//! `equal`: do two netlists give the same outputs from reset on, whatever became of their
//! registers in between?
//!
//! `check` needs every register paired by name, `map` a partner for each. A netlist a synthesizer
//! wrote has neither: registers that never change are gone, equal ones merged, every name new. The
//! question that matters is about the outputs, and the register map's proof
//! ([`super::refine`]: classes of registers that hold one value in both designs, by induction)
//! answers it with two additions:
//!
//! 1. **A constant.** The golden model gets one more register that loads 0 for ever. A register
//!    that is constant after reset falls into its class (inverted when it is constant 1) and is
//!    read as that constant by whatever reads it, in the design that kept it as in the one that
//!    folded it away.
//! 2. **The outputs.** Each primary output is added to both models as a register that loads it and
//!    that nothing reads. The two of one name end in one class only if they are proved to carry
//!    the same value in every state the classes allow.
//!
//! 🔑 Several clocks, and both edges, are no obstacle: only registers on the same edge of the same
//! clock may share a class ([`super::split_by_clock`]), and the induction then holds for a tick of
//! any one clock.
//!
//! 3. **A clock the design makes itself** (a divider, a delay line, a switch between two clocks) is
//!    a net like an output: it joins the classes as a register that nothing reads. Two registers on
//!    made clocks may share a class only while their clocks do ([`name_made_clocks`]); when a round
//!    of the proof tells two clocks apart, the registers behind them are told apart and it runs
//!    again. The clocks being equal functions of equal states and inputs, their edges come at the
//!    same moment. ⚠️ Of ideal gates: a glitch on such a clock is not seen here (`vyges-cdc
//!    structure` lists the cells to look at).
//! 4. **A latch** is state that follows its input while open; only latches may share a class.
//!
//! Clear and preset act in the model at the clock's edge. So that a register cleared at once is
//! never called equal to one that waits for its clock, the clear and the preset of every class's
//! members are compared as functions of their own.
//!
//! ⛔ An output that is not proved is not thereby different: the induction knows only the classes.
//! It is called DIFFERENT when the simulation, started from undefined registers, shows both
//! designs' defined values apart, and NOT PROVED otherwise.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::sat::{refine_once, refine_sat_with, RoundSolver, PAIR_CONFLICTS};
use super::{never, attribute, candidate_classes, class_index, keeps_held, model_with, next_net, report, simulate, simulate_defined, split_by_clock, Model, Naming, Polarity, Refine, RegId, RegName, SatEffort, Side, SimHolds, Stimulus, CONST, RESET_CYCLES};
use crate::lec::{state_net, Cone, Design, Gate, Logic, Op, Src, LATCH, MADE};
use crate::liberty::Lib;
use crate::netlist::Netlist;

const ZERO: &str = "<constant 0>";
const OUTPUT: &str = " <output>";
/// The clock of an output: none a register can have, so an output is only ever compared with one.
const NO_CLOCK: &str = "<none>";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Equal,
    Different,
    NotProved,
}

/// One output seen to differ: the first cycle (0: before the first edge) and the golden value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Seen {
    pub cycle: usize,
    pub golden: bool,
}

/// A register without a partner although everything it reads has one, or next to that.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stop {
    /// Registers it reads that have no partner themselves.
    pub reads_alone: usize,
    pub revised: bool,
    pub net: String,
    /// A register of the other design had its values in simulation: the proof told them apart, not
    /// a run.
    pub had_candidate: bool,
}

#[derive(Debug, Clone)]
pub struct EqualReport {
    pub verdict: Verdict,
    /// Outputs proved, and those that are not (with where the simulation saw them differ).
    pub proved: usize,
    pub unproved: BTreeMap<String, Option<Seen>>,
    /// Outputs only one design has.
    pub only_golden: Vec<String>,
    pub only_revised: Vec<String>,
    /// Registers of one class whose clear or preset is not proved the same.
    pub resets: Vec<(String, String)>,
    /// Nets nothing drives, and latches or memories the logic reads: each is free in the proof, so
    /// with one of them nothing is called equal.
    pub undriven: Vec<RegName>,
    pub cut: Vec<RegName>,
    pub registers: (usize, usize),
    /// Registers proved constant after reset, per design.
    pub constant: (usize, usize),
    /// Registers that never changed in the simulation after reset, in any run ([`stands_still`]),
    /// per design, the constant ones among them.
    pub still: (usize, usize),
    /// The inputs that clock registers, and how many clocks the golden design makes itself.
    pub clocks: BTreeSet<String>,
    pub made_clocks: usize,
    pub latches: (usize, usize),
    /// Registers a proof gave up on (`--conflicts`).
    pub undecided: Vec<RegName>,
    /// Where the difference starts ([`attribute`]), when something is not proved.
    pub causes: Vec<(String, String)>,
    /// Where the proof stops ([`frontier`]), by the net each register drives; and how many registers
    /// of each design hold a value the other has nowhere.
    pub frontier: Vec<Stop>,
    /// Registers without a partner that drive a net of ONE name in both designs and show different
    /// defined values in simulation, the earliest first: net, cycle, golden value. A name only
    /// points here; nothing is decided by it.
    pub apart: Vec<(String, Seen)>,
    /// Registers that drive a net of ONE name and look the same in simulation, but load different
    /// values in some state where every such pair is equal: the root of what the proof loses. The
    /// state may be one that is never reached.
    pub first_split: Vec<String>,
    /// Registers that drive a net of ONE name and are no candidates for each other: simulation gave
    /// them different values, or left one of them undefined. What reads them cannot be proved.
    pub never_paired: Vec<String>,
    pub alone: (usize, usize),
    pub rounds: usize,
    pub sat: SatEffort,
    pub reset_inputs: Vec<(String, bool)>,
    /// Pairs of values of small state registers proved never to occur, and used ([`super::never`]).
    pub never_held: usize,
}

/// How many registers of [`EqualReport::frontier`] are kept.
const FRONTIER: usize = 40;

impl EqualReport {
    /// Did most registers stand still in the simulation, beyond those proved constant? Then it
    /// proposed next to nothing for what they drive, and "no difference seen in simulation" says
    /// nothing either.
    ///
    /// 🔑 A start-up that counts to a number given on the inputs: random inputs ask for a count far
    /// beyond the [`CYCLES`] simulated, and everything behind it waits. A shorter count, held in
    /// the simulation only, lets it run.
    #[must_use]
    pub fn mostly_still(&self) -> bool {
        let most = |still: usize, constant: usize, all: usize| 2 * still.saturating_sub(constant) > all;
        most(self.still.0, self.constant.0, self.registers.0) || most(self.still.1, self.constant.1, self.registers.1)
    }
}

/// A register's signature that has one value per run from the end of reset on.
fn stands_still(sig: &[u64]) -> bool {
    sig.iter().skip(RESET_CYCLES).zip(sig.iter().skip(RESET_CYCLES + 1)).all(|(a, b)| a == b)
}

/// The conflicts one obligation may take when the caller says nothing.
pub const CONFLICTS: i32 = PAIR_CONFLICTS;

/// Three attempts at most, each only when the one before left something open: with the clock gates
/// that random inputs never open driven at random, so that what is behind them moves
/// ([`super::simulate_freeing_stuck_enables`]), then without, then with what small state registers
/// never hold proved first ([`super::never`]).
///
/// 🔑 A design whose clocks were gated by the synthesizer against the one it came from: the gate
/// has an enable to drive, the register that holds through its own multiplexer has none. Driven at
/// random, the first moves and the second stands still, and two equal registers are never even
/// candidates. The first attempt is left out when only one design has such gates.
pub fn equal(golden: &Netlist, revised: &Netlist, lib: &Lib, holds: &SimHolds, conflicts: i32) -> Result<EqualReport, String> {
    equal_told(golden, revised, lib, holds, conflicts, false)
}

/// [`equal`], telling on stderr how far the proof is when `tell`.
pub fn equal_told(golden: &Netlist, revised: &Netlist, lib: &Lib, holds: &SimHolds, conflicts: i32, tell: bool) -> Result<EqualReport, String> {
    let run = |how: Attempt| attempt(golden, revised, lib, holds, (conflicts, tell), how);
    let Some((mut rep, freed)) = run(Attempt::GatesFreed)? else { return Err("no attempt was made".into()) };
    if freed && rep.verdict == Verdict::NotProved {
        if let Some((again, _)) = run(Attempt::AsSimulated)? {
            rep = again;
        }
    }
    if rep.verdict == Verdict::NotProved {
        if let Some((last, _)) = run(Attempt::StatesProved)? {
            if last.verdict == Verdict::Equal || last.proved > rep.proved {
                rep = last;
            }
        }
    }
    Ok(rep)
}

/// What an attempt does beyond the plain proof ([`equal`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Attempt {
    GatesFreed,
    AsSimulated,
    StatesProved,
}

/// The thin sequence: models with the outputs in them, candidates, proof, resets, verdict. Also
/// whether the candidates come from a simulation with clock gates driven at random. `None`: this
/// attempt has nothing that the plain one had not.
fn attempt(golden: &Netlist, revised: &Netlist, lib: &Lib, holds: &SimHolds, (conflicts, tell): (i32, bool), how: Attempt) -> Result<Option<(EqualReport, bool)>, String> {
    if lib.cells.is_empty() {
        return Err("no cells in the Liberty".into());
    }
    let revised = &one_bit_ports(golden, revised);
    let (g, r) = (Design::any_edge_model(golden, lib), Design::any_edge_model(revised, lib));
    let mut owned = [with_outputs(&g, Side::Golden)?, with_outputs(&r, Side::Revised)?];
    let made: Vec<Vec<super::Clock>> = owned.iter().map(|m| m.clock.clone()).collect();
    let stim = Stimulus::of(&[&g, &r]).with(holds);
    let none = vec![BTreeSet::new(); 2];
    let mut never_held = 0;
    if how == Attempt::StatesProved {
        let nets = [golden, revised].map(|n| register_nets(n, lib));
        for (m, net) in owned.iter_mut().zip(&nets) {
            m.never = never::of(m, net, &stim, conflicts)?;
            never_held += m.never.len();
        }
        if tell {
            eprintln!("  .. {never_held} pair(s) of values that small state registers never hold");
        }
        if never_held == 0 {
            return Ok(None);
        }
    }
    let (mut sigs, mut freed) = simulate(&[&owned[0], &owned[1]], &stim, &none)?;
    if how == Attempt::GatesFreed && freed.iter().all(|f| !f.is_empty()) {
        (sigs, _) = simulate(&[&owned[0], &owned[1]], &stim, &freed)?;
    } else {
        freed = none;
    }
    let still = [0, 1].map(|m: usize| {
        let real = |r: &RegName| r.instance != ZERO && !r.instance.ends_with(OUTPUT);
        owned[m].regs.iter().zip(&sigs[m]).filter(|(r, s)| real(r) && stands_still(s)).count()
    });
    let (mut classes, mut inv) = candidate_classes(&[&owned[0], &owned[1]], &sigs);
    join_namesakes(&[&owned[0], &owned[1]], &[golden, revised].map(|n| register_nets(n, lib)), &mut classes, &mut inv, &stim, &freed)?;
    let mut sat = SatEffort { tell, ..SatEffort::default() };
    join_only_constants(&[&owned[0], &owned[1]], &[golden, revised].map(|n| register_nets(n, lib)), &mut classes, &mut inv, &stim, &freed, conflicts, &mut sat)?;
    let candidates = classes.clone();
    let mut rounds = 0;
    // of every round: what one gave up on stays split in all later ones
    let mut undecided: Vec<RegId> = Vec::new();
    loop {
        name_made_clocks(&mut owned, &made, &classes, &inv);
        let models = [&owned[0], &owned[1]];
        classes = split_by_clock(&models, classes);
        let (n, gave_up) = refine_sat_with(&models, &mut classes, &inv, conflicts, true, &mut sat)?;
        rounds += n;
        undecided.extend(gave_up);
        if !name_made_clocks(&mut owned, &made, &classes, &inv) {
            break;
        }
    }
    undecided.sort();
    undecided.dedup();
    let models: Vec<&Model> = owned.iter().collect();
    let resets = unequal_resets(&models, &classes, &inv, conflicts)?;
    let mut rep = outputs(&models, &classes, &inv);
    let (undriven, cut) = (models.iter().flat_map(|m| undriven_of(m)).collect::<Vec<_>>(), models.iter().flat_map(|m| cut_read(m)).collect::<Vec<_>>());
    if !rep.unproved.is_empty() {
        // a value that nothing gives is no evidence: with a free net there is nothing to see
        // and the simulation ticks every register at once, which is not how made clocks and latches go
        if undriven.is_empty() && cut.is_empty() && rep.made_clocks == 0 && rep.latches == (0, 0) {
            seen_to_differ(&models, &stim, &mut rep.unproved)?;
        }
        let mut map = report(&models, &candidates, &classes, &inv, &undecided, rounds);
        map.refine = Refine::Sat;
        attribute(&models, &sigs, &classes, &inv, &mut map)?;
        rep.causes = map.causes;
        let nets = [golden, revised].map(|n| register_nets(n, lib));
        let alone = alone(&models, &classes);
        rep.alone = (alone.iter().filter(|r| r.0 == 0).count(), alone.iter().filter(|r| r.0 == 1).count());
        rep.frontier = frontier(&models, &nets, &alone, &candidates);
        rep.apart = first_apart(&models, &nets, &alone, &stim)?;
        (rep.first_split, rep.never_paired) = first_split(&models, &nets, &split_by_clock(&[models[0], models[1]], candidates), &inv, conflicts)?;
    }
    rep.verdict = if rep.unproved.values().any(Option::is_some) {
        Verdict::Different
    } else if rep.proved > 0 && [rep.unproved.len(), rep.only_golden.len(), rep.only_revised.len(), resets.len(), undriven.len(), cut.len()] == [0; 6] {
        Verdict::Equal
    } else {
        Verdict::NotProved
    };
    rep.undecided = undecided.iter().map(|r| models[r.0].regs[r.1].clone()).collect();
    (rep.resets, rep.undriven, rep.cut, rep.rounds, rep.sat) = (resets, undriven, cut, rounds, sat);
    rep.reset_inputs = stim.held.into_iter().collect();
    rep.never_held = never_held;
    rep.still = (still[0], still[1]);
    Ok(Some((rep, freed.iter().any(|f| !f.is_empty()))))
}

/// One design's model with its outputs as registers and, in the golden one, the constant.
fn with_outputs(d: &Design, side: Side) -> Result<Model, String> {
    let outs: Vec<String> = d.netlist().outputs.to_vec();
    let extra = |inst: &str| if inst.is_empty() { outs.clone() } else { vec![format!("{inst} <CLR>"), format!("{inst} <PRE>")] };
    let finish = |c: &mut Cone| {
        let made: BTreeSet<String> = c.clock_of.iter().filter(|k| k.0.ends_with(MADE)).map(|k| k.0.clone()).collect();
        let mut add = |at: usize, name: String, clock: (&str, bool), from: Src| {
            c.gates.push(Gate { out: next_net(&name), logic: Logic::Prim(Op::Buf), pins: vec!["A".into()], ins: vec![from] });
            c.regs.insert(at, name);
            c.clock_of.insert(at, (clock.0.to_string(), clock.1));
        };
        // first, so that it heads its class
        if side == Side::Golden {
            add(0, ZERO.into(), (NO_CLOCK, true), Src::Const(false));
        }
        for k in made {
            let net = k.trim_end_matches(MADE).to_string();
            add(usize::from(side == Side::Golden), k, (NO_CLOCK, false), Src::Net(net));
        }
        for o in &outs {
            add(usize::from(side == Side::Golden), format!("{o}{OUTPUT}"), (NO_CLOCK, false), Src::Net(o.clone()));
        }
    };
    let mut m = model_with(d, side, Naming::Instance, &extra, &finish)?;
    m.constant = (side == Side::Golden).then_some(0);
    Ok(m)
}

/// Each register on a made clock gets the CLASS of that clock's net for its clock, so that the same
/// clock has one name in both designs; `made` are the clocks as the models had them. True when a
/// name changed: the proof told two clocks of one name apart (or none was named yet).
///
/// Class numbers move from round to round, so a clock is named after its class's first member.
fn name_made_clocks(models: &mut [Model; 2], made: &[Vec<super::Clock>], classes: &[Vec<RegId>], inv: &super::Polarity) -> bool {
    let mut name: HashMap<(usize, String), (String, bool)> = HashMap::new();
    for cl in classes {
        let h = cl[0];
        for &(m, k) in cl {
            let i = &models[m].regs[k].instance;
            if i.ends_with(MADE) {
                name.insert((m, i.clone()), (format!("made {} {}", h.0, h.1), inv[m][k]));
            }
        }
    }
    let mut changed = false;
    for (m, was) in made.iter().enumerate() {
        for (k, c) in was.iter().enumerate() {
            let Some((net, falls)) = c.as_ref().filter(|c| c.0.ends_with(MADE)) else { continue };
            let Some((n, inverted)) = name.get(&(m, net.clone())) else { continue };
            let now = Some((n.clone(), falls ^ inverted));
            changed |= models[m].clock[k] != now;
            models[m].clock[k] = now;
        }
    }
    changed
}

/// The revised design with its one-bit ports named as the golden one names them: a vector of one
/// bit is `x` to one front end and `x[0]` to another.
fn one_bit_ports(golden: &Netlist, revised: &Netlist) -> Netlist {
    let ports = |n: &Netlist| n.inputs.iter().chain(&n.outputs).cloned().collect::<BTreeSet<String>>();
    let (g, r) = (ports(golden), ports(revised));
    let to: BTreeMap<String, String> = r
        .iter()
        .filter(|p| !g.contains(*p))
        .filter_map(|p| {
            let t = p.strip_suffix("[0]").map_or_else(|| format!("{p}[0]"), str::to_string);
            (g.contains(&t) && !r.contains(&t)).then(|| (p.clone(), t))
        })
        .collect();
    let mut n = revised.clone();
    if to.is_empty() {
        return n;
    }
    let nets: BTreeSet<&str> = revised.insts.iter().flat_map(|i| i.conns.iter().map(|(_, n)| n.as_str())).collect();
    let to: BTreeMap<String, String> = to.into_iter().filter(|(_, t)| !nets.contains(t.as_str())).collect();
    let set = |x: &mut String| {
        if let Some(t) = to.get(x.as_str()) {
            x.clone_from(t);
        }
    };
    n.inputs.iter_mut().chain(n.outputs.iter_mut()).for_each(set);
    n.insts.iter_mut().flat_map(|i| i.conns.iter_mut().map(|(_, net)| net)).for_each(set);
    n.aliases.iter_mut().flat_map(|(a, b)| [a, b]).for_each(set);
    n.constants.iter_mut().map(|(c, _)| c).for_each(set);
    n
}

fn added(m: &Model, k: usize) -> bool {
    m.clock[k].as_ref().is_some_and(|c| c.0 == NO_CLOCK)
}

/// The outputs of both designs by name: proved when both are in one class with one polarity.
fn outputs(models: &[&Model], classes: &[Vec<RegId>], inv: &super::Polarity) -> EqualReport {
    let class_of = class_index(models, classes, &|r: RegId| inv[r.0][r.1]);
    let mut at: [HashMap<&str, (usize, bool)>; 2] = [HashMap::new(), HashMap::new()];
    let (mut registers, mut constant, mut latches, mut made_clocks) = ([0; 2], [0; 2], [0; 2], 0);
    let mut clocks = BTreeSet::new();
    for (m, model) in models.iter().enumerate() {
        for (k, r) in model.regs.iter().enumerate() {
            let class = class_of[m][&state_net(&r.instance)];
            if let Some(o) = r.instance.strip_suffix(OUTPUT) {
                at[m].insert(o, class);
            } else if r.instance.ends_with(MADE) {
                made_clocks += usize::from(m == 0);
            } else if model.clock[k].as_ref().is_some_and(|c| c.0 == LATCH) {
                latches[m] += 1;
            } else if !added(model, k) {
                registers[m] += 1;
                constant[m] += usize::from(class.0 == CONST);
                clocks.extend(model.clock[k].iter().filter(|(c, _)| !c.starts_with("made ")).map(|(c, falls)| if *falls { format!("{c} (falling)") } else { c.clone() }));
            }
        }
    }
    let (mut proved, mut unproved) = (0, BTreeMap::new());
    for (o, class) in &at[0] {
        match at[1].get(o) {
            Some(c) if c == class => proved += 1,
            Some(_) => {
                unproved.insert(o.to_string(), None);
            }
            None => {}
        }
    }
    let only = |a: usize, b: usize| at[a].keys().filter(|o| !at[b].contains_key(*o)).map(|o| o.to_string()).collect::<BTreeSet<_>>().into_iter().collect();
    EqualReport {
        verdict: Verdict::NotProved,
        proved,
        unproved,
        only_golden: only(0, 1),
        only_revised: only(1, 0),
        resets: Vec::new(),
        undriven: Vec::new(),
        cut: Vec::new(),
        registers: (registers[0], registers[1]),
        constant: (constant[0], constant[1]),
        clocks,
        made_clocks,
        latches: (latches[0], latches[1]),
        undecided: Vec::new(),
        causes: Vec::new(),
        frontier: Vec::new(),
        apart: Vec::new(),
        first_split: Vec::new(),
        never_paired: Vec::new(),
        alone: (0, 0),
        rounds: 0,
        sat: SatEffort::default(),
        reset_inputs: Vec::new(), never_held: 0, still: (0, 0),
    }
}

/// Every class's members against its first: clear with clear and preset with preset, crossed when
/// one of the two stores the complement. A constant needs none: whatever sets it, sets it to that.
fn unequal_resets(models: &[&Model], classes: &[Vec<RegId>], inv: &super::Polarity, conflicts: i32) -> Result<Vec<(String, String)>, String> {
    let class_of = class_index(models, classes, &|r: RegId| inv[r.0][r.1]);
    let mut solver = RoundSolver::with(models.len(), conflicts, true);
    let mut bad = Vec::new();
    for cl in classes {
        let h = cl[0];
        // a latch's clear and preset are in what it holds and shows, at every moment
        if added(models[h.0], h.1) || models[h.0].clock[h.1].as_ref().is_some_and(|c| c.0 == LATCH) {
            continue;
        }
        let name = |r: RegId| models[r.0].regs[r.1].instance.as_str();
        for &r in &cl[1..] {
            let crossed = inv[h.0][h.1] != inv[r.0][r.1];
            for kind in ["CLR", "PRE"] {
                let other = match (crossed, kind) {
                    (false, k) => k,
                    (true, "CLR") => "PRE",
                    (true, _) => "CLR",
                };
                if !solver.same_net(models, (h.0, &format!("{} <{kind}>", name(h))), (r.0, &format!("{} <{other}>", name(r))), &class_of)? {
                    bad.push((name(h).to_string(), name(r).to_string()));
                    break;
                }
            }
        }
    }
    Ok(bad)
}

/// The unproved outputs the simulation tells apart: both values defined, whatever the registers
/// held at the start, so the difference is real. No clock-gate enable is freed here.
fn seen_to_differ(models: &[&Model], stim: &Stimulus, unproved: &mut BTreeMap<String, Option<Seen>>) -> Result<(), String> {
    let none = vec![BTreeSet::new(); models.len()];
    let (raw, _) = simulate_defined(models, stim, &none)?;
    let at = |m: usize, o: &str| models[m].regs.iter().position(|r| r.instance.strip_suffix(OUTPUT) == Some(o));
    for (o, seen) in unproved.iter_mut() {
        let (Some(a), Some(b)) = (at(0, o), at(1, o)) else { continue };
        let ((va, ka), (vb, kb)) = (&raw[0][a], &raw[1][b]);
        // an output's register shows it one cycle later
        *seen = (1..va.len()).find_map(|c| {
            let d = (va[c] ^ vb[c]) & ka[c] & kb[c];
            (d != 0).then(|| Seen { cycle: c - 1, golden: va[c] >> d.trailing_zeros() & 1 == 1 })
        });
    }
    Ok(())
}

/// The classes of two registers of one name become one when the two's defined values never
/// contradict (or always do: one stores the complement).
///
/// 🔑 A signature also says WHERE a register is undefined, and that depends on how its logic is
/// grouped: a choice between `a` and `a ^ x` with `x` undefined is `a` in one form when the choice
/// falls on `a`, and undefined in another. A register behind a corrected read, loaded from others
/// that have no reset, was equal and never compared. The proof still decides.
///
/// 🔑 Also when each of the two already looks like others of both designs: the same output of two
/// ports, both quiet in simulation, share a class, and undefined a cycle longer their partners share
/// another. The proof takes the ports apart, and each was left alone. Whole classes are joined, as
/// the proof only splits: from a coarser start it finds all that it finds from a finer one.
fn join_namesakes(models: &[&Model], net: &[HashMap<String, String>; 2], classes: &mut Vec<Vec<RegId>>, inv: &mut Polarity, stim: &Stimulus, freed: &[BTreeSet<String>]) -> Result<(), String> {
    let named = |m: usize| -> BTreeMap<&str, RegId> { models[m].regs.iter().enumerate().map(|(k, r)| (net[m].get(&r.instance).unwrap_or(&r.instance).as_str(), (m, k))).collect() };
    let (g, r) = (named(0), named(1));
    let mut at: HashMap<RegId, usize> = classes.iter().enumerate().flat_map(|(c, cl)| cl.iter().map(move |&r| (r, c))).collect();
    let mut pairs: Vec<(RegId, RegId)> = g.iter().filter_map(|(n, &a)| Some((a, *r.get(n)?))).collect();
    pairs.retain(|(a, b)| at[a] != at[b]);
    if pairs.is_empty() {
        return Ok(());
    }
    let (raw, _) = simulate_defined(models, stim, freed)?;
    for (a, b) in pairs {
        let (ca, cb) = (at[&a], at[&b]);
        if ca == cb {
            continue; // joined by an earlier pair
        }
        let ((va, ka), (vb, kb)) = (&raw[0][a.1], &raw[1][b.1]);
        // the first cycle is the undefined start
        let seen = |x: u64| (1..va.len()).any(|c| (va[c] ^ vb[c] ^ x) & ka[c] & kb[c] != 0);
        let complement = match (seen(0), seen(!0)) {
            (false, _) => false,
            (true, false) => true,
            (true, true) => continue,
        };
        // the constant's class stays, and so does its polarity
        let is_const = |c: usize| classes[c].iter().any(|r| models[r.0].constant == Some(r.1));
        let (from, to) = if is_const(cb) { (ca, cb) } else { (cb, ca) };
        let moved = std::mem::take(&mut classes[from]);
        if (inv[0][a.1] ^ inv[1][b.1]) != complement {
            moved.iter().for_each(|&(m, k)| inv[m][k] ^= true);
        }
        at.extend(moved.iter().map(|&x| (x, to)));
        classes[to].extend(moved);
        classes[to].sort_unstable(); // the constant heads its class
    }
    classes.retain(|c| !c.is_empty());
    Ok(())
}

/// A register without reset that only ever loads one value (a byte enable that is always on, passed
/// from stage to stage) is that constant from its first load on, and synthesis may fold it away.
/// When the simulation never loads it, it looks like every other register that was never written;
/// when it does, the register is undefined at the start and so looks unlike the constant.
/// Those without a namesake join the constant's class, all that are proved to keep the value while
/// all of them have it; what they hold at power-up is taken as it is for a pair of registers
/// without reset.
#[allow(clippy::too_many_arguments)]
fn join_only_constants(models: &[&Model], net: &[HashMap<String, String>; 2], classes: &mut Vec<Vec<RegId>>, inv: &mut Polarity, stim: &Stimulus, freed: &[BTreeSet<String>], conflicts: i32, sat: &mut SatEffort) -> Result<(), String> {
    let Some(home) = classes.iter().position(|c| c.iter().any(|r| models[r.0].constant == Some(r.1))) else { return Ok(()) };
    let name = |m: usize, k: usize| net[m].get(&models[m].regs[k].instance).map(String::as_str);
    let names = [0, 1].map(|m| (0..models[m].regs.len()).filter_map(|k| name(m, k)).collect::<BTreeSet<_>>());
    let (raw, _) = simulate_defined(models, stim, freed)?;
    let mut joins: BTreeMap<RegId, bool> = BTreeMap::new();
    for (m, model) in models.iter().enumerate() {
        let lone = |k: usize| !added(model, k) && name(m, k).is_some_and(|n| !names[1 - m].contains(n));
        let lone: Vec<bool> = (0..model.regs.len()).map(lone).collect();
        for value in [true, false] {
            // never the other value where the runs do load it: the stages behind rest on it
            let only = |k: usize| raw[m][k].0.iter().zip(&raw[m][k].1).all(|(v, known)| (if value { !v } else { *v }) & known == 0);
            let mut held: Vec<Option<bool>> = (0..lone.len()).map(|k| (lone[k] && only(k)).then_some(value)).collect();
            while held.iter().any(Option::is_some) {
                let keeps = keeps_held(model, stim, &held)?;
                let mut left = false;
                for (h, k) in held.iter_mut().zip(keeps) {
                    left |= h.is_some() && !k;
                    *h = h.filter(|_| k);
                }
                if !left {
                    break;
                }
            }
            // the runs may never open an enable, and then a register keeps either value: proved for
            // these alone, every other register being free
            let kept: Vec<RegId> = (0..held.len()).filter(|&k| held[k].is_some() && !joins.contains_key(&(m, k))).map(|k| (m, k)).collect();
            if kept.is_empty() {
                continue;
            }
            let zero = (0, models[0].constant.unwrap_or_default());
            let mut alone: Vec<Vec<RegId>> = vec![std::iter::once(zero).chain(kept.iter().copied()).collect()];
            let taken: BTreeSet<RegId> = alone[0].iter().copied().collect();
            alone.extend(models.iter().enumerate().flat_map(|(m, x)| (0..x.regs.len()).map(move |k| (m, k))).filter(|r| !taken.contains(r)).map(|r| vec![r]));
            let mut turned: Polarity = models.iter().map(|x| vec![false; x.regs.len()]).collect();
            kept.iter().for_each(|r| turned[r.0][r.1] = value);
            refine_sat_with(models, &mut alone, &turned, conflicts, true, sat)?;
            joins.extend(alone.iter().filter(|c| c.contains(&zero)).flatten().filter(|r| **r != zero).map(|&r| (r, value)));
        }
    }
    for c in classes.iter_mut() {
        c.retain(|r| !joins.contains_key(r));
    }
    for (&(m, k), &value) in &joins {
        inv[m][k] = value;
        classes[home].push((m, k));
    }
    classes[home].sort_unstable(); // the constant heads its class
    classes.retain(|c| !c.is_empty());
    Ok(())
}

/// The registers whose class holds none of the other design (a constant counts as shared), those
/// that read the fewest such registers first: with 0 the difference is in their own logic, or in
/// something true of the reachable states that the classes do not say.
fn frontier(models: &[&Model], net: &[HashMap<String, String>; 2], alone: &[RegId], candidates: &[Vec<RegId>]) -> Vec<Stop> {
    let had: BTreeSet<RegId> = candidates.iter().filter(|c| of_both(c)).flatten().copied().collect();
    let states: BTreeSet<(usize, String)> = alone.iter().map(|&(m, k)| (m, state_net(&models[m].regs[k].instance))).collect();
    let mut stops: Vec<Stop> = alone
        .iter()
        .map(|&(m, k)| {
            let i = &models[m].regs[k].instance;
            let own = state_net(i);
            let reads_alone = super::states_read(models[m], k).into_iter().filter(|s| *s != own && states.contains(&(m, s.clone()))).count();
            Stop { reads_alone, revised: m == 1, net: net[m].get(i).unwrap_or(i).clone(), had_candidate: had.contains(&(m, k)) }
        })
        .collect();
    stops.sort();
    stops.truncate(FRONTIER);
    stops
}

/// Same-named registers of `alone` whose defined values differ in simulation, earliest first.
fn first_apart(models: &[&Model], net: &[HashMap<String, String>; 2], alone: &[RegId], stim: &Stimulus) -> Result<Vec<(String, Seen)>, String> {
    let named = |m: usize| -> BTreeMap<&str, usize> {
        alone.iter().filter(|r| r.0 == m).filter_map(|&(_, k)| Some((net[m].get(&models[m].regs[k].instance)?.as_str(), k))).collect()
    };
    let (g, r) = (named(0), named(1));
    let none = vec![BTreeSet::new(); models.len()];
    let (raw, _) = simulate_defined(models, stim, &none)?;
    let mut out: Vec<(String, Seen)> = g
        .iter()
        .filter_map(|(n, &a)| {
            let ((va, ka), (vb, kb)) = (&raw[0][a], &raw[1][*r.get(n)?]);
            (0..va.len()).find_map(|c| {
                let d = (va[c] ^ vb[c]) & ka[c] & kb[c];
                (d != 0).then(|| (n.to_string(), Seen { cycle: c, golden: va[c] >> d.trailing_zeros() & 1 == 1 }))
            })
        })
        .collect();
    out.sort_by_key(|x| x.1.cycle);
    out.truncate(FRONTIER);
    Ok(out)
}

/// [`EqualReport::first_split`].
fn first_split(models: &[&Model], net: &[HashMap<String, String>; 2], candidates: &[Vec<RegId>], inv: &Polarity, conflicts: i32) -> Result<(Vec<String>, Vec<String>), String> {
    let place = |classes: &[Vec<RegId>]| -> HashMap<RegId, usize> { classes.iter().enumerate().flat_map(|(c, cl)| cl.iter().map(move |&r| (r, c))).collect() };
    let named = |m: usize| -> BTreeMap<&str, RegId> { models[m].regs.iter().enumerate().filter_map(|(k, r)| Some((net[m].get(&r.instance)?.as_str(), (m, k)))).collect() };
    let (g, r, seen) = (named(0), named(1), place(candidates));
    let (pairs, never): (Vec<_>, Vec<_>) = g.iter().filter_map(|(n, &a)| Some((*n, a, *r.get(n)?))).partition(|(_, a, b)| seen[a] == seen[b]);
    let mut classes: Vec<Vec<RegId>> = pairs.iter().map(|&(_, a, b)| vec![a, b]).collect();
    let paired = place(&classes);
    // a register without a namesake (arrays are named in more than one way) stays with all that looks like it
    classes.extend(candidates.iter().map(|c| c.iter().filter(|r| !paired.contains_key(r)).copied().collect::<Vec<_>>()).filter(|c| !c.is_empty()));
    refine_once(models, &mut classes, inv, conflicts)?;
    let after = place(&classes);
    let names = |v: Vec<&(&str, RegId, RegId)>| v.iter().map(|x| x.0.to_string()).take(FRONTIER).collect();
    Ok((names(pairs.iter().filter(|(_, a, b)| after[a] != after[b]).collect()), names(never.iter().collect())))
}

fn of_both(cl: &[RegId]) -> bool {
    cl.iter().any(|r| r.0 == 0) && cl.iter().any(|r| r.0 == 1)
}

/// The registers whose class holds none of the other design and is not the constant's.
fn alone(models: &[&Model], classes: &[Vec<RegId>]) -> Vec<RegId> {
    let is_const = |cl: &[RegId]| models[cl[0].0].constant == Some(cl[0].1);
    classes.iter().filter(|c| !of_both(c) && !is_const(c)).flatten().filter(|r| !added(models[r.0], r.1)).copied().collect()
}

/// Each instance's first output net: a register is known by it, as synthesis renames instances.
fn register_nets(nl: &Netlist, lib: &Lib) -> HashMap<String, String> {
    let out = |i: &crate::netlist::Inst| i.conns.iter().position(|(p, _)| lib.cells.get(&i.cell).and_then(|c| c.pins.get(p)).is_some_and(|p| p.direction == crate::liberty::Dir::Out));
    nl.insts.iter().filter_map(|i| out(i).map(|k| (i.name.clone(), i.conns[k].1.clone()))).collect()
}

fn undriven_of(m: &Model) -> Vec<RegName> {
    m.undriven.iter().map(|n| RegName { side: m.side, instance: n.clone(), name: n.clone() }).collect()
}

/// The latches and memories whose output some logic reads (a clock gate's own latch is modelled
/// with the gate and is not among them).
fn cut_read(m: &Model) -> Vec<RegName> {
    let read: BTreeSet<&str> = m.cone.free.values().filter_map(|v| v.rsplit_once('/').map(|x| x.0)).collect();
    m.cut.iter().filter(|c| read.contains(c.instance.as_str())).cloned().collect()
}

#[cfg(test)]
mod tests;
