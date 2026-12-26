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
//! any one clock. A clock made by the design itself (a divider's output) is refused as in `map`.
//!
//! Clear and preset act in the model at the clock's edge. So that a register cleared at once is
//! never called equal to one that waits for its clock, the clear and the preset of every class's
//! members are compared as functions of their own.
//!
//! ⛔ An output that is not proved is not thereby different: the induction knows only the classes.
//! It is called DIFFERENT when the simulation, started from undefined registers, shows both
//! designs' defined values apart, and NOT PROVED otherwise.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::sat::{refine_sat, RoundSolver, PAIR_CONFLICTS};
use super::{attribute, candidate_classes, class_index, model_with, next_net, report, simulate_defined, simulate_freeing_stuck_enables, split_by_clock, Model, Naming, Refine, RegId, RegName, SatEffort, Side, SimHolds, Stimulus, CONST};
use crate::lec::{Cone, Design, Gate, Logic, Op, Src};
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
    pub clocks: BTreeSet<String>,
    /// Registers a proof gave up on (`--conflicts`).
    pub undecided: Vec<RegName>,
    /// Where the difference starts ([`attribute`]), when something is not proved.
    pub causes: Vec<(String, String)>,
    pub rounds: usize,
    pub sat: SatEffort,
    pub reset_inputs: Vec<(String, bool)>,
}

/// The conflicts one obligation may take when the caller says nothing.
pub const CONFLICTS: i32 = PAIR_CONFLICTS;

/// The thin sequence: models with the outputs in them, candidates, proof, resets, verdict.
pub fn equal(golden: &Netlist, revised: &Netlist, lib: &Lib, holds: &SimHolds, conflicts: i32) -> Result<EqualReport, String> {
    if lib.cells.is_empty() {
        return Err("no cells in the Liberty".into());
    }
    let (g, r) = (Design::any_edge_model(golden, lib), Design::any_edge_model(revised, lib));
    let models = [with_outputs(&g, Side::Golden)?, with_outputs(&r, Side::Revised)?];
    let models: Vec<&Model> = models.iter().collect();
    let stim = Stimulus::of(&[&g, &r]).with(holds);
    let (sigs, _) = simulate_freeing_stuck_enables(&models, &stim)?;
    let (classes, inv) = candidate_classes(&models, &sigs);
    let mut classes = split_by_clock(&models, classes);
    let candidates = classes.clone();
    let mut sat = SatEffort::default();
    let (rounds, undecided) = refine_sat(&models, &mut classes, &inv, conflicts, &mut sat)?;
    let resets = unequal_resets(&models, &classes, &inv, conflicts)?;
    let mut rep = outputs(&models, &classes, &inv);
    let (undriven, cut) = (models.iter().flat_map(|m| undriven_of(m)).collect::<Vec<_>>(), models.iter().flat_map(|m| cut_read(m)).collect::<Vec<_>>());
    if !rep.unproved.is_empty() {
        // a value that nothing gives is no evidence: with a free net there is nothing to see
        if undriven.is_empty() && cut.is_empty() {
            seen_to_differ(&models, &stim, &mut rep.unproved)?;
        }
        let mut map = report(&models, &candidates, &classes, &inv, &undecided, rounds);
        map.refine = Refine::Sat;
        attribute(&models, &sigs, &classes, &inv, &mut map)?;
        rep.causes = map.causes;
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
    Ok(rep)
}

/// One design's model with its outputs as registers and, in the golden one, the constant.
fn with_outputs(d: &Design, side: Side) -> Result<Model, String> {
    let outs: Vec<String> = d.netlist().outputs.to_vec();
    let extra = |inst: &str| if inst.is_empty() { outs.clone() } else { vec![format!("{inst} <CLR>"), format!("{inst} <PRE>")] };
    let finish = |c: &mut Cone| {
        let mut add = |at: usize, name: String, clock: (&str, bool), from: Src| {
            c.gates.push(Gate { out: next_net(&name), logic: Logic::Prim(Op::Buf), pins: vec!["A".into()], ins: vec![from] });
            c.regs.insert(at, name);
            c.clock_of.insert(at, (clock.0.to_string(), clock.1));
        };
        // first, so that it heads its class
        if side == Side::Golden {
            add(0, ZERO.into(), (NO_CLOCK, true), Src::Const(false));
        }
        for o in &outs {
            add(usize::from(side == Side::Golden), format!("{o}{OUTPUT}"), (NO_CLOCK, false), Src::Net(o.clone()));
        }
    };
    let mut m = model_with(d, side, Naming::Instance, &extra, &finish)?;
    m.constant = (side == Side::Golden).then_some(0);
    Ok(m)
}

fn added(m: &Model, k: usize) -> bool {
    m.clock[k].as_ref().is_some_and(|c| c.0 == NO_CLOCK)
}

/// The outputs of both designs by name: proved when both are in one class with one polarity.
fn outputs(models: &[&Model], classes: &[Vec<RegId>], inv: &super::Polarity) -> EqualReport {
    let class_of = class_index(models, classes, &|r: RegId| inv[r.0][r.1]);
    let mut at: [HashMap<&str, (usize, bool)>; 2] = [HashMap::new(), HashMap::new()];
    let (mut registers, mut constant) = ([0; 2], [0; 2]);
    let mut clocks = BTreeSet::new();
    for (m, model) in models.iter().enumerate() {
        for (k, r) in model.regs.iter().enumerate() {
            let class = class_of[m][&super::state_net(&r.instance)];
            if let Some(o) = r.instance.strip_suffix(OUTPUT) {
                at[m].insert(o, class);
            } else if !added(model, k) {
                registers[m] += 1;
                constant[m] += usize::from(class.0 == CONST);
                clocks.extend(model.clock[k].iter().map(|(c, falls)| if *falls { format!("{c} (falling)") } else { c.clone() }));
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
        undecided: Vec::new(),
        causes: Vec::new(),
        rounds: 0,
        sat: SatEffort::default(),
        reset_inputs: Vec::new(),
    }
}

/// Every class's members against its first: clear with clear and preset with preset, crossed when
/// one of the two stores the complement. A constant needs none: whatever sets it, sets it to that.
fn unequal_resets(models: &[&Model], classes: &[Vec<RegId>], inv: &super::Polarity, conflicts: i32) -> Result<Vec<(String, String)>, String> {
    let class_of = class_index(models, classes, &|r: RegId| inv[r.0][r.1]);
    let mut solver = RoundSolver::new(models.len(), conflicts);
    let mut bad = Vec::new();
    for cl in classes {
        let h = cl[0];
        if added(models[h.0], h.1) {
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
