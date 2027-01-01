//! Combinational **logic equivalence** check.
//!
//! Build a canonical ROBDD for every endpoint (primary output / flop data pin) of
//! the golden and the revised netlist in **one shared package over one shared
//! variable order**, then compare: two endpoints are equivalent *iff* their BDDs
//! are the same node. When they differ, the miter (their XOR) yields a concrete
//! input **counter-example**.
//!
//! Gate functions come from the Liberty `function` of the output pin, else from a
//! built-in standard-cell primitive map (keyed on the cell name's logic prefix —
//! INV/BUF/AND/OR/NAND/NOR/XOR/XNOR/MUX); the Liberty gives pin directions and tells
//! combinational cells from sequential. Sequential
//! state is cut at the registers: flop outputs are free inputs (`inst/Q`), flop data
//! pins are endpoints (`inst/D`) — i.e. this proves the *combinational* logic between
//! registers, the standard combinational-LEC model (registers matched by instance name).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::bdd::Bdd;
use crate::liberty::{Cell, Dir, Lib};
use crate::netlist::{Inst, Netlist};
use vyges_loom::liberty_func::Func;

#[derive(Debug, Clone)]
pub struct Mismatch {
    pub endpoint: String,
    /// a primary-input assignment under which the two designs differ
    pub counterexample: Vec<(String, bool)>,
}

#[derive(Debug, Default)]
pub struct LecReport {
    pub equivalent: bool,
    pub compared: usize,
    pub mismatches: Vec<Mismatch>,
    pub only_in_golden: Vec<String>,
    pub only_in_revised: Vec<String>,
    /// The engine gave up within its limits (the ABC engine only): neither proved nor disproved.
    pub undecided: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Buf,
    Not,
    And,
    Or,
    Nand,
    Nor,
    Xor,
    Xnor,
    Mux,
}

/// Map a cell name to a primitive logic op by its prefix (longer keywords first so
/// NAND beats AND, XNOR beats XOR, …).
fn op_of(cell: &str) -> Option<Op> {
    let c = cell.to_ascii_uppercase();
    let has = |k: &str| c.contains(k);
    if has("XNOR") {
        Some(Op::Xnor)
    } else if has("NAND") {
        Some(Op::Nand)
    } else if has("XOR") {
        Some(Op::Xor)
    } else if has("NOR") {
        Some(Op::Nor)
    } else if has("MUX") {
        Some(Op::Mux)
    } else if has("INV") || c.starts_with("NOT") {
        Some(Op::Not)
    } else if has("BUF") {
        Some(Op::Buf)
    } else if has("AND") {
        Some(Op::And)
    } else if has("OR") {
        Some(Op::Or)
    } else {
        None
    }
}

fn net_of<'a>(inst: &'a Inst, pin: &str) -> Option<&'a str> {
    inst.conns
        .iter()
        .find(|(p, _)| p == pin)
        .map(|(_, n)| n.as_str())
}

/// A gate's logic: the Liberty `function` of the pin it drives, else the primitive its cell name
/// says (a library with no `function` attributes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Logic {
    Prim(Op),
    Func(Func),
}

/// The logic of `inst` at output `out_pin`, and its input pins in the cell's pin order. With a
/// `function`, the inputs are the pins it names (a tie cell's `"1"` names none); without one, every
/// input pin but a clock. ⛔ A `function` that does not parse over the cell's input pins is an
/// error, never a fall back to the name: the name is only a guess.
fn logic_of(inst: &Inst, cell: &Cell, out_pin: &str) -> Result<(Logic, Vec<String>), String> {
    let inputs: Vec<&str> = cell
        .pins
        .iter()
        .filter(|(n, p)| p.direction == Dir::In && cell.clock_pin.as_deref() != Some(n))
        .map(|(n, _)| n.as_str())
        .collect();
    if let Some(f) = cell.pins.get(out_pin).and_then(|p| p.function.as_deref()) {
        let func = Func::parse_in(f, |p| inputs.contains(&p)).ok_or_else(|| {
            format!("cell `{}` pin `{out_pin}`: function `{f}` does not parse over its input pins", inst.cell)
        })?;
        let named = func.ports();
        let pins = inputs.iter().filter(|p| named.contains(p)).map(|p| p.to_string()).collect();
        return Ok((Logic::Func(func), pins));
    }
    let op = op_of(&inst.cell).ok_or_else(|| format!("cell `{}` is not a known logic primitive", inst.cell))?;
    Ok((Logic::Prim(op), inputs.iter().map(|p| p.to_string()).collect()))
}

/// A `function` over BDDs, `ins[k]` standing for `pins[k]`.
pub(crate) fn func_bdd(bdd: &mut Bdd, f: &Func, pins: &[String], ins: &[u32]) -> u32 {
    match f {
        Func::Port(p) => ins[pins.iter().position(|x| x == p).expect("logic_of keeps every named pin")],
        Func::Not(a) => {
            let a = func_bdd(bdd, a, pins, ins);
            bdd.not(a)
        }
        Func::And(a, b) | Func::Or(a, b) | Func::Xor(a, b) => {
            let (x, y) = (func_bdd(bdd, a, pins, ins), func_bdd(bdd, b, pins, ins));
            match f {
                Func::And(..) => bdd.and(x, y),
                Func::Or(..) => bdd.or(x, y),
                _ => bdd.xor(x, y),
            }
        }
        Func::One => bdd.one(),
        Func::Zero => bdd.zero(),
    }
}

/// A `function`'s value, `x[k]` standing for `pins[k]`.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn func_value(f: &Func, pins: &[String], x: &[bool]) -> bool {
    match f {
        Func::Port(p) => x[pins.iter().position(|q| q == p).expect("logic_of keeps every named pin")],
        Func::Not(a) => !func_value(a, pins, x),
        Func::And(a, b) => func_value(a, pins, x) && func_value(b, pins, x),
        Func::Or(a, b) => func_value(a, pins, x) || func_value(b, pins, x),
        Func::Xor(a, b) => func_value(a, pins, x) != func_value(b, pins, x),
        Func::One => true,
        Func::Zero => false,
    }
}

/// A primitive's value, `x[k]` standing for `pins[k]` (the same rules as [`apply_op`]).
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn prim_value(op: Op, pins: &[String], x: &[bool]) -> Result<bool, String> {
    let need = |n: usize| if x.len() == n { Ok(()) } else { Err(format!("primitive expected {n} input(s), got {}", x.len())) };
    if x.is_empty() && !matches!(op, Op::Mux) {
        return Err("primitive needs inputs".into());
    }
    let (and, or, odd) = (x.iter().all(|&v| v), x.iter().any(|&v| v), x.iter().filter(|&&v| v).count() % 2 == 1);
    Ok(match op {
        Op::Buf => { need(1)?; x[0] }
        Op::Not => { need(1)?; !x[0] }
        Op::And => and,
        Op::Nand => !and,
        Op::Or => or,
        Op::Nor => !or,
        Op::Xor => odd,
        Op::Xnor => !odd,
        Op::Mux => {
            need(3)?;
            let idx = |want: &str| pins.iter().position(|p| p.eq_ignore_ascii_case(want));
            let (Some(a), Some(b), Some(s)) = (idx("A"), idx("B"), idx("S")) else { return Err("MUX needs pins A, B, S".into()) };
            if x[s] { x[b] } else { x[a] }
        }
    })
}

/// What drives a gate's input pin: a net, or a constant the netlist ties the pin to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Src {
    Net(String),
    Const(bool),
}

/// The source of input `pin`: its net, else its tie (`.B(1'b0)`).
/// ⛔ A tie is an input like any other: dropping it would turn `AND2(a, 1'b0)` into `a`.
/// ⛔ An unconnected input is an error, not a dropped input: it floats, and skipping it would turn
/// `AND2(a, <open>)` into `a` just the same.
fn src_of(inst: &Inst, pin: &str) -> Result<Src, String> {
    net_of(inst, pin)
        .map(|n| Src::Net(n.to_string()))
        .or_else(|| inst.ties.iter().find(|(p, _)| p == pin).map(|&(_, v)| Src::Const(v)))
        .ok_or_else(|| format!("input pin `{pin}` of instance `{}` ({}) is unconnected", inst.name, inst.cell))
}

/// One design's view: net -> (inst index, output pin); plus the netlist + lib.
pub(crate) struct Design<'a> {
    nl: &'a Netlist,
    lib: &'a Lib,
    driver: BTreeMap<&'a str, (usize, &'a str)>,
    /// Nets touching an instance whose cell is NOT in the Liberty: net -> that instance. Without
    /// the cell's pin directions nothing says whether the instance drives the net.
    unknown: BTreeMap<&'a str, &'a str>,
    /// Nets a `supply0` / `supply1` declaration holds constant (loom `Netlist.constants`).
    constants: BTreeMap<&'a str, bool>,
    /// `assign a = b;` names one net twice. Each name that is not the class's source maps to it:
    /// the one name that is driven, constant or a primary input ([`resolve_aliases`]).
    alias: BTreeMap<&'a str, &'a str>,
    /// Registers are state, not cut points: a register output is a gate over the register's
    /// stored value ([`seq_cone`]) instead of a free input.
    sequential: bool,
    /// The sequential model with every state element outside it (a latch, a memory macro, a bank,
    /// a `statetable`: [`outside_edge_model`]) cut as `check` cuts every register ([`is_cut`]):
    /// its output a free input named by [`cut_var`], so it pairs by instance name. Only the
    /// register map asks for it ([`Design::register_model`]); `sec` and `prove` refuse them.
    ///
    /// [`is_cut`]: Design::is_cut
    /// [`cut_var`]: Design::cut_var
    cut_outside: bool,
    /// Registers on either clock edge ([`Design::any_edge_model`]).
    any_edge: bool,
    /// Instance name -> its index, for the register pin endpoints ([`Design::pin_endpoint`]).
    inst_at: HashMap<&'a str, usize>,
}

/// The register pin endpoints `check` compares beside D (gap L7): the function driving each `ff`
/// register's clock (`CK`, its `clocked_on`), clear (`CLR`) and preset (`PRE`), keyed
/// `inst/<kind>` and read through the virtual net `inst <kind>` ([`Design::pin_endpoint`]).
pub(crate) const PIN_KINDS: [&str; 3] = ["CK", "CLR", "PRE"];

/// One register pin endpoint as a gate: its logic, the pins it reads, and their sources.
type PinGate = (Logic, Vec<String>, Vec<Src>);

/// A state element the one-clock-edge register model ([`Reg`]) cannot hold: a sequential cell
/// whose state is not one `ff` group (a `latch`, which is level-sensitive; a memory macro,
/// sequential only by its clock pin; an `ff_bank`, `latch_bank` or `statetable`).
pub(crate) fn outside_edge_model(cell: &Cell) -> bool {
    cell.is_seq && cell.seq_group.as_ref().is_none_or(|g| g.latch)
}

/// A cell whose one state group is a `latch`.
fn is_latch(cell: &Cell) -> bool {
    cell.seq_group.as_ref().is_some_and(|g| g.latch)
}

/// Is `logic` the AND of all of `pins`, each once (an AND primitive, or a `function` that is an
/// AND tree of the pins)?
fn is_and_of(logic: &Logic, pins: &[String]) -> bool {
    fn leaves<'f>(f: &'f Func, out: &mut Vec<&'f str>) -> bool {
        match f {
            Func::Port(p) => {
                out.push(p);
                true
            }
            Func::And(a, b) => leaves(a, out) && leaves(b, out),
            _ => false,
        }
    }
    match logic {
        Logic::Prim(op) => *op == Op::And && pins.len() >= 2,
        Logic::Func(f) => {
            let mut v = Vec::new();
            if !leaves(f, &mut v) || v.len() < 2 {
                return false;
            }
            v.sort_unstable();
            let n = v.len();
            v.dedup();
            v.len() == n && v.len() == pins.len() && pins.iter().all(|p| v.contains(&p.as_str()))
        }
    }
}

impl<'a> Design<'a> {
    pub(crate) fn new(nl: &'a Netlist, lib: &'a Lib) -> Design<'a> {
        let mut driver = BTreeMap::new();
        let mut unknown = BTreeMap::new();
        for (i, inst) in nl.insts.iter().enumerate() {
            if let Some(cell) = lib.cells.get(&inst.cell) {
                for (pin, net) in &inst.conns {
                    if cell.pins.get(pin).map(|p| p.direction) == Some(Dir::Out) {
                        driver.insert(net.as_str(), (i, pin.as_str()));
                    }
                }
            } else {
                for (_, net) in &inst.conns {
                    unknown.entry(net.as_str()).or_insert(inst.name.as_str());
                }
            }
        }
        let constants: BTreeMap<&str, bool> = nl.constants.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let alias = resolve_aliases(nl, &driver, &constants);
        let inst_at = nl.insts.iter().enumerate().map(|(i, inst)| (inst.name.as_str(), i)).collect();
        Design { nl, lib, driver, unknown, constants, alias, sequential: false, cut_outside: false, any_edge: false, inst_at }
    }

    /// The netlist this view reads.
    pub(crate) fn netlist(&self) -> &'a Netlist {
        self.nl
    }

    /// The Liberty this view reads.
    pub(crate) fn liberty(&self) -> &'a Lib {
        self.lib
    }

    /// The design with its registers kept as state (the sequential model, [`seq_cone`]).
    #[cfg_attr(not(feature = "abc"), allow(dead_code))]
    pub(crate) fn sequential(nl: &'a Netlist, lib: &'a Lib) -> Design<'a> {
        Design { sequential: true, ..Design::new(nl, lib) }
    }

    /// The register map's model ([`crate::map`]): [`Design::sequential`] for every `ff`, and every
    /// state element outside it ([`outside_edge_model`]) CUT exactly as `check` cuts a register,
    /// one model in both commands.
    ///
    /// ⛔ A latch is level-sensitive and a memory macro has no `ff` group: the one-clock-edge
    /// model of [`Reg`] holds neither, and a clock-gate enable latch and SRAM macros are in nearly
    /// every real core. `check` already treats them as every register: an output is the free
    /// variable `inst/<pin>` ([`Design::cut_var`]), shared by name with the other design. The map
    /// takes that same assumption (two such cells of one instance name hold one value) and lists
    /// each cell it cut, so the assumption is in the report, never silent.
    pub(crate) fn register_model(nl: &'a Netlist, lib: &'a Lib) -> Design<'a> {
        Design { cut_outside: true, ..Design::sequential(nl, lib) }
    }

    /// [`Design::register_model`] with every clock a netlist can have: a register on either edge, one
    /// whose clock the design makes itself (a divider, a delay line, a switch between two clocks:
    /// its clock is then a net of the cone, named in [`Cone::clock_of`]), and latches as state. For
    /// a caller that compares a register only with registers of the same clock AND edge, and proves
    /// the made clocks the same, as [`crate::map::equal`] does.
    #[cfg_attr(not(feature = "sat"), allow(dead_code))]
    pub(crate) fn any_edge_model(nl: &'a Netlist, lib: &'a Lib) -> Design<'a> {
        Design { any_edge: true, ..Design::register_model(nl, lib) }
    }

    /// Is `net` an output of a state element this model cuts: any register in the combinational
    /// model, a latch or memory in the register map's model ([`Design::register_model`]), nothing
    /// in `sec`?
    fn is_cut(&self, net: &str) -> bool {
        let Some(&(i, _)) = self.driver.get(net) else { return false };
        match self.lib.cells.get(&self.nl.insts[i].cell).filter(|c| c.is_seq) {
            Some(cell) => !self.sequential || (self.cut_outside && outside_edge_model(cell) && !(self.any_edge && is_latch(cell))),
            None => false,
        }
    }

    /// Is `net` a free input of the model (a primary input, a register output, or undriven)?
    /// ⛔ An "undriven" net that touches an instance of a cell missing from the Liberty is an
    /// error, not a free input: that instance may well drive it, and treating it as free in both
    /// designs would compare it equal whatever the cell computes.
    fn is_free(&self, net: &str) -> Result<bool, String> {
        if self.nl.inputs.iter().any(|p| p == net) || self.is_cut(net) {
            return Ok(true);
        }
        if self.driver.contains_key(net) {
            return Ok(false);
        }
        match self.unknown.get(net) {
            Some(inst) => Err(format!(
                "net `{net}` connects to instance `{inst}`, whose cell `{}` is not in the Liberty",
                self.nl.insts.iter().find(|i| i.name == *inst).map(|i| i.cell.as_str()).unwrap_or("?")
            )),
            None => Ok(true),
        }
    }

    /// The register (instance, output pin) driving `net`, if a sequential cell drives it.
    fn seq_driver(&self, net: &str) -> Option<(&'a str, &'a str)> {
        let &(i, pin) = self.driver.get(net)?;
        let inst = &self.nl.insts[i];
        self.lib.cells.get(&inst.cell).filter(|c| c.is_seq).map(|_| (inst.name.as_str(), pin))
    }

    /// The variable free input `net` reads, shared by both designs, and whether it reads it
    /// inverted. A register output is `inst/pin`, so a register matches by its INSTANCE name
    /// whatever its output net is called (repair renames it when it buffers an output port); any
    /// other free input is its net.
    ///
    /// ⛔ A register is ONE value. Its outputs are read through its Liberty `ff` group: a pin whose
    /// function is the stored value (`IQ`) is the variable `inst/<that pin>`, and a pin whose
    /// function is its complement (`IQN`, or `!IQ`) is that same variable inverted. With each pin
    /// its own variable, a netlist reading `QN` against one inverting `Q` was reported different
    /// under the impossible assignment Q=1 QN=1. A cell with no pin of the stored value, or an
    /// output with another function (or none), keeps `inst/<pin>` as before.
    fn cut_var(&self, net: &str) -> (String, bool) {
        let Some((inst, pin)) = self.seq_driver(net) else { return (net.to_string(), false) };
        let plain = (format!("{inst}/{pin}"), false);
        let Some(cell) = self.driver.get(net).and_then(|&(i, _)| self.lib.cells.get(&self.nl.insts[i].cell)) else { return plain };
        let Some(g) = cell.seq_group.as_ref() else { return plain };
        // Some(false): the pin shows the stored value; Some(true): its complement
        let polarity = |p: &str| -> Option<bool> {
            let f = cell.pins.get(p).filter(|x| x.direction == Dir::Out)?.function.as_deref()?;
            match Func::parse_in(f, |x| x == g.iq || x == g.iqn)? {
                Func::Port(x) => Some(x == g.iqn),
                Func::Not(a) => match *a {
                    Func::Port(x) => Some(x == g.iq),
                    _ => None,
                },
                _ => None,
            }
        };
        let Some(inverted) = polarity(pin) else { return plain };
        match cell.pins.keys().find(|p| polarity(p) == Some(false)) {
            Some(q) => (format!("{inst}/{q}"), inverted),
            None => plain,
        }
    }

    /// The primary input a register's clock pin reaches through buffers (cells whose function is
    /// one input pin). ⛔ Anything else on the way (an inverter, a clock gate, logic) is an error:
    /// the sequential model has ONE clock, the same rising edge for every register.
    #[cfg_attr(not(feature = "abc"), allow(dead_code))]
    fn clock_root(&self, inst: &Inst, pin: &str) -> Result<String, String> {
        let mut net = match src_of(inst, pin)? {
            Src::Net(n) => n,
            Src::Const(_) => return Err(format!("register `{}`: clock pin `{pin}` is tied to a constant", inst.name)),
        };
        let mut seen = BTreeSet::new();
        while let Some(&(i, out)) = self.driver.get(net.as_str()) {
            let b = &self.nl.insts[i];
            let cell = &self.lib.cells[&b.cell];
            let via = match logic_of(b, cell, out) {
                Ok((Logic::Func(Func::Port(p)), _)) if !cell.is_seq => p,
                Ok((Logic::Prim(Op::Buf), pins)) if !cell.is_seq && pins.len() == 1 => pins[0].clone(),
                _ => break,
            };
            if !seen.insert(net.clone()) {
                return Err(format!("register `{}`: its clock buffers form a loop at `{net}`", inst.name));
            }
            net = match src_of(b, &via)? {
                Src::Net(n) => n,
                Src::Const(_) => return Err(format!("register `{}`: its clock is a constant", inst.name)),
            };
        }
        if self.nl.inputs.iter().any(|p| p == &net) {
            Ok(net)
        } else {
            Err(format!(
                "register `{}`: its clock reaches net `{net}`, which is not a primary input (an inverted, gated or generated clock is not modelled)",
                inst.name
            ))
        }
    }

    /// The register map's clock model ([`Design::register_model`] only): the primary input a
    /// register's clock pin reaches, and the clock gates on the way (instance indices). A gate is
    /// one of exactly two structures, both the standard integrated clock gate:
    ///
    /// - an AND (a cell whose logic is the AND of its inputs) of ONE clock and the stored-value
    ///   outputs of enable latches, each latch transparent while its own clock is LOW (`enable`
    ///   `!<pin>`), its clock on the same root and gated by nothing this gate does not also gate;
    /// - a library clock-gate cell whose `clock_gating_integrated_cell` is `latch_posedge`
    ///   (`_precontrol` / `_postcontrol`): its `clock : true` pin is the clock and its other
    ///   inputs (enable and test enable) are ORed into the latched enable.
    ///
    /// 🔑 Why a register behind such gates loads `en ? next : state` at the root's rising edge:
    /// the root is low just before the edge, every gated clock on it is then low too, so every
    /// enable latch is transparent and holds its D at the edge; the gated clock rises with the
    /// root iff every latch holds 1. During the high phase a latch whose own clock is gated off may
    /// open, but the gate's other enable is then 0, so the output cannot glitch.
    ///
    /// ⛔ Anything else on a clock path (an inverter, other logic, an AND of two clocks, a latch
    /// open on the high phase, a register output, a negedge clock-gate cell) is refused with a
    /// message naming it. `sec` and `prove` keep [`Design::clock_root`]: they refuse every gate.
    ///
    /// The flag returned: an odd number of inverters lies on the way. Only in
    /// [`Design::any_edge_model`], and only on a path without clock gates; refused otherwise.
    pub(crate) fn clock_path(&self, inst: &Inst, pin: &str) -> Result<(String, bool, Vec<usize>), String> {
        let net = match src_of(inst, pin)? {
            Src::Net(n) => n,
            Src::Const(_) => return Err(format!("register `{}`: clock pin `{pin}` is tied to a constant", inst.name)),
        };
        let (net, falls) = if self.any_edge { self.through_inverters(&net)? } else { (net, false) };
        let (root, mut gates) = self.trace_clock(&inst.name, &net, &mut BTreeSet::new())?;
        let mut seen = BTreeSet::new();
        gates.retain(|g| seen.insert(*g));
        if falls && !gates.is_empty() {
            return Err(format!("register `{}`: its clock is gated and then inverted; only buffers and inverters, or a clock gate read upright, are modelled", inst.name));
        }
        Ok((root, falls, gates))
    }

    /// `net` followed back through buffers and inverters: the first net something else drives, and
    /// whether the way there inverts.
    fn through_inverters(&self, net: &str) -> Result<(String, bool), String> {
        let mut net = self.alias.get(net).copied().unwrap_or(net).to_string();
        let (mut falls, mut seen) = (false, BTreeSet::new());
        while seen.insert(net.clone()) && !self.nl.inputs.contains(&net) {
            let Some(&(i, out)) = self.driver.get(net.as_str()) else { break };
            let (b, cell) = (&self.nl.insts[i], &self.lib.cells[&self.nl.insts[i].cell]);
            if cell.is_seq || cell.clock_gating.is_some() {
                break;
            }
            let (logic, pins) = logic_of(b, cell, out)?;
            let (pin, inverts) = match &logic {
                Logic::Func(Func::Port(p)) => (p.clone(), false),
                Logic::Prim(Op::Buf) if pins.len() == 1 => (pins[0].clone(), false),
                Logic::Func(Func::Not(f)) => match &**f {
                    Func::Port(p) => (p.clone(), true),
                    _ => break,
                },
                Logic::Prim(Op::Not) if pins.len() == 1 => (pins[0].clone(), true),
                _ => break,
            };
            let Src::Net(n) = src_of(b, &pin)? else { break };
            falls ^= inverts;
            net = self.alias.get(n.as_str()).map_or(n.clone(), |s| s.to_string());
        }
        Ok((net, falls))
    }

    /// [`Design::through_inverters`], and with `gates` through library clock-gate cells too: the clock
    /// behind them, whether the way from the last of them inverts it, and the gates.
    ///
    /// A gate is passed only when what it clocks is reached upright: its registers then load at the
    /// edge of its own clock pin that opens it, under the enable it holds there, whatever makes that
    /// clock. Behind an inverter the gate's output stays a clock of its own.
    fn through_gates(&self, net: &str, gates: bool) -> Result<(String, bool, Vec<usize>), String> {
        let (mut net, mut falls) = self.through_inverters(net)?;
        let mut passed = Vec::new();
        while gates && !falls && !self.nl.inputs.contains(&net) {
            let Some(&(i, _)) = self.driver.get(net.as_str()) else { break };
            let cell = &self.lib.cells[&self.nl.insts[i].cell];
            let latched_low = matches!(cell.clock_gating.as_deref(), Some("latch_posedge" | "latch_posedge_precontrol" | "latch_posedge_postcontrol"));
            let (true, Some(ck), false) = (latched_low, cell.clock_pin.as_deref(), passed.contains(&i)) else { break };
            let Src::Net(from) = src_of(&self.nl.insts[i], ck)? else { break };
            passed.push(i);
            (net, falls) = self.through_inverters(&from)?;
        }
        Ok((net, falls, passed))
    }

    fn trace_clock(&self, reg: &str, net: &str, seen: &mut BTreeSet<String>) -> Result<(String, Vec<usize>), String> {
        let net = self.alias.get(net).copied().unwrap_or(net);
        if self.nl.inputs.iter().any(|p| p == net) {
            return Ok((net.to_string(), Vec::new()));
        }
        if !seen.insert(net.to_string()) {
            return Err(format!("register `{reg}`: its clock path loops at `{net}`"));
        }
        let Some(&(i, out)) = self.driver.get(net) else {
            return Err(format!("register `{reg}`: its clock reaches net `{net}`, which is neither a primary input nor driven"));
        };
        let b = &self.nl.insts[i];
        let cell = &self.lib.cells[&b.cell];
        let refuse = |what: &str| {
            format!(
                "register `{reg}`: its clock passes {what} (`{}`, {}) at net `{net}`; only buffers and the standard clock gate (a low-phase enable latch ANDed with the clock, or a latch_posedge clock-gate cell) are modelled",
                b.name, b.cell
            )
        };
        let src = |p: &str| -> Result<String, String> {
            match src_of(b, p)? {
                Src::Net(n) => Ok(self.alias.get(n.as_str()).map(|s| s.to_string()).unwrap_or(n)),
                Src::Const(_) => Err(refuse(&format!("a gate with input `{p}` tied to a constant"))),
            }
        };
        if let Some(kind) = &cell.clock_gating {
            if !matches!(kind.as_str(), "latch_posedge" | "latch_posedge_precontrol" | "latch_posedge_postcontrol") {
                return Err(refuse(&format!("a clock-gate cell of type `{kind}`")));
            }
            let Some(ck) = cell.clock_pin.as_deref() else { return Err(refuse("a clock-gate cell with no clock pin")) };
            let (root, mut gates) = self.trace_clock(reg, &src(ck)?, seen)?;
            gates.push(i);
            return Ok((root, gates));
        }
        if cell.is_seq {
            return Err(refuse(if is_latch(cell) { "a latch output" } else { "a register output (a generated clock)" }));
        }
        let (logic, pins) = logic_of(b, cell, out)?;
        match &logic {
            Logic::Func(Func::Port(p)) => return self.trace_clock(reg, &src(p)?, seen),
            Logic::Prim(Op::Buf) if pins.len() == 1 => return self.trace_clock(reg, &src(&pins[0])?, seen),
            Logic::Func(Func::Not(_)) | Logic::Prim(Op::Not) => return Err(refuse("an inverter")),
            _ if !is_and_of(&logic, &pins) => return Err(refuse("a logic gate that is not an AND")),
            _ => {}
        }
        // an AND: one clock, the rest enable latches
        let (mut clock, mut latches) = (None, Vec::new());
        for p in &pins {
            let n = src(p)?;
            match self.enable_latch(&n) {
                Some(l) => latches.push(l),
                None if clock.is_none() => clock = Some(n),
                None => return Err(refuse("an AND of two clocks (or of a clock and logic)")),
            }
        }
        let Some(clock) = clock else { return Err(refuse("an AND of enable latches with no clock")) };
        let (root, mut gates) = self.trace_clock(reg, &clock, seen)?;
        let mut allowed: BTreeSet<usize> = gates.iter().copied().collect();
        allowed.extend(latches.iter().copied());
        for &l in &latches {
            let li = &self.nl.insts[l];
            let lc = &self.lib.cells[&li.cell];
            let g = lc.seq_group.as_ref().expect("enable_latch checks the group");
            let ins: Vec<&str> = lc.pins.iter().filter(|(_, x)| x.direction == Dir::In).map(|(n, _)| n.as_str()).collect();
            let en = g.attrs.get("enable").map(String::as_str).unwrap_or("");
            let Some(Func::Not(e)) = Func::parse_in(en, |x| ins.contains(&x)) else {
                return Err(format!(
                    "register `{reg}`: clock-gate latch `{}` ({}) is transparent on `{en}`, not while its clock is low; only a low-phase enable latch gates a clock",
                    li.name, li.cell
                ));
            };
            let Func::Port(ep) = *e else {
                return Err(format!("register `{reg}`: clock-gate latch `{}` ({}) has enable `{en}`, not one pin's low phase", li.name, li.cell));
            };
            let lnet = match src_of(li, &ep)? {
                Src::Net(n) => n,
                Src::Const(_) => return Err(format!("register `{reg}`: clock-gate latch `{}`: its enable pin is tied to a constant", li.name)),
            };
            let (lroot, lgates) = self.trace_clock(reg, &lnet, &mut BTreeSet::new())?;
            if lroot != root {
                return Err(format!("register `{reg}`: clock-gate latch `{}` is clocked by `{lroot}`, the gate by `{root}`", li.name));
            }
            if let Some(x) = lgates.iter().find(|x| !allowed.contains(x)) {
                return Err(format!(
                    "register `{reg}`: clock-gate latch `{}` is gated by `{}`, which does not gate its clock gate: it may open while the gated clock is high",
                    li.name, self.nl.insts[*x].name
                ));
            }
            gates.push(l);
        }
        Ok((root, gates))
    }

    /// The primary inputs that only ever reach registers' asynchronous clear or preset pins, each
    /// with the value that holds every one of them INACTIVE (the register map's stimulus,
    /// [`crate::map`]; never a modelling assumption).
    ///
    /// 🔑 Detected from the Liberty and the netlist, never from a name: from the input, forward
    /// through buffers and inverters only (a cell whose function is one input pin, or its
    /// negation), every pin reached must be a pin of a register's `ff` group's `clear` or
    /// `preset`, and that expression must be the pin or its negation (active high or low). The
    /// inactive value at the input is the pin's inactive level through the path's parity, and all
    /// pins must agree. Anything else reached (a data, clock or enable pin, other logic, a latch, a
    /// memory, a primary output, a pin with a compound clear) disqualifies the input.
    pub(crate) fn reset_inputs(&self) -> BTreeMap<String, bool> {
        let mut readers: HashMap<&str, Vec<(usize, &str)>> = HashMap::new();
        for (i, inst) in self.nl.insts.iter().enumerate() {
            let Some(cell) = self.lib.cells.get(&inst.cell) else { continue };
            for (pin, net) in &inst.conns {
                if cell.pins.get(pin).map(|p| p.direction) == Some(Dir::In) {
                    let net = self.alias.get(net.as_str()).copied().unwrap_or(net.as_str());
                    readers.entry(net).or_default().push((i, pin.as_str()));
                }
            }
        }
        let outputs: BTreeSet<&str> = self.nl.outputs.iter().map(|o| self.alias.get(o.as_str()).copied().unwrap_or(o.as_str())).collect();
        let mut out = BTreeMap::new();
        'input: for pi in &self.nl.inputs {
            let mut inactive: Option<bool> = None;
            let mut seen = BTreeSet::new();
            let mut stack: Vec<(&str, bool)> = vec![(pi.as_str(), false)];
            while let Some((net, flip)) = stack.pop() {
                if !seen.insert((net, flip)) {
                    continue;
                }
                if outputs.contains(net) {
                    continue 'input;
                }
                for &(i, pin) in readers.get(net).map(Vec::as_slice).unwrap_or(&[]) {
                    let inst = &self.nl.insts[i];
                    let cell = &self.lib.cells[&inst.cell];
                    if cell.is_seq {
                        let Some(g) = cell.seq_group.as_ref().filter(|g| !g.latch) else { continue 'input };
                        let ins: Vec<&str> = cell.pins.iter().filter(|(_, x)| x.direction == Dir::In).map(|(n, _)| n.as_str()).collect();
                        let mut level = None;
                        for key in ["clear", "preset"] {
                            let Some(e) = g.attrs.get(key) else { continue };
                            match Func::parse_in(e, |x| ins.contains(&x)) {
                                Some(Func::Port(p)) if p == pin => level = Some(true),
                                Some(Func::Not(b)) if matches!(&*b, Func::Port(p) if p == pin) => level = Some(false),
                                Some(f) if f.ports().contains(&pin) => continue 'input,
                                _ => {}
                            }
                        }
                        // the input's value that holds this pin inactive
                        let Some(active) = level else { continue 'input };
                        let v = !active ^ flip;
                        if *inactive.get_or_insert(v) != v {
                            continue 'input;
                        }
                        continue;
                    }
                    let Some(out_pin) = cell.pins.iter().find(|(_, x)| x.direction == Dir::Out).map(|(n, _)| n.as_str()) else { continue 'input };
                    let flip2 = match logic_of(inst, cell, out_pin) {
                        Ok((Logic::Func(Func::Port(p)), _)) if p == pin => flip,
                        Ok((Logic::Func(Func::Not(b)), _)) if matches!(&*b, Func::Port(p) if p == pin) => !flip,
                        Ok((Logic::Prim(Op::Buf), pins)) if pins.len() == 1 => flip,
                        Ok((Logic::Prim(Op::Not), pins)) if pins.len() == 1 => !flip,
                        _ => continue 'input,
                    };
                    if cell.pins.iter().filter(|(_, x)| x.direction == Dir::Out).count() != 1 {
                        continue 'input;
                    }
                    if let Some(n) = net_of(inst, out_pin) {
                        stack.push((self.alias.get(n).copied().unwrap_or(n), flip2));
                    }
                }
            }
            if let Some(v) = inactive {
                out.insert(pi.clone(), v);
            }
        }
        out
    }

    /// The latch whose stored value (not its complement) drives `net`, by instance index.
    fn enable_latch(&self, net: &str) -> Option<usize> {
        let &(i, out) = self.driver.get(net)?;
        let cell = self.lib.cells.get(&self.nl.insts[i].cell)?;
        let g = cell.seq_group.as_ref().filter(|g| g.latch)?;
        (cell.pins.get(out)?.function.as_deref().map(str::trim) == Some(g.iq.as_str())).then_some(i)
    }

    /// The enable clock gate `gate` (an instance index from [`Design::clock_path`]) latches: a
    /// latch's `data_in`, a clock-gate cell's enable inputs ORed. As a `function` over its pins,
    /// with the pins it reads and their sources.
    pub(crate) fn gate_enable(&self, gate: usize) -> Result<(Func, Vec<String>, Vec<Src>), String> {
        let b = &self.nl.insts[gate];
        let cell = &self.lib.cells[&b.cell];
        let ins: Vec<&str> = cell.pins.iter().filter(|(_, x)| x.direction == Dir::In).map(|(n, _)| n.as_str()).collect();
        let f = match cell.seq_group.as_ref().filter(|g| g.latch && cell.clock_gating.is_none()) {
            Some(g) => {
                let d = g.attrs.get("data_in").ok_or_else(|| format!("clock-gate latch `{}` ({}): no `data_in`", b.name, b.cell))?;
                Func::parse_in(d, |x| ins.contains(&x))
                    .ok_or_else(|| format!("clock-gate latch `{}` ({}): `data_in` `{d}` does not parse over its input pins", b.name, b.cell))?
            }
            None => ins
                .iter()
                .filter(|p| cell.clock_pin.as_deref() != Some(**p))
                .map(|p| Func::Port(p.to_string()))
                .reduce(|a, x| Func::Or(Box::new(a), Box::new(x)))
                .ok_or_else(|| format!("clock-gate cell `{}` ({}): no enable input", b.name, b.cell))?,
        };
        let mut pins: Vec<String> = f.ports().into_iter().map(str::to_string).collect();
        pins.sort();
        pins.dedup();
        let srcs = pins.iter().map(|p| src_of(b, p)).collect::<Result<_, _>>()?;
        Ok((f, pins, srcs))
    }

    /// Endpoints to compare, as (key, net): primary outputs by port name, flop data pins
    /// (setup-constrained) as `inst/pin` — matched by the register, not by its data net — and,
    /// for every `ff` register, its clock, clear and preset functions as `inst/CK`, `inst/CLR`,
    /// `inst/PRE` ([`PIN_KINDS`]).
    ///
    /// 🔑 Gap L7: with D alone, a clock gate whose enable is dropped (the gate's AND made a buffer)
    /// compared equal, because nothing read what drives a clock pin. The clock, clear and preset
    /// pins are compared like D, in the same cut model: a function of primary inputs and cut
    /// points (a clock-gate latch or cell output is the free variable `inst/<pin>`). A register
    /// with no `clear` (or `preset`) compares the constant 0, so a flop with a tied-off reset pin
    /// still matches one without. A register stored inverted must have clear and preset swapped:
    /// its clear is the other design's preset (the renamed check's `invnorm` flip swaps the pins).
    fn endpoints(&self) -> BTreeMap<String, String> {
        let mut e: BTreeMap<String, String> = self.nl.outputs.iter().map(|o| (o.clone(), o.clone())).collect();
        for inst in &self.nl.insts {
            if let Some(cell) = self.lib.cells.get(&inst.cell) {
                if cell.is_seq {
                    for (pin, p) in &cell.pins {
                        if !p.setup.is_empty() {
                            if let Some(n) = net_of(inst, pin) {
                                e.insert(format!("{}/{pin}", inst.name), n.to_string());
                            }
                        }
                    }
                    if cell.seq_group.as_ref().is_some_and(|g| !g.latch) {
                        for kind in PIN_KINDS {
                            e.entry(format!("{}/{kind}", inst.name)).or_insert_with(|| format!("{} <{kind}>", inst.name));
                        }
                    }
                }
            }
        }
        e
    }

    /// The register pin endpoint virtual net `net` (`inst <CK>`, `inst <CLR>`, `inst <PRE>`) as one
    /// gate: the `ff` group's `clocked_on`, `clear` or `preset` over the pins it reads (the
    /// constant 0 when the group has none). `None` for any other net. (A space cannot occur in a
    /// netlist name, so the virtual net collides with none.)
    fn pin_endpoint(&self, net: &str) -> Option<Result<PinGate, String>> {
        let (name, rest) = net.rsplit_once(' ')?;
        let kind = rest.strip_prefix('<')?.strip_suffix('>')?;
        let key = match kind {
            "CK" => "clocked_on",
            "CLR" => "clear",
            "PRE" => "preset",
            _ => return None,
        };
        let inst = &self.nl.insts[*self.inst_at.get(name)?];
        let cell = self.lib.cells.get(&inst.cell)?;
        let g = cell.seq_group.as_ref().filter(|g| !g.latch)?;
        let Some(expr) = g.attrs.get(key) else {
            return Some(Ok((Logic::Prim(Op::Buf), vec!["A".into()], vec![Src::Const(false)])));
        };
        let inputs: Vec<&str> = cell.pins.iter().filter(|(_, p)| p.direction == Dir::In).map(|(n, _)| n.as_str()).collect();
        let Some(f) = Func::parse_in(expr, |p| inputs.contains(&p)) else {
            return Some(Err(format!("register `{}` ({}): `{key}` `{expr}` does not parse over its input pins", inst.name, inst.cell)));
        };
        let mut pins: Vec<String> = f.ports().into_iter().map(str::to_string).collect();
        pins.sort();
        pins.dedup();
        let ins: Result<Vec<Src>, String> = pins.iter().map(|p| src_of(inst, p)).collect();
        Some(ins.map(|ins| (Logic::Func(f), pins, ins)))
    }
}

/// Gives each `inout` port the part it plays here, as this engine compares `outputs` and lets
/// `inputs` go free: one that a cell, a constant or another input drives is an output, compared with
/// the other design's; one that nothing drives is an input, the same free variable in both. Read as
/// neither, a pad that is only read was an undriven net of each design alone, and a pad driven
/// differently in the two was never compared.
///
/// One on a pin of unknown or `inout` direction (a pad cell, a cell the Liberty lacks) stays as it
/// is: nothing says who drives it.
pub fn direct_inouts(nl: &mut Netlist, lib: &Lib) {
    let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
    {
        let d = Design::new(nl, lib);
        let either: BTreeSet<&str> = nl
            .insts
            .iter()
            .flat_map(|i| i.conns.iter().map(move |(pin, net)| (i, pin, net)))
            .filter(|(i, pin, _)| match lib.cells.get(&i.cell) {
                Some(c) => c.pins.get(*pin).is_some_and(|p| !matches!(p.direction, Dir::In | Dir::Out)),
                None => true,
            })
            .map(|(_, _, net)| net.as_str())
            .collect();
        for p in &nl.inouts {
            let source = d.alias.get(p.as_str()).copied().unwrap_or(p.as_str());
            if either.contains(p.as_str()) || either.contains(source) {
                continue;
            }
            let driven = d.driver.contains_key(source) || d.constants.contains_key(source) || nl.inputs.iter().any(|i| i == source);
            if driven { &mut outputs } else { &mut inputs }.push(p.clone());
        }
    }
    nl.inouts.retain(|p| !inputs.contains(p) && !outputs.contains(p));
    nl.inputs.extend(inputs);
    nl.outputs.extend(outputs);
}

/// The alias classes of `nl.aliases` (`assign a = b;`, transitively), each name mapped to its
/// class's SOURCE: the one member that a gate drives, a `supply` holds constant, or that is a
/// primary input. With no source the class is one undriven net, named by its least member so every
/// name reads the same free variable.
///
/// ⛔ An alias is a wire, never a free input. Left unresolved, the undriven side of
/// `assign out2 = out1;` read as a primary input of its own: `prove` reported `out2` as 1 in cycle 0
/// with no register in the design, and `check` would compare two such ports equal whatever drove
/// `out1`. A class with two sources (two drivers shorted by an `assign`) is left unresolved.
fn resolve_aliases<'a>(
    nl: &'a Netlist,
    driver: &BTreeMap<&'a str, (usize, &'a str)>,
    constants: &BTreeMap<&'a str, bool>,
) -> BTreeMap<&'a str, &'a str> {
    let mut parent: BTreeMap<&'a str, &'a str> = BTreeMap::new();
    fn find<'a>(p: &mut BTreeMap<&'a str, &'a str>, x: &'a str) -> &'a str {
        let mut r = x;
        while let Some(&q) = p.get(r) {
            if q == r {
                break;
            }
            r = q;
        }
        p.insert(x, r);
        r
    }
    for (a, b) in &nl.aliases {
        let (ra, rb) = (find(&mut parent, a.as_str()), find(&mut parent, b.as_str()));
        parent.entry(ra).or_insert(ra);
        if ra != rb {
            parent.insert(rb, ra);
        }
    }
    let names: Vec<&'a str> = parent.keys().copied().collect();
    let mut classes: BTreeMap<&'a str, Vec<&'a str>> = BTreeMap::new();
    for n in names {
        let r = find(&mut parent, n);
        classes.entry(r).or_default().push(n);
    }
    let mut out = BTreeMap::new();
    for members in classes.values() {
        let sources: Vec<&'a str> = members
            .iter()
            .copied()
            .filter(|m| driver.contains_key(m) || constants.contains_key(m) || nl.inputs.iter().any(|p| p == m))
            .collect();
        let src = match sources.as_slice() {
            [one] => *one,
            [] => *members.iter().min().expect("a class has a member"),
            _ => continue,
        };
        for &m in members {
            if m != src {
                out.insert(m, src);
            }
        }
    }
    out
}

/// [`cone_bdds`]: the manager, each net's BDD, and each variable's name by index.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) type ConeBdds = (Bdd, Vec<u32>, Vec<String>);

/// The BDD of each of `nets` over a cone's free inputs and register states, as one cycle sees them:
/// every free input and every register's stored value is a variable. `None` once the BDD holds
/// more than `limit` nodes plus memo entries (checked inside each operation). The variables are named in the returned list by index: a free input by its
/// variable name ([`Cone::free`]), a register by its [`state_net`].
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn cone_bdds(c: &Cone, nets: &[String], limit: usize) -> Result<Option<ConeBdds>, String> {
    let mut bdd = Bdd::with_limit(limit);
    let mut names: Vec<String> = Vec::new();
    let mut f: HashMap<String, u32> = HashMap::new();
    let var = |bdd: &mut Bdd, names: &mut Vec<String>, name: &str| -> u32 {
        let k = match names.iter().position(|n| n == name) {
            Some(k) => k,
            None => {
                names.push(name.to_string());
                names.len() - 1
            }
        };
        bdd.var(k as u32)
    };
    for (net, v) in &c.free {
        let x = var(&mut bdd, &mut names, v);
        f.insert(net.clone(), x);
    }
    for r in &c.regs {
        let x = var(&mut bdd, &mut names, &state_net(r));
        f.insert(state_net(r), x);
    }
    for g in &c.gates {
        let ins: Vec<u32> = g
            .ins
            .iter()
            .map(|s| match s {
                Src::Net(n) => f.get(n.as_str()).copied().ok_or_else(|| format!("cone gate `{}` reads `{n}` before it is computed", g.out)),
                Src::Const(v) => Ok(if *v { bdd.one() } else { bdd.zero() }),
            })
            .collect::<Result<_, _>>()?;
        let out = match &g.logic {
            Logic::Prim(op) => apply_op(&mut bdd, *op, &ins, &g.pins)?,
            Logic::Func(func) => func_bdd(&mut bdd, func, &g.pins, &ins),
        };
        f.insert(g.out.clone(), out);
        if bdd.exhausted() {
            return Ok(None);
        }
    }
    let outs = nets
        .iter()
        .map(|n| f.get(n.as_str()).copied().ok_or_else(|| format!("net `{n}` is not in the cone")))
        .collect::<Result<_, _>>()?;
    Ok(Some((bdd, outs, names)))
}

/// Shared variable registry: a free net name -> a BDD variable index, consistent
/// across both designs (same name -> same variable).
struct Vars {
    map: HashMap<String, u32>,
    rev: Vec<String>,
}

impl Vars {
    fn new() -> Vars {
        Vars {
            map: HashMap::new(),
            rev: Vec::new(),
        }
    }
    fn get(&mut self, name: &str) -> u32 {
        if let Some(&i) = self.map.get(name) {
            return i;
        }
        let i = self.rev.len() as u32;
        self.map.insert(name.to_string(), i);
        self.rev.push(name.to_string());
        i
    }
    fn name(&self, idx: u32) -> &str {
        &self.rev[idx as usize]
    }
}

#[allow(clippy::too_many_arguments)]
fn build(
    net: &str,
    d: &Design,
    bdd: &mut Bdd,
    vars: &mut Vars,
    memo: &mut HashMap<String, u32>,
    visiting: &mut BTreeSet<String>,
) -> Result<u32, String> {
    if let Some(&f) = memo.get(net) {
        return Ok(f);
    }
    // a register's clock / clear / preset endpoint (gap L7): its `ff` expression over its pins
    if let Some(g) = d.pin_endpoint(net) {
        let (logic, pins, ins) = g?;
        let mut child = Vec::new();
        for src in &ins {
            child.push(match src {
                Src::Net(n) => build(n, d, bdd, vars, memo, visiting)?,
                Src::Const(v) => if *v { bdd.one() } else { bdd.zero() },
            });
        }
        let f = match &logic {
            Logic::Prim(op) => apply_op(bdd, *op, &child, &pins)?,
            Logic::Func(func) => func_bdd(bdd, func, &pins, &child),
        };
        memo.insert(net.to_string(), f);
        return Ok(f);
    }
    // a supply net: its constant, whatever touches it
    if let Some(&v) = d.constants.get(net) {
        return Ok(if v { bdd.one() } else { bdd.zero() });
    }
    // another name for a net (`assign`): that net's function
    if let Some(&src) = d.alias.get(net) {
        let f = build(src, d, bdd, vars, memo, visiting)?;
        memo.insert(net.to_string(), f);
        return Ok(f);
    }
    // a free input: primary input, an undriven net, or a register (flop Q) output
    if d.is_free(net)? {
        let (v, inverted) = d.cut_var(net);
        let idx = vars.get(&v);
        let f = bdd.var(idx);
        let f = if inverted { bdd.not(f) } else { f };
        memo.insert(net.to_string(), f);
        return Ok(f);
    }
    if !visiting.insert(net.to_string()) {
        return Err(format!("combinational loop through net `{net}`"));
    }
    let &(i, out_pin) = d.driver.get(net).unwrap();
    let inst = &d.nl.insts[i];
    let cell = d
        .lib
        .cells
        .get(&inst.cell)
        .ok_or_else(|| format!("no cell `{}` in Liberty", inst.cell))?;
    let (logic, pins) = logic_of(inst, cell, out_pin)?;
    let mut child = Vec::new();
    for p in &pins {
        let f = match src_of(inst, p)? {
            Src::Net(n) => build(&n, d, bdd, vars, memo, visiting)?,
            Src::Const(v) => if v { bdd.one() } else { bdd.zero() },
        };
        child.push(f);
    }
    let f = match &logic {
        Logic::Prim(op) => apply_op(bdd, *op, &child, &pins)?,
        Logic::Func(func) => func_bdd(bdd, func, &pins, &child),
    };
    visiting.remove(net);
    memo.insert(net.to_string(), f);
    Ok(f)
}

pub(crate) fn apply_op(bdd: &mut Bdd, op: Op, ins: &[u32], pins: &[String]) -> Result<u32, String> {
    let need = |n: usize| -> Result<(), String> {
        if ins.len() == n {
            Ok(())
        } else {
            Err(format!(
                "primitive expected {n} input(s), got {}",
                ins.len()
            ))
        }
    };
    Ok(match op {
        Op::Buf => {
            need(1)?;
            ins[0]
        }
        Op::Not => {
            need(1)?;
            bdd.not(ins[0])
        }
        Op::Mux => {
            // out = S ? B : A, pins named A/B/S
            need(3)?;
            let idx = |want: &str| pins.iter().position(|p| p.eq_ignore_ascii_case(want));
            let (a, b, s) = match (idx("A"), idx("B"), idx("S")) {
                (Some(a), Some(b), Some(s)) => (ins[a], ins[b], ins[s]),
                _ => return Err("MUX needs pins A, B, S".into()),
            };
            bdd.ite(s, b, a)
        }
        // n-ary reductions
        Op::And | Op::Nand => {
            let mut acc = ins.first().copied().ok_or("AND/NAND needs inputs")?;
            for &x in &ins[1..] {
                acc = bdd.and(acc, x);
            }
            if matches!(op, Op::Nand) {
                bdd.not(acc)
            } else {
                acc
            }
        }
        Op::Or | Op::Nor => {
            let mut acc = ins.first().copied().ok_or("OR/NOR needs inputs")?;
            for &x in &ins[1..] {
                acc = bdd.or(acc, x);
            }
            if matches!(op, Op::Nor) {
                bdd.not(acc)
            } else {
                acc
            }
        }
        Op::Xor | Op::Xnor => {
            let mut acc = ins.first().copied().ok_or("XOR/XNOR needs inputs")?;
            for &x in &ins[1..] {
                acc = bdd.xor(acc, x);
            }
            if matches!(op, Op::Xnor) {
                bdd.not(acc)
            } else {
                acc
            }
        }
    })
}

/// The endpoints both designs have (compared, by key, with each design's net), and the keys only
/// one has (reported, not compared).
pub(crate) struct Endpoints {
    pub shared: Vec<String>,
    pub golden_nets: Vec<String>,
    pub revised_nets: Vec<String>,
    pub only_in_golden: Vec<String>,
    pub only_in_revised: Vec<String>,
}

pub(crate) fn endpoints(g: &Design, r: &Design) -> Endpoints {
    let (ge, re) = (g.endpoints(), r.endpoints());
    let shared: Vec<String> = ge.keys().filter(|k| re.contains_key(*k)).cloned().collect();
    Endpoints {
        golden_nets: shared.iter().map(|k| ge[k].clone()).collect(),
        revised_nets: shared.iter().map(|k| re[k].clone()).collect(),
        only_in_golden: ge.keys().filter(|k| !re.contains_key(*k)).cloned().collect(),
        only_in_revised: re.keys().filter(|k| !ge.contains_key(*k)).cloned().collect(),
        shared,
    }
}

/// One gate of a cone: the net it drives, its logic, and its input pins with their sources (nets or
/// ties), in the cell's pin order (the order `build` applies them in).
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
#[derive(Clone)]
pub(crate) struct Gate {
    pub out: String,
    pub logic: Logic,
    pub pins: Vec<String>,
    pub ins: Vec<Src>,
}

/// The logic feeding a set of endpoints, as `build` sees it: gates in dependency order (every
/// gate after the gates driving its inputs), and the free inputs (primary inputs, undriven nets,
/// register outputs) the cone reads, as net -> the variable `build` names it.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
#[derive(Clone, Default)]
pub(crate) struct Cone {
    pub gates: Vec<Gate>,
    pub free: BTreeMap<String, String>,
    /// Sequential model only: the registers the cone reads, by instance name in the order found.
    /// Each has a state signal ([`state_net`]) and a gate computing its next value ([`next_net`]).
    pub regs: Vec<String>,
    /// Sequential model only: the primary input each register's clock reaches.
    #[cfg_attr(not(feature = "abc"), allow(dead_code))]
    pub clocks: BTreeSet<String>,
    /// The register map's model only: per register of `regs`, the primary input its clock pin
    /// reaches and whether it loads at that input's FALLING edge.
    pub clock_of: Vec<(String, bool)>,
}

/// The signal holding register `inst`'s stored value, and the one computing its next value. A
/// space cannot occur in a netlist name, so neither can collide with a net.
pub(crate) fn state_net(inst: &str) -> String {
    format!("{inst} <state>")
}
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn next_net(inst: &str) -> String {
    format!("{inst} <next>")
}

/// The clock of a latch in [`Cone::clock_of`]: it takes its next value whenever that differs.
pub(crate) const LATCH: &str = "<latch>";
/// After the net's name in [`Cone::clock_of`]: a clock the design makes itself.
pub(crate) const MADE: &str = " <made>";

/// The stored value in a register's expressions: a name no pin can have.
const STATE: &str = "<state>";

/// In a gated register's expressions, `<gate> <net>` reads the net `<net>` (a clock gate's
/// enable, [`gate_net`]) rather than a pin: a name no pin can have.
const GATE: &str = "<gate> ";

/// The signal holding what clock gate `inst` latches (its enable at the clock edge).
pub(crate) fn gate_net(inst: &str) -> String {
    format!("{inst} <enable>")
}

/// The clock-gate instance whose enable signal `net` is ([`gate_net`]), if it is one.
pub(crate) fn gate_of(net: &str) -> Option<&str> {
    net.strip_suffix(" <enable>")
}

/// Collect the cone of `endpoints` with exactly `build`'s rules: the same free-input test, the
/// same cell-to-primitive map, the same input pins, the same errors.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn cone(d: &Design, endpoints: &[String]) -> Result<Cone, String> {
    let mut c = Cone::default();
    let mut done = BTreeSet::new();
    for ep in endpoints {
        collect(ep, d, &mut c, &mut done, &mut BTreeSet::new())?;
    }
    Ok(c)
}

/// The sequential model's cone: [`cone`] of `endpoints` on a [`Design::sequential`], then, for
/// every register it reaches, the gate computing that register's next value and ITS cone, until no
/// new register appears. Every register is clocked by the same primary input on the same edge.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
pub(crate) fn seq_cone(d: &Design, endpoints: &[String]) -> Result<Cone, String> {
    debug_assert!(d.sequential);
    let mut c = Cone::default();
    let mut done = BTreeSet::new();
    for ep in endpoints {
        collect(ep, d, &mut c, &mut done, &mut BTreeSet::new())?;
    }
    let index: HashMap<&str, usize> = d.nl.insts.iter().enumerate().map(|(i, x)| (x.name.as_str(), i)).collect();
    let mut k = 0;
    while k < c.regs.len() {
        let inst = &d.nl.insts[index[c.regs[k].as_str()]];
        k += 1;
        let cell = &d.lib.cells[&inst.cell];
        let mut reg = Reg::of(inst, cell, None, d.any_edge)?;
        if reg.falling && !d.any_edge {
            let on = cell.seq_group.as_ref().and_then(|g| g.attrs.get("clocked_on")).map_or("", String::as_str);
            return Err(format!("register `{}` ({}): clock `{on}` is not one pin's rising edge", inst.name, inst.cell));
        }
        if d.cut_outside {
            // the register map: a register behind clock gates loads `en ? next : state`, `en` the
            // AND of what each gate latches ([`Design::clock_path`])
            if reg.latch {
                c.clock_of.push((LATCH.into(), false));
                let (pins, ins) = reg.reads(inst, &reg.next)?;
                for src in &ins {
                    if let Src::Net(n) = src {
                        collect(n, d, &mut c, &mut done, &mut BTreeSet::new())?;
                    }
                }
                c.gates.push(Gate { out: next_net(&inst.name), logic: Logic::Func(reg.next.clone()), pins, ins });
                continue;
            }
            let (root, inverted, gates) = match d.clock_path(inst, &reg.clock) {
                Err(_) if d.any_edge => {
                    let Src::Net(net) = src_of(inst, &reg.clock)? else {
                        return Err(format!("register `{}`: clock pin `{}` is tied to a constant", inst.name, reg.clock));
                    };
                    let (net, inverted, gates) = d.through_gates(&net, !reg.falling)?;
                    if d.nl.inputs.contains(&net) {
                        (net, inverted, gates)
                    } else {
                        collect(&net, d, &mut c, &mut done, &mut BTreeSet::new())?;
                        (format!("{net}{MADE}"), inverted, gates)
                    }
                }
                p => p?,
            };
            if reg.falling && !gates.is_empty() {
                return Err(format!("register `{}` ({}): a falling-edge register behind a clock gate is not modelled", inst.name, inst.cell));
            }
            c.clocks.insert(root.clone());
            c.clock_of.push((root, inverted ^ reg.falling));
            let mut en: Option<Func> = None;
            for g in gates {
                let net = gate_net(&d.nl.insts[g].name);
                if done.insert(net.clone()) {
                    let (f, pins, ins) = d.gate_enable(g)?;
                    for src in &ins {
                        if let Src::Net(n) = src {
                            collect(n, d, &mut c, &mut done, &mut BTreeSet::new())?;
                        }
                    }
                    c.gates.push(Gate { out: net.clone(), logic: Logic::Func(f), pins, ins });
                }
                let p = Func::Port(format!("{GATE}{net}"));
                en = Some(match en {
                    Some(e) => Func::And(Box::new(e), Box::new(p)),
                    None => p,
                });
            }
            if en.is_some() {
                reg = Reg::of(inst, cell, en.as_ref(), false)?;
            }
        } else {
            c.clocks.insert(d.clock_root(inst, &reg.clock)?);
        }
        let (pins, ins) = reg.reads(inst, &reg.next)?;
        for src in &ins {
            if let Src::Net(n) = src {
                collect(n, d, &mut c, &mut done, &mut BTreeSet::new())?;
            }
        }
        c.gates.push(Gate { out: next_net(&inst.name), logic: Logic::Func(reg.next.clone()), pins, ins });
    }
    Ok(c)
}

/// A register as the sequential model reads it: one `ff` group, its clock pin, and over its input
/// pins plus [`STATE`] (the stored value): the value it loads on the clock edge and the value each
/// state variable shows.
///
/// ⛔ An asynchronous `clear` / `preset` is modelled synchronously: while it is active the outputs
/// show the forced value AND the forced value is what the edge loads. That is exact at every clock
/// edge (which is all the model observes) for a reset held across an edge; a pulse between two
/// edges is not seen. Both active at once follow `clear_preset_var1` / `_var2` (`L`, `H`, `N` no
/// change, `T` toggle); a library that leaves them out leaves that case undefined, an error here.
#[cfg_attr(not(feature = "abc"), allow(dead_code))]
struct Reg {
    clock: String,
    /// loads at its clock pin's falling edge
    falling: bool,
    /// a latch: `next` is what it holds and shows, `enable ? data_in : state`
    latch: bool,
    next: Func,
    iq: (String, Func),
    iqn: (String, Func),
}

fn ite(c: &Func, t: Func, e: Func) -> Func {
    use Func::*;
    Or(Box::new(And(Box::new(c.clone()), Box::new(t))), Box::new(And(Box::new(Not(Box::new(c.clone()))), Box::new(e))))
}

/// `f` with each port `p` for which `by(p)` gives an expression replaced by it.
fn subst(f: &Func, by: &dyn Fn(&str) -> Option<Func>) -> Func {
    use Func::*;
    match f {
        Port(p) => by(p).unwrap_or_else(|| f.clone()),
        Not(a) => Not(Box::new(subst(a, by))),
        And(a, b) => And(Box::new(subst(a, by)), Box::new(subst(b, by))),
        Or(a, b) => Or(Box::new(subst(a, by)), Box::new(subst(b, by))),
        Xor(a, b) => Xor(Box::new(subst(a, by)), Box::new(subst(b, by))),
        One | Zero => f.clone(),
    }
}

impl Reg {
    /// `gate`: the clock-gate enable (over [`GATE`] names) a gated register loads under; it holds
    /// its state otherwise. Clear and preset still act: they do not wait for the clock.
    /// `latches`: a latch is state too ([`Design::any_edge_model`]).
    fn of(inst: &Inst, cell: &Cell, gate: Option<&Func>, latches: bool) -> Result<Reg, String> {
        let what = || format!("register `{}` ({})", inst.name, inst.cell);
        let g = cell.seq_group.as_ref().ok_or_else(|| format!("{}: no single `ff` group to model (a bank or a `statetable`)", what()))?;
        if g.latch && !latches {
            return Err(format!("{}: a latch is not modelled", what()));
        }
        if g.attrs.contains_key("clocked_on_also") {
            return Err(format!("{}: a second clock (`clocked_on_also`) is not modelled", what()));
        }
        let inputs: Vec<&str> = cell.pins.iter().filter(|(_, p)| p.direction == Dir::In).map(|(n, _)| n.as_str()).collect();
        let parse = |key: &str| -> Result<Option<Func>, String> {
            g.attrs
                .get(key)
                .map(|e| Func::parse_in(e, |p| inputs.contains(&p)).ok_or_else(|| format!("{}: `{key}` `{e}` does not parse over its input pins", what())))
                .transpose()
        };
        let on = if g.latch { None } else { parse("clocked_on")? };
        let (clock, falling) = match on {
            None if g.latch => (String::new(), false),
            Some(Func::Port(p)) => (p, false),
            Some(Func::Not(f)) if matches!(*f, Func::Port(_)) => match *f {
                Func::Port(p) => (p, true),
                _ => unreachable!("matched just above"),
            },
            Some(_) => return Err(format!("{}: clock `{}` is not one pin's rising edge", what(), g.attrs["clocked_on"])),
            None => return Err(format!("{}: its `ff` has no `clocked_on`", what())),
        };
        let state = Func::Port(STATE.into());
        // `next_state` may read the stored value through the group's own variables: an enable
        // register holds with `(D&DE) | (IQ&!DE)` (sky130 `edfxtp`). IQ is the stored value, IQN
        // its complement.
        let next_state = {
            let key = if g.latch { "data_in" } else { "next_state" };
            let e = g.attrs.get(key).ok_or_else(|| format!("{}: its `ff` has no `{key}`", what()))?;
            let f = Func::parse_in(e, |p| inputs.contains(&p) || p == g.iq || p == g.iqn)
                .ok_or_else(|| format!("{}: `next_state` `{e}` does not parse over its input pins and state variables", what()))?;
            let f = subst(&f, &|p| {
                if p == g.iq {
                    Some(state.clone())
                } else if p == g.iqn {
                    Some(Func::Not(Box::new(state.clone())))
                } else {
                    None
                }
            });
            match gate {
                Some(en) => ite(en, f, state.clone()),
                None => f,
            }
        };
        // what is stored while nothing forces it: an open latch already holds its input
        let kept = if g.latch {
            let en = parse("enable")?.ok_or_else(|| format!("{}: its `latch` has no `enable`", what()))?;
            ite(&en, next_state.clone(), state.clone())
        } else {
            state.clone()
        };
        let next_state = if g.latch { kept.clone() } else { next_state };
        let (clear, preset) = (parse("clear")?, parse("preset")?);
        // the value under clear / preset (one of them, or neither), else `normal`
        let forced = |normal: Func| match (&clear, &preset) {
            (Some(c), Some(p)) => ite(c, Func::Zero, ite(p, Func::One, normal)),
            (Some(c), None) => ite(c, Func::Zero, normal),
            (None, Some(p)) => ite(p, Func::One, normal),
            (None, None) => normal,
        };
        // both at once: `clear_preset_var1` for IQ (and the value loaded), `_var2` for IQN
        let both = |key: &str, keep: Func| -> Result<Option<(Func, Func)>, String> {
            let (Some(c), Some(p)) = (&clear, &preset) else { return Ok(None) };
            let v = match g.attrs.get(key).map(|v| v.trim()) {
                Some("L") => Func::Zero,
                Some("H") => Func::One,
                Some("N") => keep.clone(),
                Some("T") => Func::Not(Box::new(keep)),
                Some(v) => return Err(format!("{}: `{key}` `{v}` is not modelled", what())),
                None => return Err(format!("{}: clear and preset with no `{key}` (both active is undefined)", what())),
            };
            Ok(Some((Func::And(Box::new(c.clone()), Box::new(p.clone())), v)))
        };
        let iq_shown = forced(kept.clone());
        let not_state = Func::Not(Box::new(kept.clone()));
        let (iq, iqn, next) = match (both("clear_preset_var1", kept)?, both("clear_preset_var2", not_state)?) {
            (Some((cp, v1)), Some((_, v2))) => (
                ite(&cp, v1.clone(), iq_shown.clone()),
                ite(&cp, v2, Func::Not(Box::new(iq_shown))),
                ite(&cp, v1, forced(next_state)),
            ),
            _ => (iq_shown.clone(), Func::Not(Box::new(iq_shown)), forced(next_state)),
        };
        Ok(Reg { clock, falling, latch: g.latch, next, iq: (g.iq.clone(), iq), iqn: (g.iqn.clone(), iqn) })
    }

    /// Output pin `out`'s function over the input pins and [`STATE`]: the pin's Liberty function with
    /// each state variable replaced by the value it shows.
    fn output(&self, inst: &Inst, cell: &Cell, out: &str) -> Result<Func, String> {
        let f = cell
            .pins
            .get(out)
            .and_then(|p| p.function.as_deref())
            .ok_or_else(|| format!("register `{}` ({}): output `{out}` has no function", inst.name, inst.cell))?;
        let known = |p: &str| p == self.iq.0 || p == self.iqn.0 || cell.pins.get(p).is_some_and(|x| x.direction == Dir::In);
        let f = Func::parse_in(f, known)
            .ok_or_else(|| format!("register `{}` ({}): output `{out}` function `{f}` does not parse", inst.name, inst.cell))?;
        Ok(subst(&f, &|p| {
            if p == self.iq.0 {
                Some(self.iq.1.clone())
            } else if p == self.iqn.0 {
                Some(self.iqn.1.clone())
            } else {
                None
            }
        }))
    }

    /// The pins `f` reads, in the order the gate lists them (input pins in name order, then
    /// [`STATE`]), and their sources (the register's own state signal for [`STATE`]).
    fn reads(&self, inst: &Inst, f: &Func) -> Result<(Vec<String>, Vec<Src>), String> {
        let mut pins: Vec<String> = f.ports().into_iter().map(str::to_string).collect();
        pins.sort_by_key(|p| (p == STATE, p.clone()));
        pins.dedup();
        let ins = pins
            .iter()
            .map(|p| match p.strip_prefix(GATE) {
                _ if p == STATE => Ok(Src::Net(state_net(&inst.name))),
                Some(net) => Ok(Src::Net(net.to_string())),
                None => src_of(inst, p),
            })
            .collect::<Result<_, _>>()?;
        Ok((pins, ins))
    }
}

fn collect(
    net: &str,
    d: &Design,
    c: &mut Cone,
    done: &mut BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
) -> Result<(), String> {
    if done.contains(net) {
        return Ok(());
    }
    // a register's clock / clear / preset endpoint (gap L7), as `build` reads it
    if let Some(g) = d.pin_endpoint(net) {
        let (logic, pins, ins) = g?;
        for src in &ins {
            if let Src::Net(n) = src {
                collect(n, d, c, done, visiting)?;
            }
        }
        done.insert(net.to_string());
        c.gates.push(Gate { out: net.to_string(), logic, pins, ins });
        return Ok(());
    }
    // a supply net: a buffer of its constant, as `build` reads it
    if let Some(&v) = d.constants.get(net) {
        done.insert(net.to_string());
        c.gates.push(Gate { out: net.to_string(), logic: Logic::Prim(Op::Buf), pins: vec!["A".into()], ins: vec![Src::Const(v)] });
        return Ok(());
    }
    // another name for a net (`assign`): a buffer of that net, so the name stays readable
    if let Some(&src) = d.alias.get(net) {
        collect(src, d, c, done, visiting)?;
        done.insert(net.to_string());
        c.gates.push(Gate { out: net.to_string(), logic: Logic::Prim(Op::Buf), pins: vec!["A".into()], ins: vec![Src::Net(src.to_string())] });
        return Ok(());
    }
    if d.is_free(net)? {
        let (v, inverted) = d.cut_var(net);
        if inverted {
            // the complement of a register's value: an inverter over a cut net of the value (a
            // space cannot occur in a netlist name, so the cut net collides with none)
            let cut = format!("{net} <cut>");
            c.free.insert(cut.clone(), v);
            c.gates.push(Gate { out: net.to_string(), logic: Logic::Prim(Op::Not), pins: vec!["A".into()], ins: vec![Src::Net(cut)] });
        } else {
            c.free.insert(net.to_string(), v);
        }
        done.insert(net.to_string());
        return Ok(());
    }
    if !visiting.insert(net.to_string()) {
        return Err(format!("combinational loop through net `{net}`"));
    }
    let &(i, out_pin) = d.driver.get(net).unwrap();
    let inst = &d.nl.insts[i];
    let cell = d
        .lib
        .cells
        .get(&inst.cell)
        .ok_or_else(|| format!("no cell `{}` in Liberty", inst.cell))?;
    // the sequential model: a register output is its pin's function of the stored value
    let (logic, pins) = if d.sequential && cell.is_seq {
        if !c.regs.contains(&inst.name) {
            c.regs.push(inst.name.clone());
        }
        let reg = Reg::of(inst, cell, None, d.any_edge)?;
        let f = reg.output(inst, cell, out_pin)?;
        let (pins, ins) = reg.reads(inst, &f)?;
        for src in &ins {
            if let Src::Net(n) = src {
                if *n != state_net(&inst.name) {
                    collect(n, d, c, done, visiting)?;
                }
            }
        }
        visiting.remove(net);
        done.insert(net.to_string());
        c.gates.push(Gate { out: net.to_string(), logic: Logic::Func(f), pins, ins });
        return Ok(());
    } else {
        logic_of(inst, cell, out_pin)?
    };
    let mut ins = Vec::new();
    for p in &pins {
        let src = src_of(inst, p)?;
        if let Src::Net(net) = &src {
            collect(net, d, c, done, visiting)?;
        }
        ins.push(src);
    }
    visiting.remove(net);
    done.insert(net.to_string());
    c.gates.push(Gate { out: net.to_string(), logic, pins, ins });
    Ok(())
}

/// Check golden vs revised for combinational equivalence.
pub fn equivalence(golden: &Netlist, revised: &Netlist, lib: &Lib) -> Result<LecReport, String> {
    if lib.cells.is_empty() {
        return Err("no cells in the Liberty".into());
    }
    let g = Design::new(golden, lib);
    let r = Design::new(revised, lib);

    let mut bdd = Bdd::new();
    let mut vars = Vars::new();
    // seed the variable order with the shared primary inputs (sorted, stable)
    let mut pis: Vec<&String> = golden.inputs.iter().chain(revised.inputs.iter()).collect();
    pis.sort();
    pis.dedup();
    for p in pis {
        vars.get(p);
    }

    let Endpoints { shared, golden_nets, revised_nets, only_in_golden, only_in_revised } = endpoints(&g, &r);

    let mut mismatches = Vec::new();
    for (k, ep) in shared.iter().enumerate() {
        let mut gm = HashMap::new();
        let mut rm = HashMap::new();
        let fg = build(&golden_nets[k], &g, &mut bdd, &mut vars, &mut gm, &mut BTreeSet::new())?;
        let fr = build(&revised_nets[k], &r, &mut bdd, &mut vars, &mut rm, &mut BTreeSet::new())?;
        if fg != fr {
            let miter = bdd.xor(fg, fr);
            let cex = bdd
                .sat_one(miter)
                .unwrap_or_default()
                .into_iter()
                .map(|(v, val)| (vars.name(v).to_string(), val))
                .collect();
            mismatches.push(Mismatch {
                endpoint: ep.clone(),
                counterexample: cex,
            });
        }
    }

    Ok(LecReport {
        equivalent: mismatches.is_empty()
            && only_in_golden.is_empty()
            && only_in_revised.is_empty(),
        compared: shared.len(),
        mismatches,
        only_in_golden,
        only_in_revised,
        undecided: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lib() -> Lib {
        Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/cells.lib")).expect("cells.lib")
    }
    fn nl(src: &str) -> Netlist {
        crate::netlist::parse(src).unwrap()
    }

    /// An `inout` port nothing drives is an input, one a cell drives is an output and is compared;
    /// one on a cell the Liberty lacks is left as it is.
    #[test]
    fn an_inout_port_is_an_input_or_an_output_by_what_drives_it() {
        let directed = |src: &str| {
            let mut n = nl(src);
            direct_inouts(&mut n, &lib());
            n
        };
        let read = directed("module t(p,y);\ninout p; output y;\nINV u(.A(p),.Y(y));\nendmodule\n");
        assert_eq!((read.inputs.as_slice(), read.inouts.len()), (&["p".to_string()][..], 0));
        let through = directed("module t(p,y);\ninout p; output y;\nassign y = p;\nendmodule\n");
        assert_eq!(through.inputs, ["p"]);
        let drive = |cell: &str| directed(&format!("module t(a,p);\ninput a; inout p;\n{cell} u(.A(a),.Y(p));\nendmodule\n"));
        assert_eq!(drive("INV").outputs, ["p"]);
        assert!(equivalence(&drive("INV"), &drive("INV"), &lib()).unwrap().equivalent);
        assert!(!equivalence(&drive("INV"), &drive("BUF"), &lib()).unwrap().equivalent, "a pad driven the other way round is a difference");
        assert_eq!(drive("NOSUCH").inouts, ["p"]);
    }

    /// An output that is only an `assign` alias of another port is that port's net. Unresolved, it
    /// was a free input in both designs, and two different functions behind it compared EQUAL:
    /// here `f2` is `f1` (AND) in one design and `h` (OR) in the other.
    #[test]
    fn an_aliased_output_is_compared_by_its_driver() {
        let with = |of: &str| {
            nl(&format!(
                "module t(a,b,f1,f2,h);\ninput a,b; output f1,f2,h;\n\
                 AND2 g(.A(a),.B(b),.Z(f1));\nOR2 o(.A(a),.B(b),.Z(h));\nassign f2 = {of};\nendmodule\n"
            ))
        };
        assert!(equivalence(&with("f1"), &with("f1"), &lib()).unwrap().equivalent);
        assert!(!equivalence(&with("f1"), &with("h"), &lib()).unwrap().equivalent);
    }

    #[test]
    fn de_morgan_rewrite_is_equivalent() {
        // golden: f = a & b   |   revised: f = !(!a | !b)
        let g =
            nl("module t(a,b,f);\ninput a,b; output f;\nAND2 g(.A(a),.B(b),.Z(f));\nendmodule\n");
        let r = nl(
            "module t(a,b,f);\ninput a,b; output f;\nwire na,nb,o;\n\
             INV i1(.A(a),.Y(na));\nINV i2(.A(b),.Y(nb));\nOR2 o1(.A(na),.B(nb),.Z(o));\nINV i3(.A(o),.Y(f));\nendmodule\n",
        );
        let rep = equivalence(&g, &r, &lib()).unwrap();
        assert!(rep.equivalent, "{:?}", rep.mismatches);
        assert_eq!(rep.compared, 1);
    }

    #[test]
    fn a_real_bug_is_caught_with_a_counterexample() {
        // golden: f = a & b   |   revised (buggy): f = a | b
        let g =
            nl("module t(a,b,f);\ninput a,b; output f;\nAND2 g(.A(a),.B(b),.Z(f));\nendmodule\n");
        let r =
            nl("module t(a,b,f);\ninput a,b; output f;\nOR2 g(.A(a),.B(b),.Z(f));\nendmodule\n");
        let rep = equivalence(&g, &r, &lib()).unwrap();
        assert!(!rep.equivalent);
        assert_eq!(rep.mismatches.len(), 1);
        let cex = &rep.mismatches[0].counterexample;
        // and != or exactly when a,b are not both 1 and not both 0 — i.e. they differ
        let val = |n: &str| cex.iter().find(|(k, _)| k == n).map(|(_, v)| *v);
        // at least one of a,b is in the counterexample and they aren't equal-true
        assert!(val("a").is_some() || val("b").is_some());
    }

    /// A cell the Liberty lacks may drive the net it touches: an error, never a free input. As a
    /// free input in both designs, `f` would compare equal although the cells differ (XOR2 vs
    /// XNOR2, neither in the example Liberty).
    #[test]
    fn a_cell_missing_from_the_liberty_is_an_error() {
        let g = nl("module t(a,b,f);\ninput a,b; output f;\nXOR2 g(.A(a),.B(b),.Z(f));\nendmodule\n");
        let r = nl("module t(a,b,f);\ninput a,b; output f;\nXNOR2 g(.A(a),.B(b),.Z(f));\nendmodule\n");
        let e = equivalence(&g, &r, &lib()).unwrap_err();
        assert!(e.contains("`XOR2` is not in the Liberty"), "{e}");
        // A missing cell outside every compared cone (here: on an unused net) is no error.
        let g2 = nl("module t(a,b,f);\ninput a,b; output f;\nwire u;\n\
             AND2 g(.A(a),.B(b),.Z(f));\nFILL x(.A(u));\nendmodule\n");
        assert!(equivalence(&g2, &g2, &lib()).unwrap().equivalent);
    }

    /// A pin tied to a constant is an input of its gate: `AND2(a, 1'b0)` is 0, never `a`, and
    /// `AND2(a, 1'b1)` is `a`. Dropped, the first would compare equal to a buffer.
    #[test]
    fn a_tied_pin_is_an_input() {
        let buf = nl("module t(a,f);\ninput a; output f;\nBUF b(.A(a),.Y(f));\nendmodule\n");
        let and0 = nl("module t(a,f);\ninput a; output f;\nAND2 g(.A(a),.B(1'b0),.Z(f));\nendmodule\n");
        let and1 = nl("module t(a,f);\ninput a; output f;\nAND2 g(.A(a),.B(1'b1),.Z(f));\nendmodule\n");
        let rep = equivalence(&and0, &buf, &lib()).unwrap();
        assert!(!rep.equivalent);
        assert_eq!(rep.mismatches[0].counterexample, [("a".to_string(), true)]);
        assert!(equivalence(&and1, &buf, &lib()).unwrap().equivalent);
    }

    /// An unconnected input floats: an error, never a dropped input. Dropped, `AND2(a, <open>)`
    /// would read as `a` and compare equal to a buffer.
    #[test]
    fn an_unconnected_input_is_an_error() {
        let buf = nl("module t(a,f);\ninput a; output f;\nBUF b(.A(a),.Y(f));\nendmodule\n");
        let open = nl("module t(a,f);\ninput a; output f;\nAND2 g(.A(a),.Z(f));\nendmodule\n");
        let e = equivalence(&open, &buf, &lib()).unwrap_err();
        assert!(e.contains("input pin `B` of instance `g` (AND2) is unconnected"), "{e}");
    }

    /// A `supply0` / `supply1` net is its constant, not a free input: `AND2(a, vdd)` with `vdd`
    /// on `supply1` is `a`. Free, `vdd` would make it differ from a buffer.
    #[test]
    fn a_supply_net_is_its_constant() {
        let buf = nl("module t(a,f);\ninput a; output f;\nBUF b(.A(a),.Y(f));\nendmodule\n");
        let and1 = nl("module t(a,f);\ninput a; output f;\nsupply1 vdd;\nAND2 g(.A(a),.B(vdd),.Z(f));\nendmodule\n");
        assert!(equivalence(&and1, &buf, &lib()).unwrap().equivalent);
        let and0 = nl("module t(a,f);\ninput a; output f;\nsupply0 gnd;\nAND2 g(.A(a),.B(gnd),.Z(f));\nendmodule\n");
        assert!(!equivalence(&and0, &buf, &lib()).unwrap().equivalent);
    }

    fn func_lib() -> Lib {
        Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/func.lib")).expect("func.lib")
    }

    /// Rule (Liberty `function`): a cell's logic is its output pin's function, so an AOI is the
    /// NOR of an AND and an input, and a half adder's CO and S are each their OWN pin's function.
    #[test]
    fn a_cell_is_its_liberty_function() {
        let l = func_lib();
        let g = nl("module t(a,b,c,y);\ninput a,b,c; output y;\nAOI21X g(.A1(a),.A2(b),.B1(c),.Y(y));\nendmodule\n");
        let r = nl("module t(a,b,c,y);\ninput a,b,c; output y;\nwire ab,o;\n\
             AND2X g1(.A(a),.B(b),.Y(ab));\nOR2X g2(.A(ab),.B(c),.Y(o));\nINVX g3(.A(o),.Y(y));\nendmodule\n");
        assert!(equivalence(&g, &r, &l).unwrap().equivalent);
        let ao = nl("module t(a,b,c,y);\ninput a,b,c; output y;\nAO21X g(.A1(a),.A2(b),.B1(c),.X(y));\nendmodule\n");
        assert!(!equivalence(&g, &ao, &l).unwrap().equivalent);
        let ha = nl("module t(a,b,c,s);\ninput a,b; output c,s;\nHAX h(.A(a),.B(b),.CO(c),.S(s));\nendmodule\n");
        let prim = nl("module t(a,b,c,s);\ninput a,b; output c,s;\nAND2X g1(.A(a),.B(b),.Y(c));\nXOR2X g2(.A(a),.B(b),.Y(s));\nendmodule\n");
        let rep = equivalence(&ha, &prim, &l).unwrap();
        assert!(rep.equivalent, "{:?}", rep.mismatches);
        assert_eq!(rep.compared, 2);
    }

    /// A tie cell's function is its constant; the function wins over a name that says otherwise;
    /// a function over a pin the cell lacks is an error, never a guess from the name.
    #[test]
    fn tie_cells_and_names_follow_the_function() {
        let l = func_lib();
        let buf = nl("module t(a,f);\ninput a; output f;\nBUFX b(.A(a),.Y(f));\nendmodule\n");
        let tie = |cell: &str, pin: &str| {
            nl(&format!("module t(a,f);\ninput a; output f;\nwire k;\n{cell} t(.{pin}(k));\nAND2X g(.A(a),.B(k),.Y(f));\nendmodule\n"))
        };
        assert!(equivalence(&tie("TIEHI", "HI"), &buf, &l).unwrap().equivalent);
        assert!(!equivalence(&tie("TIELO", "LO"), &buf, &l).unwrap().equivalent);
        let and = nl("module t(a,b,f);\ninput a,b; output f;\nAND2X g(.A(a),.B(b),.Y(f));\nendmodule\n");
        let named_or = nl("module t(a,b,f);\ninput a,b; output f;\nORACLE g(.A(a),.B(b),.Y(f));\nendmodule\n");
        assert!(equivalence(&and, &named_or, &l).unwrap().equivalent);
        let bad = nl("module t(a,f);\ninput a; output f;\nBAD g(.A(a),.Y(f));\nendmodule\n");
        let e = equivalence(&bad, &buf, &l).unwrap_err();
        assert!(e.contains("function `A&Q` does not parse"), "{e}");
    }

    /// Registers match by INSTANCE: a register output is the variable `inst/Q` and a data pin the
    /// endpoint `inst/D`, whatever the nets are called. Repair buffers an output port and renames
    /// the register's Q net (and here its D net): still equivalent. Two registers that trade
    /// their data inputs are not.
    #[test]
    fn registers_match_by_instance_not_by_net() {
        let g = nl("module t(a,b,clk,q);\ninput a,b,clk; output q;\nwire d;\n\
             AND2 g(.A(a),.B(q),.Z(d));\nDFF r(.CK(clk),.D(d),.Q(q));\nendmodule\n");
        let r = nl("module t(a,b,clk,q);\ninput a,b,clk; output q;\nwire d2,net9;\n\
             AND2 g(.A(a),.B(net9),.Z(d2));\nDFF r(.CK(clk),.D(d2),.Q(net9));\nBUF ob(.A(net9),.Y(q));\nendmodule\n");
        let rep = equivalence(&g, &r, &lib()).unwrap();
        assert!(rep.equivalent, "{:?} {:?} {:?}", rep.mismatches, rep.only_in_golden, rep.only_in_revised);
        assert_eq!(rep.compared, 5, "q, r/D and (gap L7) r/CK, r/CLR, r/PRE");
        let two = |da: &str, db: &str| {
            nl(&format!("module t(a,b,clk,x,y);\ninput a,b,clk; output x,y;\n\
                 DFF ra(.CK(clk),.D({da}),.Q(x));\nDFF rb(.CK(clk),.D({db}),.Q(y));\nendmodule\n"))
        };
        let rep = equivalence(&two("a", "b"), &two("b", "a"), &lib()).unwrap();
        let mut at: Vec<&str> = rep.mismatches.iter().map(|m| m.endpoint.as_str()).collect();
        at.sort();
        assert_eq!(at, ["ra/D", "rb/D"]);
    }

    /// A register is one value: `QN` is `!Q` of the same register, never a variable of its own.
    /// One netlist reads the complement from `QN`, the other inverts `Q`: equivalent (it was
    /// reported different under Q=1 QN=1). Reading `Q` where the other reads `QN` is a real
    /// difference, and a register with no `function` on its outputs keeps one variable per pin.
    #[test]
    fn qn_is_the_complement_of_q() {
        let l = Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/seq.lib")).expect("seq.lib");
        let qn = nl("module t(clk,d,y);\ninput clk,d; output y;\nwire q;\n\
             SDF r(.CK(clk),.D(d),.SCD(d),.SCE(d),.Q(q),.QN(y));\nendmodule\n");
        let inv = nl("module t(clk,d,y);\ninput clk,d; output y;\nwire q;\n\
             SDF r(.CK(clk),.D(d),.SCD(d),.SCE(d),.Q(q));\nINV i(.A(q),.Y(y));\nendmodule\n");
        let rep = equivalence(&qn, &inv, &l).unwrap();
        assert!(rep.equivalent, "{:?}", rep.mismatches);
        let plain = nl("module t(clk,d,y);\ninput clk,d; output y;\n\
             SDF r(.CK(clk),.D(d),.SCD(d),.SCE(d),.Q(y));\nendmodule\n");
        let rep = equivalence(&qn, &plain, &l).unwrap();
        assert_eq!(rep.mismatches.iter().map(|m| m.endpoint.as_str()).collect::<Vec<_>>(), ["y"]);
        // the complement written `!IQ` rather than `IQN`
        let neg = nl("module t(clk,d,y);\ninput clk,d; output y;\nwire q;\n\
             DFQN r(.CK(clk),.D(d),.Q(q),.QN(y));\nendmodule\n");
        let neg_inv = nl("module t(clk,d,y);\ninput clk,d; output y;\nwire q;\n\
             DFQN r(.CK(clk),.D(d),.Q(q));\nINV i(.A(q),.Y(y));\nendmodule\n");
        assert!(equivalence(&neg, &neg_inv, &l).unwrap().equivalent);
    }

    /// 🔑 ONE model for `check` and `map` of state the one-edge register model cannot hold: a
    /// latch's or a memory macro's output is the same free variable (`inst/<stored-value pin>`,
    /// or `inst/<pin>` for a cell with no `ff` group) in the combinational model and in the
    /// register map's model ([`Design::register_model`]). `sec` and `prove`
    /// ([`Design::sequential`]) still refuse both.
    /// Gap L7. `check` compares each `ff` register's clock, clear and preset (`inst/CK`,
    /// `inst/CLR`, `inst/PRE`) like its D: the function driving the pin, over primary inputs and
    /// cut points. (1) A clock gate whose enable is dropped (the low-phase latch's AND made a
    /// buffer) differs at `ff/CK`; with D alone it compared equal. (2) A register flipped to store
    /// its complement (D and Q inverted around it) must swap clear and preset: flipped with the
    /// swap it matches a netlist storing the complement natively; without the swap only `r/CLR`
    /// and `r/PRE` differ. (3) A flop with no clear compares the constant 0 against one whose
    /// clear is tied inactive.
    #[test]
    fn clock_clear_and_preset_pins_are_compared_like_d() {
        let l = Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/seq.lib")).expect("seq.lib");
        let at = |g: &Netlist, r: &Netlist| -> Vec<String> {
            let rep = equivalence(g, r, &l).unwrap();
            assert!(rep.only_in_golden.is_empty() && rep.only_in_revised.is_empty(), "{rep:?}");
            rep.mismatches.iter().map(|m| m.endpoint.clone()).collect()
        };
        let gate = |g: &str| {
            nl(&format!("module t(ck,e,d,q);\ninput ck,e,d; output q;\nwire el,gck;\nLATN lt(.G(ck),.D(e),.Q(el));\n{g}\nDFF ff(.CK(gck),.D(d),.Q(q));\nendmodule\n"))
        };
        let gold = gate("AND2 cg(.A(ck),.B(el),.Y(gck));");
        assert!(at(&gold, &gate("AND2 cg(.A(el),.B(ck),.Y(gck));")).is_empty());
        assert_eq!(at(&gold, &gate("BUF cg(.A(ck),.Y(gck));")), ["ff/CK"]);
        assert_eq!(at(&gold, &gate("AND2 cg(.A(ck),.B(e),.Y(gck));")), ["ff/CK"], "the enable read around its latch");

        // the register stores !d: D and Q inverted around it; `hi` an inactive (high) pin
        let stores_complement = |clear: &str, preset: &str| {
            nl(&format!(
                "module t(ck,rn,d,q);\ninput ck,rn,d; output q;\nwire lo,hi,nd,s;\nTIE0 z(.LO(lo));\nINV h(.A(lo),.Y(hi));\n\
                 INV i0(.A(d),.Y(nd));\nDFRS r(.CK(ck),.D(nd),.RESET_B({clear}),.SET_B({preset}),.Q(s));\nINV i1(.A(s),.Y(q));\nendmodule\n"
            ))
        };
        // golden `DFRS r(.D(d),.RESET_B(rn),.SET_B(hi))` flipped: the swap moves rn to the preset
        let ours = stores_complement("hi", "rn");
        assert!(at(&stores_complement("hi", "rn"), &ours).is_empty());
        assert_eq!(at(&stores_complement("rn", "hi"), &ours), ["r/CLR", "r/PRE"], "flipped without the swap");

        let plain = |ports: &str| nl(&format!("module t(ck,d,{ports}q);\ninput ck,d; output q;\ninput rn;\nDFF r(.CK(ck),.D(d),.Q(q));\nendmodule\n"));
        let dfr = |rn: &str| {
            nl(&format!("module t(ck,d,rn,q);\ninput ck,d,rn; output q;\nwire lo,hi;\nTIE0 z(.LO(lo));\nINV h(.A(lo),.Y(hi));\nDFR r(.CK(ck),.D(d),.RESET_B({rn}),.Q(q));\nendmodule\n"))
        };
        assert!(at(&plain("rn,"), &dfr("hi")).is_empty(), "no clear is the constant 0, as a tied-off clear");
        assert_eq!(at(&plain("rn,"), &dfr("rn")), ["r/CLR"]);
    }

    #[test]
    fn a_latch_or_memory_is_one_cut_variable_in_check_and_in_the_register_map() {
        let l = Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/seq.lib")).expect("seq.lib");
        let n = nl("module t(clk,en,y);\ninput clk,en; output y;\nwire e,m,x,d,q;\n\
             LAT lt(.G(clk),.D(en),.Q(e));\nRAM1 mem(.CK(clk),.D(en),.Q(m));\nAND2 a0(.A(e),.B(m),.Y(x));\n\
             AND2 a(.A(x),.B(q),.Y(d));\nDFF r(.CK(clk),.D(d),.Q(q));\nBUF b(.A(q),.Y(y));\nendmodule\n");
        let comb = cone(&Design::new(&n, &l), &["d".to_string()]).unwrap();
        let regs = seq_cone(&Design::register_model(&n, &l), &["q".to_string()]).unwrap();
        assert_eq!(comb.free.get("e").map(String::as_str), Some("lt/Q"));
        assert_eq!(comb.free.get("m").map(String::as_str), Some("mem/Q"));
        for net in ["e", "m"] {
            assert_eq!(regs.free.get(net), comb.free.get(net), "the map cuts `{net}`'s cell as check does");
        }
        assert_eq!(regs.regs, ["r"], "neither the latch nor the memory is a register of the map");
        let e = seq_cone(&Design::sequential(&n, &l), &["q".to_string()]).err().unwrap_or_default();
        assert!(e.contains("is not modelled") || e.contains("no single `ff` group"), "sec still refuses them: {e}");
    }

    #[test]
    fn sequential_equivalence_cuts_at_registers() {
        // both register `a & b`; revised uses De Morgan in the cone feeding D.
        let g = nl("module t(a,b,clk,q);\ninput a,b,clk; output q;\nwire d;\n\
             AND2 g(.A(a),.B(b),.Z(d));\nDFF r(.CK(clk),.D(d),.Q(q));\nendmodule\n");
        let r = nl(
            "module t(a,b,clk,q);\ninput a,b,clk; output q;\nwire na,nb,o,d;\n\
             INV i1(.A(a),.Y(na));\nINV i2(.A(b),.Y(nb));\nOR2 o1(.A(na),.B(nb),.Z(o));\n\
             INV i3(.A(o),.Y(d));\nDFF r(.CK(clk),.D(d),.Q(q));\nendmodule\n",
        );
        let rep = equivalence(&g, &r, &lib()).unwrap();
        assert!(rep.equivalent, "{:?}", rep.mismatches);
        assert!(rep.compared >= 1, "compared the flop D endpoint");
    }
}
