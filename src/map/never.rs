//! What small state registers never hold (`equal`, second attempt).
//!
//! Synthesis drops the logic for a code that a state machine never takes; the register
//! correspondence takes any code for possible, and tells the two designs apart in one that is never
//! reached. Here, per design and before the two are compared:
//!
//! 1. **Candidates** ([`candidates`]): two bits of one register bank of 2 to [`WIDEST`] bits, on one
//!    clock, and two values that the simulation from reset never shows together.
//! 2. **Proof** ([`proved`]): from every state that none of the candidates rules out, one step leads to
//!    another such state; those that fail are dropped and the rest proved again, until none fails.
//!    That is induction, and the simulation from reset is its start, as for the register classes.
//! 3. **Use**: the solver of every round is told so, of the values of the two registers' classes
//!    ([`super::sat::RoundSolver::rule_out`]), and random states that show them are not counted.
//!
//! 🔑 Of the classes, not of the two registers: synthesis may have merged one of them with a third
//! that carries the same value. Changing only what reads the register itself (its value turned over in
//! the states never reached) told the readers of the two apart, and proved less than before.
use super::{class_index, Model, Op, Stimulus};
use crate::lec::{next_net, Gate, Logic, Src};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The widest bank looked at: states are small, and the pairs grow with the square.
const WIDEST: usize = 4;
/// Rounds of the proof before nothing is claimed.
const ROUNDS: usize = 200;

/// Registers `a` and `b` (places in the model) never hold `va` and `vb` together.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Never {
    pub(super) a: usize,
    pub(super) b: usize,
    pub(super) va: bool,
    pub(super) vb: bool,
}

/// The pairs proved of one design; `net` names each register.
pub(super) fn of(model: &Model, net: &HashMap<String, String>, stim: &Stimulus, conflicts: i32) -> Result<Vec<Never>, String> {
    let name = |k: usize| net.get(&model.regs[k].instance).cloned().unwrap_or_default();
    proved(model, candidates(model, &name, stim)?, conflicts)
}

/// Pairs of bits of a small bank that are both defined from some cycle on in all runs, and the two
/// values they never show together from there.
fn candidates(model: &Model, name: &dyn Fn(usize) -> String, stim: &Stimulus) -> Result<Vec<Never>, String> {
    let mut banks: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for k in 0..model.regs.len() {
        let n = name(k);
        let Some((bank, bit)) = n.strip_suffix(']').and_then(|x| x.rsplit_once('[')) else { continue };
        if !bit.is_empty() && bit.bytes().all(|b| b.is_ascii_digit()) {
            banks.entry(bank.trim_end().to_string()).or_default().push(k);
        }
    }
    let (raw, _) = super::simulate_defined(&[model], stim, &[BTreeSet::new()])?;
    let mut out = Vec::new();
    for bits in banks.into_values().filter(|b| (2..=WIDEST).contains(&b.len())) {
        for (i, &a) in bits.iter().enumerate() {
            for &b in &bits[i + 1..] {
                if model.clock[a] != model.clock[b] || model.clock[a].as_ref().is_none_or(|c| c.0 == crate::lec::LATCH) {
                    continue;
                }
                let ((wa, ka), (wb, kb)) = (&raw[0][a], &raw[0][b]);
                let Some(from) = (0..wa.len()).find(|&c| ka[c] & kb[c] == !0) else { continue };
                if (from..wa.len()).any(|c| ka[c] & kb[c] != !0) {
                    continue;
                }
                for (va, vb) in [(false, false), (false, true), (true, false), (true, true)] {
                    let hit = |c: usize| (if va { wa[c] } else { !wa[c] }) & (if vb { wb[c] } else { !wb[c] });
                    if (from..wa.len()).all(|c| hit(c) == 0) {
                        out.push(Never { a, b, va, vb });
                    }
                }
            }
        }
    }
    Ok(out)
}

/// Those of `all` that hold together in every state one step after a state where they all do.
fn proved(model: &Model, mut all: Vec<Never>, conflicts: i32) -> Result<Vec<Never>, String> {
    const ZERO: &str = "0 <never>";
    let seen = |i: usize| format!("{i} <seen>");
    for _ in 0..ROUNDS {
        if all.is_empty() {
            break;
        }
        // each pair's two values at the next state, beside a net that is 0
        let mut m = model.clone();
        m.never.clone_from(&all);
        m.cone.gates.push(gate(ZERO.into(), Op::Buf, vec![Src::Const(false)]));
        for (i, n) in all.iter().enumerate() {
            let next = |k: usize| Src::Net(next_net(&m.regs[k].instance));
            let (a, b) = (next(n.a), next(n.b));
            both(&mut m.cone.gates, seen(i), (a, n.va), (b, n.vb));
        }
        m.index_gates();
        // every register for itself: nothing is taken from the other design
        let alone: Vec<Vec<super::RegId>> = (0..m.regs.len()).map(|k| vec![(0, k)]).collect();
        let class_of = class_index(&[&m], &alone, &|_| false);
        let mut solver = super::sat::RoundSolver::with(1, conflicts, true);
        solver.rule_out(&[&m], &class_of);
        let mut keep = Vec::with_capacity(all.len());
        for i in 0..all.len() {
            keep.push(solver.same_net(&[&m], (0, ZERO), (0, &seen(i)), &class_of)?);
        }
        if keep.iter().all(|k| *k) {
            return Ok(all);
        }
        let mut k = keep.into_iter();
        all.retain(|_| k.next() == Some(true));
    }
    Ok(Vec::new())
}

fn gate(out: String, op: Op, ins: Vec<Src>) -> Gate {
    let pins = ["A", "B"][..ins.len()].iter().map(|p| (*p).to_string()).collect();
    Gate { out, logic: Logic::Prim(op), pins, ins }
}

/// `out` is 1 while `a` and `b` hold these values.
fn both(gates: &mut Vec<Gate>, out: String, a: (Src, bool), b: (Src, bool)) {
    let mut ins = Vec::with_capacity(2);
    for (side, (s, v)) in [("a", a), ("b", b)] {
        if v {
            ins.push(s);
        } else {
            let n = format!("{out} {side}");
            gates.push(gate(n.clone(), Op::Not, vec![s]));
            ins.push(Src::Net(n));
        }
    }
    gates.push(gate(out, Op::And, ins));
}
