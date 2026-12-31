//! A model's cone by index, for the passes that evaluate every gate many times: the simulation from reset
//! ([`super::simulate`]) and the counter-examples of the proof ([`super::sat`]).
use rustc_hash::FxHashMap;
use vyges_loom::liberty_func::Func;

use super::Model;
use crate::lec::{next_net, state_net, Logic, Op, Src};

/// One model's cone by index, compiled once per refinement so a resimulation is one pass over
/// words (resolving every input by name per pass cost a core minutes per class).
pub(super) struct Compiled {
    pub(super) ins: Vec<Vec<In>>,
    /// each gate's function over its inputs by position ([`program`])
    pub(super) prog: Vec<Vec<Ins>>,
    /// state nets read (by [`In::State`]), looked up in the round's classes per resimulation
    pub(super) states: Vec<String>,
    /// free-input variable names read (by [`In::Free`])
    pub(super) frees: Vec<String>,
    /// each register's next value
    pub(super) next: Vec<In>,
    /// each register's state net
    pub(super) reg_state: Vec<String>,
}

#[derive(Clone, Copy)]
pub(super) enum In {
    Const(bool),
    Gate(usize),
    State(usize),
    Free(usize),
    /// a net nothing computes: a next value only
    Unknown,
}

impl Compiled {
    /// Each gate input resolved as the BDD and CNF builders resolve it: a gate already computed,
    /// then a state, then a free input; anything else is an error.
    pub(super) fn of(model: &Model) -> Result<Compiled, String> {
        let c = &model.cone;
        let mut out = Compiled { ins: Vec::with_capacity(c.gates.len()), prog: Vec::with_capacity(c.gates.len()), states: Vec::new(), frees: Vec::new(), next: Vec::new(), reg_state: Vec::new() };
        let mut st: FxHashMap<&str, usize> = FxHashMap::default();
        let mut fr: FxHashMap<&str, usize> = FxHashMap::default();
        let mut done: FxHashMap<&str, usize> = FxHashMap::default();
        let mut resolve = |n: &str, done: &FxHashMap<&str, usize>, out: &mut Compiled| -> Option<In> {
            if let Some(&g) = done.get(n) {
                return Some(In::Gate(g));
            }
            if let Some(k) = model.state.get(n) {
                let i = *st.entry(k.as_str()).or_insert_with(|| {
                    out.states.push(k.to_string());
                    out.states.len() - 1
                });
                return Some(In::State(i));
            }
            let v = c.free.get(n)?;
            let i = *fr.entry(v.as_str()).or_insert_with(|| {
                out.frees.push(v.clone());
                out.frees.len() - 1
            });
            Some(In::Free(i))
        };
        for (g, gate) in c.gates.iter().enumerate() {
            let mut ins = Vec::with_capacity(gate.ins.len());
            for s in &gate.ins {
                ins.push(match s {
                    Src::Const(v) => In::Const(*v),
                    Src::Net(n) => resolve(n, &done, &mut out).ok_or_else(|| format!("cone gate `{}` reads `{n}` before it is computed", gate.out))?,
                });
            }
            out.prog.push(program(&gate.logic, &gate.pins, ins.len()).map_err(|e| format!("cone gate `{}`: {e}", gate.out))?);
            out.ins.push(ins);
            done.insert(gate.out.as_str(), g);
        }
        for r in &model.regs {
            let n = next_net(&r.instance);
            let i = resolve(&n, &done, &mut out).unwrap_or(In::Unknown);
            out.next.push(i);
            out.reg_state.push(state_net(&r.instance));
        }
        Ok(out)
    }
}

/// One step of a gate program, a stack machine over words: `Arg(k)` pushes input `k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ins {
    Arg(u32),
    One,
    Zero,
    Not,
    And,
    Or,
    Xor,
}

/// A gate's function as a program over its inputs by position, pins resolved once: the same
/// rules as [`super::func_word`] and [`super::prim_word`], which resolve them on every call.
pub(super) fn program(logic: &Logic, pins: &[String], n: usize) -> Result<Vec<Ins>, String> {
    fn func(f: &Func, pins: &[String], out: &mut Vec<Ins>) -> Result<(), String> {
        match f {
            Func::Port(p) => out.push(Ins::Arg(pins.iter().position(|q| q == p).ok_or_else(|| format!("function reads `{p}`, not a pin"))? as u32)),
            Func::Not(a) => {
                func(a, pins, out)?;
                out.push(Ins::Not);
            }
            Func::And(a, b) | Func::Or(a, b) | Func::Xor(a, b) => {
                func(a, pins, out)?;
                func(b, pins, out)?;
                out.push(match f {
                    Func::And(..) => Ins::And,
                    Func::Or(..) => Ins::Or,
                    _ => Ins::Xor,
                });
            }
            Func::One => out.push(Ins::One),
            Func::Zero => out.push(Ins::Zero),
        }
        Ok(())
    }
    let mut out = Vec::new();
    match logic {
        Logic::Func(f) => func(f, pins, &mut out)?,
        Logic::Prim(op) => {
            if n == 0 {
                return Err("primitive needs inputs".into());
            }
            let need = |k: usize| if n == k { Ok(()) } else { Err(format!("primitive expected {k} input(s), got {n}")) };
            let fold = |out: &mut Vec<Ins>, op: Ins| {
                out.push(Ins::Arg(0));
                for k in 1..n {
                    out.push(Ins::Arg(k as u32));
                    out.push(op);
                }
            };
            match op {
                Op::Buf | Op::Not => {
                    need(1)?;
                    out.push(Ins::Arg(0));
                }
                Op::And | Op::Nand => fold(&mut out, Ins::And),
                Op::Or | Op::Nor => fold(&mut out, Ins::Or),
                Op::Xor | Op::Xnor => fold(&mut out, Ins::Xor),
                Op::Mux => {
                    need(3)?;
                    let idx = |want: &str| pins.iter().position(|p| p.eq_ignore_ascii_case(want));
                    let (Some(a), Some(b), Some(s)) = (idx("A"), idx("B"), idx("S")) else { return Err("MUX needs pins A, B, S".into()) };
                    out.extend([Ins::Arg(s as u32), Ins::Arg(b as u32), Ins::And, Ins::Arg(s as u32), Ins::Not, Ins::Arg(a as u32), Ins::And, Ins::Or]);
                }
            }
            if matches!(op, Op::Not | Op::Nand | Op::Nor | Op::Xnor) {
                out.push(Ins::Not);
            }
        }
    }
    Ok(out)
}

/// A gate program run over the input words `x`.
pub(super) fn run(prog: &[Ins], x: &[u64], stack: &mut Vec<u64>) -> u64 {
    stack.clear();
    for &i in prog {
        match i {
            Ins::Arg(k) => stack.push(x[k as usize]),
            Ins::One => stack.push(!0),
            Ins::Zero => stack.push(0),
            Ins::Not => {
                let a = stack.pop().unwrap_or(0);
                stack.push(!a);
            }
            Ins::And | Ins::Or | Ins::Xor => {
                let b = stack.pop().unwrap_or(0);
                let a = stack.pop().unwrap_or(0);
                stack.push(match i {
                    Ins::And => a & b,
                    Ins::Or => a | b,
                    _ => a ^ b,
                });
            }
        }
    }
    stack.pop().unwrap_or(0)
}
