//! What a few nets inside the two cones of one obligation can be together, found by trying every value of
//! the inputs they read.
//!
//! 🔑 A product of two registers in front of other logic. The sweep makes two nets one that carry the same
//! value, but synthesis may fold the last gate of a product into the logic behind it: one netlist has
//! the bit as a net, the other only the two or three nets it is made of. No pair is equal, and the
//! solver is left with a multiplier built in two ways. What it needs to know is which values those nets
//! never take together, and that depends on the factors alone: 26 inputs for 10 by 16 bits.
//!
//! The nets are the last ones that read few inputs, each read by one that reads more. A solver or a
//! decision diagram may give up on them; this takes time that is known before ([`WORK`]) and no memory.
use rustc_hash::FxHashMap;

use super::{Compiled, In};
use crate::map::compiled::Ins;
use crate::map::{ClassOf, RegId};

/// Inputs the nets of one group may read together: 2^28 values are 2^22 words of 64.
const INPUTS: usize = 28;
/// Fewer than these the solver does by itself.
const FEW: usize = 10;
/// Nets of each of the two cones in one group.
const NETS: usize = 6;
/// Gates times words one group may cost: under a minute.
const WORK: u64 = if cfg!(test) { 1 << 28 } else { 1 << 34 };
/// Words done at once, a gate at a time.
const BLOCK: usize = 64;
type Block = [u64; BLOCK];

/// An input: a class of registers, or a free input by its number in the design's own list and its name.
type Leaf = (usize, String);

/// Nets (model and gate) and, by the number their values make (the first is the lowest bit), which
/// of those ever occur.
pub(super) struct Group {
    pub nets: Vec<(usize, usize)>,
    pub seen: Vec<bool>,
}

/// One cone: its gates inputs first, and for each the inputs it reads while they are few.
struct Side<'c> {
    model: usize,
    cs: &'c Compiled,
    reads: FxHashMap<usize, Option<Vec<u32>>>,
    /// gates that read few, and are read by one that reads more
    last: Vec<usize>,
}

/// What `i` stands for: a leaf's number and whether it is complemented, or a constant.
enum Value {
    Leaf(u32, bool),
    Const(bool),
}

fn value(i: In, cs: &Compiled, co: &ClassOf, leaves: &mut FxHashMap<Leaf, u32>) -> Option<Value> {
    let (leaf, neg) = match i {
        In::Const(v) => return Some(Value::Const(v)),
        // ⛔ a state without a class is no input this proof knows: the caller drops the obligation
        In::State(s) => match *co.get(cs.states[s].as_str())? {
            (crate::map::CONST, neg) => return Some(Value::Const(neg)),
            (class, neg) => ((class, String::new()), neg),
        },
        In::Free(f) => ((usize::MAX, cs.frees[f].clone()), false),
        In::Gate(_) | In::Unknown => return None,
    };
    let next = leaves.len() as u32;
    Some(Value::Leaf(*leaves.entry(leaf).or_insert(next), neg))
}

impl<'c> Side<'c> {
    fn of((model, reg): RegId, cs: &'c Compiled, co: &ClassOf, leaves: &mut FxHashMap<Leaf, u32>) -> Option<Side<'c>> {
        let In::Gate(top) = cs.next[reg] else { return None };
        let mut reads: FxHashMap<usize, Option<Vec<u32>>> = FxHashMap::default();
        let mut stack = vec![top];
        while let Some(g) = stack.pop() {
            if reads.insert(g, None).is_none() {
                stack.extend(cs.ins[g].iter().filter_map(|i| if let In::Gate(k) = i { Some(*k) } else { None }));
            }
        }
        // gates are numbered inputs first
        let mut gates: Vec<usize> = reads.keys().copied().collect();
        gates.sort_unstable();
        let mut last = Vec::new();
        for &g in &gates {
            let mut all: Option<Vec<u32>> = Some(Vec::new());
            for &i in &cs.ins[g] {
                let more = match i {
                    In::Gate(k) => reads[&k].clone(),
                    _ => Some(match value(i, cs, co, leaves)? {
                        Value::Leaf(l, _) => vec![l],
                        Value::Const(_) => Vec::new(),
                    }),
                };
                all = all.zip(more).map(|(mut a, b)| {
                    a.extend(b);
                    a.sort_unstable();
                    a.dedup();
                    a
                });
                all = all.filter(|a| a.len() <= INPUTS);
            }
            if all.is_none() {
                last.extend(cs.ins[g].iter().filter_map(|i| if let In::Gate(k) = i { reads[k].is_some().then_some(*k) } else { None }));
            }
            reads.insert(g, all);
        }
        if reads[&top].is_some() {
            last.push(top);
        }
        last.sort_unstable();
        last.dedup();
        Some(Side { model, cs, reads, last })
    }

    fn read(&self, g: usize) -> &[u32] {
        self.reads[&g].as_deref().unwrap_or(&[])
    }

    /// The nets of a group that read nothing but `set`, those that read most first.
    fn within(&self, set: &[u32]) -> Vec<usize> {
        let mut nets: Vec<usize> = self.last.iter().copied().filter(|&g| !self.read(g).is_empty() && self.read(g).iter().all(|l| set.binary_search(l).is_ok())).collect();
        nets.sort_by_key(|&g| (std::cmp::Reverse(self.read(g).len()), g));
        nets.truncate(NETS);
        nets
    }
}

/// The groups of the next values of `a` and `b`, each tried in full; what costs too much is left out.
pub(super) fn groups(sim: &[Compiled], a: RegId, b: RegId, class_of: &[ClassOf]) -> Vec<Group> {
    let mut leaves: FxHashMap<Leaf, u32> = FxHashMap::default();
    let Some(x) = Side::of(a, &sim[a.0], &class_of[a.0], &mut leaves) else { return Vec::new() };
    let Some(y) = Side::of(b, &sim[b.0], &class_of[b.0], &mut leaves) else { return Vec::new() };
    let sides = [x, y];
    // one group for each set of inputs that is not inside another
    let mut sets: Vec<Vec<u32>> = sides.iter().flat_map(|s| s.last.iter().map(|&g| s.read(g).to_vec())).filter(|r| r.len() >= FEW).collect();
    sets.sort_by_key(|r| (std::cmp::Reverse(r.len()), r.clone()));
    let mut kept: Vec<Vec<u32>> = Vec::new();
    for r in sets {
        if !kept.iter().any(|k| r.iter().all(|l| k.binary_search(l).is_ok())) {
            kept.push(r);
        }
    }
    kept.iter()
        .filter_map(|set| {
            let nets: [Vec<usize>; 2] = [sides[0].within(set), sides[1].within(set)];
            if nets.iter().any(Vec::is_empty) { None } else { try_all(&sides, &nets, set, class_of, &mut leaves) }
        })
        .collect()
}

/// One gate of the group's cones: where its inputs are, its function, the inputs it depends on.
struct Step<'c> {
    ins: Vec<Place>,
    prog: &'c [Ins],
    needs: u32,
}

#[derive(Clone, Copy)]
enum Place {
    Step(usize),
    Input(usize, bool),
    Const(bool),
}

/// Every value of the inputs `set`, 64 to a word: the low six within a word, the next six across a
/// block, the others one at a time in Gray order, so that only the gates that read the one that changed
/// are done again.
fn try_all(sides: &[Side; 2], nets: &[Vec<usize>; 2], set: &[u32], class_of: &[ClassOf], leaves: &mut FxHashMap<Leaf, u32>) -> Option<Group> {
    let (mut steps, mut outs): (Vec<Step>, Vec<usize>) = Default::default();
    for (side, nets) in sides.iter().zip(nets) {
        let (mut need, mut stack) = (std::collections::BTreeSet::new(), nets.clone());
        while let Some(g) = stack.pop() {
            if need.insert(g) {
                stack.extend(side.cs.ins[g].iter().filter_map(|i| if let In::Gate(k) = i { Some(*k) } else { None }));
            }
        }
        let mut at: FxHashMap<usize, usize> = FxHashMap::default();
        for g in need {
            let mut ins = Vec::new();
            for &i in &side.cs.ins[g] {
                ins.push(match i {
                    In::Gate(k) => Place::Step(at[&k]),
                    _ => match value(i, side.cs, &class_of[side.model], leaves)? {
                        Value::Leaf(l, neg) => Place::Input(set.binary_search(&l).ok()?, neg),
                        Value::Const(v) => Place::Const(v),
                    },
                });
            }
            let needs = side.read(g).iter().filter_map(|l| set.binary_search(l).ok()).fold(0, |m, k| m | 1 << k);
            at.insert(g, steps.len());
            steps.push(Step { ins, prog: &side.cs.prog[g], needs });
        }
        outs.extend(nets.iter().map(|g| at[g]));
    }
    let high = set.len().saturating_sub(12);
    if (steps.len() as u64) << high << 6 > WORK {
        return None;
    }
    // the inputs' own words
    const LOW: [u64; 6] = [0xaaaa_aaaa_aaaa_aaaa, 0xcccc_cccc_cccc_cccc, 0xf0f0_f0f0_f0f0_f0f0, 0xff00_ff00_ff00_ff00, 0xffff_0000_ffff_0000, 0xffff_ffff_0000_0000];
    let mut input: Vec<Block> = (0..set.len())
        .map(|k| std::array::from_fn(|w| if k < 6 { LOW[k] } else if k < 12 && w >> (k - 6) & 1 == 1 { !0 } else { 0 }))
        .collect();
    let mut val: Vec<Block> = vec![[0; BLOCK]; steps.len()];
    let mut seen = vec![false; 1 << outs.len()];
    let mut stack: Vec<Block> = Vec::new();
    for turn in 0u64..1 << high {
        let changed = if turn == 0 {
            !0
        } else {
            let k = 12 + turn.trailing_zeros() as usize;
            input[k].iter_mut().for_each(|w| *w = !*w);
            1u32 << k
        };
        for s in 0..steps.len() {
            if turn == 0 || steps[s].needs & changed != 0 {
                val[s] = run_block(&steps[s], &val, &input, &mut stack);
            }
        }
        for w in 0..BLOCK {
            mark(&outs, &val, w, !0, 0, 0, &mut seen);
        }
    }
    let nets = nets.iter().zip(sides).flat_map(|(n, s)| n.iter().map(|&g| (s.model, g))).collect();
    Some(Group { nets, seen })
}

/// The values the nets have together in the patterns `mask` of word `w`, noted.
fn mark(outs: &[usize], val: &[Block], w: usize, mask: u64, k: usize, code: usize, seen: &mut [bool]) {
    if mask == 0 {
        return;
    }
    let Some(&o) = outs.get(k) else {
        seen[code] = true;
        return;
    };
    let v = val[o][w];
    mark(outs, val, w, mask & v, k + 1, code | 1 << k, seen);
    mark(outs, val, w, mask & !v, k + 1, code, seen);
}

/// [`super::run`] over a block.
fn run_block(step: &Step, val: &[Block], input: &[Block], stack: &mut Vec<Block>) -> Block {
    stack.clear();
    for &i in step.prog {
        match i {
            Ins::Arg(k) => stack.push(match step.ins[k as usize] {
                Place::Step(s) => val[s],
                Place::Input(l, false) => input[l],
                Place::Input(l, true) => input[l].map(|w| !w),
                Place::Const(v) => [if v { !0 } else { 0 }; BLOCK],
            }),
            Ins::One => stack.push([!0; BLOCK]),
            Ins::Zero => stack.push([0; BLOCK]),
            Ins::Not => {
                if let Some(a) = stack.last_mut() {
                    a.iter_mut().for_each(|w| *w = !*w);
                }
            }
            Ins::And | Ins::Or | Ins::Xor => {
                let b = stack.pop().unwrap_or([0; BLOCK]);
                if let Some(a) = stack.last_mut() {
                    for (a, b) in a.iter_mut().zip(b) {
                        *a = match i {
                            Ins::And => *a & b,
                            Ins::Or => *a | b,
                            _ => *a ^ b,
                        };
                    }
                }
            }
        }
    }
    stack.pop().unwrap_or([0; BLOCK])
}
