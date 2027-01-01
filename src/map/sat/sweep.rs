//! One obligation of `equal` proved from its inputs up: nets inside the two cones that carry the
//! same value are proved equal first and become one, so that what is left to prove at the
//! registers is small (ABC `fraig` and `&cec`: SAT sweeping).
//!
//! 🔑 Two registers whose cones hold the same 32 comparisons and the same count, each built otherwise,
//! are out of a solver's reach as one question, and a few hundred easy ones asked in cone order.
//!
//! Candidates are nets with the same signature: their values under random patterns and under every
//! counter-example met so far, up to complement. ⛔ A signature only proposes; a net is replaced
//! only after a proof, and only for the round whose classes the proof read.
use rustc_hash::FxHashMap;

use super::{evaluate, net_lit, next_lit, Cnf, Compiled, Outcome, Var, T};
use crate::lec::next_net;
use crate::map::{ClassOf, Model, RegId};

/// Random patterns before the first counter-example, in words of 64.
const RANDOM_WORDS: u64 = 16;
/// Conflicts one pair of inner nets may take: a pair not settled at once is left as it is.
const NET_CONFLICTS: i32 = 300;
/// Counter-examples one net may cost before it is left as it is.
const NET_TRIES: usize = 50;

/// One round's sweep: a solver of its own, in which a net proved equal to an earlier one has that
/// one's literal, so whatever reads it is built on the earlier net.
pub(super) struct Sweep<'m> {
    cnf: Cnf,
    sent: usize,
    sat: cadical::Solver,
    vars: FxHashMap<Var, i32>,
    lit: Vec<FxHashMap<&'m str, i32>>,
    /// per model and gate: the signature's hash, and its first bit (the hash is of the signature
    /// complemented where that bit is set)
    sig: Vec<Vec<(u64, bool)>>,
    /// words simulated so far
    words: u64,
    /// the nets later ones are compared with: model, gate, literal; the constant 0 has no gate
    heads: Vec<(Option<(usize, usize)>, i32)>,
    by_sig: FxHashMap<u64, usize>,
}

/// A well-mixed word of `x` (splitmix64).
fn mix(x: u64) -> u64 {
    let x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// The random word number `k` of variable `v`: the same in every run.
fn random(v: &Var, k: u64) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    v.hash(&mut h);
    mix(h.finish() ^ mix(k))
}

impl<'m> Sweep<'m> {
    pub(super) fn new(models: &[&'m Model], sim: &[Compiled], class_of: &[ClassOf], never: &[[(usize, bool); 2]]) -> Sweep<'m> {
        let mut s = Sweep { sig: models.iter().map(|m| vec![(0, false); m.cone.gates.len()]).collect(), ..Sweep::empty(models.len()) };
        for k in 0..RANDOM_WORDS {
            s.simulate(models, sim, class_of, &|v| random(v, k));
        }
        super::say_never(never, &mut s.cnf, &mut s.vars);
        s
    }

    /// One more word of patterns: every signature grows by it.
    fn simulate(&mut self, models: &[&Model], sim: &[Compiled], class_of: &[ClassOf], word: &dyn Fn(&Var) -> u64) {
        for (mi, model) in models.iter().enumerate() {
            let val = evaluate(model, &sim[mi], &class_of[mi], word).0;
            for (s, w) in self.sig[mi].iter_mut().zip(val) {
                if self.words == 0 {
                    s.1 = w & 1 == 1;
                }
                s.0 = mix(s.0 ^ if s.1 { !w } else { w });
            }
        }
        self.words += 1;
        self.by_sig = (0..self.heads.len()).rev().map(|i| (self.sig_of(self.heads[i].0).0, i)).collect();
    }

    /// A net's signature; the constant 0 reads 0 under every pattern.
    fn sig_of(&self, net: Option<(usize, usize)>) -> (u64, bool) {
        match net {
            Some((mi, g)) => self.sig[mi][g],
            None => ((0..self.words).fold(0, |h, _| mix(h)), false),
        }
    }

    /// Can `a` and `b` differ? Two that cannot are said to be equal, for the round.
    fn differ(&mut self, a: i32, b: i32, limit: i32) -> Result<Outcome, String> {
        let d = self.cnf.xor2(a, b);
        if d == -T {
            return Ok(Outcome::Structural);
        }
        for c in &self.cnf.clauses[self.sent..] {
            self.sat.add_clause(c.iter().copied());
        }
        self.sent = self.cnf.clauses.len();
        self.sat.set_limit("conflicts", limit).map_err(|e| format!("SAT sweep: {e:?}"))?;
        Ok(match self.sat.solve_with([d]) {
            Some(false) => {
                self.sat.add_clause([-d]);
                Outcome::Unsat
            }
            Some(true) => Outcome::Sat(self.vars.iter().filter(|(_, &v)| self.sat.value(v).unwrap_or(false)).map(|(name, _)| name.clone()).collect()),
            None => Outcome::GaveUp,
        })
    }

    /// Every net below register `r`'s next value, inputs first: encoded on what is merged already,
    /// then merged itself where an earlier net carries the same value.
    fn merge_cone(&mut self, models: &[&'m Model], sim: &[Compiled], r: RegId, class_of: &[ClassOf]) -> Result<(), String> {
        let (mi, model) = (r.0, models[r.0]);
        let order = super::cone_gates(model, &next_net(&model.regs[r.1].instance), &|n| self.lit[mi].contains_key(n));
        for g in order {
            let out = model.cone.gates[g].out.as_str();
            let y = net_lit(&mut self.cnf, &mut self.vars, &mut self.lit[mi], model, out, &class_of[mi])?;
            if y.abs() == T {
                continue;
            }
            for _ in 0..NET_TRIES {
                let (h, neg) = self.sig[mi][g];
                let Some(&i) = self.by_sig.get(&h) else {
                    self.by_sig.insert(h, self.heads.len());
                    self.heads.push((Some((mi, g)), y));
                    break;
                };
                let (net, x) = self.heads[i];
                let x = if neg != self.sig_of(net).1 { -x } else { x };
                match self.differ(x, y, NET_CONFLICTS)? {
                    Outcome::Structural | Outcome::Unsat => {
                        self.lit[mi].insert(out, x);
                        break;
                    }
                    // the counter-example itself, and 63 patterns close to it
                    Outcome::Sat(cex) => {
                        let set: rustc_hash::FxHashSet<Var> = cex.into_iter().collect();
                        let k = self.words;
                        self.simulate(models, sim, class_of, &|v| {
                            let near = (1..6).fold(random(v, k << 3), |w, j| w & random(v, k << 3 | j)) & !1;
                            if set.contains(v) { !near } else { near }
                        });
                    }
                    Outcome::GaveUp => break,
                }
            }
        }
        Ok(())
    }

    /// [`super::RoundSolver::prove`] after both cones are merged.
    pub(super) fn prove(&mut self, models: &[&'m Model], sim: &[Compiled], h: RegId, m: RegId, class_of: &[ClassOf], limit: i32) -> Result<Outcome, String> {
        self.merge_cone(models, sim, h, class_of)?;
        self.merge_cone(models, sim, m, class_of)?;
        let a = next_lit(&mut self.cnf, &mut self.vars, &mut self.lit[h.0], models[h.0], h, &class_of[h.0])?;
        let b = next_lit(&mut self.cnf, &mut self.vars, &mut self.lit[m.0], models[m.0], m, &class_of[m.0])?;
        self.differ(a, b, limit)
    }

    /// Values nets never have together ([`super::cut`]), said to the solver for the round; is there any?
    /// The nets are encoded already: they lie in cones [`Self::prove`] has gone through.
    pub(super) fn learn(&mut self, models: &[&'m Model], groups: Vec<super::cut::Group>) -> bool {
        let mut any = false;
        for g in groups {
            let lits: Option<Vec<i32>> = g.nets.iter().map(|&(mi, k)| self.lit[mi].get(models[mi].cone.gates[k].out.as_str()).copied()).collect();
            let Some(lits) = lits else { continue };
            for code in (0..g.seen.len()).filter(|&c| !g.seen[c]) {
                self.sat.add_clause(lits.iter().enumerate().map(|(k, &l)| if code >> k & 1 == 1 { -l } else { l }));
                any = true;
            }
        }
        any
    }

    fn empty(models: usize) -> Sweep<'m> {
        Sweep {
            cnf: Cnf::new(),
            sent: 0,
            sat: cadical::Solver::with_config("plain").unwrap_or_else(|_| cadical::Solver::new()),
            vars: FxHashMap::default(),
            lit: vec![FxHashMap::default(); models],
            sig: Vec::new(),
            words: 0,
            heads: vec![(None, -T)],
            by_sig: FxHashMap::default(),
        }
    }
}
