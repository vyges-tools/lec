use super::*;

fn lib() -> Lib {
    Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/seq.lib")).expect("seq.lib")
}

/// `module t(ports) body`, `ins` its inputs and `y` its output.
fn run(ins: &str, golden: &str, revised: &str) -> EqualReport {
    let nl = |b: &str| crate::netlist::parse(&format!("module t({ins},y);\ninput {ins}; output y;\n{b}\nendmodule\n")).unwrap();
    equal(&nl(golden), &nl(revised), &lib(), &SimHolds::default(), CONFLICTS).unwrap()
}

/// The register `r` of both proved by decision diagrams alone, every input free.
fn by_diagrams(ins: &str, golden: &str, revised: &str) -> Option<bool> {
    let nl = |b: &str| crate::netlist::parse(&format!("module t({ins},y);\ninput {ins}; output y;\n{b}\nendmodule\n")).unwrap();
    let (g, r, lib) = (nl(golden), nl(revised), lib());
    let owned = [(&g, Side::Golden), (&r, Side::Revised)].map(|(n, side)| with_outputs(&Design::any_edge_model(n, &lib), side).unwrap());
    let models = [&owned[0], &owned[1]];
    let pair = [0, 1].map(|m| (m, models[m].regs.iter().position(|r| r.instance == "r").unwrap()));
    let class_of = crate::map::class_index(&models, &[pair.to_vec()], &|_| false);
    let same = |grouped| crate::map::same_by_bdd(&models, pair[0], pair[1], &class_of, 1 << 20, grouped).unwrap();
    same(false).or_else(|| same(true))
}

/// 🔑 A register that never leaves its reset value, folded away by synthesis (0 and 1 alike), and
/// one kept twice: no register map one-to-one, the outputs still proved.
#[test]
fn folded_constants_and_merged_registers_are_equal() {
    let golden = "wire q,q2,z,o,a,b,c;\nDFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(q));\nDFR r2(.CK(clk),.RESET_B(rn),.D(d),.Q(q2));\n\
        DFR k0(.CK(clk),.RESET_B(rn),.D(z),.Q(z));\nDFS k1(.CK(clk),.SET_B(rn),.D(o),.Q(o));\n\
        XOR2 x(.A(q),.B(z),.Y(a));\nAND2 n(.A(q2),.B(o),.Y(b));\nOR2 m(.A(a),.B(b),.Y(c));\nBUF u(.A(c),.Y(y));";
    let r = run("clk,rn,d", golden, "DFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(y));");
    assert_eq!((r.verdict, r.proved, r.registers, r.constant), (Verdict::Equal, 1, (4, 1), (2, 0)), "{r:?}");
}

/// 🔑 A chain that random inputs never wake (its first register loads the AND of twenty inputs) starts in the
/// constant's class whole. Random states take it apart before the solver, and what belongs together stays so.
#[test]
fn a_design_that_never_wakes_is_taken_apart_at_random() {
    let ins: Vec<String> = (0..20).map(|k| format!("i{k}")).collect();
    let mut g = String::from("wire w0;\nBUF b0(.A(i0),.Y(w0));\n");
    for k in 1..20 {
        g += &format!("wire w{k};\nAND2 a{k}(.A(w{}),.B(i{k}),.Y(w{k}));\n", k - 1);
    }
    let chain = |p: &str| {
        let mut s = format!("wire {p}0;\nDFR {p}r0(.CK(clk),.RESET_B(rn),.D(w19),.Q({p}0));\n");
        for k in 1..12 {
            s += &format!("wire {p}{k};\nDFR {p}r{k}(.CK(clk),.RESET_B(rn),.D({p}{}),.Q({p}{k}));\n", k - 1);
        }
        s
    };
    let ports = format!("clk,rn,{}", ins.join(","));
    let r = run(&ports, &format!("{g}{}BUF u(.A(p11),.Y(y));", chain("p")), &format!("{g}{}BUF u(.A(q11),.Y(y));", chain("q")));
    assert_eq!((r.verdict, r.registers, r.constant), (Verdict::Equal, (12, 12), (0, 0)), "{r:?}");
    assert!(r.sat.disproved <= 2, "left to the solver: {:?}", r.sat);
    // one register less in the chain is still seen
    let short = chain("q");
    let r = run(&ports, &format!("{g}{}BUF u(.A(p11),.Y(y));", chain("p")), &format!("{g}{short}BUF u(.A(q10),.Y(y));"));
    assert_ne!(r.verdict, Verdict::Equal, "{r:?}");
    // and the report says that the simulation never moved a register of either
    assert_eq!((r.still, r.mostly_still()), ((12, 12), true), "{r:?}");
}

/// A design that runs: nothing stands still. One whose registers are all proved constant stands still
/// for a reason, and that is not held against the simulation.
#[test]
fn registers_that_move_or_are_constant_do_not_count_as_a_simulation_that_stands_still() {
    let moving = "wire q;\nDFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(q));\nDFR s(.CK(clk),.RESET_B(rn),.D(q),.Q(y));";
    let r = run("clk,rn,d", moving, "DFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(y));");
    assert_ne!(r.verdict, Verdict::Equal);
    assert_eq!((r.still, r.mostly_still()), ((0, 0), false), "{r:?}");
    let constant = "DFR k(.CK(clk),.RESET_B(rn),.D(y),.Q(y));";
    let r = run("clk,rn,d", constant, constant);
    assert_eq!((r.verdict, r.still, r.mostly_still()), (Verdict::Equal, (1, 1), false), "{r:?}");
}

/// A register held at 1 is not one held at 0.
#[test]
fn the_wrong_constant_is_seen() {
    let r = run("clk,rn", "wire o;\nDFS k(.CK(clk),.SET_B(rn),.D(o),.Q(o));\nBUF u(.A(o),.Y(y));", "wire o;\nDFR k(.CK(clk),.RESET_B(rn),.D(o),.Q(o));\nBUF u(.A(o),.Y(y));");
    assert_eq!((r.verdict, &r.unproved["y"]), (Verdict::Different, &Some(Seen { cycle: 0, golden: true })), "{r:?}");
}

/// One wrong gate behind a register: the output differs a cycle after the inputs that show it.
#[test]
fn a_wrong_gate_is_seen_and_its_register_named() {
    let g = |x: &str| format!("wire n;\n{x} g(.A(a),.B(b),.Y(n));\nDFF r(.CK(clk),.D(n),.Q(y));");
    let r = run("clk,a,b", &g("AND2"), &g("OR2"));
    assert_eq!(r.verdict, Verdict::Different);
    assert!(r.unproved["y"].as_ref().unwrap().cycle >= 1, "{r:?}");
    assert!(r.causes.iter().any(|c| c.0 == "r"), "{r:?}");
    // the register itself is where the proof stops, in both designs
    assert_eq!(r.frontier.iter().map(|s| (s.reads_alone, s.revised, s.net.as_str())).collect::<Vec<_>>(), [(0, false, "y"), (0, true, "y")]);
}

/// 🔑 `first_split` names the root of a proof that comes apart: `a` and `b` are never both 1 from
/// reset on, so `m` and what follows it never differ in a run; with every register taken
/// for equal to the one of its name, only `m` loads two values; `y`, which loads it, does not.
#[test]
fn the_first_split_names_the_root() {
    let g = |x: &str| format!("wire a,b,n,p,i,m;\nINV v(.A(d),.Y(n));\nDFR ra(.CK(clk),.RESET_B(rn),.D(d),.Q(a));\nAND2 e(.A(n),.B(c),.Y(i));\nDFR rb(.CK(clk),.RESET_B(rn),.D(i),.Q(b));\n\
        AND2 w(.A(a),.B(b),.Y(p));\n{x}\nDFR ry(.CK(clk),.RESET_B(rn),.D(m),.Q(y));");
    let r = run("clk,rn,c,d", &g("wire o; OR2 u(.A(p),.B(a),.Y(o)); DFR rm(.CK(clk),.RESET_B(rn),.D(o),.Q(m));"), &g("wire o; XOR2 u(.A(p),.B(a),.Y(o)); DFR rm(.CK(clk),.RESET_B(rn),.D(o),.Q(m));"));
    assert_eq!((r.verdict, r.first_split.as_slice()), (Verdict::NotProved, &["m".to_string()][..]), "{r:?}");
}

/// ⛔ A difference no simulated run reaches is never called equal: here it takes 1024 enabled
/// cycles.
#[test]
fn a_difference_out_of_reach_is_not_proved() {
    let mut g = String::from("wire c0;\nBUF e(.A(en),.Y(c0));\n");
    for i in 0..10 {
        g += &format!("wire q{i},d{i},c{0};\nXOR2 x{i}(.A(q{i}),.B(c{i}),.Y(d{i}));\nAND2 a{i}(.A(q{i}),.B(c{i}),.Y(c{0}));\nDFR r{i}(.CK(clk),.RESET_B(rn),.D(d{i}),.Q(q{i}));\n", i + 1);
    }
    let r = run("clk,rn,en", &format!("{g}BUF u(.A(c10),.Y(y));"), &format!("{g}TIE0 u(.LO(y));"));
    assert_eq!((r.verdict, &r.unproved["y"]), (Verdict::NotProved, &None), "{r:?}");
}

/// Two clocks: the same logic on each is equal, a register moved to the other clock is not, though
/// it loads the same value.
#[test]
fn a_register_on_the_other_clock_is_not_the_same() {
    let g = |c: &str| format!("wire p,q;\nDFF s(.CK(ca),.D(d),.Q(p));\nDFF t({c}.D(p),.Q(q));\nBUF u(.A(q),.Y(y));");
    let r = run("ca,cb,d", &g(".CK(cb),"), &g(".CK(cb),"));
    assert_eq!((r.verdict, r.clocks.len()), (Verdict::Equal, 2), "{r:?}");
    assert_eq!(run("ca,cb,d", &g(".CK(cb),"), &g(".CK(ca),")).verdict, Verdict::NotProved);
}

/// A falling-edge register is a rising-edge one behind an inverter, and not one without it.
#[test]
fn either_edge_is_compared_with_its_own() {
    let falls = "DFN r(.CKN(clk),.D(d),.Q(y));";
    let r = run("clk,d", falls, "wire n;\nINV i(.A(clk),.Y(n));\nDFF r(.CK(n),.D(d),.Q(y));");
    assert_eq!(r.verdict, Verdict::Equal, "{r:?}");
    assert!(r.clocks.contains("clk (falling)"));
    assert_eq!(run("clk,d", falls, "DFF r(.CK(clk),.D(d),.Q(y));").verdict, Verdict::NotProved);
}

/// ⛔ A register cleared at once and one that waits for its clock load the same value at every
/// edge: only the clear itself tells them apart.
#[test]
fn a_clear_that_waits_for_the_clock_is_not_the_same() {
    let r = run("clk,rn,d", "DFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(y));", "wire n;\nAND2 g(.A(rn),.B(d),.Y(n));\nDFF r(.CK(clk),.D(n),.Q(y));");
    assert_ne!(r.verdict, Verdict::Equal, "{r:?}");
    // the register's value alone, its output hidden behind the reset, so that only the clear differs
    let g = "wire q;\nAND2 h(.A(q),.B(rn),.Y(y));\n";
    let r = run("clk,rn,d", &format!("{g}DFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(q));"), &format!("{g}wire n;\nAND2 g(.A(rn),.B(d),.Y(n));\nDFF r(.CK(clk),.D(n),.Q(q));"));
    assert_eq!((r.verdict, r.unproved.len(), r.resets.len()), (Verdict::NotProved, 0, 1), "{r:?}");
}

/// A register stored inverted, cleared where the other is preset, is the same register.
#[test]
fn a_register_stored_inverted_is_equal() {
    let r = run("clk,rn,d", "DFR r(.CK(clk),.RESET_B(rn),.D(d),.Q(y));", "wire n,q;\nINV i(.A(d),.Y(n));\nDFS r(.CK(clk),.SET_B(rn),.D(n),.Q(q));\nINV o(.A(q),.Y(y));");
    assert_eq!(r.verdict, Verdict::Equal, "{r:?}");
}

/// ⛔ Nothing is equal by a free net: an undriven net of one name in both designs.
#[test]
fn an_undriven_net_is_never_equal() {
    let r = run("clk,a", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));");
    assert_eq!((r.verdict, r.undriven.len()), (Verdict::NotProved, 2), "{r:?}");
    // and none is seen to differ by one: the simulation's value for it is made up
    let r = run("clk,a", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));", "wire f;\nOR2 g(.A(a),.B(f),.Y(y));");
    assert_eq!((r.verdict, &r.unproved["y"]), (Verdict::NotProved, &None), "{r:?}");
}

/// An output one design lacks is no proof, however equal the rest.
#[test]
fn an_output_on_one_side_only_is_not_proved() {
    let nl = |p: &str| crate::netlist::parse(&format!("module t(a,y{p});\ninput a; output y{p};\nBUF u(.A(a),.Y(y));\nendmodule\n")).unwrap();
    let r = equal(&nl(",z"), &nl(""), &lib(), &SimHolds::default(), CONFLICTS).unwrap();
    assert_eq!((r.verdict, r.proved, r.only_golden.as_slice()), (Verdict::NotProved, 1, &["z".to_string()][..]), "{r:?}");
}

/// A latch is state that follows its input while open: kept under another name it is the same, open
/// on the other phase or replaced by a register it is not.
#[test]
fn a_latch_is_compared_as_a_latch() {
    let l = "LAT l(.G(clk),.D(a),.Q(y));";
    let r = run("clk,a", l, "wire n,q;\nBUF b(.A(a),.Y(n));\nLAT other(.G(clk),.D(n),.Q(q));\nBUF o(.A(q),.Y(y));");
    assert_eq!((r.verdict, r.latches), (Verdict::Equal, (1, 1)), "{r:?}");
    assert_eq!(run("clk,a", l, "LATN l(.G(clk),.D(a),.Q(y));").verdict, Verdict::NotProved);
    assert_eq!(run("clk,a", l, "DFF l(.CK(clk),.D(a),.Q(y));").verdict, Verdict::NotProved);
}

/// A divided clock: the register behind it is the same only when the divider is.
#[test]
fn a_clock_the_design_makes_is_proved_the_same() {
    let g = |div: &str, by: &str| format!("wire h,n,{by}q;\nINV i(.A(h),.Y(n));\n{div}\nDFR r(.CK(h),.RESET_B(rn),.D(d),.Q(q));\nBUF u(.A(q),.Y(y));");
    let half = "DFR h2(.CK(clk),.RESET_B(rn),.D(n),.Q(h));";
    let r = run("clk,rn,d,en", &g(half, ""), &g("wire m;\nBUF b(.A(n),.Y(m));\nDFR other(.CK(clk),.RESET_B(rn),.D(m),.Q(h));", ""));
    assert_eq!((r.verdict, r.made_clocks), (Verdict::Equal, 1), "{r:?}");
    // the divider stopped by an input: the register loads the same value, at other times
    let r = run("clk,rn,d,en", &g(half, ""), &g("XOR2 x(.A(h),.B(en),.Y(m));\nDFR h2(.CK(clk),.RESET_B(rn),.D(m),.Q(h));", "m,"));
    assert_eq!(r.verdict, Verdict::NotProved, "{r:?}");
}

/// ⛔ Two made clocks that swap places are two clocks: `p` on one, `q` on the other.
#[test]
fn registers_do_not_change_places_between_made_clocks() {
    let g = |a: &str, b: &str| format!("wire ca,cb,p,q;\nAND2 g1(.A(clk),.B(ea),.Y(ca));\nAND2 g2(.A(clk),.B(eb),.Y(cb));\nDFF r1(.CK({a}),.D(d),.Q(p));\nDFF r2(.CK({b}),.D(d),.Q(q));\nXOR2 x(.A(p),.B(sel),.Y(m));\nAND2 o(.A(m),.B(q),.Y(y));");
    assert_eq!(run("clk,ea,eb,d,sel", &g("ca", "cb"), &g("ca", "cb")).verdict, Verdict::Equal);
    let r = run("clk,ea,eb,d,sel", &g("ca", "cb"), &g("cb", "ca"));
    assert_eq!(r.verdict, Verdict::NotProved, "{r:?}");
}

/// A vector of one bit is `y` to one front end and `y[0]` to another.
#[test]
fn a_one_bit_vector_is_its_only_bit() {
    let nl = |s: &str| crate::netlist::parse(s).unwrap();
    let a = nl("module t(a,y);\ninput a; output y;\nBUF u(.A(a),.Y(y));\nendmodule\n");
    let b = nl("module t(a,y);\ninput [0:0] a; output [0:0] y;\nBUF u(.A(a[0]),.Y(y[0]));\nendmodule\n");
    for (g, r) in [(&a, &b), (&b, &a)] {
        let r = equal(g, r, &lib(), &SimHolds::default(), CONFLICTS).unwrap();
        assert_eq!((r.verdict, r.proved), (Verdict::Equal, 1), "{r:?}");
    }
}

/// 🔑 A parity over 48 registers, summed in a chain and in another order as a tree: the solver gives
/// up on it, the decision diagrams prove it. With one input left out it is not equal.
#[test]
fn a_long_sum_grouped_otherwise_is_proved() {
    const N: usize = 48;
    let ins: Vec<String> = (0..N).map(|i| format!("a{i}")).collect();
    let regs: String = (0..N).map(|i| format!("wire q{i};\nDFF r{i}(.CK(clk),.D(a{i}),.Q(q{i}));\n")).collect();
    let sum = |mut l: Vec<String>, chain: bool| {
        let (mut g, mut k) = (String::new(), 0);
        while l.len() > 1 {
            let (a, b) = (l.remove(0), l.remove(0));
            g += &format!("wire x{k};\nXOR2 g{k}(.A({a}),.B({b}),.Y(x{k}));\n");
            if chain { l.insert(0, format!("x{k}")) } else { l.push(format!("x{k}")) }
            k += 1;
        }
        format!("{g}DFF s(.CK(clk),.D({}),.Q(y));", l[0])
    };
    let q = |n: usize| (0..n).map(|i| format!("q{}", i * 29 % N)).collect::<Vec<_>>();
    let ports = format!("clk,{}", ins.join(","));
    let r = run(&ports, &format!("{regs}{}", sum((0..N).map(|i| format!("q{i}")).collect(), true)), &format!("{regs}{}", sum(q(N), false)));
    assert_eq!(r.verdict, Verdict::Equal, "{:?}", r.sat);
    assert!(r.sat.bdd_proved > 0, "the solver did it alone: {:?}", r.sat);
    let r = run(&ports, &format!("{regs}{}", sum((0..N).map(|i| format!("q{i}")).collect(), true)), &format!("{regs}{}", sum(q(N - 1), false)));
    assert_eq!(r.verdict, Verdict::Different, "{r:?}");
}

/// 🔑 A register loaded through a choice between `a` and `a ^ q`, `q` without reset: grouped one way
/// it is defined a cycle earlier than the other way. Two of one name are compared all the same; a
/// wrong one is seen to differ.
#[test]
fn a_register_undefined_for_longer_is_still_compared() {
    // golden: s ? a ^ q : a; revised: a ^ (s & q)
    let g = "wire q,x,n,p,o,r;\nDFF f(.CK(clk),.D(b),.Q(q));\nXOR2 h(.A(a),.B(q),.Y(x));\nAND2 p1(.A(s),.B(x),.Y(p));\nINV i(.A(s),.Y(n));\nAND2 p2(.A(n),.B(a),.Y(o));\nXOR2 m(.A(p),.B(o),.Y(r));\nDFF v(.CK(clk),.D(r),.Q(y));";
    let r = |op: &str| format!("wire q,x,e,r;\nDFF f(.CK(clk),.D(b),.Q(q));\nXOR2 h(.A(a),.B(q),.Y(x));\n{op} k(.A(x),.B(s),.Y(e));\nwire n,o;\nINV i(.A(s),.Y(n));\nAND2 l(.A(a),.B(n),.Y(o));\nwire t,w;\nXOR2 c1(.A(e),.B(q),.Y(t));\nXOR2 c2(.A(t),.B(q),.Y(w));\nOR2 m(.A(w),.B(o),.Y(r));\nDFF v(.CK(clk),.D(r),.Q(y));");
    let e = run("clk,a,b,s", g, &r("AND2"));
    assert_eq!(e.verdict, Verdict::Equal, "{e:?}");
    assert_eq!(run("clk,a,b,s", g, &r("OR2")).verdict, Verdict::Different);
}

/// [`join_namesakes`] on its own: classes parted by where they are undefined come together, with the
/// polarity the values show, and registers whose values contradict stay apart.
#[test]
fn namesakes_join_unless_their_values_contradict() {
    let l = lib();
    let nl = |b: &str| crate::netlist::parse(&format!("module t(clk,a,b,y,z,w);\ninput clk,a,b; output y,z,w;\n{b}\nendmodule\n")).unwrap();
    let g = nl("wire n;\nINV i(.A(a),.Y(n));\nDFF p(.CK(clk),.D(a),.Q(y));\nDFF q(.CK(clk),.D(a),.Q(z));\nDFF s(.CK(clk),.D(a),.Q(w));");
    let r = nl("wire n;\nINV i(.A(a),.Y(n));\nDFF p(.CK(clk),.D(a),.Q(y));\nDFF q(.CK(clk),.D(n),.Q(z));\nDFF s(.CK(clk),.D(b),.Q(w));");
    let (dg, dr) = (Design::any_edge_model(&g, &l), Design::any_edge_model(&r, &l));
    let m = [with_outputs(&dg, Side::Golden).unwrap(), with_outputs(&dr, Side::Revised).unwrap()];
    let nets = [&g, &r].map(|n| register_nets(n, &l));
    let of = |k: usize, i: &str| (k, m[k].regs.iter().position(|x| x.instance == i).unwrap());
    // every register a class of its own, as if told apart by where it is undefined
    let mut classes: Vec<Vec<RegId>> = (0..2).flat_map(|k| (0..m[k].regs.len()).map(move |i| (k, i)).collect::<Vec<_>>()).map(|x| vec![x]).collect();
    let mut inv: Polarity = m.iter().map(|x| vec![false; x.regs.len()]).collect();
    join_namesakes(&[&m[0], &m[1]], &nets, &mut classes, &mut inv, &Stimulus::of(&[&dg, &dr]), &[BTreeSet::new(), BTreeSet::new()]).unwrap();
    let together = |i: &str| classes.iter().any(|c| c.contains(&of(0, i)) && c.contains(&of(1, i)));
    assert_eq!((together("p"), together("q"), together("s")), (true, true, false));
    let turned = |i: &str| inv[0][of(0, i).1] ^ inv[1][of(1, i).1];
    assert_eq!((turned("p"), turned("q")), (false, true));
}

/// 🔑 Two registers of one name become candidates also when each already looks like others of both
/// designs: `p` and `q` load the same in the golden design, and the revised `q` stores the
/// complement; its class is turned as a whole.
#[test]
fn namesakes_among_others_join_their_classes() {
    let l = lib();
    let nl = |b: &str| crate::netlist::parse(&format!("module t(clk,a,y,z,w);\ninput clk,a; output y,z,w;\n{b}\nendmodule\n")).unwrap();
    let g = nl("wire n;\nINV i(.A(a),.Y(n));\nDFF p(.CK(clk),.D(a),.Q(y));\nDFF q(.CK(clk),.D(a),.Q(z));\nDFF s(.CK(clk),.D(n),.Q(w));");
    let r = nl("wire n;\nINV i(.A(a),.Y(n));\nDFF p(.CK(clk),.D(a),.Q(y));\nDFF q(.CK(clk),.D(n),.Q(z));\nDFF s(.CK(clk),.D(n),.Q(w));");
    let (dg, dr) = (Design::any_edge_model(&g, &l), Design::any_edge_model(&r, &l));
    let m = [with_outputs(&dg, Side::Golden).unwrap(), with_outputs(&dr, Side::Revised).unwrap()];
    let nets = [&g, &r].map(|n| register_nets(n, &l));
    let of = |k: usize, i: &str| (k, m[k].regs.iter().position(|x| x.instance == i).unwrap());
    let shared = [vec![of(0, "p"), of(0, "q"), of(1, "p")], vec![of(0, "s"), of(1, "q"), of(1, "s")]];
    let mut classes = shared.to_vec();
    classes.extend((0..2).flat_map(|k| (0..m[k].regs.len()).map(move |i| (k, i))).filter(|r| !shared.concat().contains(r)).map(|r| vec![r]));
    let mut inv: Polarity = m.iter().map(|x| vec![false; x.regs.len()]).collect();
    join_namesakes(&[&m[0], &m[1]], &nets, &mut classes, &mut inv, &Stimulus::of(&[&dg, &dr]), &[BTreeSet::new(), BTreeSet::new()]).unwrap();
    let mut all = shared.concat();
    all.sort_unstable();
    assert!(classes.contains(&all), "{classes:?}");
    let turned = |k: usize, i: &str| inv[k][of(k, i).1];
    assert_eq!([turned(0, "p"), turned(0, "q"), turned(1, "p")], [false; 3]);
    assert_eq!([turned(0, "s"), turned(1, "q"), turned(1, "s")], [true; 3]);
}

/// 🔑 A register without reset that only ever loads 1, behind an enable the simulation never opens,
/// and a second one that loads the first: folded away by synthesis, the outputs are still proved.
/// One that loads an input is no constant, and folding it is not equal.
#[test]
fn registers_that_only_load_a_constant_are_that_constant() {
    let ins: Vec<String> = (0..24).map(|i| format!("i{i}")).collect();
    // the enable: 24 inputs high at once, which 64 random runs do not show
    let mut and = String::new();
    let mut last = "i0".to_string();
    for (k, i) in ins.iter().enumerate().skip(1) {
        and += &format!("wire e{k};\nAND2 g{k}(.A({last}),.B({i}),.Y(e{k}));\n");
        last = format!("e{k}");
    }
    let hold = |r: &str, q: &str, d: &str| format!("wire {q},n{r},a{r},b{r},c{r};\nINV v{r}(.A({last}),.Y(n{r}));\nAND2 x{r}(.A({last}),.B({d}),.Y(a{r}));\nAND2 z{r}(.A(n{r}),.B({q}),.Y(b{r}));\nOR2 o{r}(.A(a{r}),.B(b{r}),.Y(c{r}));\nDFF {r}(.CK(clk),.D(c{r}),.Q({q}));\n");
    let head = format!("clk,d,{}", ins.join(","));
    let golden = |first: &str| format!("{and}{}{}AND2 u(.A(d),.B(q2),.Y(y));", hold("r1", "q1", first), hold("r2", "q2", "q1"));
    let folded = "BUF u(.A(d),.Y(y));";
    let good = run(&head, &golden("1'b1"), folded);
    assert_eq!((good.verdict, good.registers, good.constant), (Verdict::Equal, (2, 0), (2, 0)), "{good:?}");
    assert_eq!(run(&head, folded, &golden("1'b1")).verdict, Verdict::Equal, "in either design");
    assert_eq!(run(&head, &golden("d"), folded).verdict, Verdict::NotProved);
    assert_eq!(run(&head, &golden("1'b0"), folded).verdict, Verdict::NotProved);
}

/// The first of two such registers is loaded in simulation, always with 1, the second never: the
/// second is a constant only because the first is one. Loaded with an input, neither is.
#[test]
fn a_loaded_register_hands_its_constant_on() {
    let ins: Vec<String> = (0..24).map(|i| format!("i{i}")).collect();
    let mut and = String::new();
    let mut last = "i0".to_string();
    for (k, i) in ins.iter().enumerate().skip(1) {
        and += &format!("wire e{k};\nAND2 g{k}(.A({last}),.B({i}),.Y(e{k}));\n");
        last = format!("e{k}");
    }
    let hold = |r: &str, q: &str, d: &str, e: &str| format!("wire {q},n{r},a{r},b{r},c{r};\nINV v{r}(.A({e}),.Y(n{r}));\nAND2 x{r}(.A({e}),.B({d}),.Y(a{r}));\nAND2 z{r}(.A(n{r}),.B({q}),.Y(b{r}));\nOR2 o{r}(.A(a{r}),.B(b{r}),.Y(c{r}));\nDFF {r}(.CK(clk),.D(c{r}),.Q({q}));\n");
    let head = format!("clk,d,{}", ins.join(","));
    let golden = |first: &str| format!("{and}{}{}AND2 u(.A(d),.B(q2),.Y(y));", hold("r1", "q1", first, "i0"), hold("r2", "q2", "q1", &last));
    let folded = "BUF u(.A(d),.Y(y));";
    assert_eq!(run(&head, &golden("1'b1"), folded).verdict, Verdict::Equal);
    assert_eq!(run(&head, folded, &golden("1'b1")).verdict, Verdict::Equal, "in either design");
    assert_ne!(run(&head, &golden("d"), folded).verdict, Verdict::Equal);
    assert_ne!(run(&head, &golden("1'b0"), folded).verdict, Verdict::Equal);
}

/// 🔑 A state register that goes 0, 2, 3, 0 never holds 1, and synthesis drops what would happen there
/// ("bit 0" stands for "state 3"). Register by register the two differ in state 1; equal all the same.
/// With a way into state 1 they are not, and with a state 3 read for a state 2 neither.
#[test]
fn a_state_never_reached_makes_no_difference() {
    // s1' = !(s1 & s0), s0' = s1 & !s0; with a way into 1: s0' also from state 3, when d
    let states = |into_1: bool| {
        let d0 = if into_1 { "OR2 j(.A(h),.B(w),.Y(d0));\nAND2 k(.A(a3),.B(d),.Y(w));\n" } else { "BUF j(.A(h),.Y(d0));\n" };
        format!("wire s0,s1,n0,a3,b,d0,h,w;\nINV i0(.A(s0),.Y(n0));\nAND2 g1(.A(s0),.B(s1),.Y(a3));\nINV i1(.A(a3),.Y(b));\nAND2 g0(.A(s1),.B(n0),.Y(h));\n{d0}DFR \\st[0] (.CK(clk),.RESET_B(rn),.D(d0),.Q(\\st[0] ));\nDFR \\st[1] (.CK(clk),.RESET_B(rn),.D(b),.Q(\\st[1] ));\nBUF q0(.A(\\st[0] ),.Y(s0));\nBUF q1(.A(\\st[1] ),.Y(s1));\n")
    };
    // a count that toggles in state 3, kept in a register so that the states reach it
    let count = |on: &str| format!("wire t,x;\nXOR2 c0(.A(t),.B({on}),.Y(x));\nDFR c(.CK(clk),.RESET_B(rn),.D(x),.Q(t));\nAND2 u(.A(t),.B(d),.Y(y));");
    let full = |into_1: bool| format!("{}wire on;\nAND2 a(.A(s0),.B(s1),.Y(on));\n{}", states(into_1), count("on"));
    let short = |into_1: bool| format!("{}{}", states(into_1), count("s0"));
    let ins = "clk,rn,d";
    let good = run(ins, &short(false), &full(false));
    assert_eq!(good.verdict, Verdict::Equal, "{good:?}");
    assert_eq!(run(ins, &full(false), &short(false)).verdict, Verdict::Equal, "in either design");
    assert_ne!(run(ins, &short(true), &full(true)).verdict, Verdict::Equal, "state 1 is reached");
    assert_ne!(run(ins, &format!("{}{}", states(false), count("s1")), &full(false)).verdict, Verdict::Equal, "state 2 counts too");
}

/// ⛔ That the simulation never shows a code proves nothing: one entered only while 24 inputs are high is
/// dropped by the proof, and the two designs that differ there are not equal. What another bank is
/// proved never to hold is used all the same.
#[test]
fn a_state_reached_once_in_a_blue_moon_counts() {
    let ins: Vec<String> = (0..24).map(|i| format!("i{i}")).collect();
    let mut rare = String::new();
    let mut last = "i0".to_string();
    for (k, i) in ins.iter().enumerate().skip(1) {
        rare += &format!("wire e{k};\nAND2 g{k}(.A({last}),.B({i}),.Y(e{k}));\n");
        last = format!("e{k}");
    }
    // a bank `b` going 0, 2, 3, 0, from 3 to 1 while `to_1` is high, its bit 0 kept upside down when
    // `turned`; `on` in state 3, or when bit 0 is set, and in state 0 while `odd` is high; a count of it
    let bank = |b: &str, to_1: &str, short: bool, turned: bool, odd: &str| {
        let on = if short { format!("BUF {b}n(.A({b}v),.Y({b}o3));\n") } else { format!("AND2 {b}n(.A({b}v),.B(\\{b}[1] ),.Y({b}o3));\n") };
        let bit = if turned {
            format!("INV {b}vi(.A(\\{b}[0] ),.Y({b}v));\nINV {b}di(.A({b}d),.Y({b}dn));\nDFS \\{b}r0 (.CK(clk),.SET_B(rn),.D({b}dn),.Q(\\{b}[0] ));\n")
        } else {
            format!("BUF {b}vi(.A(\\{b}[0] ),.Y({b}v));\nDFR \\{b}r0 (.CK(clk),.RESET_B(rn),.D({b}d),.Q(\\{b}[0] ));\n")
        };
        format!("wire {b}n0,{b}n1,{b}a3,{b}b,{b}h,{b}w,{b}d,{b}dn,{b}v,{b}o3,{b}s0,{b}od,{b}on,{b}t,{b}x;\nINV {b}1(.A({b}v),.Y({b}n0));\nAND2 {b}2(.A({b}v),.B(\\{b}[1] ),.Y({b}a3));\nINV {b}3(.A({b}a3),.Y({b}b));\nAND2 {b}4(.A(\\{b}[1] ),.B({b}n0),.Y({b}h));\nAND2 {b}5(.A({b}a3),.B({to_1}),.Y({b}w));\nOR2 {b}6(.A({b}h),.B({b}w),.Y({b}d));\n{bit}DFR \\{b}r1 (.CK(clk),.RESET_B(rn),.D({b}b),.Q(\\{b}[1] ));\n{on}INV {b}8(.A(\\{b}[1] ),.Y({b}n1));\nAND2 {b}9(.A({b}n0),.B({b}n1),.Y({b}s0));\nAND2 {b}10(.A({b}s0),.B({odd}),.Y({b}od));\nOR2 {b}11(.A({b}o3),.B({b}od),.Y({b}on));\nXOR2 {b}7(.A({b}t),.B({b}on),.Y({b}x));\nDFR {b}c(.CK(clk),.RESET_B(rn),.D({b}x),.Q({b}t));\n")
    };
    let pair = |p: String, q: String| format!("{rare}{p}{q}XOR2 u(.A(pt),.B(qt),.Y(y));");
    let low = "1'b0";
    let plain = |b: &str, to_1: &str, short: bool| bank(b, to_1, short, false, low);
    let golden = pair(plain("p", low, false), plain("q", &last, false));
    let verdict = |revised: &str| run(&format!("clk,rn,{}", ins.join(",")), &golden, revised).verdict;
    assert_eq!(verdict(&pair(plain("p", low, true), plain("q", &last, false))), Verdict::Equal, "p never holds 1");
    assert_ne!(verdict(&pair(plain("p", low, false), plain("q", &last, true))), Verdict::Equal, "q does, rarely");
    assert_eq!(verdict(&pair(bank("p", low, true, true, low), plain("q", &last, false))), Verdict::Equal, "a bit kept upside down");
    assert_ne!(verdict(&pair(bank("p", low, false, true, &last), plain("q", &last, false))), Verdict::Equal, "state 0 is reached, whatever a turned bit says");
}

/// 🔑 Two codes checked and joined at the end, small when one is walked after the other. Registers
/// that come first read a partial sum of each in turn, so in the netlist's order the two alternate. Eight sums over 60 bits each, a bit in the sums its number names; the
/// result is whether either code is wrong.
#[test]
fn two_codes_side_by_side_are_proved() {
    const K: usize = 60;
    let ins: Vec<String> = (0..K).flat_map(|i| [format!("a{i}"), format!("b{i}")]).collect();
    // a bit's place is 1..=255, spread, so every sum has about half of the bits
    let code = |i: usize| (i * 89 + 77) % 255 + 1;
    let netlist = |back: bool, short: bool, mixed: bool| {
        let (mut g, mut last) = (String::new(), HashMap::<(char, usize), String>::new());
        let order: Vec<usize> = if back { (0..K).rev().collect() } else { (0..K).collect() };
        for i in order {
            for l in ['a', 'b'] {
                for s in (0..8).filter(|s| code(i) >> s & 1 == 1 && !(short && (i, *s, l) == (7, code(7).trailing_zeros() as usize, 'b'))) {
                    let next = match last.get(&(l, s)) {
                        None => format!("{l}{i}"),
                        Some(p) => {
                            g += &format!("wire {l}x{s}_{i};\nXOR2 {l}g{s}_{i}(.A({p}),.B({l}{i}),.Y({l}x{s}_{i}));\n");
                            format!("{l}x{s}_{i}")
                        }
                    };
                    last.insert((l, s), next);
                }
            }
        }
        // joined sum by sum, one of each code in turn: a walk through it meets both codes at once
        for l in ['a', 'b'] {
            if mixed {
                let sums = (0..8).flat_map(|s| ['a', 'b'].map(|l| last[&(l, s)].clone())).skip(if l == 'a' { 0 } else { 8 }).take(8);
                g += &sums.enumerate().fold((String::new(), String::new()), |(g, p), (k, x)| if k == 0 { (g, x) } else { (g + &format!("wire {l}o{k};\nOR2 {l}h{k}(.A({p}),.B({x}),.Y({l}o{k}));\n"), format!("{l}o{k}")) }).0;
                continue;
            }
            let mut p = last[&(l, 0)].clone();
            for s in 1..8 {
                g += &format!("wire {l}o{s};\nOR2 {l}h{s}(.A({p}),.B({}),.Y({l}o{s}));\n", last[&(l, s)]);
                p = format!("{l}o{s}");
            }
        }
        if !back {
            let both = (0..K).filter_map(|i| {
                let s = (0..8).find(|s| code(i) >> s & 1 == 1 && g.contains(&format!("wire ax{s}_{i};")))?;
                Some(format!("wire m{i},w{i};\nXOR2 n{i}(.A(ax{s}_{i}),.B(bx{s}_{i}),.Y(m{i}));\nDFF e{i}(.CK(clk),.D(m{i}),.Q(w{i}));\n"))
            });
            g = both.collect::<String>() + &g;
        }
        format!("{g}wire bad;\nOR2 j(.A(ao7),.B(bo7),.Y(bad));\nDFF r(.CK(clk),.D(bad),.Q(y));")
    };
    let ports = format!("clk,{}", ins.join(","));
    for mixed in [false, true] {
        let (g, r) = (netlist(false, false, mixed), netlist(true, false, mixed));
        assert_eq!(by_diagrams(&ports, &g, &r), Some(true), "mixed: {mixed}");
        let r = run(&ports, &g, &r);
        assert_eq!(r.verdict, Verdict::Equal, "mixed: {mixed}, {:?}", r.sat);
    }
    let r = run(&ports, &netlist(false, false, false), &netlist(true, true, false));
    assert_ne!(r.verdict, Verdict::Equal, "{r:?}");
}

/// 🔑 A scheduler's shape: requests that each compare their row with the open row of their bank, a count of
/// those that match, and a register that reads every match and the count. One netlist picks the
/// row and compares, the other compares with every row and picks; the adders differ too. As one question it is
/// over the solver's limit and over the decision diagrams' (every open row is read by every request); net by net it is not.
/// With one comparison short of a bit it is not equal.
#[test]
fn equal_nets_inside_are_proved_first() {
    const N: usize = 20;
    const W: usize = 8;
    let mut ins: Vec<String> = (0..4).flat_map(|b| (0..W).map(move |k| format!("o{b}_{k}"))).collect();
    ins.extend((0..N).flat_map(|i| (0..W).map(move |k| format!("w{i}_{k}")).chain([format!("s{i}"), format!("t{i}")])));
    let netlist = |other: bool, short: bool| {
        let (mut g, mut k) = (String::new(), 0);
        let mut cell = |kind: &str, pins: &[(&str, &str)]| {
            k += 1;
            let pins: String = pins.iter().map(|(p, n)| format!(".{p}({n}),")).collect();
            g += &format!("wire n{k};\n{kind} u{k}({pins}.Y(n{k}));\n");
            format!("n{k}")
        };
        let mut two = |kind: &str, a: &str, b: &str| cell(kind, &[("A", a), ("B", b)]);
        let mut hits = Vec::new();
        for i in 0..N {
            let bits = if short && i == 7 { W - 1 } else { W };
            let (s, t) = (format!("s{i}"), format!("t{i}"));
            // `s ? b : a` out of gates
            let pick = |two: &mut dyn FnMut(&str, &str, &str) -> String, s: &str, b: &str, a: &str| {
                let d = two("XOR2", a, b);
                let d = two("AND2", s, &d);
                two("XOR2", a, &d)
            };
            let differs = |two: &mut dyn FnMut(&str, &str, &str) -> String, row: &dyn Fn(usize) -> String| {
                (0..bits).map(|k| (row(k), format!("w{i}_{k}"))).fold(String::new(), |p, (r, w)| {
                    let d = two("XOR2", &r, &w);
                    if p.is_empty() { d } else { two("OR2", &p, &d) }
                })
            };
            hits.push(if other {
                let d: Vec<String> = (0..4).map(|b| differs(&mut two, &|k| format!("o{b}_{k}"))).collect();
                let (x, y) = (pick(&mut two, &s, &d[1], &d[0]), pick(&mut two, &s, &d[3], &d[2]));
                pick(&mut two, &t, &y, &x)
            } else {
                let row: Vec<String> = (0..W)
                    .map(|k| {
                        let (x, y) = (pick(&mut two, &s, &format!("o1_{k}"), &format!("o0_{k}")), pick(&mut two, &s, &format!("o3_{k}"), &format!("o2_{k}")));
                        pick(&mut two, &t, &y, &x)
                    })
                    .collect();
                differs(&mut two, &|k| row[k].clone())
            });
        }
        // the count, one request after the other
        let mut n: Vec<String> = vec![hits[0].clone()];
        for h in &hits[1..] {
            let mut c = h.clone();
            for b in n.iter_mut() {
                let (sum, both) = (two("XOR2", b, &c), two("AND2", b, &c));
                // the carry of a half adder, said otherwise: one of them, and not the sum
                c = if other {
                    let any = two("OR2", b, &c);
                    two("XOR2", &any, &sum)
                } else {
                    both
                };
                *b = sum;
            }
            if n.len() < 5 {
                n.push(c);
            }
        }
        let many = two("AND2", &n[4], &n[1]);
        let all = hits.iter().enumerate().fold(String::new(), |p, (i, h)| {
            // every other one, so that no two requests are alike
            let d = if i % 2 == 0 { two("XOR2", h, &many) } else { two("AND2", h, &many) };
            if p.is_empty() { d } else { two("XOR2", &p, &d) }
        });
        format!("{g}DFF r(.CK(clk),.D({all}),.Q(y));")
    };
    let ports = format!("clk,{}", ins.join(","));
    assert_eq!(by_diagrams(&ports, &netlist(false, false), &netlist(true, false)), None);
    let r = run(&ports, &netlist(false, false), &netlist(true, false));
    assert_eq!((r.verdict, r.sat.swept > 0), (Verdict::Equal, true), "{:?}", r.sat);
    let r = run(&ports, &netlist(false, false), &netlist(true, true));
    assert_ne!(r.verdict, Verdict::Equal, "{:?}", r.sat);
}

/// Gates of a test netlist, each with a net of its own.
#[derive(Default)]
struct Gates(String, usize);

impl Gates {
    fn two(&mut self, op: &str, a: &str, b: &str) -> String {
        self.1 += 1;
        let k = self.1;
        self.0 += &format!("wire n{k};\n{op} g{k}(.A({a}),.B({b}),.Y(n{k}));\n");
        format!("n{k}")
    }

    /// Rows of `x` added up one by one, each with a carry that ripples; for each bit the two nets
    /// whose XOR it is, where it is made by one.
    fn product(&mut self, x: &[String], y: &[String]) -> Vec<(String, Option<(String, String)>)> {
        let mut sum: Vec<(String, Option<(String, String)>)> = y.iter().map(|y| (self.two("AND2", &x[0], y), None)).collect();
        for (i, x) in x.iter().enumerate().skip(1) {
            let mut carry: Option<String> = None;
            for (j, y) in y.iter().enumerate() {
                let mut acc = (self.two("AND2", x, y), None);
                let mut out: Option<String> = None;
                for t in [sum.get(i + j).map(|s| s.0.clone()), carry.take()].into_iter().flatten() {
                    let both = self.two("AND2", &acc.0, &t);
                    acc = (self.two("XOR2", &acc.0, &t), Some((acc.0, t)));
                    out = Some(match out {
                        Some(o) => self.two("OR2", &o, &both),
                        None => both,
                    });
                }
                if i + j < sum.len() {
                    sum[i + j] = acc;
                } else {
                    sum.push(acc);
                }
                carry = out;
            }
            sum.extend(carry.map(|c| (c, None)));
        }
        sum
    }
}

const W: usize = 10;

fn factor(f: &str) -> Vec<String> {
    (0..W).map(|k| format!("{f}{k}")).collect()
}

/// 🔑 Three products that share their factors, each with its factors exchanged in the other design, and
/// one bit of each joined behind them: neither the solver nor the diagrams of the whole register prove
/// it; the nets around the products, with every value of the factors tried, do. With one product
/// bit exchanged it is not equal.
#[test]
fn products_in_front_of_other_logic_are_proved_one_by_one() {
    let ins = ["a", "b", "c"].iter().flat_map(|f| factor(f)).collect::<Vec<_>>().join(",");
    let netlist = |swapped: bool, bit: usize| {
        let mut g = Gates::default();
        let (a, b, mut c) = (factor("a"), factor("b"), factor("c"));
        c.reverse();
        let bits: Vec<String> = [(&a, &b, W), (&b, &c, W), (&c, &a, bit)].iter().map(|(x, y, n)| if swapped { g.product(y, x)[*n].0.clone() } else { g.product(x, y)[*n].0.clone() }).collect();
        let first = g.two("XOR2", &bits[0], &bits[1]);
        let all = g.two("XOR2", &first, &bits[2]);
        format!("{}DFF r(.CK(clk),.D({all}),.Q(y));", g.0)
    };
    let ports = format!("clk,{ins}");
    assert_eq!(by_diagrams(&ports, &netlist(false, W), &netlist(true, W)), None);
    let r = run(&ports, &netlist(false, W), &netlist(true, W));
    assert_eq!((r.verdict, r.sat.swept > 0), (Verdict::Equal, true), "{:?}", r.sat);
    let r = run(&ports, &netlist(false, W), &netlist(true, W + 1));
    assert_ne!(r.verdict, Verdict::Equal, "{:?}", r.sat);
}

/// 🔑 A product bit that is a net in one design only: the other has folded its last XOR into the logic
/// behind it, so no two nets are equal, and only what the two folded nets never are together with
/// the bit proves it. With the next bit folded in it is not equal.
#[test]
fn a_product_bit_folded_into_the_logic_behind_it_is_proved() {
    let wide: Vec<String> = (0..30).map(|k| format!("w{k}")).collect();
    let netlist = |folded: Option<usize>| {
        let mut g = Gates::default();
        let (a, b) = (factor("a"), factor("b"));
        let mut c = factor("c");
        c.reverse();
        // the same in both, and with the bit too large for a diagram
        let mut other = wide[1..].iter().fold(wide[0].clone(), |s, w| g.two("XOR2", &s, w));
        for (x, y) in [(&b, &c), (&c, &a)] {
            let bit = g.product(x, y)[W].0.clone();
            other = g.two("XOR2", &other, &bit);
        }
        let next = match folded {
            None => {
                let bit = g.product(&a, &b)[W].0.clone();
                g.two("OR2", &bit, &other)
            }
            // (x | y | other) & (!(x & y) | other)
            Some(bit) => {
                let (x, y) = g.product(&b, &a)[bit].1.clone().unwrap();
                let (or, both) = (g.two("OR2", &x, &y), g.two("AND2", &x, &y));
                g.0 += &format!("wire not;\nINV gn(.A({both}),.Y(not));\n");
                let not = "not".to_string();
                let (p, q) = (g.two("OR2", &or, &other), g.two("OR2", &not, &other));
                g.two("AND2", &p, &q)
            }
        };
        format!("{}DFF r(.CK(clk),.D({next}),.Q(y));", g.0)
    };
    let ports = format!("clk,{},{},{},{}", factor("a").join(","), factor("b").join(","), factor("c").join(","), wide.join(","));
    let r = run(&ports, &netlist(None), &netlist(Some(W)));
    assert_eq!((r.verdict, r.sat.swept > 0), (Verdict::Equal, true), "{:?}", r.sat);
    let r = run(&ports, &netlist(None), &netlist(Some(W + 1)));
    assert_ne!(r.verdict, Verdict::Equal, "{:?}", r.sat);
}

/// 🔑 Clock gates a synthesizer put in: the register loads on a write to one address, which random
/// inputs never hit, so its clock never runs in simulation. Against the register that holds through
/// its own multiplexer, alone (one design has gates), and beside a register both designs gate the
/// same way (both have gates, and the attempt with them driven at random has to be given up). An
/// enable that leaves out one address bit is never equal.
#[test]
fn a_clock_gated_by_synthesis_is_equal_to_the_hold_it_replaces() {
    const N: usize = 24;
    let address: Vec<String> = (0..N).map(|k| format!("a{k}")).collect();
    let enable = |bits: usize| {
        let mut s = "wire e0,q,g,gb,p,x;\nBUF b0(.A(a0),.Y(e0));\n".to_string();
        for k in 1..bits {
            s += &format!("wire e{k};\nAND2 b{k}(.A(e{}),.B(a{k}),.Y(e{k}));\n", k - 1);
        }
        s
    };
    let both = "ICG cb(.CK(clk),.E(e20),.SE(1'b0),.GCK(gb));\nDFR rb(.CK(gb),.RESET_B(rn),.D(d),.Q(p));\nXOR2 o(.A(q),.B(p),.Y(y));";
    let hold = |last: &str| format!("{}MUX2 m(.A0(q),.A1(d),.S(e{}),.Y(x));\nDFR r(.CK(clk),.RESET_B(rn),.D(x),.Q(q));\n{last}", enable(N), N - 1);
    let gate = |bits: usize, last: &str| format!("{}ICG c(.CK(clk),.E(e{}),.SE(1'b0),.GCK(g));\nDFR r(.CK(g),.RESET_B(rn),.D(d),.Q(q));\n{last}", enable(bits), bits - 1);
    let ports = format!("clk,rn,d,{}", address.join(","));
    for last in ["BUF o(.A(q),.Y(y));", both] {
        let r = run(&ports, &hold(last), &gate(N, last));
        assert_eq!(r.verdict, Verdict::Equal, "{r:?}");
        let r = run(&ports, &hold(last), &gate(N - 1, last));
        assert_ne!(r.verdict, Verdict::Equal, "{r:?}");
    }
}

/// The same on a clock the design makes itself, a divider, and on an inverted one: the enable is read
/// at the edge that opens the gate. A gate that is left out, or on the other edge, is not equal.
#[test]
fn a_gate_on_a_made_or_inverted_clock_is_looked_through() {
    let divided = "wire t,nt;\nINV i(.A(t),.Y(nt));\nDFR dv(.CK(clk),.RESET_B(rn),.D(nt),.Q(t));\n";
    let inverted = "wire t;\nINV i(.A(clk),.Y(t));\n";
    let hold = "wire q,x;\nMUX2 m(.A0(q),.A1(d),.S(en),.Y(x));\nDFR r(.CK(t),.RESET_B(rn),.D(x),.Q(q));\nBUF o(.A(q),.Y(y));";
    let gate = |ck: &str| format!("wire q,g;\nICG c(.CK({ck}),.E(en),.SE(1'b0),.GCK(g));\nDFR r(.CK(g),.RESET_B(rn),.D(d),.Q(q));\nBUF o(.A(q),.Y(y));");
    for clock in [divided, inverted] {
        let r = run("clk,rn,d,en", &format!("{clock}{hold}"), &format!("{clock}{}", gate("t")));
        assert_eq!(r.verdict, Verdict::Equal, "{r:?}");
        let r = run("clk,rn,d,en", &format!("{clock}{hold}"), &format!("{clock}{}", gate("clk")));
        assert_ne!(r.verdict, Verdict::Equal, "{r:?}");
        let free = "wire q;\nDFR r(.CK(t),.RESET_B(rn),.D(d),.Q(q));\nBUF o(.A(q),.Y(y));";
        assert_ne!(run("clk,rn,d,en", &format!("{clock}{hold}"), &format!("{clock}{free}")).verdict, Verdict::Equal);
    }
}
