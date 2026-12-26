use super::*;

fn lib() -> Lib {
    Lib::load(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/seq.lib")).expect("seq.lib")
}

/// `module t(ports) body`, `ins` its inputs and `y` its output.
fn run(ins: &str, golden: &str, revised: &str) -> EqualReport {
    let nl = |b: &str| crate::netlist::parse(&format!("module t({ins},y);\ninput {ins}; output y;\n{b}\nendmodule\n")).unwrap();
    equal(&nl(golden), &nl(revised), &lib(), &SimHolds::default(), CONFLICTS).unwrap()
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

/// ⛔ Nothing is equal by a free net: an undriven net of one name in both designs, or a latch.
#[test]
fn an_undriven_net_or_a_latch_is_never_equal() {
    let r = run("clk,a", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));");
    assert_eq!((r.verdict, r.undriven.len()), (Verdict::NotProved, 2), "{r:?}");
    // and none is seen to differ by one: the simulation's value for it is made up
    let r = run("clk,a", "wire f;\nAND2 g(.A(a),.B(f),.Y(y));", "wire f;\nOR2 g(.A(a),.B(f),.Y(y));");
    assert_eq!((r.verdict, &r.unproved["y"]), (Verdict::NotProved, &None), "{r:?}");
    let l = "LAT l(.G(clk),.D(a),.Q(y));";
    let r = run("clk,a", l, l);
    assert_eq!((r.verdict, r.cut.len()), (Verdict::NotProved, 2), "{r:?}");
}

/// An output one design lacks is no proof, however equal the rest.
#[test]
fn an_output_on_one_side_only_is_not_proved() {
    let nl = |p: &str| crate::netlist::parse(&format!("module t(a,y{p});\ninput a; output y{p};\nBUF u(.A(a),.Y(y));\nendmodule\n")).unwrap();
    let r = equal(&nl(",z"), &nl(""), &lib(), &SimHolds::default(), CONFLICTS).unwrap();
    assert_eq!((r.verdict, r.proved, r.only_golden.as_slice()), (Verdict::NotProved, 1, &["z".to_string()][..]), "{r:?}");
}
