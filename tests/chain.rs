//! `chain`: each step of a flow proved equivalent to the step before it. A buffer inserted (as a repair step does) keeps
//! the chain equivalent; a gate whose function changed in a later step makes the chain fail at that pair, and only there.

use std::process::Command;

/// Synthesis output.
const S0: &str = "module t(a, b, c, y);\ninput a, b, c; output y;\nwire n;\nAND2X u1(.A(a), .B(b), .Y(n));\nOR2X u2(.A(n), .B(c), .Y(y));\nendmodule\n";
/// A buffer inserted on the internal net, as repair_design does: the same function.
const S1: &str = "module t(a, b, c, y);\ninput a, b, c; output y;\nwire n, nb;\nAND2X u1(.A(a), .B(b), .Y(n));\nBUFX b1(.A(n), .Y(nb));\nOR2X u2(.A(nb), .B(c), .Y(y));\nendmodule\n";
/// A later step that broke the logic: the AND became an OR.
const S2: &str = "module t(a, b, c, y);\ninput a, b, c; output y;\nwire n, nb;\nOR2X u1(.A(a), .B(b), .Y(n));\nBUFX b1(.A(n), .Y(nb));\nOR2X u2(.A(nb), .B(c), .Y(y));\nendmodule\n";

/// Exit code, the report (stdout) and the events (stderr).
fn chain(dir: &std::path::Path, steps: &[&str], json: bool) -> (i32, String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_vyges-lec"));
    c.arg("chain");
    for s in steps {
        c.arg("--step").arg(dir.join(s));
    }
    c.arg("--lib").arg("tests/data/func.lib").arg("--engine").arg("bdd").arg("--fail-on-diff");
    if json {
        c.arg("--json");
    }
    let o = c.output().expect("run vyges-lec");
    (o.status.code().unwrap_or(-1), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
}

#[test]
fn a_chain_is_equivalent_until_a_step_changes_the_logic() {
    let dir = std::env::temp_dir().join(format!("vyges-lec-chain-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (n, v) in [("s0.v", S0), ("s1.v", S1), ("s2.v", S2)] {
        std::fs::write(dir.join(n), v).unwrap();
    }
    let (rc, out, _) = chain(&dir, &["s0.v", "s1.v"], false);
    assert_eq!(rc, 0, "{out}");
    assert!(out.contains("vyges-lec chain — EQUIVALENT"), "{out}");
    // the broken step fails the chain, and the report names that pair as the one that differs
    let (rc, out, _) = chain(&dir, &["s0.v", "s1.v", "s2.v"], false);
    assert_eq!(rc, 3, "{out}");
    let lines: Vec<&str> = out.lines().filter(|l| l.contains(" -> ")).collect();
    assert_eq!(lines.len(), 2, "{out}");
    assert!(lines[0].contains("s1.v: EQUIVALENT"), "{out}");
    assert!(lines[1].contains("s2.v: NOT EQUIVALENT"), "{out}");
    let (rc, out, _) = chain(&dir, &["s0.v", "s1.v", "s2.v"], true);
    assert_eq!(rc, 3);
    let j: serde_json::Value = serde_json::from_str(&out).expect(&out);
    assert_eq!(j["equivalent"], false);
    assert_eq!(j["pairs"][0]["result"]["equivalent"], true);
    assert_eq!(j["pairs"][1]["result"]["equivalent"], false);
}

#[test]
fn a_chain_of_one_step_is_refused() {
    let o = Command::new(env!("CARGO_BIN_EXE_vyges-lec"))
        .args(["chain", "--step", "x.v", "--lib", "tests/data/func.lib"])
        .output()
        .expect("run vyges-lec");
    assert_eq!(o.status.code(), Some(2));
}
