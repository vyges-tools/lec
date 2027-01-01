//! vyges-lec CLI.
//!
//!   vyges-lec check GOLDEN.v REVISED.v --lib L.lib [--engine bdd|abc|both] [-o OUT] [--json] [--fail-on-diff]
//!   vyges-lec sec   GOLDEN.v REVISED.v --lib L.lib [-o OUT] [--json] [--fail-on-diff]
//!   vyges-lec map   GOLDEN.v REVISED.v --lib L.lib [--golden-names instance|net] [--revised-names instance|net] [--ranges RANGES.json] [--hold NET=0|1]... [--reset NET=0|1]... [--refine sat|bdd|both] [--write-map MAP.json] [-o OUT] [--json] [--fail-on-diff]
//!   vyges-lec prove DESIGN.v --lib L.lib --never NET [--never NET ...] [--bound N] [-o OUT] [--json] [--fail-on-diff]
//!
//! Proves combinational equivalence of two gate-level netlists. Exit codes:
//! 0 equivalent · 1 runtime error (including the two engines disagreeing) · 2 usage ·
//! 3 NOT equivalent (only with --fail-on-diff) · 4 undecided (only with --fail-on-diff).

use std::process::exit;

use vyges_lec::lec::{self, direct_inouts, LecReport};
use vyges_lec::{liberty::Lib, netlist};

/// A diagnostic as a structured event (`LEC-ERROR`, or `LEC-WARNING` for a warning; `vyges-events/1.0`)
/// instead of a bare stderr line; text after a blank line (the usage) stays plain help.
fn diag_line(msg: String) {
    let (head, help) = match msg.split_once("\n\n") {
        Some((h, rest)) => (h.to_string(), Some(rest.to_string())),
        None => (msg, None),
    };
    let warn = head.starts_with("warning: ");
    let text = head.strip_prefix("error: ").or_else(|| head.strip_prefix("warning: ")).unwrap_or(&head).to_string();
    let (severity, code) = if warn { (vyges_events::Severity::Warn, "LEC-WARNING") } else { (vyges_events::Severity::Error, "LEC-ERROR") };
    vyges_events::emit(&vyges_events::Event::new("vyges-lec", severity, text).with_code(code));
    if let Some(h) = help {
        eprintln!("{h}");
    }
}

macro_rules! diag {
    ($($t:tt)*) => { diag_line(format!($($t)*)) };
}


const USAGE: &str = "\
vyges physical lec — logic equivalence (combinational, sequential) and property checking

usage:
  vyges physical lec check GOLDEN.v REVISED.v --lib L.lib [--engine E] [-o OUT] [--json] [--fail-on-diff]
  vyges physical lec sec   GOLDEN.v REVISED.v --lib L.lib [-o OUT] [--json] [--fail-on-diff]
  vyges physical lec map   GOLDEN.v REVISED.v --lib L.lib [--golden-names N] [--revised-names N]
                          [--ranges RANGES.json] [--hold NET=0|1]... [--reset NET=0|1]...
                          [--refine sat|bdd|both]
                          [--write-map MAP.json] [-o OUT] [--json] [--fail-on-diff]
  vyges physical lec equal GOLDEN.v REVISED.v --lib L.lib [--ranges RANGES.json]
                          [--hold NET=0|1]... [--reset NET=0|1]... [--conflicts N] [--progress]
                          [-o OUT] [--json] [--fail-on-diff]
  vyges physical lec prove DESIGN.v --lib L.lib --never NET [--never NET ...] [--bound N]
                          [-o OUT] [--json] [--fail-on-diff]
  vyges physical lec chain --step A --step B [--step C ...] --lib L.lib [--engine E]
                          [--keep-netlists DIR] [-o OUT] [--json] [--fail-on-diff]

commands:
  check            combinational: registers cut and matched by instance name
  sec              sequential: registers kept as state, primary outputs compared on every
                   input sequence from the all-zero register state (one clock; needs --features abc)
  map              register map: each golden register paired with the revised register
                   proved to hold the same state (register correspondence from the all-zero
                   state, one clock); --write-map writes the pairs as a JSON rename map
  chain            every step of a flow proved equivalent to the step before it, as `check`
                   proves a pair: --step in flow order, each a gate-level netlist (.v) or a
                   design database (.odb, written out with the sibling vyges-opendb
                   write-verilog). One line per pair; the chain is equivalent when every pair is.
                   An ECO, resize, buffer or clock-tree step keeps register instance names, so
                   the combinational check applies; a step that renames registers needs `map`.
  equal            the outputs of two netlists proved the same from reset on, whatever became of
                   the registers: renamed, merged, folded away when constant, stored inverted.
                   Several clocks, both edges, clocks the design makes itself, latches. EQUAL, DIFFERENT
                   (seen in simulation, with the cycle) or NOT PROVED (needs the `sat` feature)
  prove            property: each --never NET stays 0 on every input sequence from the all-zero
                   register state; --bound N checks cycles 0..N only (needs --features abc)

flags:
  --lib FILE       Liberty (pin directions + comb/seq split) — required
  --engine E       abc: SAT-based (ABC), scales to real netlists, names the first differing
                        endpoint (the default in a build with --features abc, as released)
                   bdd: exact BDDs, lists every differing endpoint (the default without it)
                   both: run both and fail if they disagree; reports the bdd result
  --golden-names N, --revised-names N
                   map: a register by its `instance` (default) or by the `net` on its
                   stored-value output (an RTL elaboration that keeps names on nets only)
  --ranges FILE    map: each vector's declared range (`vyges physical syn sv-ranges`). The
                   REVISED netlist's port bits are renumbered from their declared numbering
                   (`a[8]` of [11:8], as plain Yosys keeps it) to the elaborated one (`a[0]`, as
                   syn and the reference's synthesize number it), so inputs pair by name. Each
                   renumbered bit is listed; a bit outside its range, or whose new name another
                   net has, is listed and left as written
  --hold NET=V     map, repeatable: hold primary input NET at V (0 or 1) in BOTH designs during
                   the candidate simulation only; the proof keeps NET free. Listed in the report
  --reset NET=V    map, repeatable: treat primary input NET as an asynchronous reset whose
                   INACTIVE value is V: active for the first cycles of the candidate simulation,
                   then V; the proof keeps NET free. Listed in the report
  --refine E       map: how the register classes are proved. sat (default): one incremental
                   SAT solver per round, a pair over its conflict limit left undecided; bdd: BDD
                   keys per class; both: sat, then every class re-checked by BDD keys, a class
                   they split being an error
  --conflicts N    equal: the solver's effort for one obligation (default 1000); more for wide
                   comparators and multipliers it gave up on
  --progress       equal: tell on stderr how far the proof is, and each register class that took
                   five seconds or more
  --step FILE      chain, repeatable: one step of the flow, in order (.v or .odb); at least two
  --keep-netlists DIR
                   chain: where the netlists written from .odb steps go (default: a fresh
                   directory under the system temporary directory, removed after the run)
  --write-map FILE map: write the proved pairs as {\"golden name\": \"revised name\"}
  -o FILE          write the report to FILE (default: stdout)
  --json           machine-readable JSON instead of text
  --fail-on-diff   exit 3 if the designs are not equivalent (prove: a net can be 1;
                   map: a register of either design is not in a one-to-one pair),
                   equal: 3 seen to differ, 4 not proved;
                   4 if undecided (CI gate); without it a verdict exits 0
  --describe       print a machine-readable JSON description of every command
  -h, --help · -V, --version
";

/// Every command `main` dispatches; the descriptor describes each one (a test holds them together).
const COMMANDS: [&str; 6] = ["check", "sec", "map", "equal", "prove", "chain"];

/// The thread block's place in [`DESCRIBE`], filled from loom so every engine words it the same.
const THREADS_TOKEN: &str = "\"@THREADS@\"";

fn describe() -> String {
    DESCRIBE.replace(THREADS_TOKEN, vyges_loom::threads::DESCRIBE_SINGLE_THREADED)
}

/// The machine-readable contract `vyges mcp` and the docs generator read. The top-level
/// `invocation` and `assertion` are `check`'s, the command a caller gets by default; `commands`
/// describes all three. `vyges mcp` runs the top-level invocation, so `inputs` requires
/// `check`'s arguments.
///
/// ⚠️ A descriptor rots toward whatever was true when it was written: this one described `check`
/// alone, as "combinational", for as long as `sec` and `prove` had shipped.
const DESCRIBE: &str = r#"{
  "schema": "vyges-tool-descriptor/1.1",
  "name": "lec",
  "summary": "formal checks on gate-level netlists: combinational and sequential equivalence, and property checking, with counter-examples",
  "maturity": "structured",
  "provenance_limitations": [
    "input_hash covers the argument vector, not the content of the netlists or the Liberty it names.",
    "Liberty `include` files are not enumerated.",
    "check is COMBINATIONAL: registers are cut (an output a free input, a data pin an endpoint) and matched by instance name, so two designs that differ only in register naming or retiming are reported as differing.",
    "check's default engine is ABC's SAT-based prover in the released build (built with the ABC engine), which names the FIRST differing endpoint; --engine bdd lists every differing endpoint but its BDDs can grow past what a real core allows; --engine both runs the two and is an error if they disagree. A build without the ABC engine has only bdd, and sec and prove exit 2.",
    "sec and prove share one sequential model: registers are their Liberty ff groups, all starting at 0, on ONE rising-edge clock traced back through buffers to a primary input. Asynchronous clear and preset are modelled synchronously. Latches, register banks, inverted or gated clocks and a second clock are refused with an error rather than approximated.",
    "Every counter-example sec or prove reports is replayed on the model before it is reported; one that does not replay is an error, never a verdict.",
    "Any command can be UNDECIDED when ABC gives up within its limits; it is reported as undecided (exit 4 with --fail-on-diff), never as a pass.",
    "prove --bound N checks cycles 0 to N only: no failure there is `holds_within`, which is not a proof.",
    "prove --json lists each net under `properties` with its `result` (holds, holds_within, fails, undecided, not_reached: the engine stopped at another net's failure), the engine that `decided_by` it (bdd-prepass, the one-cycle BDD before ABC; pdr; bmc; null when nothing decided it) and its `depth` with `depth_unit`: `cycle` (where it fails, or the last cycle a bounded run covered) or `pdr_frame` (the frame of pdr's inductive invariant); null where the engine has none."
  ],
  "invocation": {
    "args_template": ["check", "{golden}", "{revised}", "--lib", "{lib}"],
    "optional": [ { "arg": "out", "flag": "-o" }, { "arg": "engine", "flag": "--engine" } ],
    "emits_json": true
  },
  "inputs": {
    "type": "object",
    "required": ["golden", "revised", "lib"],
    "properties": {
      "golden": { "type": "string", "description": "path to the golden (reference) gate-level netlist" },
      "revised": { "type": "string", "description": "path to the revised gate-level netlist to compare" },
      "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
      "out": { "type": "string", "description": "write the report to FILE instead of stdout" },
      "engine": { "type": "string", "enum": ["abc", "bdd", "both"], "description": "the engine (abc by default in a build with it, bdd otherwise)" }
    }
  },
  "consumes": ["netlist", "liberty"],
  "artifacts": [ { "role": "equivalence_report", "field": "report_path" } ],
  "threads": "@THREADS@",
  "assertion": { "id": "logic-equivalent", "field": "equivalent", "pass_when": { "is_true": true } },
  "tools": [
    {
      "name": "lec.sec",
      "summary": "sequential equivalence: registers kept as state, primary outputs compared on every input sequence from the all-zero register state",
      "invocation": { "args_template": ["sec", "{golden}", "{revised}", "--lib", "{lib}"], "optional": [{ "arg": "out", "flag": "-o" }], "emits_json": true },
      "inputs": {
        "type": "object",
        "required": ["golden", "revised", "lib"],
        "properties": {
          "golden": { "type": "string", "description": "path to the golden (reference) gate-level netlist" },
          "revised": { "type": "string", "description": "path to the revised gate-level netlist to compare" },
          "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
          "out": { "type": "string", "description": "write the report to FILE instead of stdout" }
        }
      },
      "assertion": { "id": "sequentially-equivalent", "field": "equivalent", "pass_when": { "is_true": true } }
    },
    {
      "name": "lec.map",
      "summary": "register map: each golden register paired with the revised register proved to hold the same state, written as a JSON rename map",
      "invocation": {
        "args_template": ["map", "{golden}", "{revised}", "--lib", "{lib}"],
        "optional": [{ "arg": "golden_names", "flag": "--golden-names" }, { "arg": "revised_names", "flag": "--revised-names" }, { "arg": "ranges", "flag": "--ranges" }, { "arg": "hold", "flag": "--hold" }, { "arg": "reset", "flag": "--reset" }, { "arg": "refine", "flag": "--refine" }, { "arg": "write_map", "flag": "--write-map" }, { "arg": "out", "flag": "-o" }],
        "emits_json": true
      },
      "inputs": {
        "type": "object",
        "required": ["golden", "revised", "lib"],
        "properties": {
          "golden": { "type": "string", "description": "path to the golden gate-level netlist (the names the map is keyed by)" },
          "revised": { "type": "string", "description": "path to the revised gate-level netlist" },
          "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
          "golden_names": { "type": "string", "enum": ["instance", "net"], "description": "name a golden register by its instance (default) or by the net on its stored-value output" },
          "revised_names": { "type": "string", "enum": ["instance", "net"], "description": "name a revised register by its instance (default) or by the net on its stored-value output" },
          "ranges": { "type": "string", "description": "declared vector ranges (syn sv-ranges): the revised netlist's port bits are renumbered from their declared numbering to the elaborated one before inputs are paired by name" },
          "hold": { "type": "string", "description": "NET=0|1: hold a primary input constant in both designs during the candidate simulation only (the proof keeps it free); repeatable" },
          "reset": { "type": "string", "description": "NET=0|1: treat a primary input as an asynchronous reset with this inactive value, active first, during the candidate simulation only; repeatable" },
          "refine": { "type": "string", "enum": ["sat", "bdd", "both"], "description": "how the register classes are proved: sat (default; incremental SAT, a pair over its conflict limit left undecided), bdd (BDD keys), or both (sat, re-checked by BDD keys; a class they split is an error)" },
          "write_map": { "type": "string", "description": "write the proved pairs to FILE as a JSON object, golden name to revised name" },
          "out": { "type": "string", "description": "write the report to FILE instead of stdout" }
        }
      },
      "assertion": { "id": "registers-one-to-one", "field": "one_to_one", "pass_when": { "is_true": true } }
    },
    {
      "name": "lec.equal",
      "summary": "the outputs of two netlists proved the same from reset on, whatever became of the registers (renamed, merged, folded away when constant, stored inverted); several clocks and both edges",
      "invocation": {
        "args_template": ["equal", "{golden}", "{revised}", "--lib", "{lib}"],
        "optional": [{ "arg": "ranges", "flag": "--ranges" }, { "arg": "hold", "flag": "--hold" }, { "arg": "reset", "flag": "--reset" }, { "arg": "conflicts", "flag": "--conflicts" }, { "arg": "out", "flag": "-o" }],
        "emits_json": true
      },
      "inputs": {
        "type": "object",
        "required": ["golden", "revised", "lib"],
        "properties": {
          "golden": { "type": "string", "description": "path to the golden gate-level netlist" },
          "revised": { "type": "string", "description": "path to the revised gate-level netlist" },
          "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
          "ranges": { "type": "string", "description": "declared vector ranges (syn sv-ranges): the revised netlist's port bits are renumbered to the elaborated numbering before ports are paired by name" },
          "hold": { "type": "string", "description": "NET=0|1: hold a primary input constant in both designs during the simulation only (the proof keeps it free); repeatable" },
          "reset": { "type": "string", "description": "NET=0|1: treat a primary input as an asynchronous reset with this inactive value, active first, during the simulation only; repeatable" },
          "conflicts": { "type": "string", "description": "the solver's effort for one obligation (default 1000)" },
          "out": { "type": "string", "description": "write the report to FILE instead of stdout" }
        }
      },
      "assertion": { "id": "outputs-equal", "field": "equal", "pass_when": { "is_true": true } }
    },
    {
      "name": "lec.prove",
      "summary": "property check: each named net stays 0 on every input sequence from the all-zero register state",
      "invocation": {
        "args_template": ["prove", "{design}", "--lib", "{lib}"],
        "optional": [{ "arg": "never", "flag": "--never" }, { "arg": "bound", "flag": "--bound" }, { "arg": "out", "flag": "-o" }],
        "emits_json": true
      },
      "inputs": {
        "type": "object",
        "required": ["design", "lib"],
        "properties": {
          "design": { "type": "string", "description": "path to the gate-level netlist" },
          "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
          "never": { "type": "string", "description": "a net that must never be 1 (--never may be given more than once)" },
          "bound": { "type": "integer", "description": "check cycles 0 to N only (bounded, not a proof)" },
          "out": { "type": "string", "description": "write the report to FILE instead of stdout" }
        }
      },
      "assertion": { "id": "property-holds", "field": "verdict", "pass_when": { "in": ["holds", "holds_within"] } }
    },
    {
      "name": "lec.chain",
      "summary": "every step of a flow proved equivalent to the step before it (gate-level netlists or design databases, written out with vyges-opendb)",
      "invocation": {
        "args_template": ["chain", "--lib", "{lib}"],
        "optional": [{ "arg": "step", "flag": "--step" }, { "arg": "engine", "flag": "--engine" }, { "arg": "keep_netlists", "flag": "--keep-netlists" }, { "arg": "out", "flag": "-o" }],
        "emits_json": true
      },
      "inputs": {
        "type": "object",
        "required": ["lib"],
        "properties": {
          "step": { "type": "string", "description": "one step of the flow, in order: a gate-level netlist (.v) or a design database (.odb); --step is given once per step, at least twice" },
          "lib": { "type": "string", "description": "path to the Liberty file (pin directions, cell functions, ff groups)" },
          "engine": { "type": "string", "enum": ["abc", "bdd", "both"], "description": "the engine for each pair (abc by default in a build with it, bdd otherwise)" },
          "keep_netlists": { "type": "string", "description": "directory for the netlists written from .odb steps (default: a temporary directory, removed after the run)" },
          "out": { "type": "string", "description": "write the report to FILE instead of stdout" }
        }
      },
      "assertion": { "id": "chain-equivalent", "field": "equivalent", "pass_when": { "is_true": true } }
    }
  ]
}
"#;

/// Every value of a repeatable `NAME NET=0|1` option, as NET -> value; a malformed one exits 2.
fn net_values(args: &[String], name: &str) -> std::collections::BTreeMap<String, bool> {
    let mut out = std::collections::BTreeMap::new();
    for (i, a) in args.iter().enumerate() {
        if a != name {
            continue;
        }
        let v = args.get(i + 1).map(String::as_str).unwrap_or("");
        let parsed = v.rsplit_once('=').and_then(|(n, b)| match b {
            "0" => Some((n, false)),
            "1" => Some((n, true)),
            _ => None,
        });
        match parsed {
            Some((n, b)) if !n.is_empty() => {
                out.insert(n.to_string(), b);
            }
            _ => {
                diag!("error: {name} expects NET=0 or NET=1, got {v:?}");
                exit(2);
            }
        }
    }
    out
}

fn opt(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1).cloned())
}

fn render_text(r: &LecReport) -> String {
    let mut s = String::new();
    if r.undecided {
        s.push_str(&format!(
            "vyges-lec — UNDECIDED ?  ({} compared; the engine gave up within its limits)\n",
            r.compared
        ));
        return s;
    }
    if r.equivalent {
        s.push_str(&format!(
            "vyges-lec — EQUIVALENT ✓  ({} endpoint(s) proven)\n",
            r.compared
        ));
        return s;
    }
    s.push_str(&format!(
        "vyges-lec — NOT EQUIVALENT ✗  ({} compared, {} differ)\n",
        r.compared,
        r.mismatches.len()
    ));
    for m in r.mismatches.iter().take(100) {
        let cex: Vec<String> = m
            .counterexample
            .iter()
            .map(|(n, v)| format!("{n}={}", if *v { 1 } else { 0 }))
            .collect();
        s.push_str(&format!(
            "  differ at `{}`   when {}\n",
            m.endpoint,
            cex.join(" ")
        ));
    }
    for n in &r.only_in_golden {
        s.push_str(&format!("  only in golden:  {n}\n"));
    }
    for n in &r.only_in_revised {
        s.push_str(&format!("  only in revised: {n}\n"));
    }
    s
}

fn render_json(r: &LecReport) -> String {
    let mut s = String::from("{\n");
    s.push_str(&format!("  \"equivalent\": {},\n", r.equivalent));
    s.push_str(&format!("  \"compared\": {},\n", r.compared));
    if r.undecided {
        s.push_str("  \"undecided\": true,\n");
    }
    s.push_str("  \"mismatches\": [\n");
    for (i, m) in r.mismatches.iter().enumerate() {
        let comma = if i + 1 < r.mismatches.len() { "," } else { "" };
        let cex: Vec<String> = m
            .counterexample
            .iter()
            .map(|(n, v)| format!("\"{n}\": {v}"))
            .collect();
        s.push_str(&format!(
            "    {{\"endpoint\": \"{}\", \"counterexample\": {{{}}}}}{}\n",
            m.endpoint,
            cex.join(", "),
            comma
        ));
    }
    s.push_str("  ],\n");
    s.push_str(&format!("  \"only_in_golden\": {:?},\n", r.only_in_golden));
    s.push_str(&format!("  \"only_in_revised\": {:?}\n", r.only_in_revised));
    s.push_str("}\n");
    s
}

/// Emit the vyges-events causal trail for the LEC verdict + each differing endpoint —
/// to stderr (the report goes to stdout / -o). code=LEC-* is the clustering key; objects
/// are the endpoint / net refs used for cross-stage co-reference.
fn emit_lec_events(r: &LecReport) {
    use vyges_events::{Event, Severity};
    let e = |sev, code: &str, msg: String, objs: Vec<String>| {
        vyges_events::emit(
            &Event::new("vyges-lec", sev, msg)
                .with_code(code)
                .with_objects(objs),
        );
    };
    if r.undecided {
        e(
            Severity::Warn,
            "LEC-UNDECIDED",
            format!("LEC UNDECIDED ({} compared)", r.compared),
            vec![],
        );
        return;
    }
    if r.equivalent {
        e(
            Severity::Info,
            "LEC-EQUIVALENT",
            format!("LEC EQUIVALENT ({} endpoint(s) proven)", r.compared),
            vec![],
        );
        return;
    }
    // verdict headline
    e(
        Severity::Error,
        "LEC-DIFF",
        format!(
            "LEC NOT EQUIVALENT ({} compared, {} differ)",
            r.compared,
            r.mismatches.len()
        ),
        vec![],
    );
    // one event per differing endpoint, carrying the counter-example
    for m in &r.mismatches {
        let cex: Vec<String> = m
            .counterexample
            .iter()
            .map(|(n, v)| format!("{n}={}", if *v { 1 } else { 0 }))
            .collect();
        e(
            Severity::Error,
            "LEC-DIFF",
            format!("differ at `{}` when {}", m.endpoint, cex.join(" ")),
            vec![format!("endpoint:{}", m.endpoint)],
        );
    }
    for n in &r.only_in_golden {
        e(
            Severity::Warn,
            "LEC-DIFF",
            format!("endpoint only in golden: {n}"),
            vec![format!("endpoint:{n}")],
        );
    }
    for n in &r.only_in_revised {
        e(
            Severity::Warn,
            "LEC-DIFF",
            format!("endpoint only in revised: {n}"),
            vec![format!("endpoint:{n}")],
        );
    }
}

/// Add `"report_path"` to a `--json` payload so the result says where its report landed.
///
/// String surgery rather than a JSON round-trip because this crate is std-only. Inserting
/// after the opening brace keeps every existing field untouched; an empty object gets no
/// trailing comma.
fn with_report_path(json: &str, path: Option<&str>) -> String {
    let (Some(p), Some(rest)) = (path, json.trim_start().strip_prefix('{')) else {
        return json.to_string();
    };
    let esc = p.replace('\\', "\\\\").replace('"', "\\\"");
    let sep = if rest.trim_start().starts_with('}') {
        ""
    } else {
        ","
    };
    format!("{{\"report_path\": \"{esc}\"{sep}{rest}")
}

// On Linux the whole binary (Rust, C and C++) allocates through TCMalloc, as the reference does: naming
// the crate links it in place of `malloc` and `operator new`. See Cargo.toml for the pin.
// Not when this file is built into the library as `cli_main` (feature `suite`): the suite's binaries link
// it themselves.
#[cfg(all(feature = "tcmalloc", not(feature = "suite")))]
extern crate vyges_tcmalloc_lib;

pub fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--describe") {
        print!("{}", describe());
        return;
    }
    if args.iter().any(|a| a == "-h" || a == "--help") || args.is_empty() {
        print!("{USAGE}");
        return;
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("vyges-lec {}", vyges_lec::VERSION);
        return;
    }
    if !COMMANDS.contains(&args[0].as_str()) {
        diag!("error: unknown command {:?}\n{USAGE}", args[0]);
        exit(2);
    }
    // positionals: not a flag, not a flag's value
    let valued = ["--lib", "--engine", "-o", "--step", "--keep-netlists", "--never", "--bound", "--golden-names", "--revised-names", "--ranges", "--write-map", "--hold", "--reset", "--refine", "--conflicts"];
    let pos: Vec<&String> = args[1..]
        .iter()
        .enumerate()
        .filter(|(i, a)| !a.starts_with('-') && !(*i > 0 && valued.contains(&args[*i].as_str())))
        .map(|(_, a)| a)
        .collect();
    let cmd = args[0].as_str();
    if cmd == "chain" {
        chain(&args);
        return;
    }
    if cmd == "prove" {
        let (Some(design), None) = (pos.first(), pos.get(1)) else {
            diag!("error: `prove` needs one DESIGN netlist path\n{USAGE}");
            exit(2);
        };
        let Some(libp) = opt(&args, "--lib") else {
            diag!("error: `prove` needs --lib\n{USAGE}");
            exit(2);
        };
        let nets: Vec<String> = args.windows(2).filter(|w| w[0] == "--never").map(|w| w[1].clone()).collect();
        if nets.is_empty() {
            diag!("error: `prove` needs at least one --never NET\n{USAGE}");
            exit(2);
        }
        let bound = opt(&args, "--bound").map(|b| {
            b.parse::<usize>().unwrap_or_else(|_| {
                diag!("error: --bound wants a cycle count, got {b:?}");
                exit(2)
            })
        });
        let mut d = netlist::load(design).unwrap_or_else(|e| die(&format!("{design}: {e}")));
        let lib = Lib::load(&libp).unwrap_or_else(|e| die(&format!("{libp}: {e}")));
        direct_inouts(&mut d, &lib);
        prove(&args, &d, &lib, &nets, bound);
        return;
    }
    let (Some(gold), Some(rev)) = (pos.first(), pos.get(1)) else {
        diag!("error: `{cmd}` needs GOLDEN and REVISED netlist paths\n{USAGE}");
        exit(2);
    };
    let Some(libp) = opt(&args, "--lib") else {
        diag!("error: `{cmd}` needs --lib\n{USAGE}");
        exit(2);
    };

    let mut g = netlist::load(gold).unwrap_or_else(|e| die(&format!("{gold}: {e}")));
    let mut r = netlist::load(rev).unwrap_or_else(|e| die(&format!("{rev}: {e}")));
    let lib = Lib::load(&libp).unwrap_or_else(|e| die(&format!("{libp}: {e}")));
    direct_inouts(&mut g, &lib);
    direct_inouts(&mut r, &lib);

    if cmd == "sec" {
        sec(&args, &g, &r, &lib);
        return;
    }
    if cmd == "map" {
        register_map(&args, &g, &r, &lib);
        return;
    }
    if cmd == "equal" {
        equal(&args, &g, &r, &lib);
        return;
    }
    let engine = opt(&args, "--engine").unwrap_or_else(|| DEFAULT_ENGINE.into());
    let report = run_check(&engine, &g, &r, &lib);
    emit_lec_events(&report);
    let json = args.iter().any(|a| a == "--json");
    let text = if json {
        with_report_path(&render_json(&report), opt(&args, "-o").as_deref())
    } else {
        render_text(&report)
    };
    match opt(&args, "-o") {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, &text) {
                die(&format!("{p}: {e}"));
            }
            eprintln!("wrote {p}");
            // `-o` writes the report; the machine payload still goes to stdout, so asking
            // for the file does not cost the caller the parsed result.
            if json {
                print!("{text}");
            }
        }
        None => print!("{text}"),
    }
    if args.iter().any(|a| a == "--fail-on-diff") && !report.equivalent {
        exit(if report.undecided { 4 } else { 3 });
    }
}

/// `check`'s proof of one pair with the engine named; an unknown engine exits 2.
fn run_check(engine: &str, g: &netlist::Netlist, r: &netlist::Netlist, lib: &Lib) -> LecReport {
    match engine {
        "bdd" => lec::equivalence(g, r, lib).unwrap_or_else(|e| die(&e)),
        "abc" | "both" => with_abc(engine, g, r, lib),
        other => {
            diag!("error: unknown --engine {other:?} (bdd, abc or both)\n{USAGE}");
            exit(2);
        }
    }
}

/// The netlist of one chain step: a `.v` as it is, a `.odb` written out by the sibling `vyges-opendb` (next to this
/// binary, else on PATH) into `dir` as `NN-stem.v`. A database that cannot be written out is an error, never a skip.
fn step_netlist(step: &str, index: usize, dir: &std::path::Path) -> Result<std::path::PathBuf, String> {
    let path = std::path::Path::new(step);
    if path.extension().and_then(|e| e.to_str()) != Some("odb") {
        return Ok(path.to_path_buf());
    }
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("step");
    let out = dir.join(format!("{index:02}-{stem}.v"));
    let sibling = std::env::current_exe().ok().and_then(|e| e.parent().map(|d| d.join("vyges-opendb"))).filter(|p| p.is_file());
    let bin = sibling.unwrap_or_else(|| std::path::PathBuf::from("vyges-opendb"));
    let run = std::process::Command::new(&bin)
        .args(["write-verilog", "--input", step, "--output"])
        .arg(&out)
        .output()
        .map_err(|e| format!("{step}: cannot run {}: {e}", bin.display()))?;
    let written = std::fs::metadata(&out).map(|m| m.len() > 0).unwrap_or(false);
    if !run.status.success() || !written {
        let why = String::from_utf8_lossy(&run.stderr);
        return Err(format!("{step}: {} write-verilog failed: {}", bin.display(), why.lines().last().unwrap_or("no output")));
    }
    Ok(out)
}

/// `chain`: each step proved equivalent to the one before it. Exit as `check`: with --fail-on-diff 3 when a pair
/// differs, 4 when none differs but one is undecided; 2 when a step cannot be read.
fn chain(args: &[String]) {
    let steps: Vec<String> = args.windows(2).filter(|w| w[0] == "--step").map(|w| w[1].clone()).collect();
    if steps.len() < 2 {
        diag!("error: `chain` needs at least two --step files, in flow order\n{USAGE}");
        exit(2);
    }
    let Some(libp) = opt(args, "--lib") else {
        diag!("error: `chain` needs --lib\n{USAGE}");
        exit(2);
    };
    let engine = opt(args, "--engine").unwrap_or_else(|| DEFAULT_ENGINE.into());
    let keep = opt(args, "--keep-netlists");
    let dir = match &keep {
        Some(d) => std::path::PathBuf::from(d),
        None => std::env::temp_dir().join(format!("vyges-lec-chain-{}", std::process::id())),
    };
    if let Err(e) = std::fs::create_dir_all(&dir) {
        die(&format!("{}: {e}", dir.display()));
    }
    let lib = Lib::load(&libp).unwrap_or_else(|e| die(&format!("{libp}: {e}")));
    let mut pairs: Vec<(String, String, LecReport)> = Vec::new();
    let mut prev: Option<(String, netlist::Netlist)> = None;
    for (i, step) in steps.iter().enumerate() {
        let file = step_netlist(step, i, &dir).unwrap_or_else(|e| die(&e));
        let file = file.to_string_lossy().to_string();
        let mut n = netlist::load(&file).unwrap_or_else(|e| die(&format!("{step}: {e}")));
        direct_inouts(&mut n, &lib);
        if let Some((name, g)) = &prev {
            let report = run_check(&engine, g, &n, &lib);
            emit_lec_events(&report);
            pairs.push((name.clone(), step.clone(), report));
        }
        prev = Some((step.clone(), n));
    }
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    let equivalent = pairs.iter().all(|(_, _, r)| r.equivalent);
    let undecided = pairs.iter().any(|(_, _, r)| r.undecided);
    let json = args.iter().any(|a| a == "--json");
    let text = if json {
        let body: Vec<String> = pairs
            .iter()
            .map(|(a, b, r)| format!("{{\"golden\": {}, \"revised\": {}, \"result\": {}}}", json_str(a), json_str(b), render_json(r).trim_end()))
            .collect();
        format!("{{\n\"equivalent\": {equivalent},\n\"pairs\": [\n{}\n]\n}}\n", body.join(",\n"))
    } else {
        let mut s = String::new();
        for (a, b, r) in &pairs {
            let verdict = render_text(r);
            let verdict = verdict.strip_prefix("vyges-lec — ").unwrap_or(&verdict);
            s.push_str(&format!("{a} -> {b}: {verdict}"));
        }
        let all = if equivalent { "EQUIVALENT ✓" } else if undecided && pairs.iter().all(|(_, _, r)| r.equivalent || r.undecided) { "UNDECIDED ?" } else { "NOT EQUIVALENT ✗" };
        s.push_str(&format!("vyges-lec chain — {all}  ({} step(s), {} pair(s))\n", steps.len(), pairs.len()));
        s
    };
    emit(args, &text, json);
    if args.iter().any(|a| a == "--fail-on-diff") && !equivalent {
        let differs = pairs.iter().any(|(_, _, r)| !r.equivalent && !r.undecided);
        exit(if differs { 3 } else { 4 });
    }
}

#[cfg(feature = "abc")]
fn with_abc(engine: &str, g: &netlist::Netlist, r: &netlist::Netlist, lib: &Lib) -> LecReport {
    use vyges_lec::abc;
    let a = abc::equivalence(g, r, lib).unwrap_or_else(|e| die(&e));
    if engine == "abc" {
        return a.into();
    }
    let b = lec::equivalence(g, r, lib).unwrap_or_else(|e| die(&e));
    abc::cross_check(&b, &a).unwrap_or_else(|e| die(&e));
    b
}

#[cfg(not(feature = "abc"))]
fn with_abc(engine: &str, _: &netlist::Netlist, _: &netlist::Netlist, _: &Lib) -> LecReport {
    diag!("error: --engine {engine} needs a build with the ABC engine (cargo build --features abc)");
    exit(2);
}

/// `sec`: the sequential check, its report and its exit code (as `check`'s).
#[cfg(feature = "abc")]
fn sec(args: &[String], g: &netlist::Netlist, r: &netlist::Netlist, lib: &Lib) {
    use vyges_events::{Event, Severity};
    use vyges_lec::sec::{self, SecReport, SecVerdict};
    let rep = sec::equivalence(g, r, lib).unwrap_or_else(|e| die(&e));
    let regs = |r: &SecReport| format!("{} vs {} register(s)", r.golden_registers, r.revised_registers);
    let (code, sev, msg) = match &rep.verdict {
        SecVerdict::Undecided => ("LEC-UNDECIDED", Severity::Warn, format!("SEC UNDECIDED ({} output(s) compared)", rep.compared)),
        _ if rep.equivalent() => ("LEC-EQUIVALENT", Severity::Info, format!("SEC EQUIVALENT ({} output(s) proven, {})", rep.compared, regs(&rep))),
        SecVerdict::Differs { output, cycle, .. } => ("LEC-DIFF", Severity::Error, format!("SEC NOT EQUIVALENT: `{output}` differs in cycle {cycle}")),
        SecVerdict::Equivalent => ("LEC-DIFF", Severity::Error, "SEC NOT EQUIVALENT: the designs have different outputs".to_string()),
    };
    vyges_events::emit(&Event::new("vyges-lec", sev, msg).with_code(code));
    let bit = |v: &(String, bool)| format!("{}={}", v.0, u8::from(v.1));
    let json = args.iter().any(|a| a == "--json");
    let text = if json {
        let mut s = format!(
            "{{\n  \"equivalent\": {},\n  \"compared\": {},\n  \"golden_registers\": {},\n  \"revised_registers\": {},\n",
            rep.equivalent(),
            rep.compared,
            rep.golden_registers,
            rep.revised_registers
        );
        if let Some(c) = &rep.clock {
            s += &format!("  \"clock\": {c:?},\n");
        }
        match &rep.verdict {
            SecVerdict::Undecided => s += "  \"undecided\": true,\n",
            SecVerdict::Differs { output, cycle, trace } => {
                let cycles: Vec<String> = trace
                    .iter()
                    .map(|c| format!("{{{}}}", c.iter().map(|(n, v)| format!("{n:?}: {v}")).collect::<Vec<_>>().join(", ")))
                    .collect();
                s += &format!("  \"differs\": {{\"output\": {output:?}, \"cycle\": {cycle}, \"inputs_per_cycle\": [{}]}},\n", cycles.join(", "));
            }
            SecVerdict::Equivalent => {}
        }
        s += &format!("  \"only_in_golden\": {:?},\n  \"only_in_revised\": {:?}\n}}\n", rep.only_in_golden, rep.only_in_revised);
        with_report_path(&s, opt(args, "-o").as_deref())
    } else {
        let mut s = match &rep.verdict {
            SecVerdict::Undecided => format!("vyges-lec sec — UNDECIDED ?  ({} output(s) compared; the engine gave up within its limits)\n", rep.compared),
            _ if rep.equivalent() => format!(
                "vyges-lec sec — EQUIVALENT ✓  ({} output(s) proven on every input sequence from the all-zero register state; {})\n",
                rep.compared,
                regs(&rep)
            ),
            _ => format!("vyges-lec sec — NOT EQUIVALENT ✗  ({} output(s) compared; {})\n", rep.compared, regs(&rep)),
        };
        if let SecVerdict::Differs { output, cycle, trace } = &rep.verdict {
            s += &format!("  `{output}` differs in cycle {cycle} (cycle 0 is before the first clock edge), under:\n");
            for (k, c) in trace.iter().enumerate() {
                s += &format!("    cycle {k}: {}\n", c.iter().map(bit).collect::<Vec<_>>().join(" "));
            }
        }
        for n in &rep.only_in_golden {
            s += &format!("  only in golden:  {n}\n");
        }
        for n in &rep.only_in_revised {
            s += &format!("  only in revised: {n}\n");
        }
        s
    };
    emit(args, &text, json);
    if args.iter().any(|a| a == "--fail-on-diff") && !rep.equivalent() {
        exit(if rep.verdict == SecVerdict::Undecided { 4 } else { 3 });
    }
}

/// The `--json` / `-o` / stdout tail both ABC commands share.
fn emit(args: &[String], text: &str, json: bool) {
    match opt(args, "-o") {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, text) {
                die(&format!("{p}: {e}"));
            }
            eprintln!("wrote {p}");
            if json {
                print!("{text}");
            }
        }
        None => print!("{text}"),
    }
}

/// `prove`: each net stays 0. Exit codes as `check`'s: 3 a net is 1, 4 undecided (a bounded check
/// that finds nothing exits 0: it was asked for).
#[cfg(feature = "abc")]
fn prove(args: &[String], d: &netlist::Netlist, lib: &Lib, nets: &[String], bound: Option<usize>) {
    use vyges_events::{Event, Severity};
    use vyges_lec::prop::{self, PropVerdict};
    let rep = prop::never(d, lib, nets, bound).unwrap_or_else(|e| die(&e));
    let (code, sev, msg) = match &rep.verdict {
        PropVerdict::Holds => ("LEC-HOLDS", Severity::Info, format!("PROVE HOLDS ({} net(s) never 1)", nets.len())),
        PropVerdict::HoldsWithin { cycles } => ("LEC-HOLDS", Severity::Info, format!("PROVE no net is 1 in cycles 0..{cycles} (bounded)")),
        PropVerdict::Fails { net, cycle, .. } => ("LEC-FAILS", Severity::Error, format!("PROVE FAILS: `{net}` is 1 in cycle {cycle}")),
        PropVerdict::Undecided => ("LEC-UNDECIDED", Severity::Warn, "PROVE UNDECIDED".to_string()),
    };
    vyges_events::emit(&Event::new("vyges-lec", sev, msg).with_code(code));
    let json = args.iter().any(|a| a == "--json");
    let text = if json {
        let mut s = format!("{{\n  \"nets\": {:?},\n  \"registers\": {},\n", rep.nets, rep.registers);
        if let Some(c) = &rep.clock {
            s += &format!("  \"clock\": {c:?},\n");
        }
        s += &match &rep.verdict {
            PropVerdict::Holds => "  \"verdict\": \"holds\"\n".to_string(),
            PropVerdict::HoldsWithin { cycles } => format!("  \"verdict\": \"holds_within\",\n  \"cycles\": {cycles}\n"),
            PropVerdict::Undecided => "  \"verdict\": \"undecided\"\n".to_string(),
            PropVerdict::Fails { net, cycle, trace } => {
                let cycles: Vec<String> = trace
                    .iter()
                    .map(|c| format!("{{{}}}", c.iter().map(|(n, v)| format!("{n:?}: {v}")).collect::<Vec<_>>().join(", ")))
                    .collect();
                format!("  \"verdict\": \"fails\",\n  \"fails\": {{\"net\": {net:?}, \"cycle\": {cycle}, \"inputs_per_cycle\": [{}]}}\n", cycles.join(", "))
            }
        };
        // Per net: its result, the engine that decided it and its depth (null where none).
        let props: Vec<String> = rep
            .properties
            .iter()
            .map(|p| {
                let (depth, unit) = match p.depth {
                    Some(prop::Depth::Cycle(c)) => (c.to_string(), "\"cycle\""),
                    Some(prop::Depth::PdrFrame(k)) => (k.to_string(), "\"pdr_frame\""),
                    None => ("null".to_string(), "null"),
                };
                let by = p.decided_by.map_or("null".to_string(), |e| json_str(e.as_str()));
                format!(
                    "    {{\"net\": {}, \"result\": \"{}\", \"decided_by\": {by}, \"depth\": {depth}, \"depth_unit\": {unit}}}",
                    json_str(&p.net),
                    p.outcome.as_str()
                )
            })
            .collect();
        let s = format!("{},\n  \"properties\": [\n{}\n  ]\n", s.trim_end_matches('\n'), props.join(",\n"));
        with_report_path(&(s + "}\n"), opt(args, "-o").as_deref())
    } else {
        let regs = format!("{} register(s)", rep.registers);
        let mut s = match &rep.verdict {
            PropVerdict::Holds => format!(
                "vyges-lec prove — HOLDS ✓  ({} net(s) never 1 on any input sequence from the all-zero register state; {regs})\n",
                nets.len()
            ),
            PropVerdict::HoldsWithin { cycles } => format!(
                "vyges-lec prove — NO FAILURE in cycles 0..{cycles}  (a bounded check, not a proof; {regs})\n"
            ),
            PropVerdict::Undecided => "vyges-lec prove — UNDECIDED ?  (the engine gave up within its limits)\n".to_string(),
            PropVerdict::Fails { net, cycle, .. } => format!("vyges-lec prove — FAILS ✗  `{net}` is 1 in cycle {cycle} ({regs}), under:\n"),
        };
        if let PropVerdict::Fails { trace, .. } = &rep.verdict {
            for (k, c) in trace.iter().enumerate() {
                s += &format!("    cycle {k}: {}\n", c.iter().map(|(n, v)| format!("{n}={}", u8::from(*v))).collect::<Vec<_>>().join(" "));
            }
        }
        s
    };
    emit(args, &text, json);
    if args.iter().any(|a| a == "--fail-on-diff") {
        match rep.verdict {
            PropVerdict::Fails { .. } => exit(3),
            PropVerdict::Undecided => exit(4),
            _ => {}
        }
    }
}

#[cfg(not(feature = "abc"))]
fn prove(_: &[String], _: &netlist::Netlist, _: &Lib, _: &[String], _: Option<usize>) {
    diag!("error: `prove` needs a build with the ABC engine (cargo build --features abc)");
    exit(2);
}

#[cfg(not(feature = "abc"))]
fn sec(_: &[String], _: &netlist::Netlist, _: &netlist::Netlist, _: &Lib) {
    diag!("error: `sec` needs a build with the ABC engine (cargo build --features abc)");
    exit(2);
}

/// A JSON string literal.
fn json_str(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            '\r' => o.push_str("\\r"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// `{"a": "b", ...}`, one pair per line, keys in order: what `sdc diff --map` reads.
fn map_json(m: &std::collections::BTreeMap<String, String>) -> String {
    let rows: Vec<String> = m.iter().map(|(k, v)| format!("  {}: {}", json_str(k), json_str(v))).collect();
    if rows.is_empty() {
        "{}\n".to_string()
    } else {
        format!("{{\n{}\n}}\n", rows.join(",\n"))
    }
}

fn naming(args: &[String], flag: &str) -> vyges_lec::map::Naming {
    use vyges_lec::map::Naming;
    match opt(args, flag).as_deref() {
        None | Some("instance") => Naming::Instance,
        Some("net") => Naming::Net,
        Some(other) => {
            diag!("error: {flag} wants `instance` or `net`, got {other:?}\n{USAGE}");
            exit(2);
        }
    }
}

/// `[{a: x, b: y}, ...]` of name pairs.
fn pairs_as(v: &[(String, String)], a: &str, b: &str) -> String {
    let rows: Vec<String> = v.iter().map(|(x, y)| format!("{{\"{a}\": {}, \"{b}\": {}}}", json_str(x), json_str(y))).collect();
    format!("[{}]", rows.join(", "))
}

/// `--ranges` on the revised netlist: its port bits renumbered to the elaborated numbering.
#[cfg(feature = "sat")]
fn renumbered(args: &[String], r: &netlist::Netlist) -> Option<netlist::Netlist> {
    let ranges = vyges_loom::sdc_rtl_map::load_ranges(&opt(args, "--ranges")?).unwrap_or_else(|e| die(&e));
    let n = vyges_loom::sdc_rtl_map::renumber_ports(r, &ranges);
    for (b, what) in n.out_of_range.iter().map(|(b, _)| (b, "lies outside its declared range")).chain(n.name_taken.iter().map(|(b, _)| (b, "would take another net's name"))) {
        vyges_events::emit(&vyges_events::Event::new("vyges-lec", vyges_events::Severity::Warn, format!("revised port bit {b} {what}: left as written")).with_code("LEC-MAP-RANGES"));
    }
    Some(n.netlist)
}

/// `equal`: the outputs of two netlists from reset on, whatever their registers. Exit code with
/// `--fail-on-diff`: 3 seen to differ, 4 not proved.
#[cfg(feature = "sat")]
fn equal(args: &[String], g: &netlist::Netlist, r: &netlist::Netlist, lib: &Lib) {
    use vyges_events::{Event, Severity};
    use vyges_lec::map::{equal as eq, RegName, Side, SimHolds};
    let r = &renumbered(args, r).unwrap_or_else(|| r.clone());
    let holds = SimHolds { hold: net_values(args, "--hold"), reset: net_values(args, "--reset") };
    let conflicts = opt(args, "--conflicts").map_or(eq::CONFLICTS, |n| match n.parse::<i32>() {
        Ok(n) if n > 0 => n,
        _ => {
            diag!("error: --conflicts wants a number above 0, got {n:?}");
            exit(2)
        }
    });
    let tell = args.iter().any(|a| a == "--progress");
    let rep = eq::equal_told(g, r, lib, &holds, conflicts, tell).unwrap_or_else(|e| die(&e));
    let (word, code, sev) = match rep.verdict {
        eq::Verdict::Equal => ("EQUAL ✓", "LEC-EQUAL", Severity::Info),
        eq::Verdict::Different => ("DIFFERENT ✗", "LEC-DIFFERENT", Severity::Error),
        eq::Verdict::NotProved => ("NOT PROVED ✗", "LEC-NOT-PROVED", Severity::Warn),
    };
    let total = rep.proved + rep.unproved.len();
    let head = format!("{} of {total} output(s) proved; {} and {} register(s), {} and {} of them constant; {} clock(s){}{}",
        rep.proved,
        rep.registers.0,
        rep.registers.1,
        rep.constant.0,
        rep.constant.1,
        rep.clocks.len(),
        if rep.made_clocks > 0 { format!(" and {} the design makes itself", rep.made_clocks) } else { String::new() },
        if rep.latches != (0, 0) { format!("; {} and {} latch(es)", rep.latches.0, rep.latches.1) } else { String::new() }
    );
    vyges_events::emit(&Event::new("vyges-lec", sev, format!("{word} {head}")).with_code(code));
    let still = format!("{} and {} register(s) never changed in the {} cycles of the simulation", rep.still.0, rep.still.1, vyges_lec::map::CYCLES);
    if rep.verdict != eq::Verdict::Equal && rep.mostly_still() {
        let msg = format!("{still}: it says little about this design, neither which registers belong together nor that no difference was seen. If a long count stands before them, hold a short one with --hold NET=VALUE: that acts on the simulation only, the proof keeps every input free");
        vyges_events::emit(&Event::new("vyges-lec", Severity::Warn, msg).with_code("LEC-SIM-STILL"));
    }
    let regs = |v: &[RegName]| v.iter().map(|x| format!("{} {}", if x.side == Side::Golden { "golden" } else { "revised" }, x.name)).collect::<Vec<_>>();
    let pairs = |v: &[(String, String)]| v.iter().map(|(a, b)| format!("{a} ~ {b}")).collect::<Vec<_>>();
    let stops: Vec<String> = rep.frontier.iter().map(|s| format!("{} {}: reads {} without a partner{}", if s.revised { "revised" } else { "golden" }, s.net, s.reads_alone, if s.had_candidate { ", told apart by the proof" } else { ", told apart in simulation" })).collect();
    let apart: Vec<String> = rep.apart.iter().map(|(n, s)| format!("{n}: cycle {}, golden {}, revised {}", s.cycle, u8::from(s.golden), u8::from(!s.golden))).collect();
    let lists: [(&str, Vec<String>); 12] = [
        ("apart", apart),
        ("first_split", rep.first_split.clone()),
        ("never_paired", rep.never_paired.clone()),
        ("stops_at", stops),
        ("only_golden", rep.only_golden.clone()),
        ("only_revised", rep.only_revised.clone()),
        ("undriven", regs(&rep.undriven)),
        ("cut", regs(&rep.cut)),
        ("resets", pairs(&rep.resets)),
        ("undecided", regs(&rep.undecided)),
        ("causes", pairs(&rep.causes)),
        ("clocks", rep.clocks.iter().cloned().collect()),
    ];
    let text = if args.iter().any(|a| a == "--json") {
        let list = |v: &[String]| format!("[{}]", v.iter().map(|x| json_str(x)).collect::<Vec<_>>().join(", "));
        let un: Vec<String> = rep.unproved.iter().map(|(o, s)| format!("{}: {}", json_str(o), s.as_ref().map_or("null".into(), |s| format!("{{\"cycle\": {}, \"golden\": {}}}", s.cycle, u8::from(s.golden))))).collect();
        let rows: Vec<String> = lists.iter().map(|(k, v)| format!("  \"{k}\": {},\n", list(v))).collect();
        let resets: Vec<String> = rep.reset_inputs.iter().map(|(n, v)| format!("{}: {}", json_str(n), u8::from(*v))).collect();
        format!(
            "{{\n  \"verdict\": \"{}\",\n  \"equal\": {},\n  \"proved\": {},\n  \"unproved\": {{{}}},\n  \"golden_registers\": {},\n  \"revised_registers\": {},\n  \"golden_constant\": {},\n  \"revised_constant\": {},\n  \"golden_still\": {},\n  \"revised_still\": {},\n  \"made_clocks\": {},\n{}  \"reset_inputs\": {{{}}},\n  \"rounds\": {}\n}}\n",
            match rep.verdict {
                eq::Verdict::Equal => "equal",
                eq::Verdict::Different => "different",
                eq::Verdict::NotProved => "not_proved",
            },
            rep.verdict == eq::Verdict::Equal,
            rep.proved,
            un.join(", "),
            rep.registers.0,
            rep.registers.1,
            rep.constant.0,
            rep.constant.1,
            rep.still.0,
            rep.still.1,
            rep.made_clocks,
            rows.concat(),
            resets.join(", "),
            rep.rounds
        )
    } else {
        let mut s = format!("vyges-lec equal — {word}  {head}\n");
        for (o, d) in &rep.unproved {
            s += &match d {
                Some(d) => format!("  differs     {o}  in cycle {}: golden {}, revised {}\n", d.cycle, u8::from(d.golden), u8::from(!d.golden)),
                None => format!("  not proved  {o}  (no difference seen in simulation)\n"),
            };
        }
        for (k, v) in &lists {
            for x in v {
                s += &format!("  {:<11} {x}\n", k.replace('_', " "));
            }
        }
        if rep.never_held > 0 {
            s += &format!("  states      {} pair(s) of values that small state registers never hold, proved first\n", rep.never_held);
        }
        for (n, v) in &rep.reset_inputs {
            s += &format!("  reset input {n}  (simulation holds it active first, then at {})\n", u8::from(*v));
        }
        if rep.still != (0, 0) {
            s += &format!("  {still}\n");
        }
        if rep.alone != (0, 0) {
            s += &format!("  {} and {} register(s) without a partner\n", rep.alone.0, rep.alone.1);
        }
        s + &format!("  proof       {} round(s), {} proved, {} structural, {} disproved, {} given up; {} by inner nets, {} by decision diagrams\n", rep.rounds, rep.sat.proved, rep.sat.structural, rep.sat.disproved, rep.sat.gave_up, rep.sat.swept, rep.sat.bdd_proved)
    };
    match opt(args, "-o") {
        Some(p) => std::fs::write(&p, &text).unwrap_or_else(|e| die(&format!("{p}: {e}"))),
        None => print!("{text}"),
    }
    if args.iter().any(|a| a == "--fail-on-diff") {
        match rep.verdict {
            eq::Verdict::Equal => {}
            eq::Verdict::Different => exit(3),
            eq::Verdict::NotProved => exit(4),
        }
    }
}

#[cfg(not(feature = "sat"))]
fn equal(_: &[String], _: &netlist::Netlist, _: &netlist::Netlist, _: &Lib) {
    die("`equal` needs the `sat` feature (built without it)");
}

/// `map`: the proved register map, its report, `--write-map`, and its exit code (3 with
/// `--fail-on-diff` when a register of either design is not in a one-to-one pair).
fn register_map(args: &[String], g: &netlist::Netlist, r: &netlist::Netlist, lib: &Lib) {
    use vyges_events::{Event, Severity};
    use vyges_lec::map::{self, MapReport, Side};
    use vyges_loom::sdc_rtl_map::{load_ranges, renumber_ports, PortRenumbering};
    let names = (naming(args, "--golden-names"), naming(args, "--revised-names"));
    // `--ranges`: the revised netlist's port bits renumbered to the elaborated numbering first
    let renumbered: Option<PortRenumbering> = opt(args, "--ranges").map(|p| {
        let ranges = load_ranges(&p).unwrap_or_else(|e| die(&e));
        renumber_ports(r, &ranges)
    });
    if let Some(n) = &renumbered {
        for (b, d) in &n.out_of_range {
            let msg = format!("revised port bit {b} lies outside its declared range [{}:{}]: left as written", d.0, d.1);
            vyges_events::emit(&Event::new("vyges-lec", Severity::Warn, msg).with_code("LEC-MAP-RANGES"));
        }
        for (b, t) in &n.name_taken {
            let msg = format!("revised port bit {b} would be {t}, which another net is: left as written");
            vyges_events::emit(&Event::new("vyges-lec", Severity::Warn, msg).with_code("LEC-MAP-RANGES"));
        }
        let msg = format!("revised: {} port bit(s) renumbered by their declared range", n.translated.len());
        vyges_events::emit(&Event::new("vyges-lec", Severity::Info, msg).with_code("LEC-MAP-RANGES"));
    }
    let r = renumbered.as_ref().map_or(r, |n| &n.netlist);
    let holds = map::SimHolds { hold: net_values(args, "--hold"), reset: net_values(args, "--reset") };
    let engine = match opt(args, "--refine").as_deref() {
        None => map::Refine::default(),
        Some("sat") => map::Refine::Sat,
        Some("bdd") => map::Refine::Bdd,
        Some("both") => map::Refine::Both,
        Some(e) => {
            diag!("error: --refine expects sat, bdd or both, got {e:?}");
            exit(2);
        }
    };
    let rep: MapReport = map::register_map_with(g, r, lib, names, &holds, engine).unwrap_or_else(|e| die(&e));
    let one = rep.one_to_one();
    let head = format!(
        "{} of {} golden and {} revised register(s) mapped{} in {} round(s)",
        rep.mapped.len() + rep.inverted.len(),
        rep.golden_registers,
        rep.revised_registers,
        if rep.inverted.is_empty() { String::new() } else { format!(" ({} inverted)", rep.inverted.len()) },
        rep.rounds
    );
    let (code, sev) = if one { ("LEC-MAPPED", Severity::Info) } else { ("LEC-UNMAPPED", Severity::Warn) };
    vyges_events::emit(&Event::new("vyges-lec", sev, format!("MAP {head}")).with_code(code));
    if !rep.undriven.is_empty() {
        let first: Vec<String> = rep.undriven.iter().take(5).map(|x| format!("{} {}", if x.side == Side::Golden { "golden" } else { "revised" }, x.name)).collect();
        vyges_events::emit(
            &Event::new(
                "vyges-lec",
                Severity::Warn,
                format!("{} undriven net(s) read by register logic, each a free input of one design alone (first: {})", rep.undriven.len(), first.join(", ")),
            )
            .with_code("LEC-UNDRIVEN"),
        );
    }
    if let Some(p) = opt(args, "--write-map") {
        if let Err(e) = std::fs::write(&p, map_json(&rep.mapped)) {
            die(&format!("{p}: {e}"));
        }
        eprintln!("wrote {p}");
    }
    let side = |s: Side| if s == Side::Golden { "golden" } else { "revised" };
    let json = args.iter().any(|a| a == "--json");
    let text = if json {
        let list = |v: &[String]| format!("[{}]", v.iter().map(|x| json_str(x)).collect::<Vec<_>>().join(", "));
        let flags = |m: &std::collections::BTreeMap<String, bool>| {
            let rows: Vec<String> = m.iter().map(|(k, v)| format!("{}: {{\"disproved\": {v}}}", json_str(k))).collect();
            format!("{{{}}}", rows.join(", "))
        };
        let regs = |v: &[map::RegName]| {
            let rows: Vec<String> = v.iter().map(|x| format!("{{\"design\": \"{}\", \"instance\": {}}}", side(x.side), json_str(&x.instance))).collect();
            format!("[{}]", rows.join(", "))
        };
        let dup: Vec<String> = rep.duplicated.iter().map(|(k, v)| format!("{}: {}", json_str(k), list(v))).collect();
        let amb: Vec<String> = rep.ambiguous.iter().map(|(a, b)| format!("{{\"golden\": {}, \"revised\": {}}}", list(a), list(b))).collect();
        let undriven = format!("[{}]", rep.undriven.iter().map(|x| format!("{{\"design\": \"{}\", \"net\": {}}}", side(x.side), json_str(&x.name))).collect::<Vec<_>>().join(", "));
        let tied: Vec<String> = rep.tied_by_name.iter().map(|(a, b)| format!("{{\"golden\": {}, \"revised\": {}}}", list(a), list(b))).collect();
        let mapped = map_json(&rep.mapped).trim_end().replace('\n', "\n  ");
        let inverted = map_json(&rep.inverted).trim_end().replace('\n', "\n  ");
        let pairs = |v: &[(String, String)]| {
            let rows: Vec<String> = v.iter().map(|(g, r)| format!("{{\"golden\": {}, \"revised\": {}}}", json_str(g), json_str(r))).collect();
            format!("[{}]", rows.join(", "))
        };
        let s = format!(
            "{{\n  \"one_to_one\": {one},\n  \"golden_registers\": {},\n  \"revised_registers\": {},\n  \"rounds\": {},\n  \"mapped\": {mapped},\n  \"inverted\": {inverted},\n  \"duplicated\": {{{}}},\n  \"ambiguous\": [{}],\n  \"tied_by_name\": [{}],\n  \"unmatched_golden\": {},\n  \"unmatched_revised\": {},\n  \"undecided\": {},\n  \"unobserved\": {},\n  \"cut\": {},\n  \"undriven\": {},\n  \"reset_inputs\": {},\n  \"holds\": {},\n  \"resets_given\": {},\n  \"name_pairs\": {},\n  \"name_pairs_rejected\": {},\n  \"free_enables\": {},\n  \"causes\": {},\n  \"follows\": {},\n  \"unexplained\": {},\n  \"unattributed\": {},\n  \"attribution_skipped\": {},\n  \"ports_renumbered\": {},\n  \"refine\": {}\n}}\n",
            rep.golden_registers,
            rep.revised_registers,
            rep.rounds,
            dup.join(", "),
            amb.join(", "),
            tied.join(", "),
            flags(&rep.unmatched_golden),
            flags(&rep.unmatched_revised),
            regs(&rep.undecided),
            regs(&rep.unobserved),
            regs(&rep.cut),
            undriven,
            {
                let rows: Vec<String> = rep.reset_inputs.iter().map(|(n, v)| format!("{{\"input\": {}, \"inactive\": {}}}", json_str(n), u8::from(*v))).collect();
                format!("[{}]", rows.join(", "))
            },
            {
                let rows: Vec<String> = rep.holds.iter().map(|(n, v)| format!("{{\"input\": {}, \"value\": {}}}", json_str(n), u8::from(*v))).collect();
                format!("[{}]", rows.join(", "))
            },
            {
                let rows: Vec<String> = rep.resets_given.iter().map(|(n, v)| format!("{{\"input\": {}, \"inactive\": {}}}", json_str(n), u8::from(*v))).collect();
                format!("[{}]", rows.join(", "))
            },
            rep.name_pairs,
            {
                let rows: Vec<String> = rep.name_pairs_rejected.iter().map(|(g, r)| format!("{{\"golden\": {}, \"revised\": {}}}", json_str(g), json_str(r))).collect();
                format!("[{}]", rows.join(", "))
            },
            {
                let rows: Vec<String> = rep.free_enables.iter().map(|g| json_str(g)).collect();
                format!("[{}]", rows.join(", "))
            },
            pairs(&rep.causes),
            pairs(&rep.follows),
            pairs(&rep.unexplained),
            rep.unattributed,
            rep.attribution_skipped,
            renumbered.as_ref().map_or("null".to_string(), |n| {
                let range = |d: &(i64, i64)| format!("[{}, {}]", d.0, d.1);
                let out: Vec<String> = n.out_of_range.iter().map(|(b, d)| format!("{{\"bit\": {}, \"declared\": {}}}", json_str(b), range(d))).collect();
                format!(
                    "{{\"translated\": {}, \"out_of_range\": [{}], \"name_taken\": {}}}",
                    pairs_as(&n.translated, "declared", "elaborated"),
                    out.join(", "),
                    pairs_as(&n.name_taken, "bit", "would_be")
                )
            }),
            {
                let e = &rep.sat;
                format!(
                    "{{\"engine\": {}, \"proved\": {}, \"structural\": {}, \"disproved\": {}, \"gave_up\": {}, \"resimulated\": {}, \"bdd_checked\": {}, \"bdd_unchecked\": {}}}",
                    json_str(rep.refine.name()),
                    e.proved,
                    e.structural,
                    e.disproved,
                    e.gave_up,
                    e.resimulated,
                    e.bdd_checked,
                    e.bdd_unchecked
                )
            }
        );
        with_report_path(&s, opt(args, "-o").as_deref())
    } else {
        let mut s = format!("vyges-lec map — {} {head}\n", if one { "ONE-TO-ONE ✓ " } else { "PARTIAL ✗ " });
        if let Some(n) = &renumbered {
            s += &format!("  ranges      {} revised port bit(s) renumbered by their declared range\n", n.translated.len());
            for (b, d) in &n.out_of_range {
                s += &format!("  out of range revised {b}  (declared [{}:{}]; left as written)\n", d.0, d.1);
            }
            for (b, t) in &n.name_taken {
                s += &format!("  name taken  revised {b} -> {t}  (another net has it; left as written)\n");
            }
        }
        for (k, v) in &rep.mapped {
            s += &format!("  mapped      {k} -> {v}\n");
        }
        for (k, v) in &rep.inverted {
            s += &format!("  inverted    {k} -> {v}  (stores the complement: clear and preset swapped)\n");
        }
        for (k, v) in &rep.duplicated {
            s += &format!("  duplicated  {k} -> {}\n", v.join(" "));
        }
        for (a, b) in &rep.ambiguous {
            s += &format!("  ambiguous   {} -> {}\n", a.join(" "), b.join(" "));
        }
        for (a, b) in &rep.tied_by_name {
            s += &format!("  tied by name {} -> {}  (proved class, same names on both sides; paired by name)\n", a.join(" "), b.join(" "));
        }
        let why = |d: bool| if d { "candidate disproved" } else { "no candidate" };
        for (k, d) in &rep.unmatched_golden {
            s += &format!("  unmatched   golden  {k}  ({})\n", why(*d));
        }
        for (k, d) in &rep.unmatched_revised {
            s += &format!("  unmatched   revised {k}  ({})\n", why(*d));
        }
        for x in &rep.undecided {
            s += &format!("  undecided   {} {}\n", side(x.side), x.instance);
        }
        for x in &rep.unobserved {
            s += &format!("  unobserved  {} {}  (no connected output)\n", side(x.side), x.instance);
        }
        for x in &rep.undriven {
            s += &format!("  undriven    {} {}  (read by register logic, driven by nothing: a free input of this design alone)\n", side(x.side), x.name);
        }
        for (n, v) in &rep.reset_inputs {
            s += &format!("  reset input {n}  (simulation holds it active {RESET} cycle(s), then at {})\n", u8::from(*v), RESET = map::RESET_CYCLES);
        }
        if rep.refine != map::Refine::Bdd {
            let e = &rep.sat;
            s += &format!(
                "  refine      {}: {} proved, {} structural, {} disproved, {} over the conflict limit (undecided), {} resimulation(s)\n",
                rep.refine.name(),
                e.proved,
                e.structural,
                e.disproved,
                e.gave_up,
                e.resimulated
            );
            if rep.refine == map::Refine::Both {
                s += &format!("  refine      bdd re-check: {} class(es) agree, {} member(s) over the BDD budget\n", e.bdd_checked, e.bdd_unchecked);
            }
        }
        for (n, v) in &rep.holds {
            s += &format!("  hold        {n} = {}  (--hold: candidate simulation only; the proof keeps it free)\n", u8::from(*v));
        }
        for (n, v) in &rep.resets_given {
            s += &format!("  reset given {n}, inactive {}  (--reset: candidate simulation only)\n", u8::from(*v));
        }
        if rep.name_pairs > 0 {
            s += &format!(
                "  by name     {} candidate pair(s) proposed by name among never-toggling registers, {} disproved (proved like any other)\n",
                rep.name_pairs,
                rep.name_pairs_rejected.len()
            );
        }
        for (g, r) in &rep.name_pairs_rejected {
            s += &format!("  name split  {g} / {r}  (same name, disproved)\n");
        }
        for g in &rep.free_enables {
            s += &format!("  free enable {g}  (simulation drives this clock gate's enable at random; the proof uses the real one)\n");
        }
        for x in &rep.cut {
            s += &format!("  cut         {} {}  (a latch or memory, cut as check cuts it: paired by instance name, not proved)\n", side(x.side), x.instance);
        }
        if !rep.causes.is_empty() || !rep.follows.is_empty() || !rep.unexplained.is_empty() || rep.attribution_skipped {
            s += &format!(
                "  where the difference starts: {} cause(s); {} pair(s) differ only through them; {} pair(s) unexplained; {} register(s) not attributed{}\n",
                rep.causes.len(),
                rep.follows.len(),
                rep.unexplained.len(),
                rep.unattributed,
                if rep.attribution_skipped { " (skipped: too many unmatched registers)" } else { "" }
            );
            for (g, r) in &rep.causes {
                s += &format!("  cause       {g} ~ {r}  (next-state logic differs with what it reads assumed equal)\n");
            }
            for (g, r) in &rep.unexplained {
                s += &format!("  unexplained {g} ~ {r}  (differs, and reads a register left unpaired)\n");
            }
        }
        s
    };
    match opt(args, "-o") {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, &text) {
                die(&format!("{p}: {e}"));
            }
            eprintln!("wrote {p}");
            if json {
                print!("{text}");
            }
        }
        None => print!("{text}"),
    }
    if args.iter().any(|a| a == "--fail-on-diff") && !one {
        exit(3);
    }
}

/// `check`'s engine when `--engine` is not given: ABC when the build has it. The BDD engine is exact
/// but did not finish a real core (picorv32, >300 s) that ABC proves in a fraction of a second; a
/// build without ABC has only the BDD engine.
const DEFAULT_ENGINE: &str = if cfg!(feature = "abc") { "abc" } else { "bdd" };

fn die(msg: &str) -> ! {
    diag!("error: {msg}");
    exit(1);
}

#[cfg(test)]
mod tests {
    /// ABC is `check`'s default exactly when it is built in (the released binary); without it the
    /// default is the only engine there is.
    #[test]
    fn the_default_engine_is_abc_when_built_in() {
        #[cfg(feature = "abc")]
        assert_eq!(super::DEFAULT_ENGINE, "abc");
        #[cfg(not(feature = "abc"))]
        assert_eq!(super::DEFAULT_ENGINE, "bdd");
    }

    /// The map file is a JSON object `sdc diff --map` can read: names with quotes and backslashes
    /// are escaped, keys in order, an empty map is `{}`.
    #[test]
    fn the_map_file_is_json() {
        let mut m = std::collections::BTreeMap::new();
        assert_eq!(super::map_json(&m), "{}\n");
        m.insert("b\\x".to_string(), "u\"2".to_string());
        m.insert("a[0]".to_string(), "u1".to_string());
        let v: serde_json::Value = serde_json::from_str(&super::map_json(&m)).expect("valid JSON");
        assert_eq!(v["a[0]"], "u1");
        assert_eq!(v["b\\x"], "u\"2");
        assert!(super::map_json(&m).find("a[0]") < super::map_json(&m).find("b\\"));
    }

    /// Every command `main` dispatches has its own entry in the descriptor, and the thread block
    /// is loom's, not the placeholder: an agent reading `--describe` sees the whole surface.
    #[test]
    fn the_descriptor_describes_every_command() {
        let d = super::describe();
        // `check` is the main invocation; every other command is a `tools[]` entry `lec.<command>`
        assert!(d.contains(r#""args_template": ["check","#), "check is not the main invocation");
        for c in super::COMMANDS.iter().filter(|c| **c != "check") {
            assert!(d.contains(&format!("\"name\": \"lec.{c}\"")), "no descriptor entry for `{c}`");
        }
        assert!(!d.contains("@THREADS@"), "the threads placeholder was not filled");
        assert!(d.contains("\"parallel\": false"), "{d}");
    }
}

#[cfg(test)]
mod descriptor_args_tests {
    use super::DESCRIBE;
    /// Every advertised input reaches the command line, and every command-line token is
    /// advertised -- for the main operation and each `tools[]` entry. `vyges mcp` builds the
    /// argv from these and refuses an argument the template would drop; 0.1.51 shipped inputs
    /// that never arrived (ifp's die area, ppl's layers, fin's rules).
    #[test]
    fn every_advertised_input_reaches_the_command_line() {
        use std::collections::BTreeSet;
        let d: serde_json::Value = serde_json::from_str(DESCRIBE).expect("descriptor is valid JSON");
        let mut ops = vec![d.clone()];
        ops.extend(d["tools"].as_array().cloned().unwrap_or_default());
        for op in &ops {
            let inv = &op["invocation"];
            let mut used: BTreeSet<String> = inv["args_template"]
                .as_array()
                .expect("an args_template")
                .iter()
                .filter_map(|t| t.as_str())
                .filter(|t| t.starts_with('{') && t.ends_with('}'))
                .map(|t| t[1..t.len() - 1].to_string())
                .collect();
            if let Some(o) = inv.get("optional") {
                let o = o.as_array().expect("invocation.optional is an array of {arg, flag}");
                used.extend(o.iter().map(|x| x["arg"].as_str().expect("an arg").to_string()));
            }
            let props: BTreeSet<String> = op["inputs"]["properties"]
                .as_object()
                .expect("inputs.properties")
                .keys()
                .cloned()
                .collect();
            assert_eq!(used, props, "{}: command line vs advertised inputs", op["name"]);
        }
    }
}
