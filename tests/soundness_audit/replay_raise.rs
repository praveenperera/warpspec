//! An error TLC raises while it expands a state, here an invariant that fails to evaluate on
//! a successor, makes it expand that state again with its call-stack tool
//! (`ModelChecker.modelCheckImpl` calling `doNext(predErrState)`), and the first error that
//! replay throws gives the exit: 75 for a core evaluation error, 255 for a standard module's
//! and 14 for a false `Assert`. The replay finds the failing successor seen, so a sibling
//! after it decides, whichever class the first error had; a false check ends the replay under
//! breadth-first search and is passed over under `-continue`, which otherwise exits with the
//! first error's own class (14 for a false `Assert`, 255 for any other). Every compiled
//! backend once exited 76 here and tier 0 refused a module's sibling or a false `Assert`'s.
//! TLC 2026.11.28, `-workers 1`, gave each code below

use std::path::Path;

use serde_json::Value;

use crate::harness::AUTO_COLD;
use crate::support::{check, tlc, write_spec};

/// The checks a case runs, in [`RUNS`]' order
const RUNS: [&str; 6] = ["interp", AUTO_COLD, "jit", "compact", "spill", "rustc"];

/// The backends `warpspec tlc -continue` runs a case on, in this order
const CONTINUE: [&str; 4] = ["interp", AUTO_COLD, "jit", "rustc"];

/// One spec of the replay: `x` starts at 0 and steps by `next`, `inv` raising as it says
struct Case {
    name: &'static str,
    /// Definitions before Init, which `cfg` and `next` may name
    defs: &'static str,
    next: &'static str,
    inv: String,
    /// Lines the cfg adds
    cfg: &'static str,
    /// TLC's exit under breadth-first search and under `-continue`
    tlc: (i32, i32),
    /// For each of [`RUNS`] and then each of [`CONTINUE`]: `T` for TLC's exit, `R` for a
    /// refusal, where warpspec cannot tell TLC's
    runs: (&'static str, &'static str),
}

/// A core evaluation error, a standard module's and a false `Assert`
const CORE: &str = "<<1>>[2] = 1";
const MODULE: &str = "x \\div 0 = 1";
const ASSERT: &str = "Assert(FALSE, \"boom\")";
const TWO: &str = "x' = 1 \\/ x' = 2";
const THREE: &str = "x' = 1 \\/ x' = 2 \\/ x' = 3";

/// `inv` raising `at[i]` on x = i + 1
fn inv(at: &[&str]) -> String {
    let arms: String = at
        .iter()
        .enumerate()
        .map(|(i, e)| format!("IF x = {} THEN {e} ELSE ", i + 1))
        .collect();
    format!("{arms}TRUE")
}

fn case(name: &'static str, next: &'static str, at: &[&str], tlc: (i32, i32)) -> Case {
    Case {
        name,
        defs: "",
        next,
        inv: inv(at),
        cfg: "",
        tlc,
        runs: ("TTTTTT", "TTTT"),
    }
}

fn spec(c: &Case) -> (String, String) {
    let tla = format!(
        "---- MODULE {} ----\nEXTENDS Naturals, Sequences, FiniteSets, TLC\nVARIABLES x\n{}\nInit == x = 0\nNext == {}\nInv == {}\n====\n",
        c.name, c.defs, c.next, c.inv
    );
    let cfg = format!(
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{}",
        c.cfg
    );
    (tla, cfg)
}

/// The arguments of run `run` beside the backend, a spill directory under `dir`
fn run_args(run: &str, dir: &Path) -> (&'static str, Vec<String>) {
    let compact = ["--compact", "1024"].map(String::from).to_vec();
    match run {
        "compact" => ("jit", compact),
        "spill" => {
            let spill = dir.join("spill").to_string_lossy().into_owned();
            ("jit", [compact, vec!["--spill".into(), spill]].concat())
        }
        "interp" => ("interp", vec!["--no-cache".into()]),
        "jit" => ("jit", Vec::new()),
        "rustc" => ("rustc", Vec::new()),
        _ => (AUTO_COLD, Vec::new()),
    }
}

/// The counts where the search stopped: the compiled runner's, else tier 0's
fn stopped(v: &Value) -> &Value {
    ["stats", "stopped_bfs", "compiled_bfs"]
        .into_iter()
        .map(|k| &v[k])
        .find(|s| !s.is_null())
        .unwrap_or(&Value::Null)
}

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().filter_map(|s| s["vars"]["x"].as_i64()).collect())
        .unwrap_or_default()
}

/// Checks `c` on every run under breadth-first search and under `warpspec tlc -continue`,
/// with TLC's totals and trace where `counts` gives them: (generated, distinct)
fn assert_case(c: &Case, counts: Option<(u64, u64)>) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = spec(c);
    let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
    for (run, want) in RUNS.into_iter().zip(c.runs.0.bytes()) {
        if run == "rustc" && !crate::harness::test_rustc_enabled() {
            continue;
        }
        let at = format!("{} on {run}", c.name);
        let (backend, extra) = run_args(run, dir.path());
        let (code, v) = check(&p, &f, backend, &extra);
        if want == b'R' {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for answer in ["stats", "stopped_bfs", "violation", "trace"] {
                assert!(v[answer].is_null(), "{answer}: {at}: {v}");
            }
            continue;
        }
        assert_eq!(code, Some(c.tlc.0), "{at}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
        // TLC traces the error to the first successor it raised on
        assert_eq!(xs(&v), [0, 1], "{at}: {v}");
        if let Some((generated, distinct)) = counts {
            let s = stopped(&v);
            assert_eq!(s["generated"], generated, "{at}: {v}");
            assert_eq!(s["distinct"], distinct, "{at}: {v}");
            assert_eq!(s["depth"], 2, "{at}: {v}");
        }
    }
    for (backend, want) in CONTINUE.into_iter().zip(c.runs.1.bytes()) {
        if backend == "rustc" && !crate::harness::test_rustc_enabled() {
            continue;
        }
        let (code, text) = tlc(dir.path(), backend, &["-continue", c.name]);
        let at = format!("{} -continue on {backend}", c.name);
        match want {
            b'R' => assert_eq!(code, Some(1), "{at}: {text}"),
            _ => assert_eq!(code, Some(c.tlc.1), "{at}: {text}"),
        }
    }
}

/// An argument can raise before the witness reaches the print.
#[test]
fn a_deferred_print_preserves_its_argument_error() {
    for (name, defs, arg) in [
        (
            "PrintBadKey",
            "F == [i \\in 1..2 |-> i]\nASSUME F = F",
            r#"F["a"]"#,
        ),
        (
            "PrintBadMember",
            "X == [k : 1..2]\nASSUME X = X",
            r"3 \in X",
        ),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
{defs}
Init == x = 0
Next == x' = x /\ PrintT({arg})
===="
        );
        let (p, f) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        for backend in [AUTO_COLD, "jit", "interp"] {
            let (code, v) = check(&p, &f, backend, &[]);
            assert_eq!(code, Some(75), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
            let totals = stopped(&v);
            assert_eq!(
                [&totals["generated"], &totals["distinct"], &totals["depth"]],
                [1, 1, 1],
                "{v}"
            );
            assert_eq!(xs(&v), [0], "{v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{v}");
        }
    }
}

/// The sibling after the failing successor decides, whatever class the first error had
#[test]
fn a_sibling_tlcs_replay_meets_gives_the_exit() {
    for c in [
        case("RaiseModuleThenCore", TWO, &[MODULE, CORE], (75, 75)),
        case("RaiseCoreThenModule", TWO, &[CORE, MODULE], (255, 255)),
        case("RaiseAssertThenCore", TWO, &[ASSERT, CORE], (75, 75)),
        case("RaiseCoreThenAssert", TWO, &[CORE, ASSERT], (14, 14)),
    ] {
        // x = 0 and its successor 1 generated, and 2, which the replay keeps, counted
        assert_case(&c, Some((2, 3)));
    }
    // of two siblings that raise, the first the replay meets
    assert_case(
        &case("RaiseThree", THREE, &[CORE, MODULE, ASSERT], (255, 255)),
        None,
    );
}

/// `--coverage` and `--dump-dot` total the search before the replay, which still gives the
/// exit and counts the state it keeps
#[test]
fn diagnostics_keep_the_replay_and_its_totals() {
    let c = case("DiagnosedReplay", TWO, &[CORE, MODULE], (255, 255));
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = spec(&c);
    let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
    let dot = dir.path().join("graph.dot").to_string_lossy().into_owned();
    for extra in [
        vec!["--coverage".to_string()],
        vec!["--dump-dot".into(), dot],
    ] {
        let at = format!("{} on jit {extra:?}", c.name);
        let (code, v) = check(&p, &f, "jit", &extra);
        assert_eq!(code, Some(255), "{at}: {v}");
        assert_eq!(xs(&v), [0, 1], "{at}: {v}");
        let s = stopped(&v);
        assert_eq!(
            (&s["generated"], &s["distinct"]),
            (&2.into(), &3.into()),
            "{at}: {v}"
        );
    }
}

/// `-continue` reports a false invariant its replay passes over, with the trace to it, and
/// queues the state, as TLC does before it exits with the error's own class; a state the
/// constraint drops is still checked and reported, but never queued
#[test]
fn continue_reports_a_violation_its_replay_passes_over() {
    let kept = Case {
        inv: format!("IF x = 1 THEN {ASSERT} ELSE x # 2"),
        ..case("PassedOver", TWO, &[], (76, 14))
    };
    let dropped = Case {
        defs: "Keep == x # 2",
        inv: kept.inv.clone(),
        cfg: "CONSTRAINT Keep\n",
        ..case("PassedOverDropped", TWO, &[], (76, 14))
    };
    let totals = [
        (
            &kept,
            "2 states generated, 3 distinct states found, 1 states left on queue.",
        ),
        (
            &dropped,
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ),
    ];
    for (c, want) in totals {
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = spec(c);
        write_spec(dir.path(), c.name, &tla, &cfg);
        for backend in crate::harness::active_backends(&CONTINUE) {
            let (code, text) = tlc(dir.path(), backend, &["-continue", c.name]);
            let at = format!("{} -continue on {backend}", c.name);
            assert_eq!(code, Some(14), "{at}: {text}");
            let violated = text
                .split("Error: Invariant Inv is violated.")
                .nth(1)
                .unwrap_or_else(|| panic!("{at} reports the violation: {text}"));
            let trace: Vec<&str> = violated
                .lines()
                .filter(|l| l.starts_with("x = "))
                .take(2)
                .collect();
            assert_eq!(trace, ["x = 0", "x = 2"], "{at}: {text}");
            assert!(text.contains(want), "{at}: {text}");
        }
    }
}

/// A model with TLC's runtime operators halts at its first failure, admitting no successor
/// after it, so the replay finds a later sibling new, as TLC does, rather than seen
#[test]
fn a_runtime_models_replay_checks_the_siblings_after_its_failure() {
    let c = Case {
        inv: format!(
            "IF x = 1 THEN {CORE} ELSE IF x = 2 /\\ TLCGet(\"level\") = 2 THEN {MODULE} ELSE TRUE"
        ),
        // compiled -continue declines runtime operators while interp and AUTO_COLD answer
        runs: ("TTTTTT", "TTRR"),
        ..case("RuntimeSibling", TWO, &[], (255, 255))
    };
    assert_case(&c, Some((2, 3)));

    // the failing successor is already seen. Fingerprinting the next
    // sibling during replay gives the exit, not the invariant's division
    for (expr, exit) in [(r"1 \div 0", 255), (r"{1} \cup 2", 75)] {
        let dir = tempfile::tempdir().unwrap();
        let tla = format!(
            r#"---- MODULE ReplayView ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ /\ x' = 1 /\ PrintT("one")
        \/ /\ x' = 2 /\ PrintT("two")
        \/ /\ x' = 3 /\ PrintT("three")
Inv == IF x = 2 THEN 1 \div (x - 2) = 0 ELSE TRUE
V == IF x = 3 THEN {expr} ELSE x
====
"#
        );
        let (p, f) = write_spec(
            dir.path(),
            "ReplayView",
            &tla,
            "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, v) = check(&p, &f, backend, &[]);
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped", "{v}");
                assert!(v["trace"].is_null() && v["stats"].is_null(), "{v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{v}");
                continue;
            }
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(xs(&v), [0, 2], "{v}");
            let totals = stopped(&v);
            assert_eq!(totals["generated"], 3, "{v}");
            assert_eq!(totals["distinct"], 3, "{v}");
            assert_eq!(totals["queue"], 1, "{v}");
            assert_eq!(
                v["prints"],
                serde_json::json!([
                    "\"one\"",
                    "\"two\"",
                    "\"one\"",
                    "\"two\"",
                    "\"one\"",
                    "\"two\"",
                    "\"three\""
                ]),
                "{v}"
            );
        }
    }
}

/// An invariant's error on a successor the constraint prunes stops `--continue` with the
/// error's own class, as it does without `--continue` and as TLC's `-continue` does
#[test]
fn continue_stops_at_a_pruned_successors_error_with_its_class() {
    for (name, error, want) in [
        ("PrunedCore", CORE, 75),
        ("PrunedModule", MODULE, 255),
        ("PrunedAssert", ASSERT, 14),
    ] {
        let c = Case {
            defs: "Keep == x # 1",
            inv: format!("IF x = 1 THEN {error} ELSE TRUE"),
            cfg: "CONSTRAINT Keep\n",
            ..case(name, TWO, &[], (want, want))
        };
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = spec(&c);
        let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
        for backend in ["interp", "jit"] {
            let (code, v) = check(&p, &f, backend, &["--continue".to_string()]);
            assert_eq!(code, Some(want), "{name} --continue on {backend}: {v}");
        }
        for backend in crate::harness::active_backends(&CONTINUE) {
            let (code, text) = tlc(dir.path(), backend, &["-continue", c.name]);
            assert_eq!(code, Some(want), "{name} -continue on {backend}: {text}");
        }
    }
}

/// `-continue` reports the violations it met before an invariant's error on a pruned
/// successor, then stops with that error's own class, as TLC's does (3 generated, 2
/// distinct), and so does `check --continue`, naming the violation before the stop
#[test]
fn continue_keeps_the_violations_before_a_pruned_successors_error() {
    for (name, error, want) in [
        ("EarlierCore", CORE, 75),
        ("EarlierModule", MODULE, 255),
        ("EarlierAssert", ASSERT, 14),
    ] {
        let c = Case {
            defs: "Keep == x < 2",
            inv: format!("IF x = 2 THEN {error} ELSE x # 1"),
            cfg: "CONSTRAINT Keep\n",
            ..case(name, "x' = x + 1", &[], (want, want))
        };
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = spec(&c);
        let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
        for backend in ["interp", "jit"] {
            let (code, v) = check(&p, &f, backend, &["--continue".to_string()]);
            let at = format!("{name} --continue on {backend}: {v}");
            assert_eq!(code, Some(want), "{at}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}");
            assert_eq!(
                v["invariants_before_stop"],
                serde_json::json!(["Inv"]),
                "{at}"
            );
            let found: Vec<_> = v["violations"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}"))
                .iter()
                .map(|f| (f["kind"].as_str().unwrap_or_default(), xs(f)))
                .collect();
            assert_eq!(
                found,
                [("invariant", vec![0, 1]), ("evaluation", vec![0, 1, 2])],
                "{at}"
            );
            let s = stopped(&v);
            assert_eq!([&s["generated"], &s["distinct"]], [3, 2], "{at}");
        }
        for backend in crate::harness::active_backends(&CONTINUE) {
            let (code, text) = tlc(dir.path(), backend, &["-continue", c.name]);
            let at = format!("{name} -continue on {backend}: {text}");
            assert_eq!(code, Some(want), "{at}");
            let violated = text.find("Error: Invariant Inv is violated.");
            let failed = text.find("Error: Evaluating invariant Inv failed.");
            assert!(violated.is_some() && violated < failed, "{at}");
            assert!(
                text.contains(
                    "3 states generated, 2 distinct states found, 0 states left on queue."
                ),
                "{at}"
            );
        }
    }
}

/// One state's first successor fails InvA and its second makes InvB raise. TLC `-continue`
/// reports the violation with its trace, then the error with its own, and stops with exit 255
/// at 3 generated, 3 distinct and 1 on the queue
#[test]
fn continue_keeps_a_violation_before_its_siblings_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(
        dir.path(),
        "KeptThenRaise",
        "---- MODULE KeptThenRaise ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\\ (x' = 1 \\/ x' = 2)
InvA == x # 1
InvB == x = 2 => <<1>>[2] = 1
====
",
        "INIT Init\nNEXT Next\nINVARIANTS InvA InvB\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&p, &f, backend, &["--continue".to_string()]);
        let at = format!("{backend}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["error"]["invariant"], "InvB", "{at}");
        let found: Vec<_> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("{at}"))
            .iter()
            .map(|f| (f["name"].as_str().unwrap_or_default(), xs(f)))
            .collect();
        assert_eq!(found, [("InvA", vec![0, 1]), ("InvB", vec![0, 2])], "{at}");
        let s = stopped(&v);
        assert_eq!(
            [&s["generated"], &s["distinct"], &s["queue"]],
            [3, 3, 1],
            "{at}"
        );
    }
}

/// A sibling the replay finds seen, or one generated before the failing successor, raises
/// nothing in it; a pruned sibling's invariant raises in it, as TLC checks those every time
#[test]
fn only_a_sibling_the_replay_checks_raises_in_it() {
    let seen = Case {
        defs: "V == x % 2",
        cfg: "VIEW V\n",
        // --compact and --spill refuse a VIEW
        runs: ("TTTRRT", "TTTT"),
        ..case("SeenByView", TWO, &[CORE, MODULE], (76, 255))
    };
    let before = case(
        "SiblingBefore",
        "x' = 2 \\/ x' = 1",
        &[CORE, "TRUE"],
        (76, 255),
    );
    let pruned = Case {
        defs: "Small == x # 2",
        cfg: "CONSTRAINT Small\n",
        ..case("PrunedSibling", TWO, &[CORE, MODULE], (255, 255))
    };
    for c in [seen, before, pruned] {
        assert_case(&c, None);
    }
}

/// A false check ends the replay under breadth-first search, and `-continue` passes over it
/// to the next sibling, or exits with the first error's own class
#[test]
fn a_false_check_ends_the_replay_unless_continuing() {
    for c in [
        case("FalseSibling", TWO, &[CORE, "FALSE"], (76, 255)),
        case(
            "FalseThenModule",
            THREE,
            &[CORE, "FALSE", MODULE],
            (76, 255),
        ),
        case("FalseThenAssert", THREE, &[CORE, "FALSE", ASSERT], (76, 14)),
    ] {
        assert_case(&c, None);
    }
    // a [][A]_v conjunct: -continue checks no PROPERTY, and --compact/--spill skip liveness
    let property = |name, body, at: &[&str], tlc, bfs| Case {
        defs: body,
        cfg: "PROPERTY P\n",
        runs: (bfs, "RRRR"),
        ..case(name, THREE, at, tlc)
    };
    for c in [
        property(
            "PropertyRaises",
            "P == [][IF x' = 2 THEN x \\div 0 = 1 ELSE TRUE]_x",
            &[CORE],
            (255, 255),
            "TTTTTT",
        ),
        property(
            "PropertyFalse",
            "P == [][x' # 2]_x",
            &[CORE],
            (76, 255),
            "TTTTTT",
        ),
        property(
            "PropertyFalseThenAssert",
            "P == [][x' # 2]_x",
            &[CORE, "TRUE", ASSERT],
            (76, 14),
            "TTTTTT",
        ),
    ] {
        assert_case(&c, None);
    }
}

/// The trace ends in the first action. TLC meets the later error during replay,
/// not during recovery, even when the two actions have the same name
#[test]
fn an_error_computing_a_later_successor_raises_in_the_replay() {
    let core = case("NextCore", "x' = 1 \\/ x' = <<1>>[2]", &[MODULE], (75, 75));
    let later = Case {
        defs: "One == x' = 1\nByZero == x' = x \\div 0",
        ..case("NextLater", "One \\/ ByZero", &[CORE], (255, 255))
    };
    let module = case(
        "NextModule",
        "x' = 1 \\/ x' = x \\div 0",
        &[CORE],
        (255, 255),
    );
    let assert = case(
        "NextAssert",
        "x' = 1 \\/ (Assert(FALSE, \"b\") /\\ x' = 2)",
        &[CORE],
        (14, 14),
    );
    for c in [module, later, core, assert] {
        assert_case(&c, Some((2, 2)));
    }
}

/// With nothing else in the replay, breadth-first search exits 76 for an invariant's error
/// on a later state, and `-continue` with the error's own class: 14 for a false `Assert`, 255
/// for any other. A forced compiled search declines the cardinality of an infinite set, which
/// the default backend answers on the interpreter
#[test]
fn continue_exits_with_the_errors_own_class() {
    let errors = [
        ("OwnAssert", ASSERT, (76, 14)),
        ("OwnCore", CORE, (76, 255)),
        ("OwnRecord", "[a |-> 1].b = 1", (76, 255)),
        ("OwnChoose", "(CHOOSE y \\in {} : TRUE) = 1", (76, 255)),
        ("OwnDiv", MODULE, (76, 255)),
        ("OwnMod", "x % 0 = 1", (76, 255)),
        ("OwnHead", "Head(<<>>) = 1", (76, 255)),
        ("OwnTail", "Tail(<<>>) = <<>>", (76, 255)),
        ("OwnSubSeq", "SubSeq(<<1>>, 0, 1) = <<>>", (76, 255)),
        ("OwnDomain", "[i \\in 1..2 |-> i][3] = 1", (76, 255)),
        ("OwnCompare", "\"a\" < 1", (76, 255)),
        ("OwnIf", "IF 1 THEN TRUE ELSE FALSE", (76, 255)),
        ("OwnCase", "CASE x = 7 -> TRUE", (76, 255)),
        ("OwnSubset", "{1} \\subseteq 1", (76, 255)),
        ("OwnString", "x = \"a\"", (76, 255)),
        ("OwnInfinite", "Cardinality(Nat) = 1", (76, 255)),
        ("OwnNotBoolean", "1", (76, 255)),
    ];
    for (name, e, tlc) in errors {
        let mut own = case(name, "x' = 1", &[e], tlc);
        if name == "OwnInfinite" {
            own.runs = ("TTRRRR", "TTRR");
        }
        assert_case(&own, Some((2, 2)));
    }
}

/// An invariant that is no Boolean is an error of TLC's `Assert.fail` like any other, on a
/// successor a constraint prunes too, where TLC's replay evaluates the invariant again. TLC
/// tests the value once its evaluation has returned, so no expression is left on its call stack
#[test]
fn an_invariant_that_is_no_boolean_is_placed_in_the_replay() {
    let pruned = |name, defs, cfg| Case {
        defs,
        cfg,
        ..case(name, TWO, &["TRUE", "5"], (75, 75))
    };
    // 0 and 1 are kept, and 2, which raises, is generated but pruned
    for c in [
        pruned("PrunedNotBoolean", "Keep == x # 2", "CONSTRAINT Keep\n"),
        pruned(
            "ActionPrunedNotBoolean",
            "Keep == x' # 2",
            "ACTION_CONSTRAINT Keep\n",
        ),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = spec(&c);
        let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
        for run in crate::harness::active_backends(&RUNS) {
            let at = format!("{} on {run}", c.name);
            let (backend, extra) = run_args(run, dir.path());
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0, 2], "{at}: {v}");
            let s = stopped(&v);
            let counts = ["generated", "distinct", "depth"].map(|k| s[k].as_u64());
            assert_eq!(counts, [3, 2, 2].map(Some), "{at}: {v}");
        }
        for backend in crate::harness::active_backends(&CONTINUE) {
            for (extra, reports) in [(None, 1), (Some("-continue"), 2)] {
                let args: Vec<_> = extra.into_iter().chain([c.name]).collect();
                let (code, text) = tlc(dir.path(), backend, &args);
                let at = format!("{} {extra:?} on {backend}", c.name);
                assert_eq!(code, Some(75), "{at}: {text}");
                assert!(
                    text.contains("    The error call stack is empty."),
                    "{at}: {text}"
                );
                let named = text.matches("Evaluating invariant Inv failed.").count();
                assert_eq!(named, reports, "{at}: {text}");
            }
        }
    }
    // of two siblings, the one TLC's replay meets gives the exit, whichever is no Boolean
    for c in [
        case("RaiseModuleThenNotBoolean", TWO, &[MODULE, "5"], (75, 75)),
        case("RaiseNotBooleanThenModule", TWO, &["5", MODULE], (255, 255)),
    ] {
        assert_case(&c, Some((2, 3)));
    }
}

/// The backends a `--dfid` case runs on
const DFID: [&str; 4] = ["interp", AUTO_COLD, "jit", "rustc"];

enum DfidStop {
    Invariant(i32),
    /// TLC exits 255 (`next_evaluation`); compiled DFID declines the incomplete action vector
    /// (exit 1 `unsupported`)
    NextErrorCompiledUnsupported,
}

fn assert_dfid(name: &str, tla: &str, cfg: &str, depth: u32, want: DfidStop) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(dir.path(), name, tla, cfg);
    let extra = ["--dfid".to_string(), depth.to_string()];
    for backend in crate::harness::active_backends(&DFID) {
        let at = format!("{name} --dfid {depth} on {backend}");
        let (code, v) = check(&p, &f, backend, &extra);
        match want {
            DfidStop::Invariant(want) => {
                assert_eq!(code, Some(want), "{at}: {v}");
                assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
                assert_eq!(xs(&v), [0, 1], "{at}: {v}");
            }
            DfidStop::NextErrorCompiledUnsupported if matches!(backend, "jit" | "rustc") => {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            }
            DfidStop::NextErrorCompiledUnsupported => {
                assert_eq!(code, Some(255), "{at}: {v}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
    }
}

/// TLC's depth-first search replays the state an invariant raised beside at the top of the
/// next level, with its stop cleared, so the first check that fails in the replay records its
/// own code (`DFIDModelChecker.doNext`): 12 for a false invariant on a sibling, kept or pruned,
/// 76 for one that raises, whatever its class, and 255 for any error computing a later action
/// or evaluating a CONSTRAINT on a later successor,
/// a false `Assert` too. It ran no replay at its last level, which keeps 76, and an error
/// later in the same action is met before any of that action's successors is checked
#[test]
fn dfid_exits_with_the_first_check_its_replay_fails() {
    for (name, defs, next, inv, cfg, want) in [
        // a quiet replay keeps EC 2111
        (
            "DfidQuiet",
            "",
            "x' = 1",
            format!("IF x = 1 THEN {CORE} ELSE TRUE"),
            "",
            DfidStop::Invariant(76),
        ),
        // a false invariant on the sibling records EC 2110
        (
            "DfidSiblingFalse",
            "",
            TWO,
            format!("IF x = 1 THEN {CORE} ELSE x # 2"),
            "",
            DfidStop::Invariant(12),
        ),
        // and on a sibling the constraint prunes, which TLC checks all the same
        (
            "DfidPrunedFalse",
            "Keep == x # 2",
            TWO,
            format!("IF x = 1 THEN {CORE} ELSE x # 2"),
            "CONSTRAINT Keep\n",
            DfidStop::Invariant(12),
        ),
        // the sibling's error records EC 2111 again, where BFS exits 14
        (
            "DfidSiblingAssert",
            "",
            TWO,
            inv(&[CORE, ASSERT]),
            "",
            DfidStop::Invariant(76),
        ),
        (
            "DfidSiblingModule",
            "",
            TWO,
            inv(&[CORE, MODULE]),
            "",
            DfidStop::Invariant(76),
        ),
        // a later action that raises records EC 1000, whatever its class
        (
            "DfidNextModule",
            "A1 == x' = 1\nA2 == x' = x \\div 0",
            "A1 \\/ A2",
            format!("IF x = 1 THEN {CORE} ELSE TRUE"),
            "",
            DfidStop::Invariant(255),
        ),
        (
            "DfidNextAssert",
            "A1 == x' = 1\nA2 == Assert(FALSE, \"boom\") /\\ x' = 2",
            "A1 \\/ A2",
            format!("IF x = 1 THEN {CORE} ELSE TRUE"),
            "",
            DfidStop::Invariant(255),
        ),
        // the sibling's invariant raises in another action, where BFS exits 255
        (
            "DfidOtherAction",
            "A1 == x' = 1\nA2 == x' = 2",
            "A1 \\/ A2",
            inv(&[CORE, MODULE]),
            "",
            DfidStop::Invariant(76),
        ),
        // a false invariant before an error in the same action, which TLC computes first
        // (exit 255); compiled DFID declines the incomplete action vector (exit 1)
        (
            "DfidSameAction",
            "",
            "IF x = 0 THEN (x' = 1 \\/ x' = <<1>>[x + 2]) ELSE UNCHANGED x",
            "x # 1".to_string(),
            "",
            DfidStop::NextErrorCompiledUnsupported,
        ),
        // a CONSTRAINT raising on the sibling, which TLC evaluates after it checked the
        // successors before it, ends the replay (exit 255)
        (
            "DfidConstraintRaise",
            "Keep == IF x = 2 THEN <<1>>[2] = 1 ELSE TRUE",
            TWO,
            format!("IF x = 1 THEN {MODULE} ELSE TRUE"),
            "CONSTRAINT Keep\n",
            DfidStop::Invariant(255),
        ),
        // a call whose argument folds to 0 but reads x is one TLC action (`Tool.getActionsAppl`
        // splits only where SANY levels every argument constant), so the error computing its
        // second successor comes first (exit 255); its slots share the operator's name, and
        // compiled DFID declines the incomplete action vector (exit 1)
        (
            "DfidStateArgument",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nStep(p) == A1 \\/ A2",
            "Step(IF TRUE THEN 0 ELSE x)",
            "x # 1".to_string(),
            "",
            DfidStop::NextErrorCompiledUnsupported,
        ),
    ] {
        let c = Case {
            defs,
            inv,
            cfg,
            ..case(name, next, &[], (0, 0))
        };
        let (tla, cfg) = spec(&c);
        assert_dfid(name, &tla, &cfg, 3, want);
    }
}

/// TLC evaluates the CONSTRAINT on each successor of an action in turn, after it checked the
/// ones before it, so the invariant x = 1 violates stops the search before the CONSTRAINT
/// raises on x = 2 of the same action. TLC 2026.11.28, `-workers 1 -dfid 2`: exit 12, trace
/// x = 0, x = 1
#[test]
fn dfid_checks_a_successor_before_a_later_constraint_raises() {
    let c = Case {
        defs: "Keep == IF x = 2 THEN 1 \\div 0 = 1 ELSE TRUE",
        inv: "x # 1".to_string(),
        cfg: "CONSTRAINT Keep\n",
        ..case(
            "DfidLateConstraint",
            "\\E i \\in 1..(IF x = 0 THEN 10 ELSE 1) : x' = i",
            &[],
            (0, 0),
        )
    };
    let (tla, cfg) = spec(&c);
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
    for depth in [2, 3] {
        let extra = ["--dfid".to_string(), depth.to_string()];
        for backend in crate::harness::active_backends(&DFID) {
            let at = format!("{} --dfid {depth} on {backend}", c.name);
            let (code, v) = check(&p, &f, backend, &extra);
            // compiled DFID declines an action whose constraint raises before the vector finishes
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(xs(&v), [0, 1], "{at}: {v}");
        }
    }
}

/// TLC splits Next into actions only through `\/`, `\E`, LET, a label, a call whose arguments
/// SANY levels constant and TLC evaluates with no state, and an INSTANCE without substitutions
/// (`Tool.getActions`, `getActionsAppl`); A2's error then comes first only inside the action
/// that holds A1. TLC 2026.11.28, `-workers 1 -dfid 2` and `-dfid 3`
#[test]
fn dfid_splits_next_as_tlc_does() {
    let sub = "---- MODULE DfidSub ----\nEXTENDS Naturals, Sequences\nVARIABLE y\nA1 == y' = 1\nA2 == y' = <<1>>[y + 2]\nNext == A1 \\/ A2\n====\n";
    for (name, defs, next, cfg, want) in [
        // a CONSTANT replaced by a constant definition splits: exit 12
        (
            "DfidReplacedByConstant",
            "CONSTANT K\nA1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nStep(p) == A1 \\/ A2\nZero == 0",
            "Step(K)",
            "CONSTANT K <- Zero\n",
            12,
        ),
        // SANY levels K constant and TLC folds the replacement without reading x
        (
            "DfidReplacedReadingState",
            "CONSTANT K\nA1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nStep(p) == A1 \\/ A2\nArg == IF TRUE THEN 0 ELSE x",
            "Step(K)",
            "CONSTANT K <- Arg\n",
            12,
        ),
        // TLC's evaluation of the replacement reads x and throws: exit 255
        (
            "DfidReplacedThrowing",
            "K == 0\nA1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nStep(p) == A1 \\/ A2\nArg == Len(<<x>>)",
            "Step(K)",
            "CONSTANT K <- Arg\n",
            255,
        ),
        // SANY levels the definition the cfg gives a value by its body: exit 255
        (
            "DfidValuedDefinition",
            "K == x\nA1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nStep(p) == A1 \\/ A2",
            "Step(K)",
            "CONSTANT K = 0\n",
            255,
        ),
        // exit 255 for each: a form TLC never splits, or a domain that reads x
        (
            "DfidAngle",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]",
            "<<A1 \\/ A2>>_x",
            "",
            255,
        ),
        (
            "DfidFunctionAction",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]\nf[i \\in {0}] == A1 \\/ A2",
            "f[0]",
            "",
            255,
        ),
        (
            "DfidOneBullet",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]",
            "/\\ A1 \\/ A2",
            "",
            255,
        ),
        (
            "DfidStateDomain",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]",
            "\\E i \\in {Len(<<x>>)} : (A1 \\/ A2)",
            "",
            255,
        ),
        (
            "DfidInstance",
            "M == INSTANCE DfidSub WITH y <- x",
            "M!Next",
            "",
            255,
        ),
        // a constant domain splits: exit 12
        (
            "DfidConstantDomain",
            "A1 == x' = 1\nA2 == x' = <<1>>[x + 2]",
            "\\E i \\in {0} : (A1 \\/ A2)",
            "",
            12,
        ),
    ] {
        let c = Case {
            defs,
            inv: "x # 1".to_string(),
            cfg,
            ..case(name, next, &[], (0, 0))
        };
        let (tla, cfg) = spec(&c);
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(dir.path().join("DfidSub.tla"), sub).expect("write the instantiated module");
        let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
        for depth in [2, 3] {
            let extra = ["--dfid".to_string(), depth.to_string()];
            for backend in crate::harness::active_backends(&DFID) {
                let at = format!("{name} --dfid {depth} on {backend}");
                let (code, v) = check(&p, &f, backend, &extra);
                if want == 255 {
                    if matches!(backend, "jit" | "rustc") {
                        assert_eq!(code, Some(1), "{at}: {v}");
                        assert_eq!(v["result"], "stopped", "{at}: {v}");
                        assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                        continue;
                    }
                    assert_eq!(code, Some(255), "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
                    assert_eq!(xs(&v), [0], "{at}: {v}");
                    continue;
                }
                assert_eq!(code, Some(want), "{at}: {v}");
                assert_eq!(v["result"], "violation", "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                assert_eq!(xs(&v), [0, 1], "{at}: {v}");
            }
        }
    }
}

/// TLC computes all of an action's successors before it checks any, so the division by zero
/// at i = 2 stops the search before x = 1 from i = 1 of the same action is checked; the
/// domain reads x, so TLC keeps the `\E` one action. TLC 2026.11.28, `-workers 1 -dfid 2`
/// and `-dfid 3`: exit 255, trace x = 0
#[test]
fn dfid_meets_an_error_later_in_the_same_action_first() {
    let c = Case {
        inv: "x # 1".to_string(),
        ..case(
            "DfidSameActionLater",
            "\\E i \\in 1..(IF x = 0 THEN 20 ELSE 1) : x' = 1 \\div (2 - i)",
            &[],
            (0, 0),
        )
    };
    let (tla, cfg) = spec(&c);
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
    for depth in [2, 3] {
        let extra = ["--dfid".to_string(), depth.to_string()];
        for backend in crate::harness::active_backends(&DFID) {
            let at = format!("{} --dfid {depth} on {backend}", c.name);
            let (code, v) = check(&p, &f, backend, &extra);
            // compiled DFID declines an action that raises mid-slot before the vector finishes
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
        }
    }
}

/// The fuzzing find: A2 forces the lazy function A1 left unevaluated, which raises in TLC's
/// replay of x = 0, so `-dfid 3` exits 255 (EC 1000); `-dfid 2` stops in its last level with
/// no replay and exits 76. TLC 2026.11.28, `-workers 1`
#[test]
fn dfid_replay_forces_a_later_actions_lazy_function() {
    let tla = "---- MODULE LazyReplay ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
A1 == x < 2 /\\ x' = [a |-> x + 1, b |-> [t \\in BOOLEAN |-> CHOOSE y \\in {} : TRUE]][\"a\"]
A2 == x < 2 /\\ x' = [a |-> x + 1, b |-> [t \\in BOOLEAN |-> CHOOSE y \\in {} : TRUE]].a
A3 == x < 2 /\\ x' = <<x, [t \\in 0..1 |-> IF t = 0 THEN x + 1 ELSE CHOOSE y \\in {} : TRUE]>>[2][0]
Next == A1 \\/ A2 \\/ A3
Inv == IF x = 1 THEN [t \\in BOOLEAN |-> CHOOSE y \\in {} : TRUE][TRUE] ELSE x + 1 <= 2 + 1
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_dfid("LazyReplay", tla, cfg, 3, DfidStop::Invariant(255));
    assert_dfid("LazyReplay", tla, cfg, 2, DfidStop::Invariant(76));
}

/// An expanded nested `LET I == INSTANCE Mid` appends `I!J!Val` after `I!Arg` in the same
/// `LET` frame; `ActionHost::level` must still see `I!J!Val` so `I!Arg` levels `State` and
/// `Step(I!Arg)` stays one TLC action. TLC 2026.11.28 `-workers 1`: `-dfid 3` exits 255
/// (1 generated, 1 distinct); clean BFS exits 12 with trace action `Step` (2 generated, 2 distinct)
#[test]
fn nested_let_instance_argument_keeps_state_level() {
    let leaf = "---- MODULE Leaf ----\nVARIABLE y\nVal == y\n====\n";
    let mid = "---- MODULE Mid ----\nVARIABLE y\nJ == INSTANCE Leaf\nArg == IF TRUE THEN 0 ELSE J!Val\n====\n";
    let dfid_tla = "---- MODULE NestedLetInst ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
A1 == x' = 1
A2 == x' = <<1>>[x + 2]
Step(p) == A1 \\/ A2
Next == LET I == INSTANCE Mid WITH y <- x IN Step(I!Arg)
Inv == x # 1
====
";
    let bfs_tla = "---- MODULE NestedLetInstBfs ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A1 == x' = 1
A2 == x' = 2
Step(p) == A1 \\/ A2
Next == LET I == INSTANCE Mid WITH y <- x IN Step(I!Arg)
Inv == x # 1
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(dir.path().join("Leaf.tla"), leaf).expect("write Leaf.tla");
    std::fs::write(dir.path().join("Mid.tla"), mid).expect("write Mid.tla");
    let (p_dfid, f_dfid) = write_spec(dir.path(), "NestedLetInst", dfid_tla, cfg);
    let (p_bfs, f_bfs) = write_spec(dir.path(), "NestedLetInstBfs", bfs_tla, cfg);

    let dfid_extra = ["--dfid".to_string(), "3".to_string()];
    for backend in crate::harness::active_backends(&DFID) {
        let at = format!("NestedLetInst --dfid 3 on {backend}");
        let (code, v) = check(&p_dfid, &f_dfid, backend, &dfid_extra);
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
        } else {
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
            assert_eq!(v["stats"]["generated"], 1, "{at}: {v}");
            assert_eq!(v["stats"]["distinct"], 1, "{at}: {v}");
        }
    }

    for backend in crate::harness::active_backends(&DFID) {
        let at = format!("NestedLetInstBfs on {backend}");
        let (code, v) = check(&p_bfs, &f_bfs, backend, &[]);
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["result"], "violation", "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_eq!(xs(&v), [0, 1], "{at}: {v}");
        assert_eq!(v["trace"][1]["action"], "Step", "{at}: {v}");
    }
}
