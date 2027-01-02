//! Under a SYMMETRY with an invariant the permutation does not keep, the exact, `--compact`
//! and `--spill` searches give TLC's verdict, or stop on a full table, however tight the
//! table: a successor a full buffer dropped never makes a later copy of its orbit look new,
//! and a full buffer never hides a violation the search had kept

use std::path::Path;

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// Init's successors are 5 states of one shape, each breaking Inv. TLC (2026.11.28,
/// `-workers 1`): Inv is violated (exit 12) on the trace (i = 0, p = a), (i = 1, p = b)
const WIDE_INVALID: &str = "---- MODULE OrbitWideInvalid ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES i, p
TypeOK == i \\in 0..5 /\\ p \\in {a, b}
Init == i = 0 /\\ p = a
Next == i = 0 /\\ i' \\in 1..5 /\\ p' = b
Inv == p = a
Perms == Permutations({a, b})
====
";

/// (2, 3, b) is a SYMMETRY copy of (2, 3, a), which the first initial state reaches first, so
/// TLC never checks it and Inv, which it breaks, holds. TLC (2026.11.28, `-workers 1`): no
/// error, 5 distinct states, 6 generated, depth 2
const OVERFLOW_ORBIT: &str = "---- MODULE OverflowOrbit ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES q, i, p
TypeOK == /\\ q \\in 0..2 /\\ i \\in 0..3 /\\ p \\in {a, b}
Init == /\\ q \\in 0..1 /\\ i = 0 /\\ p = a
Wide == /\\ q = 0 /\\ q' = 2 /\\ i' \\in 1..3 /\\ p' = a
Copy == /\\ q = 1 /\\ q' = 2 /\\ i' = 3 /\\ p' = b
Next == Wide \\/ Copy
Inv == p = a
Perms == Permutations({a, b})
====
";

const CFG: &str = "CONSTANTS a = a\n          b = b\nINIT Init\nNEXT Next\nSYMMETRY Perms\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The table sizes each storage mode runs under: the default, and tables so small a level
/// overflows them
const SLOTS: [&[&str]; 3] = [&[], &["--slots", "4"], &["--slots", "2", "--threads", "1"]];

/// How a check may end
#[derive(Debug, PartialEq)]
enum End {
    Ok((u64, u64, u64)),
    Violates(String, Vec<Value>),
    Full,
}

fn end(code: Option<i32>, v: &Value) -> End {
    match (code, v["result"].as_str()) {
        (Some(0), Some("ok")) => End::Ok(counts(v)),
        (Some(12), Some("violation")) => End::Violates(
            v["violation"]["property"]
                .as_str()
                .expect("a property")
                .to_string(),
            v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect(),
        ),
        (Some(1), Some("stopped")) if v["error"]["kind"] == "capacity" => End::Full,
        _ => panic!("an unexpected end ({code:?}): {v}"),
    }
}

/// Every (backend, storage, slots) check of `tla`, with how it ended
fn checks(dir: &Path, name: &str, tla: &str) -> Vec<(String, End)> {
    let (spec, conf) = write_spec(dir, name, tla, CFG);
    let spill = dir.join("spill");
    let mut out = Vec::new();
    for b in BACKENDS {
        for (storage, flags) in [
            ("exact", vec![]),
            ("compact", vec!["--compact", "64"]),
            (
                "spill",
                vec![
                    "--compact",
                    "64",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ],
            ),
        ] {
            for slots in SLOTS {
                let _ = std::fs::remove_dir_all(&spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend_from_slice(&flags);
                args.extend_from_slice(slots);
                let o = run(&args);
                let v = json(&o);
                out.push((format!("{b} {storage} {slots:?}"), end(o.status.code(), &v)));
            }
        }
    }
    out
}

/// The exact and compact searches report TLC's violation and trace under every table size.
/// The spill tier may stop on a full table instead, as it cannot tell a dropped successor's
/// orbit from a new one, but it never passes
#[test]
fn a_full_table_hides_no_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let want = End::Violates(
        "Inv".into(),
        vec![
            serde_json::json!({"i": 0, "p": "a"}),
            serde_json::json!({"i": 1, "p": "b"}),
        ],
    );
    for (what, got) in checks(dir.path(), "OrbitWideInvalid", WIDE_INVALID) {
        if what.contains("spill") && !what.ends_with("[]") {
            assert!(got == want || got == End::Full, "{what}: {got:?}");
        } else {
            assert_eq!(got, want, "{what}");
        }
    }
}

/// No storage mode takes the copy of a dropped successor for a new orbit and reports the
/// violation TLC never checks: each passes with TLC's counts or stops on the full table,
/// and the default table passes
#[test]
fn a_dropped_successor_makes_no_copy_look_new() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (what, got) in checks(dir.path(), "OverflowOrbit", OVERFLOW_ORBIT) {
        if what.ends_with("[]") {
            assert_eq!(got, End::Ok((5, 6, 2)), "{what}");
        } else {
            assert!(
                got == End::Ok((5, 6, 2)) || got == End::Full,
                "{what}: {got:?}"
            );
        }
    }
}

#[test]
fn a_view_can_leave_a_stored_action_function_unbuilt() {
    use crate::gen_error_class::Answer;
    use crate::harness::AUTO_COLD;
    use crate::support::check;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Guard {
        Ambiguous,
        Stored,
        Value,
    }

    let dir = tempfile::tempdir().unwrap();
    let cfg =
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let alternatives = r"TRUE \/ TRUE";
    for (name, view, body, kind) in [
        ("Hidden", Some("x"), alternatives, Guard::Ambiguous),
        ("Partial", Some("<<a, x>>"), alternatives, Guard::Ambiguous),
        ("ValueGuard", Some("x"), alternatives, Guard::Value),
        ("OnePath", Some("x"), "TRUE", Guard::Stored),
        ("FullKey", Some("<<x, f>>"), alternatives, Guard::Stored),
        ("FullState", None, alternatives, Guard::Stored),
    ] {
        let key = view.unwrap_or("x");
        let guard = if kind == Guard::Value {
            "f[{}] = TRUE"
        } else {
            "f[{}]"
        };
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS p1, p2
VARIABLES a, f, x
Perms == Permutations({{p1, p2}})
Init == a \in {{p1, p2}} /\ x = 0 /\ f = [S \in SUBSET {{1}} |-> {body}]
Next == x < 3 /\ {guard} /\ x' = x + 1 /\ UNCHANGED <<a, f>>
View == {key}
===="
        );
        let config = if view.is_some() {
            format!("{cfg}VIEW View\n")
        } else {
            cfg.to_owned()
        };
        let (tla, config) = write_spec(dir.path(), name, &tla, &config);
        for backend in crate::harness::active_backends(&["jit", "rustc", AUTO_COLD, "interp"]) {
            let compiled = matches!(backend, "jit" | "rustc");
            // the interpreter can only evaluate the stored guard as a value
            if !compiled && kind == Guard::Stored {
                continue;
            }
            for (compact, spill) in [(false, false), (true, false), (false, true), (true, true)] {
                if !compiled && (compact || spill) {
                    continue;
                }
                let mut options = Vec::new();
                if compact {
                    options.extend(["--compact", "16"].map(String::from));
                }
                if spill {
                    let path = dir.path().join(format!("{name}-{backend}-{compact}"));
                    options.extend(["--spill", arg(&path), "--spill-ram", "0"].map(String::from));
                }
                let (code, v) = check(&tla, &config, backend, &options);
                let at = format!("{name} {backend} {options:?}");
                if !(kind == Guard::Ambiguous || view.is_some() && compact) {
                    Answer::new(0, (4, 5, 4)).assert(&at, code, &v);
                    assert_eq!(v["stats"]["init_generated"], 2, "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    if compiled {
                        assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                    }
                    continue;
                }
                // TLC generates eight states here and five after renaming a and f
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                if compiled {
                    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
                    assert!(v["cpu_backend"].is_null(), "{at}: {v}");
                }
                for key in [
                    "stats",
                    "violation",
                    "trace",
                    "lasso_trace",
                    "compiled_bfs",
                    "stopped_bfs",
                ] {
                    assert!(v[key].is_null(), "{at}: {v}");
                }
                assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
            }
        }
    }
}

#[test]
fn updated_interval_guards_keep_their_paths_under_view() {
    use crate::gen_error_class::Answer;
    use crate::harness::AUTO_COLD;
    use crate::support::check;

    let dir = tempfile::tempdir().unwrap();
    let cache = ["--cache-dir", arg(dir.path())].map(String::from);
    for (name, view, body, totals) in [
        ("LetKey", "LET v == <<x, flag>> IN v", "TRUE", (4, 5, 3)),
        ("WrappedKey", "Id(<<x, flag>>)", "TRUE", (4, 5, 3)),
        (
            "BranchKey",
            "IF x > 1 THEN <<x, flag>> ELSE <<0, flag>>",
            "TRUE",
            (4, 5, 3),
        ),
        (
            "FunctionKey",
            r#"[k \in {"x","f"} |-> IF k = "x" THEN x ELSE flag]"#,
            "TRUE",
            (4, 5, 3),
        ),
        ("Entries", "<<x, flag[1], flag[2]>>", "TRUE", (4, 5, 3)),
        ("HiddenFlag", "x", "TRUE", (3, 4, 3)),
        ("EagerAlternatives", "x", r"TRUE \/ TRUE", (3, 4, 3)),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES flag, x
Id(z) == z
Init == flag = [p \in 1..2 |-> {body}] /\ x = 0
Next == \E p \in 1..2 : x < 3 /\ flag[p] /\ x' = x + 1 /\ flag' = [flag EXCEPT ![p] = FALSE]
View == {view}
===="
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in
            crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc", "auto"])
        {
            let (code, v) = check(&tla, &cfg, backend, &cache);
            let at = format!("{name} {backend}");
            Answer::new(0, totals).assert(&at, code, &v);
            assert_eq!(v["result"], "ok", "{at}: {v}");
            if backend == "auto" {
                assert_eq!(v["cache"]["hit"], true, "{at}: {v}");
                assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
            } else if backend != AUTO_COLD {
                assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            }
        }
    }
}

#[test]
fn lazy_action_guards_need_a_guaranteed_view_coordinate() {
    use crate::gen_error_class::Answer;
    use crate::harness::AUTO_COLD;
    use crate::support::check;

    enum Expected {
        /// Distinct states, generated states and depth of a forced compiled search
        Compiled((u64, u64, u64)),
        /// The interpreter's, where a compiled search stops
        Interpreted((u64, u64, u64)),
        Unanswered,
    }
    use Expected::{Compiled, Interpreted, Unanswered};

    let dir = tempfile::tempdir().unwrap();
    let lazy = r"[p \in SUBSET {1} |-> TRUE \/ TRUE]";
    let single = r"[p \in SUBSET {1} |-> TRUE]";
    let unchanged = (lazy, r"x < 3 /\ flag[{}] /\ x' = x + 1 /\ UNCHANGED flag");
    let update = r"\E p \in SUBSET {1} : x < 3 /\ flag[p] /\ x' = x + 1 /\ flag' = [flag EXCEPT ![p] = FALSE]";
    let functions = (
        r"[p \in [1..1 -> BOOLEAN] |-> TRUE \/ TRUE]",
        r"x < 3 /\ flag[<<TRUE>>] /\ x' = x + 1 /\ flag' = [flag EXCEPT ![<<TRUE>>] = FALSE]",
    );
    let later = r"x < 3 /\ flag[{}] /\ x' = x + 1 /\ flag' = [p \in SUBSET {1} |-> TRUE \/ TRUE]";
    for (name, view, (init, next), expected) in [
        (
            "LetField",
            "LET v == <<x, flag>> IN v",
            unchanged,
            Compiled((4, 4, 4)),
        ),
        (
            "ArgField",
            "Id(<<x, flag>>)",
            unchanged,
            Compiled((4, 4, 4)),
        ),
        (
            "BothArms",
            "IF x > 1 THEN <<x, flag>> ELSE <<0, flag>>",
            unchanged,
            Compiled((1, 2, 1)),
        ),
        (
            "NamedField",
            "[n |-> x, f |-> flag]",
            unchanged,
            Compiled((4, 4, 4)),
        ),
        (
            "MappedField",
            r#"[k \in {"x","f"} |-> IF k = "x" THEN x ELSE flag]"#,
            unchanged,
            Compiled((4, 4, 4)),
        ),
        (
            "RangeField",
            r"[k \in 1..2 |-> IF k = 1 THEN x ELSE flag]",
            unchanged,
            Compiled((4, 4, 4)),
        ),
        (
            "EmptyMap",
            r"<<x, [k \in {} |-> flag]>>",
            unchanged,
            Interpreted((4, 7, 4)),
        ),
        (
            "OneArm",
            "IF x > 1 THEN <<x, flag>> ELSE <<x, 0>>",
            unchanged,
            Interpreted((4, 6, 4)),
        ),
        // TLC keeps pending updates on a lambda, giving 13 / 4 / 4 and 7 / 4 / 4
        ("LazyUpdate", "x", (lazy, update), Unanswered),
        ("SingleUpdate", "x", (single, update), Unanswered),
        ("FunctionDomain", "x", functions, Unanswered),
        // the primed assignment introduces a second path
        ("LaterLambda", "x", (single, later), Interpreted((4, 6, 4))),
        (
            "InitiallyListed",
            "x",
            (r"[p \in {{}, {1}} |-> TRUE]", later),
            Interpreted((4, 6, 4)),
        ),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES flag, x
Id(z) == z
Init == flag = {init} /\ x = 0
Next == {next}
View == {view}
===="
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&["jit", "rustc", AUTO_COLD, "interp"]) {
            let compiled = matches!(backend, "jit" | "rustc");
            if matches!(expected, Compiled(_)) && !compiled {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}");
            match expected {
                Compiled(totals) => {
                    Answer::new(0, totals).assert(&at, code, &v);
                    assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                }
                Interpreted(totals) if !compiled => {
                    Answer::new(0, totals).assert(&at, code, &v);
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                }
                Interpreted(_) | Unanswered => assert_guard_stop(&at, backend, code, &v),
            }
        }
    }
}

fn assert_guard_stop(at: &str, backend: &str, code: Option<i32>, v: &Value) {
    use crate::harness::AUTO_COLD;

    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    let kind = v["error"]["kind"].as_str();
    match backend {
        "jit" | "rustc" => {
            assert_eq!(kind, Some("generation"), "{at}: {v}");
            assert!(v["cpu_backend"].is_null(), "{at}: {v}");
        }
        "interp" => assert_eq!(kind, Some("runner"), "{at}: {v}"),
        // either engine can report its refusal first on a cold check
        AUTO_COLD => assert!(matches!(kind, Some("generation" | "runner")), "{at}: {v}"),
        _ => panic!("unexpected backend {backend}"),
    }
    for key in [
        "stats",
        "trace",
        "lasso_trace",
        "violation",
        "compiled_bfs",
        "stopped_bfs",
    ] {
        assert!(v[key].is_null(), "{at}: {v}");
    }
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
}

/// TLC enters the original body of a stored lambda even after EXCEPT. Using
/// the updated Boolean instead can hide the first state that violates Inv
#[test]
fn an_application_can_leave_an_interval_guard_unbuilt() {
    use crate::gen_error_class::Answer;
    use crate::harness::AUTO_COLD;
    use crate::support::check;

    enum Guard {
        Eager,
        Receiver,
        CompiledStop,
    }
    let dir = tempfile::tempdir().unwrap();
    let update =
        r"\E p \in 1..2 : x < 3 /\ flag[p] /\ x' = x + 1 /\ flag' = [flag EXCEPT ![p] = FALSE]";
    let later = r"IF x = 0 THEN flag' = <<[q \in 1..2 |-> TRUE]>>[1] /\ x' = 1 ELSE \E p \in 1..2 : x < 4 /\ flag[p] /\ x' = x + 1 /\ flag' = [flag EXCEPT ![p] = FALSE]";
    let frozen = r"x < 3 /\ flag[1] /\ x' = x + 1 /\ UNCHANGED flag";
    let inv = "x < 3";
    let plain = r"[p \in 1..2 |-> TRUE]";
    for (name, def, init, next, predicate, guard) in [
        // TLC faafd17 violates Inv at 6 generated, 4 distinct, depth 4
        (
            "KeepLazyInv",
            "",
            r"<<[p \in 1..2 |-> TRUE]>>[1]",
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "ConstKeepLazy",
            r"C == <<[p \in 1..2 |-> TRUE]>>[1]",
            "C",
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "KeepLazyAppField",
            "",
            r"<<[a |-> [p \in 1..2 |-> TRUE]]>>[1].a",
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "KeepLazyChoose",
            "",
            r"(CHOOSE f \in <<{[p \in 1..2 |-> TRUE]}>>[1] : TRUE)",
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "KeepLazyRecord",
            "",
            r#"[a |-> [p \in 1..2 |-> TRUE]]["a"]"#,
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "KeepLazyColonGt",
            "",
            r"(1 :> [p \in 1..2 |-> TRUE])[1]",
            update,
            inv,
            Guard::Receiver,
        ),
        (
            "LazyParameter",
            "Wrap(f) == IF f[1] THEN f ELSE f",
            r"Wrap([p \in 1..2 |-> TRUE])",
            update,
            inv,
            Guard::CompiledStop,
        ),
        (
            "LazyLocal",
            "",
            r"(LET f == [p \in 1..2 |-> TRUE] IN IF f[1] THEN f ELSE f)",
            update,
            inv,
            Guard::CompiledStop,
        ),
        (
            "RecFuncView",
            r"R[p \in 1..2] == IF p = 1 THEN TRUE ELSE R[1]",
            "R",
            update,
            inv,
            Guard::CompiledStop,
        ),
        // TLC violates Inv at 7 / 5 / 5 after a lazy primed assignment
        (
            "KeepLazyNextInv",
            "",
            plain,
            later,
            "x < 4",
            Guard::Receiver,
        ),
        // TLC reaches 4 / 4 / 4 even with an update in the frozen initial value
        (
            "KeepLazyExceptInit",
            "",
            r"<<[[p \in 1..2 |-> TRUE] EXCEPT ![1] = FALSE]>>[1]",
            frozen,
            "TRUE",
            Guard::Receiver,
        ),
        (
            "EagerField",
            "",
            r"[a |-> [p \in 1..2 |-> TRUE]].a",
            update,
            inv,
            Guard::Eager,
        ),
        (
            "EagerConst",
            r"C == [p \in 1..2 |-> TRUE]",
            "C",
            update,
            inv,
            Guard::Eager,
        ),
        (
            "EagerLocal",
            "",
            r"(LET f == [p \in 1..2 |-> TRUE] IN f)",
            update,
            inv,
            Guard::Eager,
        ),
        (
            "EagerParameter",
            "Wrap(f) == f",
            r"Wrap([p \in 1..2 |-> TRUE])",
            update,
            inv,
            Guard::Eager,
        ),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, TLC
VARIABLES flag, x
{def}
Init == flag = {init} /\ x = 0
Next == {next}
View == x
Inv == {predicate}
===="
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let backends: &[&str] = match guard {
            Guard::Receiver => &[AUTO_COLD, "interp", "jit", "rustc"],
            Guard::Eager | Guard::CompiledStop => &["jit", "rustc"],
        };
        for backend in crate::harness::active_backends(backends) {
            let spill = dir.path().join(format!("{name}-{backend}"));
            for options in [
                vec![],
                vec![
                    "--spill".into(),
                    arg(&spill).into(),
                    "--spill-ram".into(),
                    "0".into(),
                ],
            ] {
                let at = format!("{name} {backend} {options:?}");
                let (code, v) = check(&tla, &cfg, backend, &options);
                match guard {
                    Guard::Receiver | Guard::CompiledStop => {
                        assert_guard_stop(&at, backend, code, &v)
                    }
                    Guard::Eager => {
                        Answer::new(0, (3, 4, 3)).assert(&at, code, &v);
                        assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                    }
                }
            }
        }
    }
}

#[test]
fn recursive_guards_keep_the_same_action_question() {
    use crate::gen_error_class::Answer;
    use crate::support::check;

    enum Expected {
        OnePath,
        TwoPaths,
        HiddenGuard,
        ProjectedGuard,
        MaskedFault,
    }

    let dir = tempfile::tempdir().unwrap();
    let fault = r"[q \in 1..2 |-> TRUE \/ 1 \div x = 1]";
    let hidden = r"[s \in SUBSET {1} |-> TRUE \/ TRUE]";
    let tuple = "RECURSIVE F(_)\nF(n) == IF n = 0 THEN";
    for (name, definition, guard, expected) in [
        (
            "OneDirect",
            r"P[p \in 1..3] == IF p = 1 THEN TRUE ELSE P[p - 1]".into(),
            "P[3]",
            Expected::OnePath,
        ),
        (
            "TwoDirect",
            r"P[p \in 1..3] == IF p = 1 THEN TRUE \/ TRUE ELSE P[p - 1]".into(),
            "P[3]",
            Expected::TwoPaths,
        ),
        (
            "ErrFun",
            format!(r"P[p \in 1..2] == IF p = 1 THEN <<{fault}, {fault}>> ELSE P[p - 1][1]"),
            "P[2][1]",
            Expected::MaskedFault,
        ),
        (
            "ErrHead",
            format!(
                "RECURSIVE F(_, _)\nF(n, g) == IF n = 0 THEN g ELSE F(n - 1, Head(<<{fault}>>))"
            ),
            r"F(1, [q \in 1..2 |-> TRUE])[1]",
            Expected::MaskedFault,
        ),
        (
            "DepthTuple",
            format!(r"{tuple} <<[q \in 1..2 |-> TRUE \/ TRUE]>> ELSE F(n - 1)[1]"),
            "F(1)[1]",
            Expected::ProjectedGuard,
        ),
        (
            "MixedMode",
            r"RECURSIVE F(_)
F(n) == IF n=0 THEN [q \in 1..2 |-> TRUE \/ TRUE] ELSE F(n-1)[1]
G == [i \in 1..2 |-> F(i)]"
                .into(),
            "G[1]",
            Expected::ProjectedGuard,
        ),
        (
            "HidTuple",
            format!("{tuple} <<flag>> ELSE F(n - 1)[1]"),
            "F(1)[{}]",
            Expected::HiddenGuard,
        ),
    ] {
        let (flag, extra) = match expected {
            Expected::HiddenGuard => (hidden, "VIEW View\n"),
            Expected::MaskedFault => ("0", "INVARIANT Inv\n"),
            _ => ("0", ""),
        };
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, TLC
VARIABLES flag, x
{definition}
Init == flag = {flag} /\ x = 0
Next == {guard} /\ x < 3 /\ x' = x + 1 /\ UNCHANGED flag
Inv == x < 5
View == x
===="
        );
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{extra}");
        let (spec, cfg) = write_spec(dir.path(), name, &tla, &cfg);
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let spill = dir.path().join(format!("{name}-{backend}"));
            let mut modes = vec![
                vec![],
                vec![
                    "--spill".into(),
                    arg(&spill).into(),
                    "--spill-ram".into(),
                    "0".into(),
                ],
            ];
            if !matches!(expected, Expected::HiddenGuard) {
                modes.push(vec!["--compact".into(), "64".into()]);
            }
            for options in modes {
                let at = format!("{name} {backend} {options:?}");
                let (code, v) = check(&spec, &cfg, backend, &options);
                match expected {
                    Expected::OnePath => {
                        Answer::new(0, (4, 4, 4)).assert(&at, code, &v);
                        assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                    }
                    Expected::TwoPaths
                    | Expected::MaskedFault
                    | Expected::ProjectedGuard
                    | Expected::HiddenGuard => assert_guard_stop(&at, backend, code, &v),
                }
            }
        }
    }
}
