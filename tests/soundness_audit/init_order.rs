//! Init's states are checked in the order Init generates them, kept and pruned alike, with
//! Init's prints between them, as TLC checks each initial state when it generates it: the run
//! stops at the first that fails, prints nothing Init or an invariant would print after it,
//! and traces that state. TLC counts every state Init generates, pruned and repeated ones
//! included, so a stop among the initial states counts those before it too. After an error in
//! an initial state's liveness atom TLC computes Init again with every check forced: a pruned
//! or already found state's invariants and initial predicates can end that replay, with an
//! error there being the run's (exit 75) and a false check ending it on the atom's error (exit
//! 255). A successor whose invariant raises an error makes TLC expand its parent again, finding
//! the level's other new states. A pruned successor that fails before a kept one ends the trace

use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use crate::evaluation_order::assert_declined;
use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{
    AUTO_COLD, SelectCpu, cache_dir, continued_stop, counts, json, repo, run, stdout,
};
use crate::support::{BACKENDS, arg, left_to_interpreter, stop_totals, write_spec};

/// The exit code and report of checking `tla` on one worker on `backend` with `extra` flags
fn check(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a print").to_string())
        .collect()
}

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// `x \in 0..n` with `<<"init", x>>` printed as each state is generated, and `invs` below
fn printing(name: &str, n: u32, extra: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in 0..{n} /\\ PrintT(<<\"init\", x>>)
Next == UNCHANGED x
{extra}====
"
    )
}

/// TLC (2026.11.28, `-workers 1`) prints `<<"init", 0>>` and `<<"init", 1>>`, then stops on the
/// division by zero in Bad at x = 1 with exit 75: Init never generates x = 2, so it never
/// prints it. TLC prints the two lines again as it reevaluates Init to locate the error,
/// which warpspec leaves out. TLC builds the printed tuples' text from their Java class, so the
/// compiled searches decline
#[test]
fn an_initial_invariant_error_stops_init_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing(
        "InitPrint",
        2,
        "Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE\n",
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "InitPrint", &tla, cfg, b, &[]);
        Answer::new(75, (2, 2, 1))
            .prints(&[r#"<<"init", 0>>"#, r#"<<"init", 1>>"#])
            .assert(b, code, &v);
        assert!(v["trace"].is_null(), "{b}: {v}");
        assert_eq!(crate::harness::closing(&v)["queue"], 2, "{b}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{b}: {v}");
        assert_eq!(v["error"]["invariant"], "Bad", "{b}: {v}");
    }
}

/// TLC prints Init's line for x = 0, 1 and 2, where Inv fails (exit 12), and never generates
/// x = 3; x = 1, which the CONSTRAINT prunes, passes. The compiled searches decline the
/// printed tuples
#[test]
fn an_initial_violation_stops_init_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing("InitStopPrint", 3, "Small == x # 1\nInv == x # 2\n");
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "InitStopPrint", &tla, cfg, b, &[]);
        Answer::initial(12, &["x = 2"])
            .prints(&[r#"<<"init", 0>>"#, r#"<<"init", 1>>"#, r#"<<"init", 2>>"#])
            .assert(b, code, &v);
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
    }
}

/// Compact and spilled storage print what Init prints, in its order
#[test]
fn compact_and_spill_print_init_as_tlc_does() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill).to_string();
    let modes: [&[&str]; 2] = [
        &["--compact", "1024"],
        &["--compact", "1024", "--spill", &spill, "--spill-ram", "0"],
    ];
    let only = "---- MODULE InitOnly ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\\ PrintT(\"init\")
Next == UNCHANGED x
====
";
    let stop = printing("InitStopPrint", 3, "Small == x # 1\nInv == x # 2\n");
    let stop_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let inv = printing("InitInvPrint", 1, "Inv == PrintT(<<\"inv\", x>>)\n");
    let inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let (code, v) = check(dir.path(), "InitOnly", only, cfg, b, &[]);
        Answer::new(0, (1, 2, 1))
            .prints(&["\"init\""])
            .assert(b, code, &v);
        if b == "interp" {
            continue;
        }
        for mode in modes {
            for (name, tla, cfg, want) in [
                (
                    "InitOnly",
                    only,
                    cfg,
                    Answer::new(0, (1, 2, 1)).prints(&["\"init\""]),
                ),
                (
                    "InitStopPrint",
                    stop.as_str(),
                    stop_cfg,
                    Answer::initial(12, &["x = 2"]).prints(&[
                        r#"<<"init", 0>>"#,
                        r#"<<"init", 1>>"#,
                        r#"<<"init", 2>>"#,
                    ]),
                ),
                (
                    "InitInvPrint",
                    inv.as_str(),
                    inv_cfg,
                    Answer::new(0, (2, 4, 1)).prints(&[
                        r#"<<"init", 0>>"#,
                        r#"<<"inv", 0>>"#,
                        r#"<<"init", 1>>"#,
                        r#"<<"inv", 1>>"#,
                    ]),
                ),
            ] {
                let _ = std::fs::remove_dir_all(&spill);
                let (code, v) = check(dir.path(), name, tla, cfg, b, mode);
                want.assert(&format!("{name} {mode:?} {b}"), code, &v);
            }
        }
    }
}

/// TLC checks each initial state's invariants before Init generates the next, so Init's
/// prints and the invariant's interleave; 4 generated, 2 distinct, depth 1
#[test]
fn init_prints_interleave_with_initial_invariant_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing("InitInvPrint", 1, "Inv == PrintT(<<\"inv\", x>>)\n");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let want = [
        "<<\"init\", 0>>",
        "<<\"inv\", 0>>",
        "<<\"init\", 1>>",
        "<<\"inv\", 1>>",
    ];
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "InitInvPrint", &tla, cfg, b, &[]);
        let answer = Answer::new(0, (2, 4, 1)).prints(&want);
        answer.assert(b, code, &v);
    }
}

/// TLC reports the first initial state that fails, in Init's order, not the lowest
/// invariant: B at x = 0, though A, first in the cfg, fails at x = 1
#[test]
fn the_first_failing_initial_state_in_init_order_is_reported() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE InitOrder ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
A == x # 1
B == x # 0
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "65536", "--slots", "65536"][..]] {
            let (code, v) = check(dir.path(), "InitOrder", tla, cfg, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
        }
    }
}

/// x = 0, which the CONSTRAINT prunes, fails First before kept x = 1 divides by zero in
/// Bad. TLC `-continue` (2026.11.28, `-workers 1`) reports First at x = 0, then stops in Init on
/// Bad with exit 75, naming no state: 2 generated, 1 distinct, 1 left on the queue, depth 1.
/// Without `-continue` it stops on First at x = 0 (exit 12)
#[test]
fn a_pruned_failure_before_a_kept_error_keeps_init_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE MixedInit ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
Small == x \\in {1, 3}
First == x # 0
Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE
Late == x # 2
====
";
    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANTS First Bad Late\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "MixedInit", tla, cfg);
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "MixedInit", tla, cfg, b, &["--continue"]);
        assert_eq!(code, Some(75), "{b} --continue: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b} --continue: {v}");
        let found: Vec<(&str, u64, Option<Vec<i64>>)> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .map(|f| {
                (
                    f["name"].as_str().expect("name"),
                    f["states"].as_u64().expect("states"),
                    (!f["trace"].is_null()).then(|| xs(f)),
                )
            })
            .collect();
        assert_eq!(
            found,
            vec![("First", 1, Some(vec![0])), ("Bad", 1, None)],
            "{b} --continue: {v}"
        );

        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf),
                arg(&spec),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{b} tlc -continue:\n{text}");
        let first = text.find("Error: Invariant First is violated by the initial state:\nx = 0");
        let bad = text.find("Evaluating invariant Bad failed on an initial state");
        assert!(
            first.is_some() && bad.is_some() && first < bad,
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            !text.contains("Invariant Late"),
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            text.contains("2 states generated, 1 distinct states found, 1 states left on queue."),
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 1."),
            "{b} tlc -continue:\n{text}"
        );

        let (code, v) = check(dir.path(), "MixedInit", tla, cfg, b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "First", "{b}: {v}");
        assert_eq!(xs(&v), vec![0], "{b}: {v}");
    }
}

/// x = 1 divides by zero in Prop's initial predicate. TLC (2026.12.01, `-workers 1`) stops in
/// Init on the error with exit 75, not on a false property, and reports its totals there,
/// whether the liveness pass keeps its graph in memory or spills it: 2 generated, 2 distinct
/// and 2 left on the queue when x = 1 is kept (`KeptPropError`), and 2 generated, 1 distinct
/// and 1 left when the CONSTRAINT prunes it (`PrunedPropError`), at depth 1
#[test]
fn a_pruned_initial_property_error_is_an_evaluation_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let tla = |name: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Small == x # 1
Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE
Prop == Bad /\\ []<>(x # 1)
====
"
        )
    };
    let cases = [
        (
            "PrunedPropError",
            "INIT Init\nNEXT Next\nCONSTRAINT Small\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            (2, 1),
        ),
        (
            "KeptPropError",
            "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            (2, 2),
        ),
    ];
    for (name, cfg, (generated, distinct)) in cases {
        let tla = tla(name);
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        for b in EVERY_BACKEND {
            for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
                if b == "interp" && !extra.is_empty() {
                    continue;
                }
                let (code, v) = check(dir.path(), name, &tla, cfg, b, extra);
                assert_eq!(code, Some(75), "{name} {b} {extra:?}: {v}");
                assert_eq!(
                    v["error"]["kind"], "property_evaluation",
                    "{name} {b} {extra:?}: {v}"
                );
                assert_eq!(
                    v["error"]["property"], "Prop: initial predicate",
                    "{name} {b} {extra:?}: {v}"
                );
                assert!(
                    v["error"]["invariant"].is_null(),
                    "{name} {b} {extra:?}: {v}"
                );
                assert!(v["violation"].is_null(), "{name} {b} {extra:?}: {v}");
                assert_eq!(
                    *continued_stop(&v),
                    serde_json::json!({
                        "depth": 1, "generated": generated, "distinct": distinct,
                        "queue": distinct, "init": null,
                    }),
                    "{name} {b} {extra:?}: {v}"
                );
            }
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1", "-config", arg(&conf), arg(&spec)])
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .cpu_backend_env(b)
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{name} {b} tlc:\n{text}");
            assert!(
                text.contains(
                    "Error: The second argument of \\div is 0.\nError: The error occurred when TLC was evaluating the nested"
                ) && !text.contains("invariant"),
                "{name} {b} tlc:\n{text}"
            );
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found, {distinct} states left on queue.\nThe depth of the complete state graph search is 1."
                )),
                "{name} {b} tlc:\n{text}"
            );
            assert!(
                !text.contains("Finished computing initial states"),
                "{name} {b} tlc:\n{text}"
            );
        }
    }
}

/// Init sets a TLC register that the invariant reads; the initial invariant violation must keep
/// its counterexample trace `[x = 0]` instead of failing trace replay
#[test]
fn initial_invariant_failure_keeps_trace_when_init_sets_register() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE RegisterTrace ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\\ TLCSet(0, 1)
Next == UNCHANGED x
Inv == TLCGet(0) = 0
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "RegisterTrace", tla, cfg, b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), vec![0], "{b}: {v}");
    }
}

/// Initial-state PROPERTY predicates evaluate in cfg order before ordinary temporal atoms: an
/// earlier false initial predicate beats a later erroring initial predicate (`PropOrder`, TLC exit
/// 13, naming the conjunct A; confirmed with TLC 2026.11.28), and an erroring temporal atom never
/// falsely trips a true initial predicate (`UnseenAtomError`, TLC evaluation error)
#[test]
fn initial_property_checks_follow_cfg_order_before_temporal_atoms() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");

    let prop_order = "---- MODULE PropOrder ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == x = 1
Bad == 1 \\div x = 1
P == A /\\ []<>(x = 0)
Q == Bad /\\ []<>(x = 0)
====
";
    let cfg = "INIT Init\nNEXT Next\nPROPERTIES P Q\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            let (code, v) = check(dir.path(), "PropOrder", prop_order, cfg, b, extra);
            assert_eq!(code, Some(13), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["kind"], "initial", "{b} {extra:?}: {v}");
            // TLC names the violated conjunct by the operator it unfolds to ("Property A is
            // violated by the initial state")
            assert_eq!(v["violation"]["property"], "A", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
        }
    }

    let unseen = "---- MODULE UnseenAtomError ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == []<>(1 \\div x = 0)
Q == (x = 0) /\\ []<>(x = 0)
====
";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            // TLC evaluates P's atom only as it expands x = 0, so it exits 255 with that state's
            // behavior, 2 generated and none left on the queue (TLC 2026.11.28)
            let (code, v) = check(dir.path(), "UnseenAtomError", unseen, cfg, b, extra);
            assert_eq!(code, Some(255), "{b} {extra:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "liveness_evaluation",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(
                v["error"]["atom"], "P: state predicate 0",
                "{b} {extra:?}: {v}"
            );
            assert!(v["violation"].is_null(), "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
        }
    }
}

/// Both pruned (`PropPruned`) and kept (`PropCounts`) initial property violations return the
/// 1-state counterexample `[x = 0]`, in JSON and in `warpspec tlc`
#[test]
fn pruned_and_kept_initial_property_violations_include_traces() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");

    let prop_pruned = "---- MODULE PropPruned ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Keep == x # 0
P == (x # 0) /\\ []<>(x = 2)
====
";
    let cfg_pruned = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "PropPruned", prop_pruned, cfg_pruned);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            let (code, v) = check(dir.path(), "PropPruned", prop_pruned, cfg_pruned, b, extra);
            assert_eq!(code, Some(13), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["kind"], "initial", "{b} {extra:?}: {v}");
            // TLC names the conjunct it checks on the initial states by where it is written
            // (exit 13, TLC 2026.11.28)
            assert_eq!(
                v["violation"]["property"], "line 7, col 7 to line 7, col 11 of module PropPruned",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
            assert_eq!(v["trace"][0]["pruned"], true, "{b} {extra:?}: {v}");
        }
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-config", arg(&conf), arg(&spec)])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{b} tlc:\n{text}");
        assert!(
            text.contains(
                "Error: Property line 7, col 7 to line 7, col 11 of module PropPruned is violated by the initial state:\nx = 0"
            ),
            "{b} tlc:\n{text}"
        );
    }

    let prop_counts = "---- MODULE PropCounts ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
P == (x # 0) /\\ []<>(x = 2)
====
";
    let cfg_counts = "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            let (code, v) = check(dir.path(), "PropCounts", prop_counts, cfg_counts, b, extra);
            assert_eq!(code, Some(13), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["kind"], "initial", "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["property"], "line 6, col 7 to line 6, col 11 of module PropCounts",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
        }
    }
}

/// Duplicate Init disjuncts count every emission in Init's generated count and cutoff position,
/// matching TLC on `DuplicateFatal` (`--continue`), `PrunedDuplicateSuccess`, and
/// `PrunedDuplicate` (`--continue`)
#[test]
fn duplicate_initial_emissions_preserve_tlc_counts_and_cutoffs() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");

    // DuplicateFatal: TLC -continue exits 75 with 3 generated, 2 distinct, depth 1, naming no state
    let dup_fatal = "---- MODULE DuplicateFatal ----
EXTENDS Integers
VARIABLE x
Init == \\/ x = 0
        \\/ x = 0
        \\/ x = 1
Next == UNCHANGED x
Inv == IF x = 1 THEN 1 \\div (x - 1) = 0 ELSE TRUE
====
";
    let cfg_fatal = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (spec_f, conf_f) = write_spec(dir.path(), "DuplicateFatal", dup_fatal, cfg_fatal);
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "DuplicateFatal",
            dup_fatal,
            cfg_fatal,
            b,
            &["--continue"],
        );
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(counts(&v), (2, 3, 1), "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");

        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf_f),
                arg(&spec_f),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{b} tlc:\n{text}");
        assert!(
            text.contains("3 states generated, 2 distinct states found, 2 states left on queue."),
            "{b} tlc:\n{text}"
        );
    }

    // PrunedDuplicateSuccess: TLC exits 0 with 4 generated, 1 distinct, depth 1
    let pruned_ok = "---- MODULE PrunedDuplicateSuccess ----
EXTENDS Integers
VARIABLE x
Init == \\/ x = 0
        \\/ x = 0
        \\/ x = 1
Next == UNCHANGED x
Keep == x = 1
====
";
    let cfg_ok = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [
            &[][..],
            &["--compact", "65536", "--slots", "65536"][..],
            &[
                "--compact",
                "65536",
                "--slots",
                "65536",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ][..],
        ] {
            let (code, v) = check(
                dir.path(),
                "PrunedDuplicateSuccess",
                pruned_ok,
                cfg_ok,
                b,
                extra,
            );
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (1, 4, 1), "{b} {extra:?}: {v}");
        }
    }

    // PrunedDuplicate: TLC -continue counts 4 generated, 1 distinct, prints "second", and
    // reports Inv violated twice on x = 0
    let pruned_dup = "---- MODULE PrunedDuplicate ----
EXTENDS Integers, TLC
VARIABLE x
Init == \\/ x = 0
        \\/ x = 0 /\\ PrintT(\"second\")
        \\/ x = 1
Next == UNCHANGED x
Keep == x # 0
Inv == x # 0
====
";
    let cfg_dup = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (spec_d, conf_d) = write_spec(dir.path(), "PrunedDuplicate", pruned_dup, cfg_dup);
    for b in EVERY_BACKEND {
        let (code, v) = check(
            dir.path(),
            "PrunedDuplicate",
            pruned_dup,
            cfg_dup,
            b,
            &["--continue"],
        );
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(counts(&v), (1, 4, 1), "{b}: {v}");
        assert_eq!(v["violations"][0]["name"], "Inv", "{b}: {v}");
        assert_eq!(v["violations"][0]["states"], 2, "{b}: {v}");
        assert_eq!(xs(&v), vec![0], "{b}: {v}");
        assert_eq!(prints(&v), vec!["\"second\""], "{b}: {v}");

        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf_d),
                arg(&spec_d),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{b} tlc:\n{text}");
        assert!(
            text.contains("4 states generated, 1 distinct states found, 0 states left on queue."),
            "{b} tlc:\n{text}"
        );
    }
}

/// `p = b` is the second state of the one SYMMETRY class Init generates and violates Inv.
/// TLC's simulator (2026.12.01, `-workers 1 -simulate num=1 -depth 2 -seed 1`) checks each
/// initial state, not one per class, and exits 12 on `p = b`, with or without a PROPERTY
/// whose initial predicate holds, while its exhaustive search checks only `p = a` and passes
#[test]
fn simulation_checks_every_initial_state_of_a_symmetry_class() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE SimOrbit ----
EXTENDS TLC
CONSTANTS a, b
VARIABLE p
Init == p = a \\/ p = b
Next == UNCHANGED p
Inv == p = a
Perms == Permutations({a, b})
Prop == (p \\in {a, b}) /\\ []<>(p \\in {a, b})
====
";
    let safety = "CONSTANTS a = a\n          b = b\nINIT Init\nNEXT Next\nSYMMETRY Perms\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let live = format!("{safety}PROPERTY Prop\n");
    let sim = [
        "--simulate",
        "--num-traces",
        "1",
        "--depth",
        "2",
        "--seed",
        "1",
    ];
    for b in EVERY_BACKEND {
        for cfg in [safety, live.as_str()] {
            let (code, v) = check(dir.path(), "SimOrbit", tla, cfg, b, &sim);
            if left_to_interpreter("SimOrbit", (b, &sim), cfg == live, code, &v) {
                continue;
            }
            assert_eq!(v["simulation"]["states_generated"], 2, "{b} {cfg}: {v}");
            assert_eq!(code, Some(12), "{b} {cfg}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b} {cfg}: {v}");
            let trace = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"));
            assert_eq!(trace.len(), 1, "{b} {cfg}: {v}");
            assert_eq!(trace[0]["vars"]["p"], "b", "{b} {cfg}: {v}");
        }
        // the search keeps one state of the class, `p = a`, and passes as TLC's does
        let (code, v) = check(dir.path(), "SimOrbit", tla, safety, b, &[]);
        assert_eq!(code, Some(0), "{b} search: {v}");
        assert_eq!(counts(&v), (1, 3, 1), "{b} search: {v}");
    }
}

/// Simulation runs initial-state invariant checks with effects enabled, so register writes
/// (`SimRegisters`) and prints (`SimPrint`) happen as in TLC rather than being muted
#[test]
fn simulation_runs_initial_invariant_effects() {
    let dir = tempfile::tempdir().expect("temp dir");
    let sim = [
        "--simulate",
        "--num-traces",
        "1",
        "--depth",
        "2",
        "--seed",
        "1",
    ];
    let regs_tla = "---- MODULE SimRegisters ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Write == TLCSet(1, x + 1)
Read == TLCGet(1) = 1
====
";
    let regs_cfg = "INIT Init\nNEXT Next\nINVARIANTS Write Read\nCHECK_DEADLOCK FALSE\n";
    let print_tla = "---- MODULE SimPrint ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == PrintT(<<\"inv\", x>>)
====
";
    let print_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    for b in EVERY_BACKEND {
        for (name, tla, cfg, expected) in [
            ("SimRegisters", regs_tla, regs_cfg, vec![]),
            ("SimPrint", print_tla, print_cfg, vec!["<<\"inv\", 0>>"; 3]),
        ] {
            let (code, v) = check(dir.path(), name, tla, cfg, b, &sim);
            assert_eq!(code, Some(0), "{name} {b}: {v}");
            assert_eq!(v["result"], "ok", "{name} {b}: {v}");
            assert_eq!(v["simulation"]["states_generated"], 3, "{name} {b}: {v}");
            assert_eq!(v["simulation"]["traces_completed"], 1, "{name} {b}: {v}");
            assert_eq!(prints(&v), expected, "{name} {b}: {v}");
        }
    }
}

/// `--slots 2` has no room for the ordered successor `x = 2`, whose level is still checked as TLC
/// does: its evaluation error on `A` (exit 76) comes before the pruned violation of `B` at
/// `x = 3`, with the same prints, counts and trace as with no limit
#[test]
fn a_level_past_the_slots_keeps_the_error_before_a_pruned_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE FixedError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \\/ /\\ x' = 1 /\\ PrintT(\"one\")
        \\/ /\\ x' = 2 /\\ PrintT(\"two\")
        \\/ /\\ x' = 3 /\\ PrintT(\"three\")
Keep == x # 3
A == IF x = 2 THEN 1 \\div (x - 2) = 0 ELSE TRUE
B == x # 3
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        // TLC repeats Next through x = 2 to print the trace, then through
        // the pruned violation at x = 3 while collecting the call stack
<<<<<<< HEAD
        for extra in [&[][..], &["--slots", "2"]] {
            let (code, v) = check(dir.path(), "FixedError", tla, cfg, b, extra);
            if forced(b) {
                Decline::Effects.assert(b, code, &v);
                continue;
            }
            assert_eq!(code, Some(76), "{b} {extra:?}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{b} {extra:?}: {v}");
            assert_eq!(v["error"]["invariant"], "A", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0, 2], "{b} {extra:?}: {v}");
            assert_eq!(
                prints(&v),
                [
                    "\"one\"",
                    "\"two\"",
                    "\"one\"",
                    "\"two\"",
                    "\"one\"",
                    "\"two\"",
                    "\"three\""
                ],
                "{b} {extra:?}: {v}"
            );
            let totals = crate::support::stop_totals(&v);
            assert_eq!(totals["generated"], 3, "{b} {extra:?}: {v}");
            assert_eq!(totals["distinct"], 3, "{v}");
            assert_eq!(totals["queue"], 1, "{v}");
        }
||||||| 3e86a7b80
        let (code, v) = check(dir.path(), "FixedError", tla, cfg, b, &[]);
        if forced(b) {
            Decline::Effects.assert(b, code, &v);
            let (code, v) = check(dir.path(), "FixedError", tla, cfg, b, &["--slots", "2"]);
            Decline::Effects.assert(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(76), "auto {b}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "auto {b}: {v}");
        assert_eq!(v["error"]["invariant"], "A", "auto {b}: {v}");
        assert_eq!(xs(&v), vec![0, 2], "auto {b}: {v}");
        assert_eq!(
            prints(&v),
            [
                "\"one\"",
                "\"two\"",
                "\"one\"",
                "\"two\"",
                "\"one\"",
                "\"two\"",
                "\"three\""
            ],
            "auto {b}: {v}"
        );
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["generated"], 3, "{v}");
        assert_eq!(totals["distinct"], 3, "{v}");
        assert_eq!(totals["queue"], 1, "{v}");

        // fixed --slots 2 stops on capacity instead of printing "three" or reporting B (exit 12)
        let (code, v) = check(dir.path(), "FixedError", tla, cfg, b, &["--slots", "2"]);
        assert_eq!(code, Some(1), "fixed {b}: {v}");
        assert_eq!(v["result"], "stopped", "fixed {b}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "fixed {b}: {v}");
        assert_eq!(v["error"]["message"], "table full", "fixed {b}: {v}");
        assert_eq!(prints(&v), vec!["\"one\"", "\"two\""], "fixed {b}: {v}");
=======
        let (code, v) = check(dir.path(), "FixedError", tla, cfg, b, &[]);
        assert_eq!(code, Some(76), "auto {b}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "auto {b}: {v}");
        assert_eq!(v["error"]["invariant"], "A", "auto {b}: {v}");
        assert_eq!(xs(&v), vec![0, 2], "auto {b}: {v}");
        assert_eq!(
            prints(&v),
            [
                "\"one\"",
                "\"two\"",
                "\"one\"",
                "\"two\"",
                "\"one\"",
                "\"two\"",
                "\"three\""
            ],
            "auto {b}: {v}"
        );
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["generated"], 3, "{v}");
        assert_eq!(totals["distinct"], 3, "{v}");
        assert_eq!(totals["queue"], 1, "{v}");

        // with --slots 2 a compiled search checks A on x = 2 before its table takes the state. The
        // interpreter stops there, before it prints "three" or reports B (exit 12)
        let (code, fixed) = check(dir.path(), "FixedError", tla, cfg, b, &["--slots", "2"]);
        if b != "interp" {
            assert_eq!(code, Some(76), "fixed {b}: {fixed}");
            for part in ["error", "trace", "prints"] {
                assert_eq!(fixed[part], v[part], "fixed {b}: {fixed}");
            }
            continue;
        }
        let v = fixed;
        assert_eq!(code, Some(1), "fixed {b}: {v}");
        assert_eq!(v["result"], "stopped", "fixed {b}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "fixed {b}: {v}");
        assert_eq!(v["error"]["message"], "table full", "fixed {b}: {v}");
        assert_eq!(prints(&v), vec!["\"one\"", "\"two\""], "fixed {b}: {v}");
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }
}

/// When Init has multiple states and a later state's CONSTRAINT reads a register written by an
/// earlier initial state's invariant, the compiled searches, which fix no order for the reads,
/// decline rather than evaluate CONSTRAINT before the invariant write and keep a state TLC prunes
#[test]
fn initial_constraint_reading_register_written_by_invariant_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ConstraintWrongVerdict ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x \\in 0..1
Next == IF x = 1 THEN x' = 2 ELSE UNCHANGED x
Keep == TLCGet(1) = 0
Write == TLCSet(1, 1)
Safe == x # 2
====
";
    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS Write Safe\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "ConstraintWrongVerdict", tla, cfg, b, &[]);
        // the CONSTRAINT reads x = 1 after the invariants of x = 0 wrote the register: TLC
        // 2026.11.28 (-workers 1) prunes x = 1 and passes, 1 distinct of 3 generated, 2 of
        // them initial
        if forced(b) {
            Decline::InitReadsCheck.assert(b, code, &v);
            continue;
        }
        Answer::new(0, (1, 3, 1)).assert(b, code, &v);
        assert_eq!(v["stats"]["init_generated"], 2, "{b}: {v}");
    }
}

/// A temporal state atom's error on an earlier initial state (`x = 0`) is not hidden by a later
/// initial state's (`x = 1`) invariant violation (`TemporalBeforeSafety`): TLC prints the error,
/// checks Init again, reports `Inv` on `x = 1` and exits 255 with 2 generated, 2 distinct and 2
/// queued. A pruned `x = 0` is skipped, and an earlier invariant violation without a temporal
/// error still reports the invariant
#[test]
fn initial_temporal_atom_error_beats_later_initial_invariant_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");

    let tla = "---- MODULE TemporalBeforeSafety ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Inv == x = 0
P == <>(1 \\div x = 1)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            let (code, v) = check(dir.path(), "TemporalBeforeSafety", tla, cfg, b, extra);
            assert_eq!(code, Some(255), "{b} {extra:?}: {v}");
            assert_eq!(v["result"], "error", "{b} {extra:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "temporal_evaluation",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Inv", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![1], "{b} {extra:?}: {v}");
            assert_eq!(
                *crate::harness::continued_stop(&v),
                serde_json::json!({"depth": 1, "generated": 2, "distinct": 2, "queue": 2, "init": null}),
                "{b} {extra:?}: {v}"
            );
        }
    }

    // when x = 0 is pruned by CONSTRAINT, TLC never evaluates temporal state atoms on it
    let pruned_tla = "---- MODULE TemporalPrunedInit ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Keep == x # 0
P == <>(1 \\div x = 1)
====
";
    let pruned_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "TemporalPrunedInit",
            pruned_tla,
            pruned_cfg,
            b,
            &[],
        );
        assert_eq!(code, Some(0), "pruned {b}: {v}");
        assert_eq!(counts(&v), (1, 3, 1), "pruned {b}: {v}");
    }

    // when x = 0 violates Inv without erroring in P, x = 0's Inv violation beats x = 1's error
    let earlier_inv_tla = "---- MODULE InvBeforeTemporal ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Inv == x # 0
P == <>(IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE)
====
";
    let earlier_inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "InvBeforeTemporal",
            earlier_inv_tla,
            earlier_inv_cfg,
            b,
            &[],
        );
        assert_eq!(code, Some(12), "earlier inv {b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "earlier inv {b}: {v}");
        assert_eq!(xs(&v), vec![0], "earlier inv {b}: {v}");
    }
}

/// `warpspec tlc` prints both generated and distinct initial counts on Init's completion line
/// (`EC.TLC_INIT_GENERATED2` = 2191) when CONSTRAINT prunes initial states
#[test]
fn tlc_adapter_reports_initial_generated_count_when_constraint_prunes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ContinueInit ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Keep == x # 0
A == x # 0
B == x # 0
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "ContinueInit", tla, cfg);
    for b in BACKENDS {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf),
                arg(&spec),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{b} tlc:\n{text}");
        assert!(
            text.contains(
                "Finished computing initial states: 3 states generated, with 2 of them distinct at "
            ),
            "{b} tlc:\n{text}"
        );
        assert!(
            text.contains("5 states generated, 2 distinct states found, 0 states left on queue."),
            "{b} tlc:\n{text}"
        );

        let tool = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-tool",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf),
                arg(&spec),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc -tool");
        let tool_text = stdout(&tool);
        assert_eq!(tool.status.code(), Some(0), "{b} tlc -tool:\n{tool_text}");
        assert!(
            tool_text.contains(
                "@!@!@STARTMSG 2191:0 @!@!@\nFinished computing initial states: 3 states generated, with 2 of them distinct at "
            ),
            "{b} tlc -tool:\n{tool_text}"
        );
    }
}

/// `warpspec tlc -workers 1` on `spec` and `conf` with the CPU `backend`: its exit code and
/// stdout
fn tlc(spec: &Path, conf: &Path, backend: &str, extra: &[&str]) -> (Option<i32>, String) {
    let mut args = vec!["tlc", "-workers", "1"];
    args.extend_from_slice(extra);
    args.extend_from_slice(&["-config", arg(conf), arg(spec)]);
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(&args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .cpu_backend_env(backend)
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc");
    (out.status.code(), stdout(&out))
}

const SIM_ONE: [&str; 7] = [
    "--simulate",
    "--num-traces",
    "1",
    "--depth",
    "1",
    "--seed",
    "1",
];

/// Simulation samples Init's states with their multiplicity, as TLC's simulator does, so `x = 0`,
/// emitted twice by `SimDuplicate`'s Init, runs Inv twice: the first run passes (`<<"inv", 0>>`),
/// the second sees the register it wrote (`<<"inv", 1>>`) and fails. TLC (2026.11.28, `-simulate
/// num=1 -depth 1`) exits 12 with the trace `x = 0`
#[test]
fn simulation_keeps_duplicate_initial_states() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE SimDuplicate ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == (x = 0) \\/ (x \\in {0, 1})
Next == x' = 1
Inv == IF x = 0 THEN
          LET n == TLCGet(1) IN TLCSet(1, n + 1) /\\ PrintT(<<\"inv\", n>>) /\\ n = 0
       ELSE TRUE
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "SimDuplicate", tla, cfg, b, &SIM_ONE);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), vec![0], "{b}: {v}");
        assert_eq!(
            prints(&v),
            vec!["<<\"inv\", 0>>", "<<\"inv\", 1>>"],
            "{b}: {v}"
        );
        assert_eq!(v["simulation"]["states_generated"], 3, "{b}: {v}");
    }
}

/// Simulation checks every initial state's invariants before any initial property, as TLC's
/// simulator does, so `SimChecks` fails invariant I on `x = 1` rather than property P on `x = 0`.
/// TLC (2026.11.28) exits 12 on I with the trace `x = 1`
#[test]
fn simulation_checks_initial_invariants_before_properties() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE SimChecks ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..1
Next == x' = (x + 1) % 2
I == x = 0
P == (x # 0) /\\ []<>(x = 1)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT I\nPROPERTY P\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "SimChecks", tla, cfg, b, &SIM_ONE);
        if left_to_interpreter("SimChecks", (b, &SIM_ONE), true, code, &v) {
            continue;
        }
        assert_eq!(v["simulation"]["states_generated"], 2, "{b}: {v}");
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "I", "{b}: {v}");
        assert_eq!(xs(&v), vec![1], "{b}: {v}");
    }
}

/// A temporal atom's error on an initial state does not end the Init walk. TLC prints it and
/// checks Init again with every check forced, so in `SameStateLive` the error on `x = 0` is
/// followed by Static's violation on that state (exit 255, 1 generated, 1 distinct), and in
/// `TemporalAndInitError` the replay's error in P on `x = 1` sets the exit to 75 (2 generated, 2
/// distinct). Confirmed with TLC 2026.11.28
#[test]
fn an_initial_temporal_atom_error_replays_init() {
    let dir = tempfile::tempdir().expect("temp dir");
    let same = "---- MODULE SameStateLive ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in 0..2
Next == x' = (x + 1) % 3
Static == x = 2
Temporal == <>((1 \\div x) = 1)
====
";
    let same_cfg = "INIT Init\nNEXT Next\nPROPERTY Static\nPROPERTY Temporal\n";
    let both = "---- MODULE TemporalAndInitError ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..2
Next == x' = (x + 1) % 3
P == IF x = 1 THEN (1 \\div (x - 1)) = 1 ELSE TRUE
Q == <>(IF x = 0 THEN (1 \\div x) = 1 ELSE TRUE)
====
";
    let both_cfg = "INIT Init\nNEXT Next\nPROPERTIES P Q\nCHECK_DEADLOCK FALSE\n";
    let stopped = |n: u64| serde_json::json!({"depth": 1, "generated": n, "distinct": n, "queue": n, "init": null});
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "SameStateLive", same, same_cfg, b, &[]);
        assert_eq!(code, Some(255), "same {b}: {v}");
        assert_eq!(v["error"]["kind"], "temporal_evaluation", "same {b}: {v}");
        assert_eq!(v["violation"]["kind"], "initial", "same {b}: {v}");
        assert_eq!(v["violation"]["property"], "Static", "same {b}: {v}");
        assert_eq!(xs(&v), vec![0], "same {b}: {v}");
        assert_eq!(*continued_stop(&v), stopped(1), "same {b}: {v}");

        let (code, v) = check(dir.path(), "TemporalAndInitError", both, both_cfg, b, &[]);
        assert_eq!(code, Some(75), "both {b}: {v}");
        assert_eq!(v["error"]["kind"], "property_evaluation", "both {b}: {v}");
        assert_eq!(
            v["error"]["property"], "P: initial predicate",
            "both {b}: {v}"
        );
        assert_eq!(*continued_stop(&v), stopped(2), "both {b}: {v}");

        let (spec, conf) = write_spec(dir.path(), "SameStateLive", same, same_cfg);
        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(255), "same tlc {b}:\n{text}");
        assert!(
            text.contains(
                "Error: The second argument of \\div is 0.\nError: Property Static is violated by the initial state:\nx = 0\n"
            ),
            "same tlc {b}:\n{text}"
        );
        assert!(
            text.contains("1 states generated, 1 distinct states found, 1 states left on queue."),
            "same tlc {b}:\n{text}"
        );

        let (spec, conf) = write_spec(dir.path(), "TemporalAndInitError", both, both_cfg);
        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(75), "both tlc {b}:\n{text}");
        assert!(
            text.contains("2 states generated, 2 distinct states found, 2 states left on queue."),
            "both tlc {b}:\n{text}"
        );
        // TLC reports the replay error followed by its evaluation context
        assert_eq!(text.matches("Error:").count(), 2, "both tlc {b}:\n{text}");
        assert!(
            text.contains("Error: The second argument of \\div is 0.\nError: The error occurred when TLC was evaluating the nested"),
            "both tlc {b}:\n{text}"
        );
    }
}

/// Under SYMMETRY, the default liveness check of the unreduced graph traces the initial state that
/// violates P (`p = a`), as TLC does (exit 13)
#[test]
fn symmetry_liveness_traces_initial_property_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE LivenessTrace ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLE p
Init == p \\in {a, b}
Next == UNCHANGED p
Sym == Permutations({a, b})
P == (p = b) /\\ []<>(p = b)
====
";
    let cfg = "CONSTANTS a = a\n          b = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let spill_dir = tempfile::tempdir().expect("spill dir");
    let spill = arg(spill_dir.path());
    for b in BACKENDS.into_iter().chain(["interp"]) {
        // the interpreter does not support --spill; compiled backends support both
        for extra in [&[][..], &["--spill", spill]] {
            let (code, v) = check(dir.path(), "LivenessTrace", tla, cfg, b, extra);
            if !extra.is_empty() && b == "interp" {
                assert_eq!(code, Some(1), "{b} {extra:?}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["stats"].is_null() && v["trace"].is_null());
                continue;
            }
            assert_eq!(code, Some(13), "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["property"],
                "line 8, col 7 to line 8, col 11 of module LivenessTrace",
                "{b} {extra:?}: {v}"
            );
            let trace = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"));
            assert_eq!(trace.len(), 1, "{b} {extra:?}: {v}");
            assert_eq!(trace[0]["vars"]["p"], "a", "{b} {extra:?}: {v}");
        }
    }
}

/// Under `--continue`, an Init that passes the slots stops the run once it is checked to its end,
/// with the prints TLC's Init makes and none of Next's states
#[test]
fn an_init_past_the_slots_under_continue_stops() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ContinueFull ----
EXTENDS Naturals, TLC
VARIABLE x
Init == \\E a \\in 0..10 : PrintT(<<\"init\", a>>) /\\ x = a
Next == x' = (x + 1) % 11
Inv == PrintT(<<\"inv\", x>>) /\\ x \\in 0..10
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let want: Vec<String> = (0..=10)
        .flat_map(|x| [format!("<<\"init\", {x}>>"), format!("<<\"inv\", {x}>>")])
        .collect();
    for b in EVERY_BACKEND {
        let extra = ["--continue", "--slots", "4"];
        let (code, v) = check(dir.path(), "ContinueFull", tla, cfg, b, &extra);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{b}: {v}");
        assert_eq!(prints(&v), want, "{b}: {v}");
    }
}

/// `--emitted-init` keeps the full simulation Init stream even when a pruned initial
/// state raises an invariant or PROPERTY evaluation error, so simulation matches TLC's check
/// order and prints: `SimPrunedPropError` exits 12 on invariant `I` at `x = 2` (3 generated),
/// and `SimPrunedFatal` exits 255 printing `0, 1, 2`, 3 generated, error on `I` at `x = 0`
/// (with and without `--no-trace`). Confirmed with TLC 2026.11.28
#[test]
fn simulation_keeps_full_init_stream_past_pruned_errors() {
    let dir = tempfile::tempdir().expect("temp dir");
    let prop_tla = "---- MODULE SimPrunedPropError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Keep == x # 0
P == 1 \\div x = 1
I == x # 2
====
";
    let prop_cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT I\nPROPERTY P\n";
    let fatal_tla = "---- MODULE SimPrunedFatal ----
EXTENDS Integers, TLC
VARIABLE x
Init == \\E a \\in 0..2 : PrintT(<<\"init\", a>>) /\\ x = a
Next == UNCHANGED x
Keep == x # 0
I == (1 \\div x) > 0
====
";
    let fatal_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT I\n";
    let fatal_prints = vec![
        "<<\"init\", 0>>".to_string(),
        "<<\"init\", 1>>".to_string(),
        "<<\"init\", 2>>".to_string(),
    ];
    for b in EVERY_BACKEND {
        let (code, v) = check(
            dir.path(),
            "SimPrunedPropError",
            prop_tla,
            prop_cfg,
            b,
            &SIM_ONE,
        );
        if !left_to_interpreter("SimPrunedPropError", (b, &SIM_ONE), true, code, &v) {
            assert_eq!(code, Some(12), "prop {b}: {v}");
            assert_eq!(v["violation"]["property"], "I", "prop {b}: {v}");
            assert_eq!(xs(&v), vec![2], "prop {b}: {v}");
            assert_eq!(v["simulation"]["states_generated"], 3, "prop {b}: {v}");
        }

        let mut no_trace = SIM_ONE.to_vec();
        no_trace.push("--no-trace");
        for args in [SIM_ONE.as_slice(), &no_trace] {
            let (code, v) = check(dir.path(), "SimPrunedFatal", fatal_tla, fatal_cfg, b, args);
            if left_to_interpreter("SimPrunedFatal", (b, args), true, code, &v) {
                assert!(prints(&v).is_empty());
                continue;
            }
            assert_eq!(code, Some(255), "fatal {b}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "fatal {b}: {v}");
            assert_eq!(v["error"]["invariant"], "I", "fatal {b}: {v}");
            assert_eq!(prints(&v), fatal_prints, "fatal {b}: {v}");
            if args.contains(&"--no-trace") {
                assert!(v["trace"].is_null(), "{b}: {v}");
            } else {
                assert_eq!(xs(&v), vec![0], "fatal {b}: {v}");
            }
            assert_eq!(v["simulation"]["states_generated"], 3, "fatal {b}: {v}");
        }
    }
}

/// Init generates nine states, which pass `--slots 4`, and is checked to its end: `I` fails at
/// `x = 6` after the prints 0 to 6, as in TLC, and with no failure, or under `--continue`, the
/// check stops before the next level, past all nine prints
#[test]
fn plain_init_past_the_slots_is_printed_and_checked_to_its_end() {
    let dir = tempfile::tempdir().expect("temp dir");
    let inv_tla = "---- MODULE PlainInitFullInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == \\E a \\in 0..8 : PrintT(<<\"init\", a>>) /\\ x = a
Next == UNCHANGED x
I == x # 6
====
";
    let inv_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT I\n";
    let plain_tla = "---- MODULE PlainInitFull ----
EXTENDS Naturals, TLC
VARIABLE x
Init == \\E a \\in 0..8 : PrintT(<<\"init\", a>>) /\\ x = a
Next == UNCHANGED x
====
";
    let plain_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let want: Vec<String> = (0..=8).map(|x| format!("<<\"init\", {x}>>")).collect();
    for b in EVERY_BACKEND {
        for extra in [&["--slots", "4"][..], &["--continue", "--slots", "4"][..]] {
            let (code, v) = check(dir.path(), "PlainInitFullInv", inv_tla, inv_cfg, b, extra);
<<<<<<< HEAD
            if forced(b) {
                let why = if extra.contains(&"--continue") {
                    CONTINUED_EFFECTS
                } else {
                    CompiledDecline::Effects
                };
                assert_declined(b, code, &v, why);
                continue;
            }
            if !extra.contains(&"--continue") {
                assert_eq!(code, Some(12), "inv {b} {extra:?}: {v}");
                assert_eq!(v["violation"]["property"], "I", "inv {b} {extra:?}: {v}");
                assert_eq!(xs(&v), vec![6], "inv {b} {extra:?}: {v}");
                assert_eq!(prints(&v), want[..=6], "inv {b} {extra:?}: {v}");
                continue;
            }
||||||| 3e86a7b80
            if forced(b) {
                let why = if extra.contains(&"--continue") {
                    CONTINUED_EFFECTS
                } else {
                    CompiledDecline::Effects
                };
                assert_declined(b, code, &v, why);
                continue;
            }
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            assert_eq!(code, Some(1), "inv {b} {extra:?}: {v}");
            assert_eq!(v["error"]["kind"], "capacity", "inv {b} {extra:?}: {v}");
            assert_eq!(prints(&v), want, "inv {b} {extra:?}: {v}");
        }
        let (code, v) = check(
            dir.path(),
            "PlainInitFull",
            plain_tla,
            plain_cfg,
            b,
            &["--slots", "4"],
        );
        assert_eq!(code, Some(1), "plain {b}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "plain {b}: {v}");
        assert_eq!(prints(&v), want, "plain {b}: {v}");
    }
}

/// Under SYMMETRY, the Init summary reports the deduplicated distinct seed count (`stats.init = 1`
/// and `2 states generated, with 1 of them distinct` in `warpspec tlc`), matching TLC 2026.11.28
/// across exact, fixed, compact, and compact-spill on both CPU backends
#[test]
fn symmetry_init_summary_counts_distinct_orbits() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE SymInitCount ----
EXTENDS TLC
CONSTANTS a, b
VARIABLE p
Init == p \\in {a, b}
Next == UNCHANGED p
Perm == Permutations({a, b})
====
";
    let cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS a = a\n b = b\nSYMMETRY Perm\n";
    let spill_dir = tempfile::tempdir().expect("spill dir");
    let spill = arg(spill_dir.path());
    for b in BACKENDS {
        for extra in [
            &[][..],
            &["--slots", "16"][..],
            &["--compact", "64"][..],
            &["--compact", "64", "--spill", spill][..],
        ] {
            let (code, v) = check(dir.path(), "SymInitCount", tla, cfg, b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(v["stats"]["init"], 1, "{b} {extra:?}: {v}");
            assert_eq!(v["stats"]["distinct"], 1, "{b} {extra:?}: {v}");
            assert_eq!(v["stats"]["generated"], 3, "{b} {extra:?}: {v}");
            assert_eq!(v["stats"]["depth"], 1, "{b} {extra:?}: {v}");
        }
        let (spec, conf) = write_spec(dir.path(), "SymInitCount", tla, cfg);
        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(0), "tlc {b}:\n{text}");
        assert!(
            text.contains(
                "Finished computing initial states: 2 states generated, with 1 of them distinct"
            ),
            "tlc {b}:\n{text}"
        );
    }
}

/// An Init branch error or VIEW error after pruned initial states preserves the generated count
/// (exit 75, `1 generated, 0 distinct, 0 queued` for `PrunedBeforeInitError` and `2 generated, 0
/// distinct, 0 queued` for `PrunedBeforeViewError`), matching TLC 2026.11.28
#[test]
fn init_branch_and_view_errors_after_pruned_states_keep_generated_count() {
    let dir = tempfile::tempdir().expect("temp dir");
    let init_tla = "---- MODULE PrunedBeforeInitError ----
EXTENDS Integers, TLC
VARIABLE x
Init == \\/ x = 0
        \\/ Assert(FALSE, \"late\") /\\ x = 1
Next == UNCHANGED x
Keep == x = 1
====
";
    let init_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n";
    let view_tla = "---- MODULE PrunedBeforeViewError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Keep == x # 0
V == IF x = 1 THEN Assert(FALSE, \"view\") ELSE x
====
";
    let view_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nVIEW V\n";
    let stopped = |g: u64| serde_json::json!({"depth": 1, "generated": g, "distinct": 0, "queue": 0, "init": null});
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "16"][..], &["--compact", "64"][..]] {
            let (code, v) = check(
                dir.path(),
                "PrunedBeforeInitError",
                init_tla,
                init_cfg,
                b,
                extra,
            );
            assert_eq!(code, Some(75), "init {b} {extra:?}: {v}");
            assert_eq!(
                *crate::harness::continued_stop(&v),
                stopped(1),
                "init {b} {extra:?}: {v}"
            );
        }
        let (spec, conf) = write_spec(dir.path(), "PrunedBeforeInitError", init_tla, init_cfg);
        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(75), "init tlc {b}:\n{text}");
        assert!(
            text.contains("1 states generated, 0 distinct states found, 0 states left on queue."),
            "init tlc {b}:\n{text}"
        );
    }
    // the unselected integer branch and Assert have different representations
    for b in [AUTO_COLD, "interp"] {
        let (code, v) = check(
            dir.path(),
            "PrunedBeforeViewError",
            view_tla,
            view_cfg,
            b,
            &[],
        );
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "view_evaluation", "{b}: {v}");
        assert_eq!(*crate::harness::continued_stop(&v), stopped(2), "{b}: {v}");
    }
    // a Boolean on both branches lets the compiled model reach the same failed VIEW
    let compiled = view_tla.replace("ELSE x", "ELSE TRUE");
    let view_tla = compiled.as_str();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for extra in [&[][..], &["--slots", "16"][..]] {
            let (code, v) = check(
                dir.path(),
                "PrunedBeforeViewError",
                view_tla,
                view_cfg,
                backend,
                extra,
            );
            assert_eq!(code, Some(75), "view {backend} {extra:?}: {v}");
            assert_eq!(
                *crate::harness::continued_stop(&v),
                stopped(2),
                "view {backend} {extra:?}: {v}"
            );
        }
        let (spec, conf) = write_spec(dir.path(), "PrunedBeforeViewError", view_tla, view_cfg);
        let (code, text) = tlc(&spec, &conf, backend, &[]);
        assert_eq!(code, Some(75), "view tlc {backend}:\n{text}");
        assert!(
            text.contains("2 states generated, 0 distinct states found, 0 states left on queue."),
            "view tlc {backend}:\n{text}"
        );
    }
}

/// When an initial temporal atom error triggers TLC's second Init pass and
/// that replay hits a pruned invariant evaluation error (`ReplayPruneError`), TLC 2026.12.01
/// prints one error block, whose positions are the invariant's, and exits 75 with
/// `2 generated, 1 distinct, 1 queued`; `warpspec tlc` reports the invariant's error alone
#[test]
fn replay_pruned_invariant_error_reports_the_replay_alone() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ReplayPruneError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
Keep == x # 1
I == IF x = 1 THEN Assert(FALSE, \"inv\") ELSE x \\in 0..3
Live == <> (1 \\div x = 1)
====
";
    let cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT I\nPROPERTY Live\n";
    let (spec, conf) = write_spec(dir.path(), "ReplayPruneError", tla, cfg);
    for b in BACKENDS {
        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(75), "tlc {b}:\n{text}");
        assert!(
            text.contains(
                "Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\"inv\""
            ),
            "tlc {b}:\n{text}"
        );
        assert!(!text.contains("argument of \\div is 0"), "tlc {b}:\n{text}");
        assert_eq!(
            text.matches("Error: The first argument").count(),
            1,
            "tlc {b}:\n{text}"
        );
        assert!(
            text.contains("2 states generated, 1 distinct states found, 1 states left on queue."),
            "tlc {b}:\n{text}"
        );
    }
}

/// Temporal predicate P raises on `x = 0`, and as TLC computes Init again Q raises on `x = 1`
/// (`ReplayTwice`). TLC 2026.12.01 prints one error block at Q's failure and exits 75 with `2
/// generated, 2 distinct, 2 queued`; `warpspec` reports Q alone, as a PROPERTY's predicate rather
/// than an invariant
#[test]
fn init_replay_error_reports_the_second_atom_alone() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ReplayTwice ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
P == <>(IF x = 0 THEN 1 \\div x = 1 ELSE TRUE)
Q == <>(IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE)
====
";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES P Q\n";
    let stopped =
        serde_json::json!({"depth": 1, "generated": 2, "distinct": 2, "queue": 2, "init": null});
    let (spec, conf) = write_spec(dir.path(), "ReplayTwice", tla, cfg);
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "ReplayTwice", tla, cfg, b, &[]);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "property_evaluation", "{b}: {v}");
        assert_eq!(v["error"]["property"], "Q: state predicate 1", "{b}: {v}");
        assert!(v["error"]["invariant"].is_null(), "{b}: {v}");
        assert!(v["violation"].is_null(), "{b}: {v}");
        assert_eq!(*continued_stop(&v), stopped, "{b}: {v}");

        let (code, text) = tlc(&spec, &conf, b, &[]);
        assert_eq!(code, Some(75), "tlc {b}:\n{text}");
        assert_eq!(text.matches("Error:").count(), 2, "tlc {b}:\n{text}");
        assert!(
            text.contains(
                "Error: The second argument of \\div is 0.\nError: The error occurred when TLC was evaluating the nested"
            ),
            "tlc {b}:\n{text}"
        );
        assert!(!text.contains("invariant"), "tlc {b}:\n{text}");
        assert!(
            text.contains("2 states generated, 2 distinct states found, 2 states left on queue."),
            "tlc {b}:\n{text}"
        );
    }
}

/// The BFS stop at a pruned initial state whose invariant raises is the search's, not Init's. In
/// `DfidCut` the CONSTRAINT prunes `x = 0`, where Inv divides by zero, and Init's second branch
/// prints `"late-init"` and fails an Assert. TLC 2026.11.28 BFS stops at the division (exit 75,
/// `1 generated, 0 distinct, 0 queued`) and prints nothing, while `-dfid 3` computes all of Init
/// first, prints `"late-init"` on both passes and reports the Assert (exit 75). A compiled
/// depth-first search asked for by name takes no Init that raises
#[test]
fn dfid_computes_init_past_a_pruned_invariant_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE DfidCut ----
EXTENDS Naturals, TLC
VARIABLE x
Init == \\/ x = 0
        \\/ x = 1 /\\ PrintT(\"late-init\") /\\ Assert(FALSE, \"late-error\")
Next == UNCHANGED x
Keep == x # 0
Inv == IF x = 0 THEN 1 \\div x = 0 ELSE TRUE
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let stopped =
        serde_json::json!({"depth": 1, "generated": 1, "distinct": 0, "queue": 0, "init": null});
    for b in EVERY_BACKEND {
        let (code, v) = check(dir.path(), "DfidCut", tla, cfg, b, &["--dfid", "3"]);
        let answer = Answer::new(75, (0, 0, 0))
            .prints(&["\"late-init\"", "\"late-init\""])
            .depth_first();
        if forced(b) {
            let why = crate::evaluation_order::Decline::Runner("incomplete Init batch");
            assert_declined(&format!("dfid {b}"), code, &v, why);
        } else {
            answer.assert(&format!("dfid {b}"), code, &v);
            assert_eq!(v["error"]["kind"], "init_evaluation", "dfid {b}: {v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("Assert")),
                "dfid {b}: {v}"
            );
            assert!(v["trace"].is_null(), "dfid {b}: {v}");
        }

        for extra in [&[][..], &["--slots", "16"][..]] {
            let (code, v) = check(dir.path(), "DfidCut", tla, cfg, b, extra);
            let answer = Answer::new(75, (0, 1, 1));
            answer.assert(&format!("bfs {b} {extra:?}"), code, &v);
            assert_eq!(v["error"]["kind"], "evaluation", "bfs {b} {extra:?}: {v}");
            assert_eq!(
                *crate::harness::continued_stop(&v),
                stopped,
                "bfs {b} {extra:?}: {v}"
            );
        }

        if b != "interp" {
            let (code, v) = check(dir.path(), "DfidCut", tla, cfg, b, &["--compact", "64"]);
            assert_eq!(code, Some(75), "compact {b}: {v}");
            assert_eq!(v["compiled_bfs"], stopped, "compact {b}: {v}");
            assert!(v["trace"].is_null(), "compact {b}: {v}");
            assert_eq!(prints(&v), Vec::<String>::new(), "compact {b}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "compact {b}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "compact {b}: {v}");
            assert_eq!(
                *crate::harness::continued_stop(&v),
                stopped,
                "compact {b}: {v}"
            );
        }
    }
}

/// A conformance check matches a log against every state Init allows, past a pruned initial state
/// whose invariant raises. In `ConformCut` the CONSTRAINT prunes `x = 0`, where Inv divides by
/// zero, so TLC 2026.11.28 BFS stops there (exit 75, `1 generated, 0 distinct, 0 queued`), but the
/// log `{"x":1}` starts in Init's `x = 1` and conforms, with or without `--no-invariants`
#[test]
fn conform_keeps_init_past_a_pruned_invariant_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ConformCut ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Keep == x # 0
Inv == IF x = 0 THEN 1 \\div x = 0 ELSE TRUE
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "ConformCut", tla, cfg);
    let log = dir.path().join("ConformCut.jsonl");
    std::fs::write(&log, "{\"x\":1}\n").expect("write the log");
    let stopped =
        serde_json::json!({"depth": 1, "generated": 1, "distinct": 0, "queue": 0, "init": null});
    for b in EVERY_BACKEND {
        for extra in [&[][..], &["--no-invariants"][..]] {
            let mut args = vec![
                "conform",
                arg(&spec),
                arg(&conf),
                arg(&log),
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "conform {b} {extra:?}: {v}");
            assert_eq!(v["verdict"], "conforms", "conform {b} {extra:?}: {v}");
            assert_eq!(v["matched"], 1, "{b}: {v}");
        }

        let (code, v) = check(dir.path(), "ConformCut", tla, cfg, b, &[]);
        assert_eq!(code, Some(75), "bfs {b}: {v}");
        assert_eq!(stop_totals(&v), &stopped, "bfs {b}: {v}");
    }
}

/// TLC's second pass over Init after a temporal atom's error checks every initial state, those
/// sharing a VIEW with an earlier one too. In `ViewReplay` `x = 0` and `x = 1` share the view `x
/// \div 2`; P divides by zero on `x = 0`, and Inv fails on `x = 1`. TLC 2026.11.28 reports both
/// errors, traces `x = 1`, and stops with `2 generated, 1 distinct, 1 queued` (exit 255), in
/// memory and with the liveness graph on disk, on both `rustc` and `jit`
#[test]
fn init_replay_checks_states_that_share_a_view() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ViewReplay ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
V == x \\div 2
Inv == x = 0
P == <> (IF x = 0 THEN 1 \\div x = 0 ELSE x = 0)
====
";
    let cfg = "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let spill = dir.path().join("spill");
    let stopped =
        serde_json::json!({"depth": 1, "generated": 2, "distinct": 1, "queue": 1, "init": null});
    for backend in EVERY_BACKEND {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            if backend == "interp" && !extra.is_empty() {
                continue;
            }
            let (code, v) = check(dir.path(), "ViewReplay", tla, cfg, backend, extra);
            assert_eq!(code, Some(255), "{backend} {extra:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "temporal_evaluation",
                "{backend} {extra:?}: {v}"
            );
            assert_eq!(
                v["violation"]["property"], "Inv",
                "{backend} {extra:?}: {v}"
            );
            assert_eq!(xs(&v), vec![1], "{backend} {extra:?}: {v}");
            assert_eq!(*continued_stop(&v), stopped, "{backend} {extra:?}: {v}");
        }
    }

    let (spec, conf) = write_spec(dir.path(), "ViewReplay", tla, cfg);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, text) = tlc(&spec, &conf, backend, &[]);
        assert_eq!(code, Some(255), "tlc {backend}:\n{text}");
        assert!(
            text.contains("Error: The second argument of \\div is 0.\nError: Invariant Inv is violated by the initial state:\nx = 1\n"),
            "tlc {backend}:\n{text}"
        );
        assert!(
            text.contains("2 states generated, 1 distinct states found, 1 states left on queue."),
            "tlc {backend}:\n{text}"
        );
    }
}

/// A fixed table (`--slots`) must dispatch initial-state PROPERTY checks just like a growing
/// table, covering kept violations (`FixedInitProp`), pruned violations (`FixedPrunedProp`),
/// predicate evaluation errors (`InitPropError`), `--no-trace`, tiny tables that fill during Init,
/// and ordered safety/property precedence across auto, JIT, and rustc
#[test]
fn fixed_table_checks_initial_state_properties() {
    let dir = tempfile::tempdir().expect("temp dir");
    let kept_tla = "---- MODULE FixedInitProp ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
P == x = 0
====
";
    let kept_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";

    let pruned_tla = "---- MODULE FixedPrunedProp ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Small == x = 0
P == x = 0
====
";
    let pruned_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Small\nPROPERTY P\n";

    let err_tla = "---- MODULE InitPropError ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
P == IF x = 1 THEN 1 \\div (x - 1) = 0 ELSE TRUE
====
";
    let err_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";

    let order_tla = "---- MODULE FixedPropOrder ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
P == x # 0
Inv == x # 1
====
";
    let order_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nPROPERTY P\n";

    let err_stopped =
        serde_json::json!({"depth": 1, "generated": 2, "distinct": 2, "queue": 2, "init": null});

    for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
        let run_case = |name: &str, tla: &str, cfg: &str, extra: &[&str]| {
            let (spec, conf) = write_spec(dir.path(), name, tla, cfg);
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--threads",
                "1",
                "--json",
            ];
            if backend != "auto" {
                args.extend_from_slice(&["--cpu-backend", backend]);
            }
            args.extend_from_slice(extra);
            let out = run(&args);
            (out.status.code(), json(&out))
        };

        // FixedInitProp: TLC exits 13, Property P violated on x = 1
        for (extra, has_trace) in [
            (&["--slots", "65536"][..], true),
            (&["--slots", "65536", "--no-trace"][..], false),
            (&["--slots", "1"][..], true),
        ] {
            let (code, v) = run_case("FixedInitProp", kept_tla, kept_cfg, extra);
            assert_eq!(code, Some(13), "kept {backend} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "initial",
                "kept {backend} {extra:?}: {v}"
            );
            assert_eq!(
                v["violation"]["property"], "P",
                "kept {backend} {extra:?}: {v}"
            );
            if has_trace {
                assert_eq!(xs(&v), vec![1], "kept {backend} {extra:?}: {v}");
            } else {
                assert!(v["trace"].is_null(), "kept {backend} {extra:?}: {v}");
            }
        }

        // FixedPrunedProp: TLC exits 13, Property P violated on pruned x = 1
        for (extra, has_trace) in [
            (&["--slots", "65536"][..], true),
            (&["--slots", "65536", "--no-trace"][..], false),
        ] {
            let (code, v) = run_case("FixedPrunedProp", pruned_tla, pruned_cfg, extra);
            assert_eq!(code, Some(13), "pruned {backend} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "initial",
                "pruned {backend} {extra:?}: {v}"
            );
            assert_eq!(
                v["violation"]["property"], "P",
                "pruned {backend} {extra:?}: {v}"
            );
            if has_trace {
                assert_eq!(xs(&v), vec![1], "pruned {backend} {extra:?}: {v}");
                assert_eq!(
                    v["trace"][0]["pruned"], true,
                    "pruned {backend} {extra:?}: {v}"
                );
            } else {
                assert!(v["trace"].is_null(), "pruned {backend} {extra:?}: {v}");
            }
        }

        // InitPropError: TLC exits 75 at x = 1 (2 generated, 2 distinct, 2 queued)
        for extra in [
            &["--slots", "65536"][..],
            &["--slots", "65536", "--no-trace"][..],
        ] {
            let (code, v) = run_case("InitPropError", err_tla, err_cfg, extra);
            assert_eq!(code, Some(75), "err {backend} {extra:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "property_evaluation",
                "err {backend} {extra:?}: {v}"
            );
            assert_eq!(
                v["error"]["property"], "P: initial predicate",
                "err {backend} {extra:?}: {v}"
            );
            assert_eq!(
                *continued_stop(&v),
                err_stopped,
                "err {backend} {extra:?}: {v}"
            );
        }

        // FixedPropOrder: P failing on x = 0 comes before Inv failing on x = 1
        let (code, v) = run_case(
            "FixedPropOrder",
            order_tla,
            order_cfg,
            &["--slots", "65536"],
        );
        assert_eq!(code, Some(13), "order {backend}: {v}");
        assert_eq!(v["violation"]["kind"], "initial", "order {backend}: {v}");
        assert_eq!(v["violation"]["property"], "P", "order {backend}: {v}");
        assert_eq!(xs(&v), vec![0], "order {backend}: {v}");
    }
}

/// A spec and TLC's answer with one worker: exit code, (generated, distinct, queue, depth) and
/// the trace's x, which a stop on a liveness atom's error leaves empty
struct Case {
    name: &'static str,
    body: &'static str,
    cfg: &'static str,
    /// Whether the cfg has a PROPERTY the liveness pass checks, which runs in memory or spilled
    /// rather than in the compact set
    live: bool,
    exit: i32,
    totals: (u64, u64, u64, u64),
    trace: &'static [i64],
}

const CASES: [Case; 10] = [
    // Bad raises on x = 0; the replay forces Start on x = 0, which raises too
    Case {
        name: "InitReplaySame",
        body: r"Init == x \in 0..2
Next == UNCHANGED x
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Start == x # 0 \/ 2 \div x = x",
        cfg: "PROPERTIES Live Start\n",
        live: true,
        exit: 75,
        totals: (1, 1, 1, 1),
        trace: &[],
    },
    // Bad raises on x = 0; the replay checks the pruned x = 1, whose invariant raises, which
    // the JSON traces because the replay identifies the pruned state
    Case {
        name: "InitReplayPruned",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 1
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Inv == x # 1 \/ x \div (x - 1) = 1",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (2, 1, 1, 1),
        trace: &[1],
    },
    // Bad raises on x = 0, then again on x = 1 in the replay
    Case {
        name: "InitReplayRepeat",
        body: r"Init == x \in 0..1
Next == UNCHANGED x
Bad == 1 \div (x - x) = x
Live == <> Bad",
        cfg: "PROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (2, 2, 2, 1),
        trace: &[],
    },
    // Bad raises on x = 0; the replay finds x = 1 false for Inv, which TLC reports after
    // Bad's error with that state
    Case {
        name: "InitReplayFalse",
        body: r"Init == x \in 0..2
Next == UNCHANGED x
Bad == x # 0 \/ 1 \div x = 1
Live == <> Bad
Inv == x # 1",
        cfg: "INVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 255,
        totals: (2, 2, 2, 1),
        trace: &[1],
    },
    // the pruned x = 0 counts as generated before x = 2 raises without a trace
    Case {
        name: "InitCountPruned",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 0
Inv == x # 2 \/ x \div (x - 2) = 1",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\n",
        live: false,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[],
    },
    Case {
        name: "InitCountPrunedLive",
        body: r"Init == x \in 0..4
Next == UNCHANGED x
Keep == x # 0
Inv == x # 2 \/ x \div (x - 2) = 1
Live == <> (x > 100)",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\nPROPERTY Live\n",
        live: true,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[],
    },
    // the second x = 0 counts as generated before x = 1 raises
    Case {
        name: "InitCountDuplicate",
        body: r"Init == (x = 0) \/ (x = 0) \/ (x = 1) \/ (x = 2)
Next == UNCHANGED x
Inv == x # 1 \/ x \div (x - 1) = 1",
        cfg: "INVARIANT Inv\n",
        live: false,
        exit: 75,
        totals: (3, 2, 2, 1),
        trace: &[],
    },
    // the pruned x = 1 fails before the kept x = 2
    Case {
        name: "PrunedFirst",
        body: r"Init == x = 0
Next == IF x = 0 THEN (x' = 1 \/ x' = 2) ELSE UNCHANGED x
Keep == x # 1
Inv == x = 0",
        cfg: "CONSTRAINT Keep\nINVARIANT Inv\n",
        live: false,
        exit: 12,
        totals: (2, 1, 0, 1),
        trace: &[0, 1],
    },
    // P raises on x = 1, so TLC expands x = 0 again and finds x = 2 too
    Case {
        name: "Atom021",
        body: r"Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE UNCHANGED x
Bad == x # 1 \/ 1 \div (x - 1) = x
Good == x = 0
P == [](Bad \/ Good)",
        cfg: "PROPERTY P\n",
        live: false,
        exit: 76,
        totals: (2, 3, 1, 2),
        trace: &[0, 1],
    },
    // P is false on x = 1, which stops TLC there
    Case {
        name: "Atom021False",
        body: r"Init == x = 0
Next == IF x = 0 THEN x' \in {1, 2} ELSE UNCHANGED x
Bad == x # 1
Good == x = 0
P == [](Bad \/ Good)",
        cfg: "PROPERTY P\n",
        live: false,
        exit: 12,
        totals: (2, 2, 0, 2),
        trace: &[0, 1],
    },
];

/// The x of each state of the report's trace, none where it has no trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default()
}

/// TLC's totals, where `check --json` reports where the search stopped
fn stopped(v: &Value) -> (u64, u64, u64, u64) {
    let s = crate::harness::closing(v);
    let n = |k: &str| {
        s[k].as_u64()
            .unwrap_or_else(|| panic!("stopped_bfs.{k}: {v}"))
    };
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// TLC's exit code, totals and trace for each case, on both CPU backends, in memory, in the
/// compact set and spilled, or beside the liveness pass in memory and spilled
#[test]
fn init_and_replays_follow_tlcs_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in EVERY_BACKEND {
        for c in &CASES {
            let tla = format!(
                "---- MODULE {} ----\nEXTENDS Integers\nVARIABLE x\n{}\n====\n",
                c.name, c.body
            );
            let cfg = format!("INIT Init\nNEXT Next\n{}", c.cfg);
            let (p, f) = write_spec(dir.path(), c.name, &tla, &cfg);
            for extra in if c.live { liveness } else { safety } {
                if b == "interp" && !extra.is_empty() {
                    continue;
                }
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&f),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{} {b} {extra:?}: {v}", c.name);
                assert_eq!(out.status.code(), Some(c.exit), "{at}");
                assert_eq!(stopped(&v), c.totals, "{at}");
                if c.trace.is_empty() {
                    assert!(v["trace"].is_null(), "{at}");
                }
                let want: Vec<Value> = c.trace.iter().map(|x| json!(x)).collect();
                assert_eq!(trace(&v), want, "{at}");
            }
        }
    }
}

/// TLC adds an initial state to each PROPERTY's liveness graph through its tableau's initial
/// nodes alone (`MaskForm`): on `x = 0` First's initial node skips Q once P is false, and
/// Second's initial node evaluates R, which divides by zero, so TLC stops inside Init (exit 255,
/// 1 generated, 1 distinct, 1 queued) for each way of writing Second. The Init walk once
/// evaluated the atoms in a later state's order, met Q's error in First's later node first,
/// set it aside as an error TLC meets only expanding `x = 0`, and so never reached R: the run
/// passed. With First alone, Q's error comes as TLC expands `x = 0` (2 generated, 2 distinct,
/// 1 queued, depth 2). Confirmed with TLC 2026.11.28
#[test]
fn an_initial_tableau_node_error_is_not_hidden_by_a_later_nodes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let spec = |name: &str, props: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
P == x = 1
Q == IF x = 0 THEN 1 \\div x = 0 ELSE TRUE
R == IF x = 0 THEN 1 \\div x = 0 ELSE FALSE
First == P ~> Q
{props}
====
"
        )
    };
    // TLC's (generated, distinct, queue, depth) where the run stopped
    let stopped = |v: &Value| {
        let s = crate::harness::continued_stop(v);
        ["generated", "distinct", "queue", "depth"].map(|k| s[k].as_u64())
    };
    let forms = [
        ("MaskForm0", "Second == ~<>(R)"),
        ("MaskForm1", "Second == ~[](R)"),
        ("MaskForm2", "Second == ~<>(~R)"),
        ("MaskForm3", "Second == ~[]~R"),
    ];
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"][..]] {
            for (name, second) in forms {
                let _ = std::fs::remove_dir_all(spill);
                let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES First Second\n";
                let (code, v) = check(dir.path(), name, &spec(name, second), cfg, b, extra);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(code, Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(stopped(&v), [Some(1); 4], "{at}");
                // TLC stops computing Init, before it counts the initial states
                assert_eq!(
                    crate::harness::continued_stop(&v)["init"],
                    Value::Null,
                    "{at}"
                );
            }

            let _ = std::fs::remove_dir_all(spill);
            let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES First\n";
            let (code, v) = check(
                dir.path(),
                "FirstOnly",
                &spec("FirstOnly", ""),
                cfg,
                b,
                extra,
            );
            let at = format!("FirstOnly {b} {extra:?}: {v}");
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(stopped(&v), [Some(2), Some(2), Some(1), Some(2)], "{at}");
            assert_eq!(xs(&v), vec![0], "{at}");
        }
    }
}

/// The diagnostic pass rebuilds a failed DFID batch, but neither pass admits states
#[test]
fn dfid_repeats_the_print_in_a_failed_init_argument() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r#"---- MODULE Failed ----
EXTENDS TLC
VARIABLE x
P(l) == (l = 42) /\ l /\ x = 0
Init == P(Print("hit", 42))
Next == UNCHANGED x
===="#;
    for backend in [AUTO_COLD, "interp"] {
        let (code, v) = check(
            dir.path(),
            "Failed",
            tla,
            "INIT Init\nNEXT Next\n",
            backend,
            &["--dfid", "3"],
        );
        assert_eq!(code, Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (0, 0, 0), "{backend}: {v}");
        assert_eq!(
            prints(&v),
            [r#""hit"  42"#, r#""hit"  42"#],
            "{backend}: {v}"
        );
        assert!(v["trace"].is_null(), "{backend}: {v}");
    }
}
