//! Interval-initialized set variables mutated in Next (`forks = 1..N`, `forks' = forks \ {p}`),
//! mixed reducible set-member representations, interval unions with an empty right operand, and
//! guards/conditions that stage an encoding/representation overflow before folding to a constant,
//! before a later runtime guard, or before a later `Assert`.
//!
//! 1. `stored_set_rep` once classified `Sym::Interval(..)` as `VarSetRep::ConstLazy` instead of
//!    `VarSetRep::Interval`, `cfg_set_rep` returned `None` for `VarSetRep::EnumOrInterval`, and
//!    `member_rep` dropped mixed reducible elements like `{1..2, {3}}`.
//! 2. `(1..2) \cup {}` once returned the left `Sym::Interval` directly instead of converting to
//!    TLC's `SetEnumValue`, which caused a false TLC error on `EXCEPT` with an untyped model value.
//! 3. Semantic/form overflows (`Why::Form`) and sequence cuts folded in `IF`/`CASE`/guards were
//!    either missing from `err_at` or ordered after `Assert` in `stops_at`, allowing dead-branch
//!    dropping, later runtime guards, or unreachable `Assert`s to hide the encoding overflow.

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

/// The cases both forced compiled backends must answer, so a new refusal cannot hide behind
/// [`compiled_stop`]. A backend that learns another case only adds to this list
const COMPILED: &[&str] = &[
    "CutInvLive_BadInv",
    "CutInvLive_ConPruned",
    "CutInvLive_Inv",
    "CutInvLive_Pruned",
    "CutOrd_NextRuntimeGuardConj_NoCon",
    "MixedBool_AC",
    "MixedBool_Con",
    "MixedBool_CutAC",
    "MixedBool_CutCon",
    "MixedBool_CutGuard",
    "MixedBool_CutInv",
    "MixedBool_CutLive",
    "MixedBool_Guard",
    "MixedBool_InitCon",
    "MixedBool_Inv",
    "MixedBool_Live",
    "MixedCondition_Assert",
    "MixedCondition_AssertGrow",
    "MixedCondition_CaseInv",
    "MixedCondition_CaseNext",
    "MixedCondition_CaseReach",
    "MixedCondition_Choose",
    "MixedCondition_ChooseGrow",
    "MixedCondition_DomainCase",
    "MixedCondition_DomainCaseGrow",
    "MixedCondition_DomainIf",
    "MixedCondition_DomainIfDiv",
    "MixedCondition_DomainIfGrow",
    "MixedCondition_ExceptCase",
    "MixedCondition_ExceptCaseGrow",
    "MixedCondition_ExceptCaseNever",
    "MixedCondition_ExceptIf",
    "MixedCondition_ExceptIfGrow",
    "MixedCondition_ExceptIfNever",
    "MixedCondition_Filter",
    "MixedCondition_FoldCase",
    "MixedCondition_FoldCaseGrow",
    "MixedCondition_FoldIf",
    "MixedCondition_FoldIfGrow",
    "MixedCondition_FoldImplies",
    "MixedCondition_FoldImpliesGrow",
    "MixedCondition_IfNext",
    "MixedCondition_IfReach",
    "MixedCondition_IffInv",
    "MixedCondition_IffNever",
    "MixedCondition_PickCase",
    "MixedCondition_PickCaseGrow",
    "MixedCondition_PickIf",
    "MixedCondition_PickIfGrow",
    "MixedCondition_PickNever",
    "MixedCondition_Quant",
    "MixedCondition_QuantGrow",
    "MixedCondition_UnreachedArm",
    "MixedSet_HeldCase",
    "MixedSet_HeldIf",
    "MixedSet_HeldIfGrow",
];

/// Whether forced backend `backend` stopped `case` without an answer. Such a stop is either a
/// refusal before the search, which reports no part of an answer, or an encoding overflow of
/// kind `cut` where the case names one. `interp` and the default backend must answer instead
fn compiled_stop(
    case: &str,
    backend: &str,
    code: Option<i32>,
    v: &serde_json::Value,
    cut: Option<&str>,
) -> bool {
    if !matches!(backend, "jit" | "rustc") || code != Some(1) {
        return false;
    }
    assert!(
        !COMPILED.contains(&case),
        "{case} on {backend} must answer: {v}"
    );
    if v["error"]["kind"] == "encoding_overflow" {
        assert_eq!(v["result"], "stopped", "{case} on {backend}: {v}");
        if let Some(cut) = cut {
            assert_eq!(v["error"]["cause"]["kind"], cut, "{case} on {backend}: {v}");
        }
    } else {
        refused(&format!("{case} on {backend}"), code, v);
    }
    true
}

/// A typed refusal with no part of an answer
fn refused(at: &str, code: Option<i32>, v: &serde_json::Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(
        v["error"]["kind"],
        crate::harness::refusal_kind(v),
        "{at}: {v}"
    );
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    for field in ["stats", "violation", "trace", "lasso_trace", "alias"] {
        assert!(v[field].is_null(), "{at}: {v}");
    }
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
}

/// TLC's exit on the spec at `tla`, where `WARPSPEC_LIVE_TLC` asks for the pinned jar
fn tlc_exits(tla: &std::path::Path, code: i32) {
    if std::env::var_os("WARPSPEC_LIVE_TLC").is_none() {
        return;
    }
    let out = std::process::Command::new("java")
        .current_dir(tla.parent().expect("a directory"))
        .arg("-cp")
        .arg(crate::harness::repo().join("tools/tla2tools.jar"))
        .args(["tlc2.TLC", "-workers", "1", "-cleanup", "-noGenerateSpecTE"])
        .arg(tla.file_stem().expect("a module name"))
        .output()
        .expect("run TLC");
    assert_eq!(
        out.status.code(),
        Some(code),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
}

const INTERVAL_SET: &str = "\
---- MODULE IntervalSet ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \\in SUBSET (1..3)
Init == f = 1..3
Take(i) == i \\in f /\\ f' = f \\ {i}
Put(i) == i \\notin f /\\ f' = f \\cup {i}
Next == \\E i \\in 1..3 : Take(i) \\/ Put(i)
NoDeadlock == ENABLED Next
====
";

const INTERVAL_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n";

const NESTED_INTERVAL: &str = "\
---- MODULE NestedInterval ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \\in [1..2 -> SUBSET (1..2)]
Init == f = [i \\in 1..2 |-> 1..2]
Next == \\E i \\in 1..2 : \\E x \\in 1..2 :
  \\/ (x \\in f[i] /\\ f' = [f EXCEPT ![i] = f[i] \\ {x}])
  \\/ (x \\notin f[i] /\\ f' = [f EXCEPT ![i] = f[i] \\cup {x}])
NoDeadlock == ENABLED Next
====
";

const MIXED_REDUCIBLE: &str = "\
---- MODULE MixedReducible ----
EXTENDS Naturals
VARIABLE s
TypeOK == s \\in SUBSET (1..3)
InitLit == s \\in {1..2, {3}}
InitCup == s \\in ({1..2} \\cup {{3}})
Next == \\E x \\in 1..3 : (x \\in s /\\ s' = s \\ {x}) \\/ (x \\notin s /\\ s' = s \\cup {x})
====
";

const INTERVAL_UNION_EMPTY: &str = "\
---- MODULE IntervalUnionEmpty ----
EXTENDS Naturals
CONSTANT mv
VARIABLE f
InitRightEmpty == f = (1..2) \\cup {}
InitRightEmptyIv == f = (1..2) \\cup (1..0)
InitLeftEmpty == f = {} \\cup (1..2)
Next == f' = f
Inv == [x \\in f |-> 0] = [[x \\in f |-> 0] EXCEPT ![mv] = 1]
====
";

const UNKNOWN_GUARD: &str = "\
---- MODULE UnknownGuard ----
EXTENDS Naturals, TLC
VARIABLE f, y
TypeOK == f \\in SUBSET ({1} \\X {2}) /\\ y \\in {0, 1}
Inv == f # {}
Init == f = ({1} \\X {2}) /\\ y = 0
Next == <<1, 2>> \\in f /\\ f' = {} /\\ y' = y
NextOr == (<<1, 2>> \\in f \\/ y = 1) /\\ f' = {} /\\ y' = y
NextAssert == f' = {} /\\ y' = y /\\ (IF <<1, 2>> \\in f THEN TRUE ELSE Assert(FALSE, \"unreachable\"))
NoDeadlock == ENABLED Next
====
";

const SEQ_CUT_BEFORE_GUARD: &str = "\
---- MODULE SeqCutBeforeGuard ----
EXTENDS Naturals, Sequences
VARIABLE s, y, ok
TypeOK == s \\in Seq(0..15) /\\ y \\in {0, 1} /\\ ok \\in BOOLEAN
Inv == ok
Init == s = <<1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1>> /\\ y = 0 /\\ ok = TRUE
NextIf ==
  IF Len(Append(s, 1)) > 15
  THEN s' = s /\\ y' = y /\\ ok' = FALSE
  ELSE y = 1 /\\ s' = s /\\ y' = y /\\ ok' = ok
NextCase ==
  CASE Len(Append(s, 1)) > 15 -> s' = s /\\ y' = y /\\ ok' = FALSE
    [] OTHER -> y = 1 /\\ s' = s /\\ y' = y /\\ ok' = ok
NextConcat ==
  IF Len(s \\o <<1>>) > 15
  THEN s' = s /\\ y' = y /\\ ok' = FALSE
  ELSE y = 1 /\\ s' = s /\\ y' = y /\\ ok' = ok
====
";

const WITNESS_LOOP_GUARD: &str = "\
---- MODULE WitnessLoopGuard ----
EXTENDS Naturals
VARIABLES S, f, n
TypeOK == f \\in SUBSET ({1} \\X {2})
Init == S = {[a |-> 1, b |-> 0, c |-> 0]} /\\ f = ({1} \\X {2}) /\\ n = 0
Grow == n < 2 /\\ n' = n + 1 /\\ f' = f /\\ S' = S \\cup {[a |-> n + 2, b |-> 2^30 + n, c |-> 2^29 - n]}
Step == \\E r \\in S : <<1, 2>> \\in f /\\ f' = {} /\\ S' = S /\\ n' = n
Next == Grow \\/ Step
NoDeadlock == ENABLED Step
====
";

// TLC 2.19: 8 distinct, 25 generated, depth 4, exit 0
#[test]
fn interval_initialized_set_mutated_in_next_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(dir.path(), "IntervalSet", INTERVAL_SET, INTERVAL_CFG);
    tlc_exits(&p, 0);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        if compiled_stop("IntervalSet", backend, code, &v, None) {
            continue;
        }
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 8, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 25, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 4, "{backend}: {v}");
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for (tag, extra) in [
            (
                "compact",
                vec!["--no-cache".into(), "--compact".into(), "64".into()],
            ),
            (
                "compact+spill",
                vec![
                    "--no-cache".into(),
                    "--compact".into(),
                    "64".into(),
                    "--spill".into(),
                    dir.path()
                        .join(format!("cspill-{backend}"))
                        .display()
                        .to_string(),
                    "--spill-ram".into(),
                    "0".into(),
                ],
            ),
        ] {
            let (code, v) = check(&p, &c, backend, &extra);
            if compiled_stop("IntervalSet", backend, code, &v, None) {
                continue;
            }
            assert_eq!(code, Some(0), "{backend} {tag}: {v}");
            assert_eq!(v["result"], "ok", "{backend} {tag}: {v}");
            assert_eq!(v["stats"]["distinct"], 8, "{backend} {tag}: {v}");
            assert_eq!(v["stats"]["generated"], 25, "{backend} {tag}: {v}");
            assert_eq!(v["stats"]["depth"], 4, "{backend} {tag}: {v}");
        }
    }
}

// TLC 2.19: 16 distinct, 65 generated, depth 5, exit 0
#[test]
fn nested_interval_initialized_set_mutated_in_next_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(dir.path(), "NestedInterval", NESTED_INTERVAL, INTERVAL_CFG);
    tlc_exits(&p, 0);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        if compiled_stop("NestedInterval", backend, code, &v, None) {
            continue;
        }
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 16, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 65, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 5, "{backend}: {v}");
    }
}

// TLC 2.19: 8 distinct, 26 generated, depth 2, exit 0 for both `{1..2, {3}}` and `{1..2} \cup {{3}}`
#[test]
fn mixed_reducible_member_rep_matches_tlc() {
    for init in ["InitLit", "InitCup"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let cfg = format!("INIT {init}\nNEXT Next\nINVARIANT TypeOK\n");
        let (p, c) = write_spec(dir.path(), "MixedReducible", MIXED_REDUCIBLE, &cfg);
        tlc_exits(&p, 0);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            if compiled_stop("MixedReducible", backend, code, &v, None) {
                continue;
            }
            assert_eq!(code, Some(0), "{init} on {backend}: {v}");
            assert_eq!(v["result"], "ok", "{init} on {backend}: {v}");
            assert_eq!(v["stats"]["distinct"], 8, "{init} on {backend}: {v}");
            assert_eq!(v["stats"]["generated"], 26, "{init} on {backend}: {v}");
            assert_eq!(v["stats"]["depth"], 2, "{init} on {backend}: {v}");
        }
    }
}

// TLC 2.19: `(1..2) \cup {}` and `(1..2) \cup (1..0)` produce a SetEnumValue (exit 0, 1 distinct,
// 2 generated, depth 1 on EXCEPT with an untyped model value), whereas `{} \cup (1..2)` keeps the
// right IntervalValue (exit 75 eval error on non-integer argument `mv`).
#[test]
fn interval_union_empty_matches_tlc_except_semantics() {
    for (init, want_code) in [
        ("InitRightEmpty", 0),
        ("InitRightEmptyIv", 0),
        ("InitLeftEmpty", 75),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let cfg = format!("CONSTANT mv = mv\nINIT {init}\nNEXT Next\nINVARIANT Inv\n");
        let (p, c) = write_spec(dir.path(), "IntervalUnionEmpty", INTERVAL_UNION_EMPTY, &cfg);
        tlc_exits(&p, want_code);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            if compiled_stop(init, backend, code, &v, None) {
                continue;
            }
            // TLC raises on an interval domain it built and keeps one it applies lazily, which
            // the interpreter does not tell apart, so it may refuse this one
            if want_code == 75 && code == Some(1) {
                refused(&format!("{init} on {backend}"), code, &v);
                continue;
            }
            assert_eq!(code, Some(want_code), "{init} on {backend}: {v}");
            if want_code == 0 {
                assert_eq!(v["result"], "ok", "{init} on {backend}: {v}");
                assert_eq!(v["stats"]["distinct"], 1, "{init} on {backend}: {v}");
                assert_eq!(v["stats"]["generated"], 2, "{init} on {backend}: {v}");
                assert_eq!(v["stats"]["depth"], 1, "{init} on {backend}: {v}");
            } else {
                assert_eq!(v["result"], "error", "{init} on {backend}: {v}");
            }
        }
    }
}

// TLC 2.19: Inv violated at depth 2 (exit 12) for Next, NextOr, and NextAssert (no assertion
// failure); NoDeadlock violated at depth 2 (exit 12) for enabled_guard. Compiled backends that
// cannot track the set representation must stop with exit 1, never drop the branch into a false
// pass or report the unreachable `Assert`.
#[test]
fn unknown_set_rep_in_guard_never_drops_branch_or_fires_assert() {
    let cases = [
        (
            "direct_guard",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n",
            "Inv",
        ),
        (
            "disjunct_guard",
            "INIT Init\nNEXT NextOr\nINVARIANT TypeOK Inv\n",
            "Inv",
        ),
        (
            "assert_after_overflow",
            "INIT Init\nNEXT NextAssert\nINVARIANT TypeOK Inv\n",
            "Inv",
        ),
        (
            "enabled_guard",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n",
            "NoDeadlock",
        ),
    ];
    for (name, cfg, inv) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let (p, c) = write_spec(dir.path(), "UnknownGuard", UNKNOWN_GUARD, cfg);
        tlc_exits(&p, 12);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            if compiled_stop(name, backend, code, &v, None) {
                continue;
            }
            assert_eq!(code, Some(12), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "violation", "{name} on {backend}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{name} on {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(|a| a.len()),
                Some(2),
                "{name} on {backend}: {v}"
            );
        }
    }
}

// TLC 2.19: Inv violated at depth 2 (exit 12) for NextIf, NextCase, and NextConcat because
// Len(Append(s, 1)) = 16 > 15 takes the THEN/first arm. With `--seq-words 1`, the 15-element
// sequence sits at its full 64-bit packed capacity (`cap = 15`), so the compiled path folds
// the length test to FALSE; the Why::SeqLen cut must still stop the run before the later
// `y = 1` runtime guard disables the slot.
#[test]
fn folded_seq_len_overflow_before_runtime_guard_stops() {
    for next in ["NextIf", "NextCase", "NextConcat"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let cfg = format!("INIT Init\nNEXT {next}\nINVARIANT TypeOK Inv\n");
        let (p, c) = write_spec(dir.path(), "SeqCutBeforeGuard", SEQ_CUT_BEFORE_GUARD, &cfg);
        tlc_exits(&p, 12);
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            assert_eq!(code, Some(12), "{next} on {backend}: {v}");
            assert_eq!(v["result"], "violation", "{next} on {backend}: {v}");
            assert_eq!(
                v["violation"]["property"], "Inv",
                "{next} on {backend}: {v}"
            );
            assert_eq!(
                v["trace"].as_array().map(|a| a.len()),
                Some(2),
                "{next} on {backend}: {v}"
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check(
                &p,
                &c,
                backend,
                &[
                    "--no-cache".into(),
                    "--seq-words".into(),
                    "1".into(),
                    "--no-auto-widen".into(),
                ],
            );
            if !compiled_stop(next, backend, code, &v, Some("seq_len")) {
                assert_eq!(code, Some(12), "{next} no-auto-widen on {backend}: {v}");
                assert_eq!(
                    v["violation"]["property"], "Inv",
                    "{next} on {backend}: {v}"
                );
            }
            // With auto-widen enabled, catching the cut-short seq_len overflow triggers widening
            // to 2 words and reproduces TLC's exact Inv violation.
            let (code, v) = check(
                &p,
                &c,
                backend,
                &["--no-cache".into(), "--seq-words".into(), "1".into()],
            );
            if compiled_stop(next, backend, code, &v, Some("seq_len")) {
                continue;
            }
            assert_eq!(code, Some(12), "{next} auto-widen on {backend}: {v}");
            assert_eq!(v["result"], "violation", "{next} on {backend}: {v}");
            assert_eq!(
                v["violation"]["property"], "Inv",
                "{next} on {backend}: {v}"
            );
            assert_eq!(
                v["trace"].as_array().map(|a| a.len()),
                Some(2),
                "{next} on {backend}: {v}"
            );
        }
    }
}

// Exercises `witness_loop` (a runtime loop over an interned handle set `S`) with an unknown
// set-representation guard inside `ENABLED Step`. TLC 2.19 violates `NoDeadlock` at depth 2
// (exit 12); a compiled backend that cannot track the representation stops with exit 1.
#[test]
fn runtime_witness_loop_unknown_guard_never_drops_branch() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n";
    let (p, c) = write_spec(dir.path(), "WitnessLoopGuard", WITNESS_LOOP_GUARD, cfg);
    tlc_exits(&p, 12);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        if compiled_stop("WitnessLoopGuard", backend, code, &v, None) {
            continue;
        }
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "NoDeadlock", "{backend}: {v}");
        assert_eq!(
            v["trace"].as_array().map(|a| a.len()),
            Some(2),
            "{backend}: {v}"
        );
    }
}

const CUT_SHORT_ORDERING: &str = r#"---- MODULE CutShortOrdering ----
EXTENDS Naturals, Sequences, TLC
VARIABLES s, y, ok
TypeOK == s \in Seq(0..15) /\ y \in {0, 1} /\ ok \in BOOLEAN
Inv == ok
Init == s = <<1,1,1,1,1,1,1,1,1,1,1,1,1,1,1>> /\ y = 0 /\ ok = TRUE
Flip == s' = s /\ y' = y /\ ok' = FALSE
Stay == s' = s /\ y' = y /\ ok' = ok
LenBound == Len(s) <= 15
NextDisjGuard == IF (y = 1 \/ Len(Append(s, 1)) > 15) THEN Flip ELSE y = 1 /\ Stay
NextDisjGuardConcat == IF (y = 1 \/ Len(s \o <<1>>) > 15) THEN Flip ELSE y = 1 /\ Stay
NextRuntimeGuardConj == (y = 1 \/ Len(Append(s, 1)) > 15) /\ y = 0 /\ Flip
NextCutThenAssert == IF (Len(Append(s, 1)) > 15 \/ Assert(FALSE, "unreachable")) THEN y = 1 /\ Stay ELSE Flip
NextCutThenEval == IF (Len(Append(s, 1)) > 15 \/ Head(<<>>) = 1) THEN Flip ELSE Stay
NextRhs == y = 0 /\ s' = s /\ y' = y /\ ok' = (IF Len(Append(s, 1)) > 15 THEN FALSE ELSE Head(<<>>))
NextIncomplete == IF Len(Append(s, 1)) > 15 THEN Flip ELSE s' = s /\ y' = y
NextAt16 == IF Append(s, 1)[16] = 1 THEN Flip ELSE Stay
NextImply == IF (Len(Append(s, 1)) > 15 => FALSE) THEN y = 1 /\ Stay ELSE Flip
====
"#;

// Cut-short Append / \o checks must stop the run before any later runtime guard, Assert,
// evaluation error, out-of-range index, or incomplete-successor error can mask them — both
// without a CONSTRAINT cap (`seq_len`) and under `CONSTRAINT Len(s) <= 15` (`cut`). Confirmed
// against TLC 2.19: `NextCutThenAssert` passes (exit 0, 1 state); all others violate `Inv`
// (exit 12, depth 2).
crate::support::case_tests! {
    cut_short_sequence_beats_disjunction_guards_errors_and_incomplete, check_cut_order;
    next_disj_guard => ("NextDisjGuard", "", "seq_len", 12),
    next_disj_guard_concat => ("NextDisjGuardConcat", "", "seq_len", 12),
    next_runtime_guard_conj => ("NextRuntimeGuardConj", "", "seq_len", 12),
    next_cut_then_assert => ("NextCutThenAssert", "", "seq_len", 0),
    next_cut_then_eval => ("NextCutThenEval", "", "seq_len", 12),
    next_rhs => ("NextRhs", "", "seq_len", 12),
    next_incomplete => ("NextIncomplete", "", "seq_len", 12),
    next_at16 => ("NextAt16", "", "seq_len", 12),
    next_imply => ("NextImply", "", "seq_len", 12),
    bounded_next_disj_guard => ("NextDisjGuard", "CONSTRAINT LenBound\n", "cut", 12),
    bounded_next_cut_then_assert => ("NextCutThenAssert", "CONSTRAINT LenBound\n", "cut", 0),
    bounded_next_rhs => ("NextRhs", "CONSTRAINT LenBound\n", "cut", 12),
    bounded_next_incomplete => ("NextIncomplete", "CONSTRAINT LenBound\n", "cut", 12),
    bounded_next_at16 => ("NextAt16", "CONSTRAINT LenBound\n", "cut", 12),
    bounded_next_imply => ("NextImply", "CONSTRAINT LenBound\n", "cut", 12),
}

/// The flags that hold a sequence in one word, with or without room to widen
fn one_word(widen: bool) -> Vec<String> {
    let mut flags = vec!["--no-cache".into(), "--seq-words".into(), "1".into()];
    if !widen {
        flags.push("--no-auto-widen".into());
    }
    flags
}

fn check_cut_order((next, extra, expected_cause, tlc_code): (&str, &str, &str, i32)) {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg =
        format!("INIT Init\nNEXT {next}\n{extra}CHECK_DEADLOCK FALSE\nINVARIANT TypeOK Inv\n");
    let name = format!(
        "CutOrd_{next}_{}",
        if extra.is_empty() { "NoCon" } else { "Con" }
    );
    let src = CUT_SHORT_ORDERING.replace("CutShortOrdering", &name);
    let (p, c) = write_spec(dir.path(), &name, &src, &cfg);
    tlc_exits(&p, tlc_code);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        for widen in [false, true] {
            let (code, v) = check(&p, &c, backend, &one_word(widen));
            if compiled_stop(&name, backend, code, &v, Some(expected_cause)) {
                continue;
            }
            let at = format!("{name} on {backend} (widen {widen}): {v}");
            assert_eq!(code, Some(tlc_code), "{at}");
            if tlc_code == 12 {
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{at}");
            } else {
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(v["stats"]["distinct"], 1, "{at}");
            }
        }
    }
}

crate::support::case_tests! {
    cut_short_sequence_in_invariant_pruned_and_liveness_beats_unreachable_error, check_cut_invariant;
    // each case verifies that an unreachable error or non-boolean arm reached through a
    // cut-short sequence condition gives TLC's verdict or stops, never falsely exiting 75.
    // TLC (tla2tools.jar, -workers 1) exits 0 on every case but Memo and AC, which exit 12 on Inv:
    // `Cut` is `16 > 15`, so the `ELSE` arms are never reached
    inv => (
        "Inv",
        "INIT Init\nNEXT Stay\nINVARIANT TypeOK InlineInv\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
    bad_inv => (
        "BadInv",
        "INIT Init\nNEXT Stay\nINVARIANT TypeOK InlineBadInv\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
    pruned => (
        "Pruned",
        "INIT Init\nNEXT Flip\nINVARIANT TypeOK InlineInv\nACTION_CONSTRAINT Prune\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
    con_pruned => (
        "ConPruned",
        "INIT Init\nNEXT Flip\nINVARIANT TypeOK InlineInv\nCONSTRAINT LenBound\nACTION_CONSTRAINT Prune\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
    memo => (
        "Memo",
        "INIT Init\nNEXT MemoNext\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
        12,
        Some("seq_len"),
    ),
    ac => (
        "AC",
        "INIT Init\nNEXT Flip\nINVARIANT TypeOK Inv\nCONSTRAINT LenBound\nACTION_CONSTRAINT ACCut\nCHECK_DEADLOCK FALSE\n",
        12,
        Some("cut"),
    ),
    live => (
        "Live",
        "INIT Init\nNEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveProp\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
    live_bad => (
        "LiveBad",
        "INIT Init\nNEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveBadProp\nCHECK_DEADLOCK FALSE\n",
        0,
        None,
    ),
}

fn check_cut_invariant((tag, cfg, tlc_code, expected_cause): (&str, &str, i32, Option<&str>)) {
    const SPEC: &str = r#"---- MODULE CutInvLive ----
EXTENDS Naturals, Sequences, TLC
VARIABLES s, y, ok
TypeOK == s \in Seq(0..15) /\ y \in {0, 1} /\ ok \in BOOLEAN
Inv == ok
Init == s = <<1,1,1,1,1,1,1,1,1,1,1,1,1,1,1>> /\ y = 0 /\ ok = TRUE
Stay == UNCHANGED <<s, y, ok>>
Flip == s' = s /\ y' = y /\ ok' = FALSE
LenBound == Len(s) <= 15
Cut == Len(Append(s, 1)) > 15
InlineInv == IF Cut THEN TRUE ELSE Head(<<>>) = 1
InlineBadInv == IF Cut THEN TRUE ELSE 1
Test == Cut \/ Assert(FALSE, "unreachable")
MemoNext == IF (IF y = 1 THEN Test ELSE Test) THEN Flip ELSE Stay
ACCut == IF Cut THEN TRUE ELSE Assert(FALSE, "unreachable")
Prune == y' = 1
LiveProp == <>InlineInv
LiveBadProp == <>InlineBadInv
====
"#;
    let dir = tempfile::tempdir().unwrap();
    let name = format!("CutInvLive_{tag}");
    let src = SPEC.replace("CutInvLive", &name);
    let (p, c) = write_spec(dir.path(), &name, &src, cfg);
    tlc_exits(&p, tlc_code);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        for widen in [false, true] {
            let (code, v) = check(&p, &c, backend, &one_word(widen));
            if compiled_stop(&name, backend, code, &v, expected_cause) {
                continue;
            }
            let at = format!("{name} on {backend} (widen {widen}): {v}");
            assert_eq!(code, Some(tlc_code), "{at}");
            if tlc_code == 12 {
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
            } else {
                assert_eq!(v["result"], "ok", "{at}");
            }
        }
    }
}

/// A runtime check of the value `IF Cut \/ Len(s) < 14 THEN TRUE ELSE 1`, where `s` is a state
/// variable, the CONSTRAINT, the ACTION_CONSTRAINT, Next's guard, an invariant on a successor
/// the ACTION_CONSTRAINT prunes, or a liveness atom expects to be a Boolean
const MIXED_BOOL: &str = r#"---- MODULE MixedBool ----
EXTENDS Naturals, Sequences, TLC
VARIABLES s
TypeOK == s \in Seq(0..15)
Init == s = [i \in 1..LEN |-> 1]
Grow == Len(s) < 15 /\ s' = Append(s, 1)
Stay == UNCHANGED s
Cut == Len(Append(s, 1)) > 15
Mixed == IF Cut \/ Len(s) < 14 THEN TRUE ELSE 1
MixedGrow == Mixed /\ Grow
MixedStay == Mixed /\ Stay
Prune == Len(s') < 14
LiveProp == <>Mixed
====
"#;

/// What TLC (tla2tools.jar, `-workers 1`) reports on a mixed-Boolean case
#[derive(Clone, Copy)]
enum MixedVerdict {
    /// No error, after generating `generated` states, `distinct` of them distinct
    Ok { generated: u64, distinct: u64 },
    /// TLC's error with exit `code` on the first state where the value is no Boolean,
    /// reported as `kind` after a trace of `trace` states
    Error {
        code: i32,
        kind: &'static str,
        trace: usize,
    },
}

const MIXED_OK: MixedVerdict = MixedVerdict::Ok {
    generated: 2,
    distinct: 1,
};

crate::support::case_tests! {
    mixed_boolean_value_is_tlc_error_only_where_reached, check_mixed_value;
    // (tag, Init's length of s, cfg, TLC's verdict, whether the interpreter refuses it)
    inv => (
        "Inv",
        13,
        "NEXT Grow\nINVARIANT TypeOK Mixed",
        MixedVerdict::Error {
            code: 76,
            kind: "evaluation",
            trace: 2,
        },
        false,
    ),
    pruned => (
        "Pruned",
        13,
        "NEXT Grow\nINVARIANT TypeOK Mixed\nACTION_CONSTRAINT Prune",
        MixedVerdict::Error {
            code: 75,
            kind: "evaluation",
            trace: 2,
        },
        true,
    ),
    con => (
        "Con",
        13,
        "NEXT Grow\nINVARIANT TypeOK\nCONSTRAINT Mixed",
        MixedVerdict::Error {
            code: 75,
            kind: "next_evaluation",
            trace: 2,
        },
        false,
    ),
    init_con => (
        "InitCon",
        14,
        "NEXT Grow\nINVARIANT TypeOK\nCONSTRAINT Mixed",
        MixedVerdict::Error {
            code: 75,
            kind: "init_evaluation",
            trace: 1,
        },
        false,
    ),
    ac => (
        "AC",
        13,
        "NEXT Grow\nINVARIANT TypeOK\nACTION_CONSTRAINT Mixed",
        MixedVerdict::Error {
            code: 75,
            kind: "next_evaluation",
            trace: 3,
        },
        false,
    ),
    guard => (
        "Guard",
        13,
        "NEXT MixedGrow\nINVARIANT TypeOK",
        MixedVerdict::Error {
            code: 75,
            kind: "next_evaluation",
            trace: 2,
        },
        false,
    ),
    live => (
        "Live",
        13,
        "NEXT Grow\nINVARIANT TypeOK\nPROPERTY LiveProp",
        MixedVerdict::Error {
            code: 255,
            kind: "liveness_evaluation",
            trace: 1,
        },
        false,
    ),
    // `Cut` holds on every state, so the `ELSE 1` arm is never reached
    cut_inv => ("CutInv", 15, "NEXT Stay\nINVARIANT TypeOK Mixed", MIXED_OK, false),
    cut_con => (
        "CutCon",
        15,
        "NEXT Stay\nINVARIANT TypeOK\nCONSTRAINT Mixed",
        MIXED_OK,
        false,
    ),
    cut_ac => (
        "CutAC",
        15,
        "NEXT Stay\nINVARIANT TypeOK\nACTION_CONSTRAINT Mixed",
        MIXED_OK,
        false,
    ),
    cut_guard => (
        "CutGuard",
        15,
        "NEXT MixedStay\nINVARIANT TypeOK",
        MIXED_OK,
        false,
    ),
    cut_live => (
        "CutLive",
        15,
        "NEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveProp",
        MIXED_OK,
        false,
    ),
}

fn check_mixed_value(
    (tag, len, cfg, tlc, interp_refuses): (&str, usize, &str, MixedVerdict, bool),
) {
    use MixedVerdict::{Error, Ok};
    let dir = tempfile::tempdir().unwrap();
    let name = format!("MixedBool_{tag}");
    let src = MIXED_BOOL
        .replace("MixedBool", &name)
        .replace("LEN", &len.to_string());
    let cfg = format!("INIT Init\n{cfg}\nCHECK_DEADLOCK FALSE\n");
    let (p, c) = write_spec(dir.path(), &name, &src, &cfg);
    tlc_exits(
        &p,
        match tlc {
            Ok { .. } => 0,
            Error { code, .. } => code,
        },
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        for widen in [true, false] {
            let (code, v) = check(&p, &c, backend, &one_word(widen));
            if compiled_stop(&name, backend, code, &v, None) {
                continue;
            }
            let at = format!("{name} on {backend} (widen {widen}): {v}");
            if interp_refuses {
                // the interpreter has no support for it, and stops rather than guess
                refused(&at, code, &v);
                continue;
            }
            match tlc {
                Ok {
                    generated,
                    distinct,
                } => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(v["result"], "ok", "{at}");
                    assert_eq!(v["stats"]["generated"], generated, "{at}");
                    assert_eq!(v["stats"]["distinct"], distinct, "{at}");
                }
                Error {
                    code: c,
                    kind,
                    trace,
                } => {
                    assert_eq!(code, Some(c), "{at}");
                    assert_eq!(v["error"]["kind"], kind, "{at}");
                    let steps = v["trace"].as_array().map_or(0, Vec::len);
                    assert_eq!(steps, trace, "{at}");
                    if tag == "InitCon" {
                        assert_eq!(crate::harness::continued_counts(&v), (0, 1, 1), "{at}");
                        assert_eq!(
                            v["trace"][0]["vars"],
                            serde_json::json!({"s": vec![1; len]}),
                            "{at}"
                        );
                        assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                    }
                }
            }
        }
    }
}

/// A condition TLC expects to be a Boolean that is `TRUE` on the initial state and `1` on the
/// next, read by a later CONSTRAINT conjunct, Next's IF and CASE, a branch count, an
/// invariant's CASE and `<=>`, a function's domain, application and EXCEPT, a set filter,
/// CHOOSE, a quantifier and Assert
const MIXED_CONDITION: &str = r#"---- MODULE MixedCondition ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Empty == x = 0 /\ x = 1
TypeOK == x \in 0..2
Grow == x' = (IF x = 0 THEN 1 ELSE 2)
Stay == UNCHANGED x
Mixed == IF x = 0 THEN TRUE ELSE 1
Keep == x # 1
Effect == PrintT(x)
IfNext == IF Mixed THEN Stay ELSE Grow
CaseNext == CASE Mixed -> Stay [] OTHER -> Grow
IfReach == IF Mixed THEN Grow ELSE Stay
CaseReach == CASE Mixed -> Grow [] OTHER -> Stay
CaseInv == CASE Mixed -> x = 0 [] OTHER -> x = 1
IffInv == Mixed <=> TRUE
NeverBool == IF x = 0 THEN 1 ELSE "other"
IffNever == x = 0 \/ (Mixed <=> NeverBool)
Nested == CASE Mixed -> TRUE [] OTHER -> TRUE
FoldIf == ((IF Mixed THEN TRUE ELSE FALSE) \/ FALSE) /\ Stay
FoldCase == ((CASE Mixed -> TRUE [] OTHER -> FALSE) \/ FALSE) /\ Stay
FoldImplies == (Mixed => TRUE) /\ Stay
FoldIfGrow == ((IF Mixed THEN TRUE ELSE FALSE) \/ FALSE) /\ Grow
FoldCaseGrow == ((CASE Mixed -> TRUE [] OTHER -> FALSE) \/ FALSE) /\ Grow
FoldImpliesGrow == (Mixed => TRUE) /\ Grow
UnreachedArm == ((CASE TRUE -> TRUE [] (1 \div 0 = 0) -> TRUE) \/ FALSE) /\ Stay
SetIf == IF Mixed THEN 1..2 ELSE 3..4
SetCase == CASE Mixed -> 1..2 [] OTHER -> 3..4
DomainIf == [i \in 1..2 |-> i] \in [SetIf -> 1..2]
DomainCase == [i \in 1..2 |-> i] \in [SetCase -> 1..2]
SetIfDiv == IF Mixed THEN 1..2 ELSE (1 \div 0)..2
DomainIfDiv == [i \in 1..2 |-> i] \in [SetIfDiv -> 1..2]
FunIf == IF Mixed THEN [i \in 1..2 |-> i] ELSE [i \in 3..4 |-> i]
FunCase == CASE Mixed -> [i \in 1..2 |-> i] [] OTHER -> [i \in 3..4 |-> i]
PickIf == <<FunIf>>[1][1] = 1
PickCase == <<FunCase>>[1][1] = 1
ExceptIf == [[i \in {1} |-> [j \in 1..2 |-> i]] EXCEPT ![1] = FunIf][1][1] = 1
ExceptCase == [[i \in {1} |-> [j \in 1..2 |-> i]] EXCEPT ![1] = FunCase][1][1] = 1
FunIfNever == IF x = 0 THEN [i \in 1..2 |-> i]
              ELSE IF 1 THEN [i \in 1..2 |-> i] ELSE [i \in 1..2 |-> i + 1]
FunCaseNever == CASE x = 0 -> [i \in 1..2 |-> i] [] 1 -> [i \in 1..2 |-> i]
                [] OTHER -> [i \in 1..2 |-> i + 1]
PickNever == FunCaseNever[1] = 1
ExceptIfNever == [[i \in {1} |-> [j \in 1..2 |-> i]] EXCEPT ![1] = FunIfNever][1][1] = 1
ExceptCaseNever == [[i \in {1} |-> [j \in 1..2 |-> i]] EXCEPT ![1] = FunCaseNever][1][1] = 1
Filter == {y \in {1, 2} : Mixed} = {1, 2}
Choose == (CHOOSE y \in {1, 2} : Mixed) = 1
F1 == [i \in (IF x = 0 THEN {1} ELSE {1, 2}) |-> i]
F2 == [i \in {1} |-> 2]
Quant == \A f \in {F1, F2} : Mixed
AssertMixed == Assert(Mixed, "fail")
====
"#;

/// [`MIXED_CONDITION`]'s mixed condition choosing the set a variable is assigned, which the
/// successor walk lists rather than evaluates
const MIXED_SET: &str = r#"---- MODULE MixedSet ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {}
TypeOK == x \in 0..2 /\ s \in SUBSET (SUBSET {0})
Mixed == IF x = 0 THEN TRUE ELSE 1
HeldIf == x' = x /\ s' = (IF Mixed THEN {y \in SUBSET {0} : y = {}} ELSE {{0}})
HeldCase == x' = x /\ s' = (CASE Mixed -> {y \in SUBSET {0} : y = {}} [] OTHER -> {{0}})
HeldIfGrow == x' = 1 /\ s' = (IF Mixed THEN {y \in SUBSET {0} : y = {}} ELSE {{0}})
====
"#;

/// TLC's error on the state x = 1, after the initial state x = 0
fn on_one(code: i32, kind: &'static str) -> MixedVerdict {
    MixedVerdict::Error {
        code,
        kind,
        trace: 2,
    }
}

crate::support::case_tests! {
    mixed_boolean_condition_is_checked_where_tlc_evaluates_it, check_mixed_condition;
    // (tag, module, cfg after `INIT Init` unless it names its own INIT, TLC's verdict), each
    // from tla2tools.jar with -workers 1
    // TLC never evaluates Mixed on x = 1, which Keep prunes first
    constraint_order => (
        "ConstraintOrder",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT Keep Mixed",
        MIXED_OK,
    ),
    nested => (
        "Nested",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT Keep Nested",
        MIXED_OK,
    ),
    // a CONSTRAINT that is never a Boolean, on no state at all
    never_con => (
        "NeverCon",
        MIXED_CONDITION,
        "INIT Empty\nNEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT NeverBool",
        MixedVerdict::Ok {
            generated: 0,
            distinct: 0,
        },
    ),
    if_next => ("IfNext", MIXED_CONDITION, "NEXT IfNext\nINVARIANT TypeOK", MIXED_OK),
    case_next => ("CaseNext", MIXED_CONDITION, "NEXT CaseNext\nINVARIANT TypeOK", MIXED_OK),
    if_reach => (
        "IfReach",
        MIXED_CONDITION,
        "NEXT IfReach\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
    case_reach => (
        "CaseReach",
        MIXED_CONDITION,
        "NEXT CaseReach\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
    case_inv => (
        "CaseInv",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK CaseInv",
        on_one(76, "evaluation"),
    ),
    iff_inv => (
        "IffInv",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK IffInv",
        on_one(76, "evaluation"),
    ),
    iff_never => (
        "IffNever",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK IffNever",
        on_one(76, "evaluation"),
    ),
    fold_if => ("FoldIf", MIXED_CONDITION, "NEXT FoldIf\nINVARIANT TypeOK", MIXED_OK),
    fold_case => ("FoldCase", MIXED_CONDITION, "NEXT FoldCase\nINVARIANT TypeOK", MIXED_OK),
    fold_implies => (
        "FoldImplies",
        MIXED_CONDITION,
        "NEXT FoldImplies\nINVARIANT TypeOK",
        MIXED_OK,
    ),
    fold_if_grow => (
        "FoldIfGrow",
        MIXED_CONDITION,
        "NEXT FoldIfGrow\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
    fold_case_grow => (
        "FoldCaseGrow",
        MIXED_CONDITION,
        "NEXT FoldCaseGrow\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
    fold_implies_grow => (
        "FoldImpliesGrow",
        MIXED_CONDITION,
        "NEXT FoldImpliesGrow\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
    // TLC never reaches the CASE arm that divides by zero
    unreached_arm => (
        "UnreachedArm",
        MIXED_CONDITION,
        "NEXT UnreachedArm\nINVARIANT TypeOK",
        MIXED_OK,
    ),
    domain_if => ("DomainIf", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK DomainIf", MIXED_OK),
    domain_case => (
        "DomainCase",
        MIXED_CONDITION,
        "NEXT Stay\nINVARIANT TypeOK DomainCase",
        MIXED_OK,
    ),
    domain_if_grow => (
        "DomainIfGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK DomainIf",
        on_one(76, "evaluation"),
    ),
    domain_case_grow => (
        "DomainCaseGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK DomainCase",
        on_one(76, "evaluation"),
    ),
    // TLC never reaches the ELSE arm that divides by zero
    domain_if_div => (
        "DomainIfDiv",
        MIXED_CONDITION,
        "NEXT Stay\nINVARIANT TypeOK DomainIfDiv",
        MIXED_OK,
    ),
    pick_if => ("PickIf", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK PickIf", MIXED_OK),
    pick_case => ("PickCase", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK PickCase", MIXED_OK),
    pick_if_grow => (
        "PickIfGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK PickIf",
        on_one(76, "evaluation"),
    ),
    pick_case_grow => (
        "PickCaseGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK PickCase",
        on_one(76, "evaluation"),
    ),
    except_if => ("ExceptIf", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK ExceptIf", MIXED_OK),
    except_case => (
        "ExceptCase",
        MIXED_CONDITION,
        "NEXT Stay\nINVARIANT TypeOK ExceptCase",
        MIXED_OK,
    ),
    except_if_grow => (
        "ExceptIfGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK ExceptIf",
        on_one(76, "evaluation"),
    ),
    except_case_grow => (
        "ExceptCaseGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK ExceptCase",
        on_one(76, "evaluation"),
    ),
    // an arm condition that is never a Boolean, reached only on x = 1
    pick_never => (
        "PickNever",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK PickNever",
        on_one(76, "evaluation"),
    ),
    except_if_never => (
        "ExceptIfNever",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK ExceptIfNever",
        on_one(76, "evaluation"),
    ),
    except_case_never => (
        "ExceptCaseNever",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK ExceptCaseNever",
        on_one(76, "evaluation"),
    ),
    filter => ("Filter", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK Filter", MIXED_OK),
    choose => ("Choose", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK Choose", MIXED_OK),
    choose_grow => (
        "ChooseGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK Choose",
        on_one(76, "evaluation"),
    ),
    quant => ("Quant", MIXED_CONDITION, "NEXT Stay\nINVARIANT TypeOK Quant", MIXED_OK),
    quant_grow => (
        "QuantGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK Quant",
        on_one(76, "evaluation"),
    ),
    assert => (
        "Assert",
        MIXED_CONDITION,
        "NEXT Stay\nINVARIANT TypeOK AssertMixed",
        MIXED_OK,
    ),
    // TLC's Assert fails on any value but TRUE
    assert_grow => (
        "AssertGrow",
        MIXED_CONDITION,
        "NEXT Grow\nINVARIANT TypeOK AssertMixed",
        on_one(76, "evaluation"),
    ),
    held_if => (
        "HeldIf",
        MIXED_SET,
        "NEXT HeldIf\nINVARIANT TypeOK",
        MixedVerdict::Ok {
            generated: 3,
            distinct: 2,
        },
    ),
    held_case => (
        "HeldCase",
        MIXED_SET,
        "NEXT HeldCase\nINVARIANT TypeOK",
        MixedVerdict::Ok {
            generated: 3,
            distinct: 2,
        },
    ),
    held_if_grow => (
        "HeldIfGrow",
        MIXED_SET,
        "NEXT HeldIfGrow\nINVARIANT TypeOK",
        on_one(75, "next_evaluation"),
    ),
}

fn check_mixed_condition((tag, module, cfg, tlc): (&str, &str, &str, MixedVerdict)) {
    use MixedVerdict::{Error, Ok};
    let dir = tempfile::tempdir().unwrap();
    let base = if module == MIXED_SET {
        "MixedSet"
    } else {
        "MixedCondition"
    };
    let name = format!("{base}_{tag}");
    let src = module.replace(base, &name);
    let init = if cfg.starts_with("INIT ") {
        ""
    } else {
        "INIT Init\n"
    };
    let cfg = format!("{init}{cfg}\nCHECK_DEADLOCK FALSE\n");
    let (p, c) = write_spec(dir.path(), &name, &src, &cfg);
    tlc_exits(
        &p,
        match tlc {
            Ok { .. } => 0,
            Error { code, .. } => code,
        },
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        if compiled_stop(&name, backend, code, &v, None) {
            continue;
        }
        let at = format!("{name} on {backend}: {v}");
        match tlc {
            Error {
                code: c,
                kind,
                trace,
            } => {
                assert_eq!(code, Some(c), "{at}");
                assert_eq!(v["error"]["kind"], kind, "{at}");
                let steps = v["trace"].as_array().map_or(0, Vec::len);
                assert_eq!(steps, trace, "{at}");
                assert_eq!(v["trace"][1]["tla"]["x"], "1", "{at}");
            }
            Ok {
                generated,
                distinct,
            } => {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(v["stats"]["generated"], generated, "{at}");
                assert_eq!(v["stats"]["distinct"], distinct, "{at}");
            }
        }
    }
}

/// A constraint-pruned successor holding a lazy set (`{x + 1} \X {2}`) stays un-fingerprinted
/// during search, and trace recovery compares both sides in the same normalized form so
/// invariant violations on the pruned state report TLC's exit 12 and trace instead of failing
/// recovery as a false fingerprint collision. Verified against `tools/tla2tools.jar`.
#[test]
fn pruned_lazy_successor_trace_recovery_matches_tlc() {
    const VIOLATION_SPEC: &str = "\
---- MODULE PrunedLazyTrace ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\\ s = {}
Next == s' = ({x + 1} \\X {2}) /\\ x' = 1
Con == x = 0
Inv == x = 0
====
";
    const PRUNED_INFINITE_SPEC: &str = "\
---- MODULE PrunedInfiniteLazy ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\\ s = {}
Next == s' = Nat /\\ x' = 1
Con == x = 0
====
";
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(
        dir.path(),
        "PrunedLazyTrace",
        VIOLATION_SPEC,
        "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    tlc_exits(&p, 12);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        if compiled_stop("PrunedLazyTrace", backend, code, &v, None) {
            continue;
        }
        assert_eq!(code, Some(12), "PrunedLazyTrace on {backend}: {v}");
        assert_eq!(
            v["result"], "violation",
            "PrunedLazyTrace on {backend}: {v}"
        );
        assert_eq!(
            v["violation"]["property"], "Inv",
            "PrunedLazyTrace on {backend}: {v}"
        );
        assert_eq!(
            v["trace"].as_array().map(|a| a.len()),
            Some(2),
            "PrunedLazyTrace on {backend}: {v}"
        );
        assert_eq!(v["trace"][1]["tla"]["x"], "1", "{backend}: {v}");
        assert_eq!(v["trace"][1]["tla"]["s"], "{<<1, 2>>}", "{backend}: {v}");
    }

    // Pruned states holding non-enumerable lazy sets are still never fingerprinted during search
    let (p2, c2) = write_spec(
        dir.path(),
        "PrunedInfiniteLazy",
        PRUNED_INFINITE_SPEC,
        "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = check(&p2, &c2, backend, &["--no-cache".into()]);
        assert_eq!(code, Some(0), "PrunedInfiniteLazy on {backend}: {v}");
        assert_eq!(v["result"], "ok", "PrunedInfiniteLazy on {backend}: {v}");
        assert_eq!(
            v["stats"]["distinct"], 1,
            "PrunedInfiniteLazy on {backend}: {v}"
        );
        assert_eq!(
            v["stats"]["generated"], 2,
            "PrunedInfiniteLazy on {backend}: {v}"
        );
    }
}

/// TLC writes [0] in Init or [3] in Inv and passes with 5 generated, 4 distinct, depth 4.
/// With TLCSet("exit", TRUE) it stops successfully after generating the second state.
/// A model that cannot perform these calls must stop at the call before any later failure
#[test]
fn runtime_effects_stop_in_evaluation_order() {
    use crate::harness::{counts, json, warpspec};
    use crate::support::arg;

    let tla = r#"---- MODULE Effects ----
EXTENDS Naturals, TLC, Json, CSV, CBOR
VARIABLE x
Write == JsonSerialize("late.json", <<x>>)
Fail == Assert(x < 3, "earlier")
Init == x = 0
WriteInit == x = 0 /\ Write
BadInit == x = 0 /\ Write /\ Assert(x # 0, "later")
Next == x' = (x + 1) % 4
Exit == Next /\ TLCSet("exit", TRUE)
Guarded == Next /\ TLCSet("exit", x = 2) /\ Assert(x # 2, "later")
Skip == Next /\ TLCSet("exit", FALSE) /\ TLCSet("exit", 1) /\ TLCSet("exit", x)
Inv == x < 3 \/ Write
After == x < 3 \/ (Write /\ Fail)
Before == x < 3 \/ (Fail /\ Write)
Unreached == x < 4 \/ Write
Row == x < 3 \/ CSVWrite("%s", <<x>>, "late.csv")
Csv == x < 3 \/ CSVWriteRecord([a |-> x], ",", FALSE, "late.csv")
Cbor == x < 3 \/ CBORSerialize("late.cbor", x)
Bad == Write /\ Assert(x # 0, "later")
Prune == x # 0
====
"#;
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let compact = ["--compact", "32", "--skip-liveness"];
    let spilled = [
        compact.as_slice(),
        &["--spill", arg(&spill), "--spill-ram", "0"],
    ]
    .concat();
    #[derive(Clone, Copy)]
    enum Expected {
        Refused,
        Write(&'static str, &'static [u8]),
        Exit,
        Assert,
        Evaluation,
        Complete,
    }
    use Expected::{Assert, Complete, Evaluation, Exit, Refused, Write};
    let row = if cfg!(windows) {
        b"3\r\n".as_slice()
    } else {
        b"3\n"
    };
    let serialize = Some(Decline::JavaMethod("Json!JsonSerialize"));
    let write = Some(Decline::Runner("unsupported builtin in compiled model"));
    let exit_register = Some(Decline::Generation(r#"the named TLC register "exit""#));
    for (init, next, rest, expected, decline) in [
        (
            "WriteInit",
            "Next",
            "",
            Write("late.json", b"[0]"),
            serialize,
        ),
        ("BadInit", "Next", "", Refused, serialize),
        ("Init", "Next", "CONSTRAINT Bad", Refused, serialize),
        ("Init", "Next", "VIEW Bad", Refused, serialize),
        (
            "Init",
            "Next",
            "CONSTRAINT Prune\nINVARIANT Bad",
            Refused,
            serialize,
        ),
        (
            "Init",
            "Next",
            "INVARIANT Inv",
            Write("late.json", b"[3]"),
            write,
        ),
        ("Init", "Next", "INVARIANT After", Refused, write),
        ("Init", "Next", "INVARIANT Before", Evaluation, None),
        (
            "Init",
            "Next",
            "INVARIANT Csv",
            Write("late.csv", row),
            write,
        ),
        (
            "Init",
            "Next",
            "INVARIANT Row",
            Write("late.csv", row),
            write,
        ),
        (
            "Init",
            "Next",
            "INVARIANT Cbor",
            Write("late.cbor", &[3]),
            write,
        ),
        ("Init", "Exit", "", Exit, exit_register),
        ("Init", "Guarded", "", Assert, exit_register),
        (
            "Init",
            "Skip",
            "INVARIANT Unreached",
            Complete,
            exit_register,
        ),
    ] {
        let cfg = format!("INIT {init}\nNEXT {next}\n{rest}\n");
        let (spec, conf) = write_spec(dir.path(), "Effects", tla, &cfg);
        for (backend, extra) in crate::harness::active_rows(
            [
                (AUTO_COLD, &[][..]),
                ("interp", &[]),
                ("jit", &[]),
                ("rustc", &[]),
                ("jit", compact.as_slice()),
                ("jit", spilled.as_slice()),
            ],
            |row| row.0,
        ) {
            let out = warpspec(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .args(extra)
            .current_dir(dir.path())
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{cfg} on {backend} {extra:?}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}");
            let expected = if rest == "VIEW Bad" && extra.contains(&"--compact") {
                assert_declined(
                    &at,
                    out.status.code(),
                    &v,
                    Decline::Generation("--compact under the cfg's VIEW is not supported"),
                );
                Refused
            } else if forces_compiled(backend)
                && let Some(why) = decline
            {
                assert_declined(&at, out.status.code(), &v, why);
                Refused
            } else {
                expected
            };
            match expected {
                Complete | Write(..) | Exit => {
                    assert_eq!(out.status.code(), Some(0), "{at}");
                    assert_eq!(v["result"], "ok", "{at}");
                    let exiting = matches!(expected, Exit);
                    assert_eq!(
                        counts(&v),
                        if exiting { (2, 2, 2) } else { (4, 5, 4) },
                        "{at}"
                    );
                    assert_eq!(v["stats"]["queue"], u64::from(exiting), "{at}");
                }
                Refused => {
                    assert_eq!(out.status.code(), Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    for field in ["violation", "stats", "runner", "simulation", "lasso_trace"] {
                        assert!(v[field].is_null(), "{at}");
                    }
                    assert!(v["trace"].is_null(), "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                }
                Assert | Evaluation => {
                    let (exit, kind, total) = if matches!(expected, Assert) {
                        (14, "assert", 3)
                    } else {
                        (76, "evaluation", 4)
                    };
                    assert_eq!(out.status.code(), Some(exit), "{at}");
                    assert_eq!(v["error"]["kind"], kind, "{at}");
                    let trace = v["trace"].as_array().unwrap();
                    assert_eq!(trace.len(), total, "{at}");
                    for (x, state) in trace.iter().enumerate() {
                        assert_eq!(state["tla"]["x"], x.to_string(), "{at}");
                    }
                    let total = total as u64;
                    assert_eq!(counts(&v), (total, total, total), "{at}");
                    assert_eq!(crate::harness::closing(&v)["queue"], 0, "{at}");
                }
            }
            for file in ["late.json", "late.csv", "late.cbor"] {
                let path = dir.path().join(file);
                if let Write(name, bytes) = expected
                    && name == file
                {
                    assert_eq!(std::fs::read(&path).unwrap(), bytes, "{at}");
                    std::fs::remove_file(path).unwrap();
                } else {
                    assert!(!path.try_exists().unwrap(), "{file} written: {at}");
                }
            }
        }
    }
}

// TLC -continue stops at Quit with three generated and three distinct states. It reports
// Early once and never reaches Late. A full search would count Early again at x = 5
#[test]
fn continued_runtime_effects_cut_off_later_results() {
    use crate::harness::{counts, json, warpspec};
    use crate::support::arg;
    let tla = r#"---- MODULE ExitTest ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME CSVWrite("%s", <<1>>, "rows.csv")
Init == x = 0
Next == x' = (x + 1) % 6
Quit == x # 2 \/ TLCSet("exit", TRUE)
NoQuit == x # 2 \/ TLCSet("exit", FALSE)
Early == x # 1 /\ x # 5
Late == x # 4
Post == PrintT(<<"AFTER", TLCGet("distinct")>>)
====
"#;
    let dir = tempfile::tempdir().unwrap();
    let csv = dir.path().join("rows.csv");
    for (invs, extra) in [
        ("Quit Late", &[][..]),
        ("Early Quit Late", &[]),
        ("Early Quit Late", &["--no-trace"]),
        ("Early Quit Late", &["--trace-limit", "1"]),
        ("NoQuit Late", &[]),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invs}\nPOSTCONDITION Post\n");
        let (p, c) = write_spec(dir.path(), "ExitTest", tla, &cfg);
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let out = warpspec(&[
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--continue",
                "--json",
            ])
            .args(extra)
            .current_dir(dir.path())
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{invs} {extra:?} on {backend}: {v}");
            assert_eq!(std::fs::read(&csv).unwrap(), b"1\n", "{at}");
            std::fs::remove_file(&csv).unwrap();
            if forces_compiled(backend) {
                assert_declined(
                    &at,
                    out.status.code(),
                    &v,
                    Decline::Generation("continued checks with properties or runtime effects"),
                );
                for field in [
                    "compiled_bfs",
                    "invariants_before_stop",
                    "violations",
                    "postcondition",
                    "runner",
                    "auto_widen",
                ] {
                    assert!(v[field].is_null(), "{field}: {at}");
                }
                continue;
            }
            if invs != "NoQuit Late" {
                let early = invs == "Early Quit Late";
                // check ranks the invariant first, while tlc -continue exits after Post
                assert_eq!(out.status.code(), Some(if early { 12 } else { 0 }), "{at}");
                assert_eq!(counts(&v), (3, 3, 3), "{at}");
                assert_eq!(v["stats"]["queue"], 1, "{at}");
                assert_eq!(
                    v["postcondition"]["printed"],
                    serde_json::json!([r#"<<"AFTER", 3>>"#]),
                    "{at}"
                );
                assert_eq!(v["prints"], v["postcondition"]["printed"], "{at}");
                if early {
                    assert_eq!(v["violation"]["property"], "Early", "{at}");
                    assert_eq!(v["violations"].as_array().unwrap().len(), 1, "{at}");
                    let first = &v["violations"][0];
                    assert_eq!(first["name"], "Early", "{at}");
                    assert_eq!(first["states"], 1, "{at}");
                    assert_eq!(first["depth"], 2, "{at}");
                    if extra.is_empty() {
                        assert_eq!(v["trace"][1]["vars"]["x"], 1, "{at}");
                    } else {
                        assert!(v["trace"].is_null(), "{at}");
                    }
                } else {
                    assert_eq!(v["violations"], serde_json::json!([]), "{at}");
                    assert!(v["trace"].is_null() && v["violation"].is_null(), "{at}");
                }
                if extra.is_empty() {
                    let (code, text) =
                        crate::support::tlc(dir.path(), backend, &["-continue", "ExitTest"]);
                    assert_eq!(code, Some(0), "{text}");
                    assert_eq!(
                        text.matches("Invariant Early is violated").count(),
                        usize::from(early),
                        "{text}"
                    );
                    assert!(!text.contains("Late"), "{text}");
                    assert_eq!(std::fs::read(&csv).unwrap(), b"1\n", "{text}");
                    std::fs::remove_file(&csv).unwrap();
                }
                continue;
            }

            assert_eq!(out.status.code(), Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Late", "{at}");
            assert_eq!(counts(&v), (6, 7, 6), "{at}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 5, "{at}");
            for x in 0..5 {
                assert_eq!(v["trace"][x]["vars"]["x"], x, "{at}");
            }
            assert_eq!(v["prints"], v["postcondition"]["printed"], "{at}");
            assert_eq!(
                v["prints"],
                serde_json::json!([r#"<<"AFTER", 6>>"#]),
                "{at}"
            );
        }
    }
}

// Java stops at Real with x = 0, 1 and at the failed action with x = 0, 1, 2.
// Reversing the order reaches exit first, before the later assertion or Late
#[test]
fn continued_effects_respect_mixed_failure_order() {
    use crate::support::tlc;
    let tla = r#"---- MODULE Mixed ----
EXTENDS Naturals, TLC
VARIABLE x, f
Init == x = 0 /\ f = ({1} \X {2})
Next == x' = (x + 1) % 6 /\ f' = IF x = 5 THEN {} ELSE f
TypeOK == x \in 0..5 /\ f \in SUBSET ({1} \X {2})
Real == Assert(x # 1, "first") /\ (x # 2 \/ TLCSet("exit", TRUE)) /\ (x # 3 \/ <<1,2>> \in f)
Active == Assert(x # 5, "after") /\ (x # 2 \/ TLCSet("exit", TRUE)) /\ (x # 3 \/ <<1,2>> \in f)
Plain == (x # 2 \/ <<1,2>> \in f) /\ (x # 7 \/ TLCSet("exit", TRUE))
Late == x # 4
NextFirst == Next \/ (x = 2 /\ TLCSet("exit", TRUE) /\ UNCHANGED <<x,f>>) \/ (x = 3 /\ Assert(FALSE, "later") /\ UNCHANGED <<x,f>>)
NextSecond == Next \/ (x = 3 /\ TLCSet("exit", TRUE) /\ UNCHANGED <<x,f>>) \/ (x = 2 /\ Assert(FALSE, "first") /\ UNCHANGED <<x,f>>)
NextShared == NextSecond \/ (x = 2 /\ 1 \div (x - 2) = 0 /\ UNCHANGED <<x,f>>)
Post == PrintT(<<"AFTER", TLCGet("distinct")>>)
====
"#;
    let dir = tempfile::tempdir().unwrap();
    let model = |next, inv| {
        let cfg =
            format!("INIT Init\nNEXT {next}\nINVARIANT TypeOK {inv} Late\nPOSTCONDITION Post\n");
        write_spec(dir.path(), "Mixed", tla, &cfg)
    };
    let opts = ["--threads", "1", "--continue"].map(String::from);
    enum Answer {
        Exit(u64, u64),
        Error(&'static str, [u64; 2], &'static [i64]),
    }
    use Answer::{Error, Exit};
    // the ordered search stops at the first action error, even if a later action raises too
    for (next, inv, answer) in [
        ("Next", "Real", Error("evaluation", [2, 0], &[0, 1])),
        ("Next", "Active", Exit(3, 3)),
        ("NextFirst", "", Exit(5, 4)),
        ("NextSecond", "", Error("assert", [4, 1], &[0, 1, 2])),
        ("NextShared", "", Error("assert", [4, 1], &[0, 1, 2])),
    ] {
        let (p, c) = model(next, inv);
        // only the interpreter performs TLCSet("exit"), so a forced compiled backend refuses
        // the check before its search
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check(&p, &c, backend, &opts);
            assert_eq!(code, Some(1), "{next} {inv} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{next} {inv} {backend}: {v}");
            assert_eq!(
                v["error"]["message"],
                "continued checks with properties or runtime effects require the interpreter",
                "{next} {inv} {backend}: {v}"
            );
            assert!(v["compiled_bfs"].is_null(), "{next} {inv} {backend}: {v}");
        }
        for trace in [true, false] {
            let mut args = opts.to_vec();
            if !trace {
                args.push("--no-trace".into());
            }
            let (code, v) = check(&p, &c, AUTO_COLD, &args);
            let at = format!("{next} {inv} {trace}: {v}");
            let (totals, generated, distinct, queue) = match answer {
                Exit(generated, distinct) => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(v["violations"], serde_json::json!([]), "{at}");
                    assert!(v["trace"].is_null(), "{at}");
                    let printed = format!(r#"<<"AFTER", {distinct}>>"#);
                    let post = &v["postcondition"]["printed"];
                    assert_eq!(*post, serde_json::json!([printed]), "{at}");
                    (&v["stats"], generated, distinct, 1)
                }
                Error(kind, [total, queue], path) => {
                    assert_eq!(code, Some(14), "{at}");
                    assert_eq!(v["error"]["kind"], kind, "{at}");
                    if trace {
                        let xs: Vec<_> = v["trace"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|s| s["vars"]["x"].as_i64().unwrap())
                            .collect();
                        assert_eq!(xs, path, "{at}");
                    } else {
                        assert!(v["trace"].is_null(), "{at}");
                    }
                    assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                    for k in ["stats", "postcondition"] {
                        assert!(v[k].is_null(), "{k}: {at}");
                    }
                    (&v["stopped_bfs"], total, total, queue)
                }
            };
            assert_eq!(totals["depth"], distinct, "{at}");
            assert_eq!(totals["distinct"], distinct, "{at}");
            assert_eq!(totals["generated"], generated, "{at}");
            assert_eq!(totals["queue"], queue, "{at}");
            assert!(!v.to_string().contains("Late"), "{at}");
        }
        let Error(_, [total, _], path) = answer else {
            continue;
        };
        for tool in [false, true] {
            let mut args = vec!["-continue", "-config", "Mixed.cfg", "Mixed.tla"];
            if tool {
                args.insert(0, "-tool");
            }
            let (code, text) = tlc(dir.path(), AUTO_COLD, &args);
            assert_eq!(code, Some(14), "{text}");
            for forbidden in ["Late", "AFTER", "Model checking completed"] {
                assert!(!text.contains(forbidden), "{text}");
            }
            let xs: Vec<_> = text
                .lines()
                .filter_map(|s| s.trim().strip_prefix("/\\ x = "))
                .map(|x| x.parse::<i64>().unwrap())
                .collect();
            // TLC prints the trace again under the message of the raised Assert
            assert_eq!(xs, [path, path].concat(), "{text}");
            assert!(
                text.contains(&format!(
                    "{total} states generated, {total} distinct states found"
                )),
                "{text}"
            );
        }
    }
    // TLC's -continue finds Late false at x = 4 on both cycles and Plain false at x = 2 on
    // the second, once f is empty, then runs the POSTCONDITION and exits 0 (13 generated, 12
    // distinct)
    let (p, c) = model("Next", "Plain");
    let (code, v) = check(&p, &c, AUTO_COLD, &opts);
    assert_eq!(code, Some(12), "{v}");
    let found: Vec<_> = (v["violations"].as_array().unwrap().iter())
        .map(|f| {
            (
                f["name"].as_str(),
                f["states"].as_u64(),
                f["depth"].as_u64(),
            )
        })
        .collect();
    let want = [
        (Some("Late"), Some(2), Some(5)),
        (Some("Plain"), Some(1), Some(9)),
    ];
    assert_eq!(found, want, "{v}");
    assert_eq!(v["stats"]["generated"], 13, "{v}");
    assert_eq!(v["stats"]["distinct"], 12, "{v}");
    let printed = serde_json::json!([r#"<<"AFTER", 12>>"#]);
    assert_eq!(v["postcondition"]["printed"], printed, "{v}");
    let (code, text) = tlc(
        dir.path(),
        AUTO_COLD,
        &["-continue", "-config", "Mixed.cfg", "Mixed.tla"],
    );
    assert_eq!(code, Some(0), "{text}");
    assert_eq!(
        text.matches("Invariant Late is violated").count(),
        2,
        "{text}"
    );
    assert_eq!(
        text.matches("Invariant Plain is violated").count(),
        1,
        "{text}"
    );
    let last = text.rfind("Invariant ").unwrap();
    assert!(text[last..].contains(r#"<<"AFTER", 12>>"#), "{text}");
}

// A spilled search has no ordered replay. Neither the first action error seen by
// a worker nor a shorter trace is proof that it preceded an unsupported operation
#[test]
fn continued_effects_require_order_after_spill() {
    use crate::harness::counts;
    let tla = r#"---- MODULE Spill ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 600
NextGroup == Next \/ (x = 510 /\ Assert(FALSE, "earlier") /\ x' = x) \/ (x = 520 /\ TLCSet("exit", TRUE) /\ x' = x)
Quit == x # 510 \/ TLCSet("exit", TRUE)
Late == x # 550
Early == x # 0
Start == x # 0 \/ TLCSet("exit", TRUE)
====
"#;
    let dir = tempfile::tempdir().unwrap();
    let opts = ["--threads", "1", "--continue", "--int-bits", "12"].map(String::from);
    let spilled = [opts.as_slice(), &["--auto-ram", "4096"].map(String::from)].concat();
    for (next, inv, exit, totals, last) in [
        ("Next", "Late", 12, (600, 601, 600), Some(550)),
        ("Next", "Quit Late", 0, (511, 511, 511), None),
        ("NextGroup", "Late", 14, (512, 512, 512), Some(510)),
        ("Next", "Early Start Late", 12, (1, 1, 1), Some(0)),
    ] {
        let cfg = format!("INIT Init\nNEXT {next}\nINVARIANT {inv}\n");
        let (p, c) = write_spec(dir.path(), "Spill", tla, &cfg);
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let compiled = forces_compiled(backend);
            let extra = if compiled { &spilled[..] } else { &opts[..] };
            let (code, v) = check(&p, &c, backend, extra);
            let at = format!("{next} {inv} {backend}");
            if compiled && (next != "Next" || inv != "Late") {
                assert_declined(
                    &at,
                    code,
                    &v,
                    Decline::Generation("continued checks with properties or runtime effects"),
                );
                for field in [
                    "runner",
                    "violations",
                    "compiled_bfs",
                    "invariants_before_stop",
                ] {
                    assert!(v[field].is_null(), "{field}: {at}: {v}");
                }
                continue;
            }
            if compiled {
                assert_eq!(v["runner"]["index"]["kind"], "spill", "{at}: {v}");
            }
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(counts(&v), totals, "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
            if exit == 12 {
                assert_eq!(
                    v["violation"]["property"],
                    inv.split_whitespace().next().unwrap(),
                    "{at}: {v}"
                );
            } else if exit == 14 {
                assert_eq!(v["error"]["kind"], "assert", "{at}: {v}");
            }
            if let Some(last) = last {
                let trace = v["trace"].as_array().expect("trace");
                assert_eq!(trace.len(), last + 1, "{at}: {v}");
                for (x, state) in trace.iter().enumerate() {
                    assert_eq!(state["vars"]["x"], x, "{at}: {state}");
                }
            } else {
                assert!(v["trace"].is_null(), "{at}: {v}");
            }
        }
    }
}
