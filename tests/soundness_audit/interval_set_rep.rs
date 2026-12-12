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

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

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
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 8, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 25, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 4, "{backend}: {v}");
    }
    for backend in ["jit", "rustc"] {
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
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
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
        for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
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
        for backend in [AUTO_COLD, "jit", "rustc"] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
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
        // tier-0 interp declines non-integer EXCEPT keys on tuples/functions rather than answering
        // differently from TLC
        let (code, v) = check(&p, &c, "interp", &["--no-cache".into()]);
        assert!(
            code == Some(want_code) || code == Some(1),
            "{init} on interp: {v}"
        );
    }
}

// TLC 2.19: Inv violated at depth 2 (exit 12) for Next, NextOr, and NextAssert (no assertion
// failure); NoDeadlock violated at depth 2 (exit 12) for enabled_guard. Compiled backends that
// cannot track the set representation must stop with exit 1 (`encoding_overflow`), never drop
// the branch into a false pass or report the unreachable `Assert`.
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
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            assert_eq!(code, Some(12), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "violation", "{name} on {backend}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{name} on {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(|a| a.len()),
                Some(2),
                "{name} on {backend}: {v}"
            );
        }
        for backend in ["jit", "rustc"] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            assert_eq!(code, Some(1), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "encoding_overflow",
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
        for backend in ["jit", "rustc"] {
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
            assert_eq!(code, Some(1), "{next} no-auto-widen on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{next} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "encoding_overflow",
                "{next} on {backend}: {v}"
            );
            assert_eq!(
                v["error"]["cause"]["kind"], "seq_len",
                "{next} on {backend}: {v}"
            );
            // With auto-widen enabled, catching the cut-short seq_len overflow triggers widening
            // to 2 words and reproduces TLC's exact Inv violation.
            let (code, v) = check(
                &p,
                &c,
                backend,
                &["--no-cache".into(), "--seq-words".into(), "1".into()],
            );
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
// (exit 12); compiled backends stop with `encoding_overflow` (exit 1).
#[test]
fn runtime_witness_loop_unknown_guard_never_drops_branch() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n";
    let (p, c) = write_spec(dir.path(), "WitnessLoopGuard", WITNESS_LOOP_GUARD, cfg);
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "NoDeadlock", "{backend}: {v}");
        assert_eq!(
            v["trace"].as_array().map(|a| a.len()),
            Some(2),
            "{backend}: {v}"
        );
    }
    for backend in ["jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        assert!(
            v["notes"].to_string().contains("S: held as handles"),
            "{backend} should exercise witness_loop on handle set S: {v}"
        );
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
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
#[test]
fn cut_short_sequence_beats_disjunction_guards_errors_and_incomplete() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("NextDisjGuard", "", "seq_len", 12),
        ("NextDisjGuardConcat", "", "seq_len", 12),
        ("NextRuntimeGuardConj", "", "seq_len", 12),
        ("NextCutThenAssert", "", "seq_len", 0),
        ("NextCutThenEval", "", "seq_len", 12),
        ("NextRhs", "", "seq_len", 12),
        ("NextIncomplete", "", "seq_len", 12),
        ("NextAt16", "", "seq_len", 12),
        ("NextImply", "", "seq_len", 12),
        ("NextDisjGuard", "CONSTRAINT LenBound\n", "cut", 12),
        ("NextCutThenAssert", "CONSTRAINT LenBound\n", "cut", 0),
        ("NextRhs", "CONSTRAINT LenBound\n", "cut", 12),
        ("NextIncomplete", "CONSTRAINT LenBound\n", "cut", 12),
        ("NextAt16", "CONSTRAINT LenBound\n", "cut", 12),
        ("NextImply", "CONSTRAINT LenBound\n", "cut", 12),
    ];
    for (next, extra, expected_cause, tlc_code) in cases {
        let cfg =
            format!("INIT Init\nNEXT {next}\n{extra}CHECK_DEADLOCK FALSE\nINVARIANT TypeOK Inv\n");
        let name = format!(
            "CutOrd_{next}_{}",
            if extra.is_empty() { "NoCon" } else { "Con" }
        );
        let src = CUT_SHORT_ORDERING.replace("CutShortOrdering", &name);
        let (p, c) = write_spec(dir.path(), &name, &src, &cfg);
        for backend in ["jit", "rustc"] {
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
            assert_eq!(code, Some(1), "{name} no-widen on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "encoding_overflow",
                "{name} on {backend}: {v}"
            );
            assert_eq!(
                v["error"]["cause"]["kind"], expected_cause,
                "{name} on {backend}: {v}"
            );

            let (code, v) = check(
                &p,
                &c,
                backend,
                &["--no-cache".into(), "--seq-words".into(), "1".into()],
            );
            assert_eq!(code, Some(tlc_code), "{name} widen on {backend}: {v}");
            if tlc_code == 12 {
                assert_eq!(v["result"], "violation", "{name} on {backend}: {v}");
                assert_eq!(
                    v["violation"]["property"], "Inv",
                    "{name} on {backend}: {v}"
                );
            } else {
                assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                assert_eq!(v["stats"]["distinct"], 1, "{name} on {backend}: {v}");
            }
        }
    }
}

#[test]
fn cut_short_sequence_in_invariant_pruned_and_liveness_beats_unreachable_error() {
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
    // Each case verifies that an unreachable error or non-boolean arm reached through a
    // cut-short sequence condition stops with encoding_overflow under --no-auto-widen (never
    // falsely exiting 75), and with auto-widen matches TLC's verdict or stays encoding_overflow.
    // TLC (tla2tools.jar, -workers 1) exits 0 on every case but Memo and AC, which exit 12 on Inv:
    // `Cut` is `16 > 15`, so the `ELSE` arms are never reached
    let cases = [
        (
            "Inv",
            "INIT Init\nNEXT Stay\nINVARIANT TypeOK InlineInv\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
        (
            "BadInv",
            "INIT Init\nNEXT Stay\nINVARIANT TypeOK InlineBadInv\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
        (
            "Pruned",
            "INIT Init\nNEXT Flip\nINVARIANT TypeOK InlineInv\nACTION_CONSTRAINT Prune\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
        (
            "ConPruned",
            "INIT Init\nNEXT Flip\nINVARIANT TypeOK InlineInv\nCONSTRAINT LenBound\nACTION_CONSTRAINT Prune\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
        (
            "Memo",
            "INIT Init\nNEXT MemoNext\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
            Some(12),
            Some("seq_len"),
        ),
        (
            "AC",
            "INIT Init\nNEXT Flip\nINVARIANT TypeOK Inv\nCONSTRAINT LenBound\nACTION_CONSTRAINT ACCut\nCHECK_DEADLOCK FALSE\n",
            Some(12),
            Some("cut"),
        ),
        (
            "Live",
            "INIT Init\nNEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveProp\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
        (
            "LiveBad",
            "INIT Init\nNEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveBadProp\nCHECK_DEADLOCK FALSE\n",
            Some(0),
            None,
        ),
    ];
    for (tag, cfg, widen_code, expected_cause) in cases {
        let name = format!("CutInvLive_{tag}");
        let src = SPEC.replace("CutInvLive", &name);
        let (p, c) = write_spec(dir.path(), &name, &src, cfg);
        for backend in ["jit", "rustc"] {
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
            assert_eq!(code, Some(1), "{name} no-widen on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "encoding_overflow",
                "{name} on {backend}: {v}"
            );
            if let Some(cause) = expected_cause {
                assert_eq!(
                    v["error"]["cause"]["kind"], cause,
                    "{name} on {backend}: {v}"
                );
            }

            let (code, v) = check(
                &p,
                &c,
                backend,
                &["--no-cache".into(), "--seq-words".into(), "1".into()],
            );
            match widen_code {
                Some(0) => {
                    assert_eq!(code, Some(0), "{name} widen on {backend}: {v}");
                    assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                }
                Some(12) => {
                    assert_eq!(code, Some(12), "{name} widen on {backend}: {v}");
                    assert_eq!(v["result"], "violation", "{name} on {backend}: {v}");
                    assert_eq!(
                        v["violation"]["property"], "Inv",
                        "{name} on {backend}: {v}"
                    );
                }
                None => {
                    assert_eq!(code, Some(1), "{name} widen on {backend}: {v}");
                    assert_eq!(
                        v["error"]["kind"], "encoding_overflow",
                        "{name} on {backend}: {v}"
                    );
                }
                _ => unreachable!(),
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

#[test]
fn mixed_boolean_value_is_tlc_error_only_where_reached() {
    use MixedVerdict::{Error, Ok};
    // `Cut` holds on every state, so the `ELSE 1` arm is never reached
    let ok = Ok {
        generated: 2,
        distinct: 1,
    };
    // (tag, Init's length of s, cfg, TLC's verdict, whether the interpreter refuses it)
    let cases = [
        (
            "Inv",
            13,
            "NEXT Grow\nINVARIANT TypeOK Mixed",
            Error {
                code: 76,
                kind: "evaluation",
                trace: 2,
            },
            false,
        ),
        (
            "Pruned",
            13,
            "NEXT Grow\nINVARIANT TypeOK Mixed\nACTION_CONSTRAINT Prune",
            Error {
                code: 75,
                kind: "evaluation",
                trace: 2,
            },
            true,
        ),
        (
            "Con",
            13,
            "NEXT Grow\nINVARIANT TypeOK\nCONSTRAINT Mixed",
            Error {
                code: 75,
                kind: "next_evaluation",
                trace: 2,
            },
            false,
        ),
        (
            "InitCon",
            14,
            "NEXT Grow\nINVARIANT TypeOK\nCONSTRAINT Mixed",
            Error {
                code: 75,
                kind: "init_evaluation",
                trace: 0,
            },
            false,
        ),
        (
            "AC",
            13,
            "NEXT Grow\nINVARIANT TypeOK\nACTION_CONSTRAINT Mixed",
            Error {
                code: 75,
                kind: "next_evaluation",
                trace: 3,
            },
            false,
        ),
        (
            "Guard",
            13,
            "NEXT MixedGrow\nINVARIANT TypeOK",
            Error {
                code: 75,
                kind: "next_evaluation",
                trace: 2,
            },
            false,
        ),
        (
            "Live",
            13,
            "NEXT Grow\nINVARIANT TypeOK\nPROPERTY LiveProp",
            Error {
                code: 255,
                kind: "liveness_evaluation",
                trace: 1,
            },
            true,
        ),
        ("CutInv", 15, "NEXT Stay\nINVARIANT TypeOK Mixed", ok, false),
        (
            "CutCon",
            15,
            "NEXT Stay\nINVARIANT TypeOK\nCONSTRAINT Mixed",
            ok,
            false,
        ),
        (
            "CutAC",
            15,
            "NEXT Stay\nINVARIANT TypeOK\nACTION_CONSTRAINT Mixed",
            ok,
            false,
        ),
        (
            "CutGuard",
            15,
            "NEXT MixedStay\nINVARIANT TypeOK",
            ok,
            false,
        ),
        (
            "CutLive",
            15,
            "NEXT Stay\nINVARIANT TypeOK\nPROPERTY LiveProp",
            ok,
            true,
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (tag, len, cfg, tlc, interp_refuses) in cases {
        let name = format!("MixedBool_{tag}");
        let src = MIXED_BOOL
            .replace("MixedBool", &name)
            .replace("LEN", &len.to_string());
        let cfg = format!("INIT Init\n{cfg}\nCHECK_DEADLOCK FALSE\n");
        let (p, c) = write_spec(dir.path(), &name, &src, &cfg);
        for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
            let compiled = backend == "jit" || backend == "rustc";
            for widen in [true, false] {
                let mut extra = vec!["--no-cache".into(), "--seq-words".into(), "1".into()];
                if !widen {
                    extra.push("--no-auto-widen".into());
                }
                let (code, v) = check(&p, &c, backend, &extra);
                let at = format!("{name} on {backend} (widen {widen}): {v}");
                if backend == "interp" && interp_refuses {
                    // the interpreter has no support for it, and stops rather than guess
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["error"]["kind"], "generation", "{at}");
                    continue;
                }
                match tlc {
                    // a compiled check with no room to widen stops at the cut-short Append
                    // in `Cut` before it decides the IF
                    Ok { .. } if compiled && !widen => {
                        assert_eq!(code, Some(1), "{at}");
                        assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}");
                    }
                    // tier 0 checks no liveness, so the compiled check behind it stops at the cut
                    Ok { .. } if backend == AUTO_COLD && !widen && tag == "CutLive" => {
                        assert_eq!(code, Some(1), "{at}");
                        assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}");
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
                    Error {
                        code: c,
                        kind,
                        trace,
                    } => {
                        assert_eq!(code, Some(c), "{at}");
                        assert_eq!(v["error"]["kind"], kind, "{at}");
                        let steps = v["trace"].as_array().map_or(0, Vec::len);
                        assert_eq!(steps, trace, "{at}");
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

#[test]
fn mixed_boolean_condition_is_checked_where_tlc_evaluates_it() {
    use MixedVerdict::{Error, Ok};
    let ok = Ok {
        generated: 2,
        distinct: 1,
    };
    // TLC's error on the state x = 1, after the initial state x = 0
    let on_one = |code, kind| Error {
        code,
        kind,
        trace: 2,
    };
    let (cond, set) = (MIXED_CONDITION, MIXED_SET);
    // (tag, module, cfg after `INIT Init` unless it names its own INIT, TLC's verdict), each
    // from tla2tools.jar with -workers 1
    let cases = [
        // TLC never evaluates Mixed on x = 1, which Keep prunes first
        (
            "ConstraintOrder",
            cond,
            "NEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT Keep Mixed",
            ok,
        ),
        (
            "Nested",
            cond,
            "NEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT Keep Nested",
            ok,
        ),
        // a CONSTRAINT that is never a Boolean, on no state at all
        (
            "NeverCon",
            cond,
            "INIT Empty\nNEXT Grow\nINVARIANT TypeOK Effect\nCONSTRAINT NeverBool",
            Ok {
                generated: 0,
                distinct: 0,
            },
        ),
        ("IfNext", cond, "NEXT IfNext\nINVARIANT TypeOK", ok),
        ("CaseNext", cond, "NEXT CaseNext\nINVARIANT TypeOK", ok),
        (
            "IfReach",
            cond,
            "NEXT IfReach\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
        (
            "CaseReach",
            cond,
            "NEXT CaseReach\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
        (
            "CaseInv",
            cond,
            "NEXT Grow\nINVARIANT TypeOK CaseInv",
            on_one(76, "evaluation"),
        ),
        (
            "IffInv",
            cond,
            "NEXT Grow\nINVARIANT TypeOK IffInv",
            on_one(76, "evaluation"),
        ),
        (
            "IffNever",
            cond,
            "NEXT Grow\nINVARIANT TypeOK IffNever",
            on_one(76, "evaluation"),
        ),
        ("FoldIf", cond, "NEXT FoldIf\nINVARIANT TypeOK", ok),
        ("FoldCase", cond, "NEXT FoldCase\nINVARIANT TypeOK", ok),
        (
            "FoldImplies",
            cond,
            "NEXT FoldImplies\nINVARIANT TypeOK",
            ok,
        ),
        (
            "FoldIfGrow",
            cond,
            "NEXT FoldIfGrow\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
        (
            "FoldCaseGrow",
            cond,
            "NEXT FoldCaseGrow\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
        (
            "FoldImpliesGrow",
            cond,
            "NEXT FoldImpliesGrow\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
        // TLC never reaches the CASE arm that divides by zero
        (
            "UnreachedArm",
            cond,
            "NEXT UnreachedArm\nINVARIANT TypeOK",
            ok,
        ),
        ("DomainIf", cond, "NEXT Stay\nINVARIANT TypeOK DomainIf", ok),
        (
            "DomainCase",
            cond,
            "NEXT Stay\nINVARIANT TypeOK DomainCase",
            ok,
        ),
        (
            "DomainIfGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK DomainIf",
            on_one(76, "evaluation"),
        ),
        (
            "DomainCaseGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK DomainCase",
            on_one(76, "evaluation"),
        ),
        // TLC never reaches the ELSE arm that divides by zero
        (
            "DomainIfDiv",
            cond,
            "NEXT Stay\nINVARIANT TypeOK DomainIfDiv",
            ok,
        ),
        ("PickIf", cond, "NEXT Stay\nINVARIANT TypeOK PickIf", ok),
        ("PickCase", cond, "NEXT Stay\nINVARIANT TypeOK PickCase", ok),
        (
            "PickIfGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK PickIf",
            on_one(76, "evaluation"),
        ),
        (
            "PickCaseGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK PickCase",
            on_one(76, "evaluation"),
        ),
        ("ExceptIf", cond, "NEXT Stay\nINVARIANT TypeOK ExceptIf", ok),
        (
            "ExceptCase",
            cond,
            "NEXT Stay\nINVARIANT TypeOK ExceptCase",
            ok,
        ),
        (
            "ExceptIfGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK ExceptIf",
            on_one(76, "evaluation"),
        ),
        (
            "ExceptCaseGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK ExceptCase",
            on_one(76, "evaluation"),
        ),
        // an arm condition that is never a Boolean, reached only on x = 1
        (
            "PickNever",
            cond,
            "NEXT Grow\nINVARIANT TypeOK PickNever",
            on_one(76, "evaluation"),
        ),
        (
            "ExceptIfNever",
            cond,
            "NEXT Grow\nINVARIANT TypeOK ExceptIfNever",
            on_one(76, "evaluation"),
        ),
        (
            "ExceptCaseNever",
            cond,
            "NEXT Grow\nINVARIANT TypeOK ExceptCaseNever",
            on_one(76, "evaluation"),
        ),
        ("Filter", cond, "NEXT Stay\nINVARIANT TypeOK Filter", ok),
        ("Choose", cond, "NEXT Stay\nINVARIANT TypeOK Choose", ok),
        (
            "ChooseGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK Choose",
            on_one(76, "evaluation"),
        ),
        ("Quant", cond, "NEXT Stay\nINVARIANT TypeOK Quant", ok),
        (
            "QuantGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK Quant",
            on_one(76, "evaluation"),
        ),
        (
            "Assert",
            cond,
            "NEXT Stay\nINVARIANT TypeOK AssertMixed",
            ok,
        ),
        // TLC's Assert fails on any value but TRUE
        (
            "AssertGrow",
            cond,
            "NEXT Grow\nINVARIANT TypeOK AssertMixed",
            on_one(76, "evaluation"),
        ),
        (
            "HeldIf",
            set,
            "NEXT HeldIf\nINVARIANT TypeOK",
            Ok {
                generated: 3,
                distinct: 2,
            },
        ),
        (
            "HeldCase",
            set,
            "NEXT HeldCase\nINVARIANT TypeOK",
            Ok {
                generated: 3,
                distinct: 2,
            },
        ),
        (
            "HeldIfGrow",
            set,
            "NEXT HeldIfGrow\nINVARIANT TypeOK",
            on_one(75, "next_evaluation"),
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (tag, module, cfg, tlc) in cases {
        let base = if module == set {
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
        for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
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
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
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
    for (init, next, rest, exit) in [
        ("WriteInit", "Next", "", 1),
        ("BadInit", "Next", "", 1),
        ("Init", "Next", "CONSTRAINT Bad", 1),
        ("Init", "Next", "VIEW Bad", 1),
        ("Init", "Next", "CONSTRAINT Prune\nINVARIANT Bad", 1),
        ("Init", "Next", "INVARIANT Inv", 1),
        ("Init", "Next", "INVARIANT After", 1),
        ("Init", "Next", "INVARIANT Before", 76),
        ("Init", "Next", "INVARIANT Csv", 1),
        ("Init", "Next", "INVARIANT Cbor", 1),
        ("Init", "Exit", "", 1),
        ("Init", "Guarded", "", 1),
        ("Init", "Skip", "INVARIANT Unreached", 0),
    ] {
        let cfg = format!("INIT {init}\nNEXT {next}\n{rest}\n");
        let (spec, conf) = write_spec(dir.path(), "Effects", tla, &cfg);
        for (backend, extra) in [
            (AUTO_COLD, &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", compact.as_slice()),
            ("jit", spilled.as_slice()),
        ] {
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
            assert_eq!(out.status.code(), Some(exit), "{at}");
            match exit {
                0 => {
                    assert_eq!(v["result"], "ok", "{at}");
                    assert_eq!(counts(&v), (4, 5, 4), "{at}");
                }
                1 => {
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert!(v["violation"].is_null(), "{at}");
                }
                76 => {
                    assert_eq!(v["error"]["kind"], "evaluation", "{at}");
                    assert_eq!(v["trace"][3]["tla"]["x"], "3", "{at}");
                }
                _ => unreachable!(),
            }
            for file in ["late.json", "late.csv", "late.cbor"] {
                assert!(!dir.path().join(file).exists(), "{file} written: {at}");
            }
        }
    }
}
