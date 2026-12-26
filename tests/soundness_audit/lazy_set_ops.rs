//! Soundness regressions for lazy set emptiness (`SetCupValue`/`SetCapValue`/`SetDiffValue`/
//! `UnionValue`), held lazy sets whose raw enumeration depends on TLC's in-place conversion
//! history, `SortSeq` comparator exception classes, recursive `IsFiniteSet` (`Value.isFinite()`),
//! and `CHOOSE` pre-enumeration `Value.normalize()`, verified directly against `tla2tools.jar`
//! across `interp`, `auto-cold`, `jit` (exact, `--compact`, `--spill`), and `rustc`

use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, modes, write_spec};

const ALL_BACKENDS: [&str; 4] = ["interp", AUTO_COLD, "jit", "rustc"];

fn assert_clean_refusal(code: Option<i32>, v: &serde_json::Value, at: &str) {
    assert_eq!(code, Some(1), "{at}");
    assert_eq!(v["result"], "stopped", "{at}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
}

fn check_inv_across_backends(
    dir: &std::path::Path,
    name: &str,
    ext: &str,
    inv: &str,
    want_code: i32,
) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS {ext}\nVARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == {inv}\n====\n"
    );
    let (tla, cfg) = write_spec(
        dir,
        name,
        &tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for backend in ALL_BACKENDS {
        for mode in modes(dir, name) {
            if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}: {v}");
            if matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_clean_refusal(code, &v, &at);
                continue;
            }
            assert_eq!(code, Some(want_code), "{at}");
            if want_code == 0 {
                assert_eq!(v["result"], "ok", "{at}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (1, 2), "{at}");
            } else {
                assert_eq!(v["result"], "error", "{at}");
            }
        }
    }
}

/// `SetCupValue.isEmpty()` opens both enumerators before pulling from the left side, raising
/// `SUBSET {x, "a"}` normalization errors while short-circuiting a right-hand `SetDiffValue`
/// when the left side is non-empty
#[test]
fn lazy_cup_cap_diff_and_union_emptiness_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, inv) in [
        (
            "CupSubProdErr",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "CupSubRecSetErr",
            r#"[a : ((SUBSET {x, "a"}) \cup {{1}}), b : {}] = {}"#,
        ),
        (
            "CupSubFunSetErr",
            r#"[((SUBSET {x, "a"}) \cup {{1}}) -> {}] = {}"#,
        ),
        (
            "CupSubCardErr",
            r#"Cardinality((((SUBSET {x, "a"}) \cup {{1}}) \X {})) = 0"#,
        ),
        (
            "CupSubSubseteqErr",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) \subseteq {}"#,
        ),
        (
            "CupDiffLeftErr",
            r#"((((SUBSET {x}) \ (SUBSET {"a"})) \cup (SUBSET {1})) \X {}) = {}"#,
        ),
        (
            "UnionBadMemberErr",
            r#"((UNION {SUBSET {x, "a"}}) \X {}) = {}"#,
        ),
        (
            "CapBadLeftErr",
            r#"(((SUBSET {x, "a"}) \cap (SUBSET {})) \X {}) = {}"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets", inv, 75);
    }

    for (name, inv) in [
        (
            "CupDiffRightOk",
            r#"(({{1}} \cup ((SUBSET {x}) \ (SUBSET {"a"}))) \X {}) = {}"#,
        ),
        (
            "CupEmptyFunSetOk",
            r#"(([Nat -> {}] \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "CapOkLeft",
            r#"(((SUBSET {}) \cap (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
        (
            "DiffEmptyLeftOk",
            r#"(({} \ (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets", inv, 0);
    }
}

/// `UNION {{y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}, {{1}}}` produces 29 vs 21
/// generated states in TLC depending on element order (`SetEnumValue.compareTo` vs
/// `SetPredValue.compareTo`'s in-place `convertAndCache()`). Refusing conversion-dependent
/// held lazy sets prevents silent state-count divergence, while direct and duplicate-free
/// enumerations match TLC's exact counts
#[test]
fn held_lazy_sets_refuse_on_conversion_dependent_repeats_and_pass_otherwise() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, next) in [
        (
            "HeldPredUnionFirst",
            r#"x' \in UNION {{y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}, {{1}}}"#,
        ),
        (
            "HeldProdUnionFirst",
            r#"x' \in UNION {(((SUBSET {1}) \cup (SUBSET {1, 2})) \X {0}), {<<{1}, 0>>}}"#,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {{1}}\nNext == {next}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ALL_BACKENDS {
            for mode in modes(dir.path(), name) {
                if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {backend} {mode:?}: {v}");
                assert_clean_refusal(code, &v, &at);
            }
        }
    }

    // neighboring supported cases with exact TLC counts
    for (name, next, want_distinct, want_generated) in [
        (
            "HeldPredUnionSecond",
            r#"x' \in UNION {{{1}}, {y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}}"#,
            4,
            21,
        ),
        (
            "PredOverCupDirect",
            r#"x' \in {y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}"#,
            4,
            25,
        ),
        (
            "HeldPredUniqueUnion",
            r#"x' \in UNION {{y \in ((SUBSET {1}) \cup (SUBSET {2})) : y # {}}, {{1}}}"#,
            2,
            7,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {{1}}\nNext == {next}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ALL_BACKENDS {
            for mode in modes(dir.path(), name) {
                if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {backend} {mode:?}: {v}");
                if matches!(backend, "jit" | "rustc") && code == Some(1) {
                    assert_clean_refusal(code, &v, &at);
                    continue;
                }
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (want_distinct, want_generated), "{at}");
            }
        }
    }
}

/// `SortSeq` comparator errors format invalid operands before throwing `EvalException`, so
/// `{1, TRUE}` exits 75 while printable `"a"` or `1` exits 255, and valid sorts match TLC
#[test]
fn sortseq_comparator_exit_codes_match_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, next, want_code) in [
        (
            "SortSeqIncompCmp",
            "x' = Len(SortSeq(<<1, {1, TRUE}>>, LAMBDA y, z : y < z))",
            75,
        ),
        (
            "SortSeqStrCmp",
            "x' = Len(SortSeq(<<1, \"a\">>, LAMBDA y, z : y < z))",
            255,
        ),
        (
            "SortSeqIncompRet",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : {1, TRUE}))",
            75,
        ),
        (
            "SortSeqIntRet",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : 1))",
            255,
        ),
        (
            "SortSeqOk",
            "x' = Head(SortSeq(<<3, 1, 2>>, LAMBDA y, z : y < z))",
            0,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == {next}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ALL_BACKENDS {
            for mode in modes(dir.path(), name) {
                if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {backend} {mode:?}: {v}");
                if matches!(backend, "jit" | "rustc") && code == Some(1) {
                    assert_clean_refusal(code, &v, &at);
                    continue;
                }
                assert_eq!(code, Some(want_code), "{at}");
                if want_code == 0 {
                    assert_eq!(v["result"], "ok", "{at}");
                    let (d, g, _) = counts(&v);
                    assert_eq!((d, g), (2, 3), "{at}");
                } else {
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
                }
            }
        }
    }
}

/// `IsFiniteSet` recursively matches TLC's `Value.isFinite()` on tuples, records, and
/// functions inside lazy sets, and `CHOOSE` invokes `Value.normalize()` before enumerating
#[test]
fn isfiniteset_and_choose_normalization_match_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, inv) in [
        ("FinSubTuple", "IsFiniteSet(SUBSET <<1, 2>>)"),
        ("FinSubRecord", "IsFiniteSet(SUBSET [a |-> 1])"),
        ("FinSubFcn", "IsFiniteSet(SUBSET [y \\in {1} |-> y])"),
        ("FinTupleCupNat", "~IsFiniteSet(<<1, 2>> \\cup Nat)"),
        ("FinNatCapTuple", "IsFiniteSet(Nat \\cap <<1, 2>>)"),
        ("FinUnionTuple", "IsFiniteSet(UNION {<<1, 2>>})"),
        (
            "ChooseCapOk",
            "(CHOOSE y \\in ((SUBSET {1}) \\cap (SUBSET {1, 2})) : y # {}) = {1}",
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets, Sequences", inv, 0);
    }

    for (name, inv) in [
        (
            "FinSubLambdaErr",
            "IsFiniteSet(SUBSET [y \\in SUBSET {1} |-> y])",
        ),
        ("FinTupleProdErr", "IsFiniteSet(<<1, 2>> \\X {})"),
        (
            "FinCupProdErr",
            r#"IsFiniteSet(((SUBSET {x, "a"}) \cup {{1}}) \X {})"#,
        ),
        (
            "ChooseCapNormErr",
            r#"(CHOOSE y \in ((SUBSET {}) \cap (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "ChooseDiffNormErr",
            r#"(CHOOSE y \in ((SUBSET {}) \ (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "ChooseProdNormErr",
            r#"(CHOOSE y \in ({} \X (SUBSET {x, "a"})) : TRUE) = {}"#,
        ),
        (
            "ChooseFunSetNormErr",
            r#"(CHOOSE y \in [{} -> (SUBSET {x, "a"})] : TRUE) = {}"#,
        ),
        (
            "ChooseRecSetNormErr",
            r#"(CHOOSE y \in [a : {}, b : (SUBSET {x, "a"})] : TRUE) = {}"#,
        ),
        (
            "ChoosePredNormErr",
            r#"(CHOOSE y \in {z \in ({} \X (SUBSET {x, "a"})) : TRUE} : TRUE) = {}"#,
        ),
        (
            "ChooseFunSetAfterCardErr",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "ChooseFunSetAfterRhsNeqErr",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN {} # S /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "RecLetSubErr",
            r#"LET f[y \in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(SUBSET f)"#,
        ),
        (
            "RecLetPlainErr",
            r#"LET f[y \in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(f)"#,
        ),
        (
            "RecLetCupNatErr",
            r#"LET f[y \in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN ~IsFiniteSet(f \cup Nat)"#,
        ),
        (
            "RecLetNatCapErr",
            r#"LET f[y \in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(Nat \cap f)"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Integers, FiniteSets, Sequences", inv, 75);
    }

    for (name, inv) in [
        (
            "ChooseCapAfterCardOk",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
        ),
        (
            "ChooseFunSetAfterLhsNeqOk",
            r#"LET S == [{} -> (SUBSET {x, "a"})] IN S # {} /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "ChoosePredCapAfterCardOk",
            r#"LET S == {z \in ((SUBSET {}) \cap (SUBSET {x, "a"})) : TRUE} IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
        ),
        (
            "ChoosePredFunSetAfterCardOk",
            r#"LET S == {z \in [{} -> (SUBSET {x, "a"})] : TRUE} IN Cardinality(S) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
        ),
        (
            "NonRecLetOk",
            r#"LET f[y \in 1..3] == y IN IsFiniteSet(f) /\ IsFiniteSet(SUBSET f)"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Integers, FiniteSets, Sequences", inv, 0);
    }
}

/// State-fingerprinted lazy sets are converted in place by TLC and walk in settled order,
/// while constant-level containers that are never fingerprinted still refuse cleanly
#[test]
fn state_stored_lazy_sets_and_constant_containers_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, body, want_distinct, want_generated) in [
        (
            "StateProductCup",
            "VARIABLES x, y\nInit == x = ([t : {\"b\"}] \\cup [t : {\"a\"}]) \\X {0} /\\ y = <<[t |-> \"a\"], 0>>\nNext == y' \\in x /\\ x' = x",
            2,
            5,
        ),
        (
            "StateRecFieldProduct",
            "VARIABLES x, y\nInit == x = [m |-> (([t : {\"b\"}] \\cup [t : {\"a\"}]) \\X {0})] /\\ y = <<[t |-> \"a\"], 0>>\nNext == y' \\in x.m /\\ x' = x",
            2,
            5,
        ),
        (
            "StateCapCup",
            "VARIABLES x, y\nInit == x = ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap (SUBSET {1, 2}) /\\ y = {}\nNext == y' \\in x /\\ x' = x",
            4,
            17,
        ),
    ] {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Integers\n{body}\n====\n");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ALL_BACKENDS {
            for mode in modes(dir.path(), name) {
                if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {backend} {mode:?}: {v}");
                if matches!(backend, "jit" | "rustc") && code == Some(1) {
                    assert_clean_refusal(code, &v, &at);
                    continue;
                }
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (want_distinct, want_generated), "{at}");
            }
        }
    }

    let name = "ConstContainerProductRefused";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nS == <<((SUBSET {{1}}) \\cup (SUBSET {{1, 2}})) \\X {{0}}>>\nInit == x = <<{{1}}, 0>>\nNext == x' \\in S[1]\n====\n"
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ALL_BACKENDS {
        for mode in modes(dir.path(), name) {
            if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}: {v}");
            assert_clean_refusal(code, &v, &at);
        }
    }
}

/// `compareTo` conversion caching, action/init `LET` non-sharing, constant factor sizing,
/// bare constant `Unreduced` conversion, and `TLCEval` of recursive functions match TLC
/// across `interp` and `auto-cold`
#[test]
fn compare_to_let_scoping_and_tlceval_recursive_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, inv, want_code) in [
        (
            "CmpCapSecondOk",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {{{}}, S} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            0,
        ),
        (
            "CmpCapTupleOk",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {<<{{}}>>, <<S>>} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            0,
        ),
        (
            "CmpCapFirstErr",
            r#"LET S == (SUBSET {}) \cap (SUBSET {x, "a"}) T == {S, {{}}} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = {}"#,
            75,
        ),
        (
            "CmpFunSetSecondOk",
            r#"LET S == [{} -> SUBSET {x, "a"}] T == {{<<>>}, S} IN Cardinality(T) = 1 /\ (CHOOSE y \in S : TRUE) = <<>>"#,
            0,
        ),
        (
            "TlcEvalRecOk",
            r#"LET f[y \in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1] IN IsFiniteSet(TLCEval(f)) /\ IsFiniteSet(SUBSET TLCEval(f))"#,
            0,
        ),
    ] {
        check_inv_across_backends(
            dir.path(),
            name,
            "Integers, FiniteSets, TLC",
            inv,
            want_code,
        );
    }

    // exact-count checks on `interp` and `auto-cold`
    for (name, body, want_distinct, want_generated) in [
        (
            "ConstProdSortConverted",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}>>\nInit == x = 0 /\\ y = 0\nNext == Cardinality({{}, S[1]}) = 2 /\\ x' = 1 /\\ y' \\in S[1]",
            5,
            21,
        ),
        (
            "ConstProdCheckCardConverted",
            "VARIABLES x, y\nS == <<((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}>>\nCheck(u) == Cardinality(u[1]) = 4\nInit == x = 0 /\\ y = 0\nNext == Check(S) /\\ x' = 1 /\\ y' \\in S[1]",
            5,
            21,
        ),
        (
            "BareConstFilterCard",
            "VARIABLES x, y\nS == {z \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}\nInit == x = 0 /\\ y = 0\nNext == Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
            5,
            21,
        ),
        (
            "ActionLetProdFresh",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == ((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0} IN Cardinality(S) > 0 /\\ x' = 1 /\\ y' \\in S",
            5,
            31,
        ),
    ] {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\n{body}\n====\n");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (want_distinct, want_generated), "{at}");
        }
    }

    // action/init LET tuple with unconverted lazy union refuses cleanly rather than giving 21 or 4
    for (name, body) in [
        (
            "ActionLetTupleRefused",
            "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == LET S == <<((SUBSET {1}) \\cup (SUBSET {1, 2}))>> IN Cardinality(S[1]) = 4 /\\ x' = 1 /\\ y' \\in S[1]",
        ),
        (
            "InitLetTupleRefused",
            "VARIABLE x\nInit == LET S == <<((SUBSET {1}) \\cup (SUBSET {1, 2}))>> IN Cardinality(S[1]) = 4 /\\ x \\in S[1]\nNext == x' = x",
        ),
    ] {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\n{body}\n====\n");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_clean_refusal(code, &v, &at);
        }
    }
}

/// Converted `FcnLambdaValue` (`EXCEPT` after fingerprinting / `=` / `\in`), `TLCEval` on
/// constant sets of lazy sets, and unprintable initial states holding unsortable lazy sets
/// match TLC's exit codes and counts on `interp` and `auto-cold`
#[test]
fn converted_lambda_tlceval_set_and_unprintable_initial_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let f_def = "f[y \\in 1..3] == IF y = 1 THEN 1 ELSE f[y - 1]";

    // Converted `FcnLambdaValue` delegates `EXCEPT` to `this.fcnRcd` (finite, exit 0)
    for (name, body, cfg_extra, want_distinct, want_generated) in [
        (
            "LambdaStateFpExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = f\nNext == IsFiniteSet([x EXCEPT ![1] = 5]) /\\ x' = x"
            ),
            "",
            1,
            2,
        ),
        (
            "LambdaStateFpNextInv",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = f\nNext == x' = [x EXCEPT ![1] = 5]\nInv == x[1] = 5 => IsFiniteSet(x)"
            ),
            "INVARIANT Inv\n",
            2,
            3,
        ),
        (
            "LambdaEqExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaMemberFunSetExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == f \\in [1..3 -> {{1}}] /\\ IsFiniteSet([f EXCEPT ![2] = 1])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaToStringSubsetExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString(SUBSET {{f}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaToStringProdExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString({{f}} \\X {{1}}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaToStringFunSetExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([{{1}} -> {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaToStringRecSetExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == ToString([a : {{f}}]) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
        (
            "LambdaPrintTSetExcept",
            format!(
                "VARIABLE x\n{f_def}\nInit == x = 0\nNext == x' = 0\nInv == PrintT({{f}}) /\\ IsFiniteSet([f EXCEPT ![1] = 5])"
            ),
            "INVARIANT Inv\n",
            1,
            2,
        ),
    ] {
        let tla =
            format!("---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets, TLC\n{body}\n====\n");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            &format!("INIT Init\nNEXT Next\n{cfg_extra}CHECK_DEADLOCK FALSE\n"),
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (want_distinct, want_generated), "{at}");
        }
    }

    // Unconverted `EXCEPT`, direct `IsFiniteSet(f)` after `=`, `<<1,1,1>> = f`, `Print`/`PrintT`
    // on a `deepCopy()`'d function, and `ToString` on an empty lazy set still exit 75
    let unbuilt_def = "f == [i \\in SUBSET {1} |-> 1]";
    for (name, def, inv) in [
        (
            "LambdaUnconvExceptErr",
            f_def,
            "IsFiniteSet([f EXCEPT ![1] = 5])",
        ),
        ("LambdaConvDirectErr", f_def, "f = f /\\ IsFiniteSet(f)"),
        (
            "LambdaTupleEqNoConvErr",
            f_def,
            "<<1, 1, 1>> = f /\\ IsFiniteSet([f EXCEPT ![1] = 5])",
        ),
        (
            "UnbuiltPrintTNoConvErr",
            unbuilt_def,
            "PrintT(f) /\\ IsFiniteSet([f EXCEPT ![{}] = 2])",
        ),
        (
            "UnbuiltPrintNoConvErr",
            unbuilt_def,
            "Print(f, TRUE) /\\ IsFiniteSet([f EXCEPT ![{}] = 2])",
        ),
        (
            "LambdaToStringEmptyProdErr",
            f_def,
            "ToString({} \\X {f}) # \"\" /\\ IsFiniteSet([f EXCEPT ![1] = 5])",
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\n{def}\nInit == x = 0\nNext == x' = 0\nInv == {inv}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(75), "{at}");
        }
    }

    // `TLCEval` on a constant set of lazy sets never re-sorts an already-normalized `SetEnumValue`:
    // unconverted element first refuses cleanly (never wrong 31/6), reversed order matches TLC 31/6
    for (tag, expr) in [
        ("Cup", "((SUBSET {1}) \\cup (SUBSET {1, 2}))"),
        (
            "Cap",
            "((SUBSET {1}) \\cup (SUBSET {1, 2})) \\cap SUBSET {1, 2}",
        ),
        (
            "Filter",
            "{s \\in ((SUBSET {1}) \\cup (SUBSET {1, 2})) : TRUE}",
        ),
        ("Product", "((SUBSET {1}) \\cup (SUBSET {1, 2})) \\X {0}"),
    ] {
        let name = format!("TlcEvalSet{tag}Refused");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nT == {{{expr}, {{{{9}}}}}}\nInit == x = 0 /\\ y = 0\nNext == TLCEval(T) # {{{{7}}}} /\\ x' = 1 /\\ \\E q \\in T : y' \\in q\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            &name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_clean_refusal(code, &v, &at);
        }

        let rev_name = format!("TlcEvalSet{tag}RevOk");
        let rev_tla = format!(
            "---- MODULE {rev_name} ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nT == {{{{{{9}}}}, {expr}}}\nInit == x = 0 /\\ y = 0\nNext == TLCEval(T) # {{{{7}}}} /\\ x' = 1 /\\ \\E q \\in T : y' \\in q\n====\n"
        );
        let (rev_tla, rev_cfg) = write_spec(
            dir.path(),
            &rev_name,
            &rev_tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&rev_tla, &rev_cfg, backend, &[]);
            let at = format!("{rev_name} {backend}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (6, 31), "{at}");
        }
    }

    // Initial states holding unsortable lazy sets exit 255 (TLC `errState.toString()` throws),
    // while `Next`-state equivalents exit 75
    for (tag, expr) in [
        ("FunSet", "[(SUBSET {3, \"a\"}) -> {0}]"),
        ("Cap", "(SUBSET {3, \"a\"}) \\cap (SUBSET {1})"),
        ("Cup", "(SUBSET {3, \"a\"}) \\cup (SUBSET {1})"),
        ("Diff", "(SUBSET {3, \"a\"}) \\ (SUBSET {1})"),
        ("Union", "UNION {SUBSET {3, \"a\"}}"),
        ("Product", "(SUBSET {3, \"a\"}) \\X {0}"),
        ("RecSet", "[a : SUBSET {3, \"a\"}]"),
        ("Subset", "SUBSET {3, \"a\"}"),
        ("Seq", "Seq({3, \"a\"})"),
        ("Filter", "{y \\in SUBSET {3, \"a\"} : TRUE}"),
    ] {
        let init_name = format!("InitUnsortable{tag}");
        let init_tla = format!(
            "---- MODULE {init_name} ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = {expr}\nNext == x' = x\n====\n"
        );
        let (init_tla, init_cfg) = write_spec(
            dir.path(),
            &init_name,
            &init_tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&init_tla, &init_cfg, backend, &[]);
            let at = format!("{init_name} {backend}: {v}");
            assert_eq!(code, Some(255), "{at}");
        }

        let next_name = format!("NextUnsortable{tag}");
        let next_tla = format!(
            "---- MODULE {next_name} ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = {expr}\n====\n"
        );
        let (next_tla, next_cfg) = write_spec(
            dir.path(),
            &next_name,
            &next_tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&next_tla, &next_cfg, backend, &[]);
            let at = format!("{next_name} {backend}: {v}");
            assert_eq!(code, Some(75), "{at}");
        }
    }
}
