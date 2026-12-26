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
            "HeldPredUnionSecond",
            r#"x' \in UNION {{{1}}, {y \in ((SUBSET {1}) \cup (SUBSET {1, 2})) : TRUE}}"#,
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
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets, Sequences", inv, 75);
    }
}
