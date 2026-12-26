//! Soundness regressions for lazy set emptiness (`SetCupValue`/`SetCapValue`/`SetDiffValue`/
//! `UnionValue`) and `SortSeq`/integer-comparison exception classes, verified directly against
//! `tla2tools.jar` across `interp`, `auto-cold`, `jit` (exact, `--compact`, `--spill`), and
//! `rustc`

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

/// `SortSeq` comparator and integer comparison errors format invalid operands before throwing
/// `EvalException`, so `{1, TRUE}` exits 75 while printable `"a"` or `1` exits 255, and valid
/// sorts match TLC
#[test]
fn sortseq_comparator_exit_codes_match_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, next, want_code) in [
        (
            "SortSeqDuplicateRet",
            "x' = Len(SortSeq(<<1, 2>>, LAMBDA y, z : {x, x}))",
            255,
        ),
        ("ModIntDuplicate", "x' = IF 1 < {x, x} THEN 1 ELSE 0", 255),
        ("ModIntMixed", r#"x' = IF 1 < {1, "a"} THEN 1 ELSE 0"#, 75),
        (
            "ModIntNested",
            r#"x' = IF 1 < {{1, "a"}} THEN 1 ELSE 0"#,
            75,
        ),
        (
            "ModIntInfinite",
            "x' = IF 1 < {Nat, Int} THEN 1 ELSE 0",
            255,
        ),
        (
            "ModIntUserSets",
            "x' = IF 1 < {Nat, STRING} THEN 1 ELSE 0",
            75,
        ),
        (
            "ModIntNestedUserSets",
            "x' = IF 1 < {{Nat, STRING}} THEN 1 ELSE 0",
            75,
        ),
        (
            "ModIntTupleUserSets",
            "x' = IF 1 < <<{Nat, STRING}>> THEN 1 ELSE 0",
            75,
        ),
        (
            "ModIntFilteredUserSets",
            r"x' = IF 1 < {y \in {Nat, STRING} : TRUE} THEN 1 ELSE 0",
            75,
        ),
        (
            "ModIntEagerFilter",
            r"x' = IF 1 < {y \in {0} : 1 \div y = 0} THEN 1 ELSE 0",
            255,
        ),
        (
            "ModIntFailedFilter",
            r#"x' = IF 1 < {y \in SUBSET {x} : 1 = "a"} THEN 1 ELSE 0"#,
            255,
        ),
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
        ("ModIntLtIncomp", "x' = IF 1 < {1, TRUE} THEN 1 ELSE 0", 75),
        ("ModIntLtStr", "x' = IF 1 < \"a\" THEN 1 ELSE 0", 255),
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

/// A lazy read-ahead can either fault or succeed in TLC. Neither outcome is safe to
/// assume when the walk depends on whether an earlier operation listed a component
#[test]
fn uncertain_enumerator_read_ahead_stops_without_an_answer() {
    let dir = tempfile::tempdir().expect("temp dir");
    let check_stop = |name: &str, defs: &str| {
        let tla = format!(
            r#"---- MODULE {name} ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
F == {{s \in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \div 0 = 0}}
{defs}
====
"#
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
                assert!(
                    v["stopped_bfs"].is_null() && v["compiled_bfs"].is_null(),
                    "{at}"
                );
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                if matches!(backend, "interp" | AUTO_COLD) {
                    assert_eq!(v["error"]["reason"], "unsettled", "{at}");
                }
            }
        }
    };
    for (name, set) in [
        ("ProductFilter", r"{0} \X F"),
        ("RecordFilter", "[a : F]"),
        ("FunctionFilter", "[{0} -> F]"),
    ] {
        check_stop(
            name,
            &format!(r"Next == x' \in ((({set}) \cup (SUBSET {{1}})) \X {{}})"),
        );
    }
    for (name, guard) in [
        ("SizedUnion", "Cardinality(U) = 2"),
        (
            "ComparedUnion",
            r"({{x, x + 1}} \X {x}) \subseteq {<<U, x>>}",
        ),
        (
            "NestedUnion",
            r"IsFiniteSet((({0} \X ({0} \X ((SUBSET {}) \cup (UNION SUBSET {U})))) \cup (SUBSET {1})) \X {})",
        ),
    ] {
        check_stop(
            name,
            &format!(
                r#"Check(U) == /\ {guard}
               /\ x' \in ((({{2}} \X (F \X U)) \cup (SUBSET {{1}})) \X {{}})
Next == Check(UNION SUBSET {{x, x + 1}})"#
            ),
        );
    }
}
