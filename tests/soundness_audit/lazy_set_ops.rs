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

/// `SetOfTuplesValue$Enumerator`, `SetOfRcdsValue$Enumerator`, and `SetOfFcnsValue$Enumerator`
/// read ahead inside `nextElement()` before returning their first element, so lazy-filter
/// faults on element 2 (or element 3 when nested) raise TLC's exit 75 instead of passing, and
/// field-order-dependent multi-field record sets refuse cleanly
#[test]
fn product_recset_and_funset_readahead_matches_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    let run = |name: &str, expr: &str, want_code: i32| {
        let tla = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             F == {{s \\in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
             F2 == {{s \\in SUBSET {{0, 1}} : IF s = {{}} \\/ s = {{0}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
             Next == x' \\in ({expr})\n\
             ====\n"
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
                if want_code == 1 || (matches!(backend, "jit" | "rustc") && code == Some(1)) {
                    assert_clean_refusal(code, &v, &at);
                    continue;
                }
                assert_eq!(code, Some(want_code), "{at}");
                if want_code == 0 {
                    assert_eq!(v["result"], "ok", "{at}");
                    let (d, g, _) = counts(&v);
                    assert_eq!((d, g), (1, 1), "{at}");
                } else {
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
                }
            }
        }
    };

    for (name, expr) in [
        ("ProdRightF", r#"(({0} \X F) \cup (SUBSET {1})) \X {}"#),
        ("ProdLeftF", r#"((F \X {0}) \cup (SUBSET {1})) \X {}"#),
        ("RecSingleF", r#"(([a : F]) \cup (SUBSET {1})) \X {}"#),
        (
            "RecTwoCarryF",
            r#"(([a : F, b : {0}]) \cup (SUBSET {1})) \X {}"#,
        ),
        ("FunSingleF", r#"(([{0} -> F]) \cup (SUBSET {1})) \X {}"#),
        ("FunTwoF", r#"(([{0, 1} -> F]) \cup (SUBSET {1})) \X {}"#),
        (
            "NestedProdF2",
            r#"(({0} \X ({1} \X F2)) \cup (SUBSET {1})) \X {}"#,
        ),
        (
            "NestedFunF2",
            r#"(([{0} -> ({1} \X F2)]) \cup (SUBSET {1})) \X {}"#,
        ),
    ] {
        run(name, expr, 75);
    }

    for (name, expr) in [
        (
            "ProdLeftFTwoRight",
            r#"((F \X {0, 1}) \cup (SUBSET {1})) \X {}"#,
        ),
        ("FunEmptyDomF", r#"(([{} -> F]) \cup (SUBSET {1})) \X {}"#),
        ("ProdRightF2", r#"(({0} \X F2) \cup (SUBSET {1})) \X {}"#),
    ] {
        run(name, expr, 0);
    }

    run(
        "RecOrderDepF",
        r#"(([a : F, b : {0, 1}]) \cup (SUBSET {1})) \X {}"#,
        1,
    );
}

/// Caching a `UnionValue` or `SetCupValue` via `Cardinality` drops repeated entries during
/// enumeration and triggers odometer carry into a faulting lazy filter; untracked lazy sets
/// with repeats refuse cleanly across all backends
#[test]
fn cached_union_and_cup_listings_match_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    let run = |name: &str, defs: &str, want_code: i32| {
        let tla = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Integers, FiniteSets\n\
             VARIABLE x\n\
             Init == x = 0\n\
             F == {{s \\in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \\div 0 = 0}}\n\
             {defs}\n\
             ====\n"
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
                    assert_eq!(v["error"]["kind"], "generation", "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    continue;
                }
                if want_code == 1 {
                    assert_clean_refusal(code, &v, &at);
                    continue;
                }
                assert_eq!(code, Some(want_code), "{at}");
                assert_eq!(counts(&v), (1, 1, 1), "{at}");
                if want_code == 0 {
                    assert_eq!(v["result"], "ok", "{at}");
                } else {
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
                }
            }
        }
    };

    for (name, operand, cache, code) in [
        ("ProbeUnion", "UNION SUBSET {x, x + 1}", "", 0),
        ("ProbeCup", r"(SUBSET {x}) \cup (SUBSET {x})", "", 0),
        (
            "ProbeThenCache",
            "UNION SUBSET {x, x + 1}",
            r"/\ Cardinality(U) = 2",
            75,
        ),
    ] {
        run(
            name,
            &format!(
                r#"Check(U) ==
                    /\ IsFiniteSet(
                         (({{0}} \X ({{0}} \X ((SUBSET {{}}) \cup (UNION SUBSET {{U}}))))
                          \cup (SUBSET {{1}})) \X {{}})
                    {cache}
                    /\ x' \in ((({{2}} \X (F \X U)) \cup (SUBSET {{1}})) \X {{}})
                   Next == Check({operand})"#
            ),
            code,
        );
    }

    run(
        "CachedUnionCarry",
        r#"Check(U) == /\ Cardinality(U) = 2
                       /\ x' \in ((({2} \X (F \X U)) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
        75,
    );
    run(
        "UncachedUnionNoCarry",
        r#"Check(U) == x' \in ((({2} \X (F \X U)) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
        0,
    );
    run(
        "HeldCachedUnionCarry",
        r#"Check(U) == /\ Cardinality(U) = 2
                       /\ x' \in ((({2} \X (F \X (<<U>>[1]))) \cup (SUBSET {1})) \X {})
           Next == Check(UNION SUBSET {x, x + 1})"#,
        75,
    );
    run(
        "CachedCupCarry",
        r#"Check(U) == /\ Cardinality(U) = 1
                       /\ x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check((SUBSET {}) \cup (SUBSET {}))"#,
        75,
    );
    run(
        "UncachedCupNoCarry",
        r#"Check(U) == x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check((SUBSET {}) \cup (SUBSET {}))"#,
        0,
    );
    run(
        "CachedCapCarryRefused",
        r#"Check(U) == /\ Cardinality(U) = 1
                       /\ x' \in (((F \X U) \cup (SUBSET {1})) \X {})
           Next == Check(((SUBSET {}) \cup (SUBSET {})) \cap (SUBSET {}))"#,
        1,
    );
}
