//! Soundness regressions for lazy set emptiness (`SetCupValue`/`SetCapValue`/`SetDiffValue`/
//! `UnionValue`) across the interpreter, cold automatic selection, JIT and rustc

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
                let result = if want_code == 12 {
                    "violation"
                } else {
                    "error"
                };
                assert_eq!(v["result"], result, "{at}");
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

/// TLC keeps a set of functions, records, tuples or subsets as written. One it never lists is no
/// error, whatever the sets it is made of, so no compiled search may report one
#[test]
fn a_described_set_tlc_never_lists_is_no_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (kind, set) in [
        ("Power", r#"SUBSET {x, "a"}"#),
        ("Powers", r#"SUBSET SUBSET {x, "a"}"#),
        ("Values", r#"[{1} -> {x, "a"}]"#),
        ("Keys", r#"[{x, "a"} -> {1}]"#),
        ("Fields", r#"[a : {x, "a"}]"#),
        ("Pairs", r#"{x, "a"} \X {1}"#),
    ] {
        for (place, inv) in [
            ("Beside", format!("<<({set}), 2>>[2] = 2")),
            ("Field", format!("[a |-> ({set}), b |-> x].b = x")),
            (
                "Chosen",
                format!("Len(<<IF x = 0 THEN ({set}) ELSE {{}}>>) = 1"),
            ),
            ("Alone", format!("Cardinality({{({set})}}) = 1")),
            ("Domain", format!("Len(<<[q \\in ({set}) |-> 1]>>) = 1")),
        ] {
            let name = format!("{kind}{place}");
            let ext = "Naturals, FiniteSets, Sequences";
            check_inv_across_backends(dir.path(), &name, ext, &inv, 0);
        }
        // listed, it is
        let name = format!("{kind}Listed");
        let inv = format!("({set}) # {{}}");
        check_inv_across_backends(dir.path(), &name, "Naturals, FiniteSets", &inv, 75);
    }
    for (name, op, inv_code) in [("CapKept", r"\cap", 0), ("DiffKept", r"\", 12)] {
        let inv = format!(r#"((SUBSET {{}}) {op} (SUBSET {{x, "a"}})) # {{}}"#);
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets", &inv, inv_code);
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
