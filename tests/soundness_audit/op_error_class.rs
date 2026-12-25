//! Operator-owned TLC error-class parity: core set operations (`SUBSET`, `\cup`, `\cap`, `\`,
//! `UNION`) and tuple destructuring raise TLC's core runtime exception (exit 75 in `Next`),
//! while standard-module operators (`FiniteSets!Cardinality`, `Sequences!Len`, `SubSeq`, `Head`)
//! raise TLC's `EvalException` (exit 255 in `Next`), verified across JIT, rustc, `--compact`,
//! `--spill`, `auto` cold, and the interpreter.

use serde_json::Value;

use crate::gen_error_class::check_every_mode;
use crate::support::stopped_counts;

const CFG: &str = "INIT Init\nNEXT Next\n";

fn trace_xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .expect("error trace")
        .iter()
        .map(|state| {
            state["vars"]["x"]
                .as_i64()
                .expect("integer x in error trace")
        })
        .collect()
}

fn check_next_error_cases(cases: &[(&str, &str, i32)]) {
    let dir = tempfile::tempdir().expect("temp dir");
    for &(name, expr, want_exit) in cases {
        let tla = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Integers, FiniteSets, Sequences\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({expr}) /\\ x' = 2)\n\
             ====\n"
        );
        check_every_mode(dir.path(), name, &tla, CFG, |at, code, v| {
            assert_eq!(code, Some(want_exit), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(stopped_counts(v), (2, 2, 2), "{at}: {v}");
            assert_eq!(trace_xs(v), [0, 1], "{at}: {v}");
        });
    }
}

/// Core set operators (`SUBSET`, `\cup`, `\cap`, `\`, `UNION`) on non-sets and tuple-binder
/// destructuring of non-tuples (including strings) exit 75 (`next_evaluation`, core error)
/// across every backend and storage mode, never 255 (`ModuleError`)
#[test]
fn core_set_and_tuple_ops_exit_75_not_module_255() {
    check_next_error_cases(&[
        (
            "SubsetNonSet",
            "Cardinality(SUBSET (IF x = 0 THEN {} ELSE 1)) = 1",
            75,
        ),
        (
            "CupNonSet",
            "Cardinality({0} \\cup (IF x = 0 THEN {1} ELSE 2)) = 2",
            75,
        ),
        (
            "CapNonSet",
            "Cardinality({0} \\cap (IF x = 0 THEN {0} ELSE 2)) = 1",
            75,
        ),
        (
            "DiffNonSet",
            "Cardinality({0} \\ (IF x = 0 THEN {} ELSE 2)) = 1",
            75,
        ),
        (
            "BigUnionNonSet",
            "Cardinality(UNION (IF x = 0 THEN {{0}} ELSE 1)) = 1",
            75,
        ),
        (
            "TupleDestructStr",
            "\\E <<a, b>> \\in (IF x = 0 THEN {<<1, 2>>} ELSE {\"ab\"}) : a = 1",
            75,
        ),
    ]);
}

/// Standard-module operators (`Cardinality`, `Len`, `SubSeq`, `Head`) keep TLC's module
/// `EvalException` (exit 255 in `Next`) across every backend and storage mode
#[test]
fn module_ops_keep_exit_255() {
    check_next_error_cases(&[
        (
            "CardNonSet",
            "Cardinality(IF x = 0 THEN {} ELSE 1) = 0",
            255,
        ),
        ("LenNonSeq", "Len(IF x = 0 THEN <<>> ELSE 1) = 0", 255),
        (
            "SubSeqOob",
            "SubSeq(<<1>>, 1, IF x = 0 THEN 1 ELSE 5) = <<1>>",
            255,
        ),
        ("HeadEmpty", "Head(IF x = 0 THEN <<1>> ELSE <<>>) = 1", 255),
    ]);
}
