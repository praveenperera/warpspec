//! Operator-owned TLC error-class parity: core set operations (`SUBSET`, `\cup`, `\cap`, `\`,
//! `UNION`) and tuple destructuring raise TLC's core runtime exception (exit 75 in `Next`),
//! empty-set short-circuits on `\cup`, `\cap`, and `\` follow TLC's `SetEnumValue` rules without
//! eagerly faulting on the other operand, and standard-module operators (`FiniteSets!Cardinality`,
//! `Sequences!Len`, `SubSeq`, `Head`) raise TLC's `EvalException` (exit 255 in `Next`), verified
//! across JIT, rustc, `--compact`, `--spill`, `auto` cold, and the interpreter.

use serde_json::Value;

use crate::gen_error_class::{check_every_mode, forced_run};
use crate::harness::counts;
use crate::support::{Ends, every_run_ends, stopped_counts};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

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

fn spec(name: &str, expr: &str) -> String {
    format!(
        "---- MODULE {name} ----\n\
         EXTENDS Integers, FiniteSets, Sequences\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({expr}) /\\ x' = 2)\n\
         ====\n"
    )
}

fn check_next_error_cases(cases: &[(&str, &str, i32)]) {
    let dir = tempfile::tempdir().expect("temp dir");
    for &(name, expr, want_exit) in cases {
        let tla = spec(name, expr);
        check_every_mode(dir.path(), name, &tla, CFG, |at, code, v| {
            assert_eq!(code, Some(want_exit), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(stopped_counts(v), (2, 2, 2), "{at}: {v}");
            assert_eq!(trace_xs(v), [0, 1], "{at}: {v}");
        });
    }
}

fn check_pass_cases(cases: &[(&str, &str)]) {
    let dir = tempfile::tempdir().expect("temp dir");
    for &(name, expr) in cases {
        let tla = spec(name, expr);
        check_every_mode(dir.path(), name, &tla, CFG, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (3, 3, 3), "{at}: {v}");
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

/// Empty-set short-circuits on `\cup`, `\cap`, and `\` match TLC (`SetEnumValue`):
/// - `S \cup {}` and `{} \cup S` (including `1..0` and runtime-empty sets) return `S` untouched,
///   so `= 3` passes and outer `Cardinality`/`Len` raises exit 255 (`ModuleError`), not exit 75
/// - `S \cap {}`, `{} \cap S`, and `{} \ S` return `{}` without checking `S`
/// - `S \ {}` on a non-set still raises core `EvalError` (exit 75 in TLC), verified directly on
///   compiled raw/opt LIR + Cranelift in `pipeline_parity::diff_right_empty_non_set_raises_core_eval_error`
#[test]
fn empty_set_short_circuits_match_tlc() {
    check_pass_cases(&[
        (
            "CupRightEmptyVal",
            "((IF x = 0 THEN {1} ELSE 3) \\cup {}) = 3",
        ),
        (
            "CupLeftEmptyVal",
            "({} \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "CupDynRightEmptyVal",
            "((IF x = 0 THEN {1} ELSE 3) \\cup (IF x = 0 THEN {2} ELSE {})) = 3",
        ),
        (
            "CupDynLeftEmptyVal",
            "((IF x = 0 THEN {2} ELSE {}) \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "CapRightEmptyVal",
            "((IF x = 0 THEN {1} ELSE 3) \\cap {}) = {}",
        ),
        (
            "CapLeftEmptyVal",
            "({} \\cap (IF x = 0 THEN {1} ELSE 3)) = {}",
        ),
        (
            "CapDynRightEmptyVal",
            "((IF x = 0 THEN {1} ELSE 3) \\cap (IF x = 0 THEN {1} ELSE {})) = {}",
        ),
        (
            "DiffLeftEmptyVal",
            "({} \\ (IF x = 0 THEN {1} ELSE 3)) = {}",
        ),
        (
            "DiffDynLeftEmptyVal",
            "((IF x = 0 THEN {1} ELSE {}) \\ (IF x = 0 THEN {2} ELSE 3)) = {}",
        ),
        (
            "CapRangeRightEmptyVal",
            "((IF x = 0 THEN {1} ELSE 3) \\cap (1..0)) = {}",
        ),
        (
            "DiffRangeLeftEmptyVal",
            "((1..0) \\ (IF x = 0 THEN {1} ELSE 3)) = {}",
        ),
    ]);

    check_next_error_cases(&[
        (
            "CupRightEmptyCard",
            "Cardinality((IF x = 0 THEN {1} ELSE 3) \\cup {}) = 0",
            255,
        ),
        (
            "CupLeftEmptyCard",
            "Cardinality({} \\cup (IF x = 0 THEN {1} ELSE 3)) = 0",
            255,
        ),
        (
            "CupRangeEmptyCard",
            "Cardinality((IF x = 0 THEN {1} ELSE 3) \\cup (1..0)) = 0",
            255,
        ),
        (
            "CupRangeLeftEmptyCard",
            "Cardinality((1..0) \\cup (IF x = 0 THEN {1} ELSE 3)) = 0",
            255,
        ),
        (
            "CupRightEmptyLen",
            "Len((IF x = 0 THEN {1} ELSE 3) \\cup {}) = 0",
            255,
        ),
        (
            "CupDynRightEmptyCard",
            "Cardinality((IF x = 0 THEN {1} ELSE 3) \\cup (IF x = 0 THEN {2} ELSE {})) = 0",
            255,
        ),
        (
            "CupDynLeftEmptyCard",
            "Cardinality((IF x = 0 THEN {2} ELSE {}) \\cup (IF x = 0 THEN {1} ELSE 3)) = 0",
            255,
        ),
    ]);
}

fn assert_clean_forced_stop(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    let kind = v["error"]["kind"].as_str().unwrap_or_default();
    let reason = v["error"]["reason"].as_str().unwrap_or_default();
    assert!(
        matches!(kind, "generation" | "runner") && matches!(reason, "unsupported" | "unsettled"),
        "expected clean stop (generation|runner with unsupported|unsettled), not {kind}/{reason} ({at}): {v}"
    );
    for part in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
        assert!(v[part].is_null(), "{at}: {part}: {v}");
    }
}

/// Lazy empty sets (`[{1} -> {}]`, `{} \X {1}`, `[a : {}]`, `(SUBSET {1}) \ (SUBSET {1})`,
/// `[{1} -> E]`, `[1..2 -> S]`) are NOT `Reducible` in TLC, so `\cup` never takes the reducible
/// empty-set shortcut on them:
/// - `auto` and `interp` match TLC's exact exit 75 (Next) / exit 76 (Invariant) and counts
/// - compiled-only backends (`jit`, `rustc`, `--compact`, `--spill`) stop cleanly (exit 1,
///   `"stopped"`, `generation`/`unsupported` or `runner`/`unsettled`) rather than falsely passing
///   with exit 0 or failing witness replay (`runner`/`fault`)
#[test]
fn lazy_empty_sets_never_take_reducible_shortcut() {
    let dir = tempfile::tempdir().expect("temp dir");
    let next_cases = [
        ("FuncSetCup3", "([{1} -> {}] \\cup 3) = 3"),
        ("ThreeCupFuncSet", "(3 \\cup [{1} -> {}]) = 3"),
        (
            "FuncSetCupD",
            "([{1} -> {}] \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "ProdCupD",
            "(({} \\X {1}) \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "RecSetCupD",
            "([a : {}] \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "SubDiffCupD",
            "(((SUBSET {1}) \\ (SUBSET {1})) \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "DynFuncSetCupD",
            "([{1} -> (IF x = 0 THEN {1} ELSE {})] \\cup (IF x = 0 THEN {1} ELSE 3)) = 3",
        ),
        (
            "CardFuncSetCupD",
            "Cardinality([{1} -> {}] \\cup (IF x = 0 THEN {1} ELSE 3)) = 0",
        ),
    ];
    for (name, expr) in next_cases {
        let tla = spec(name, expr);
        check_every_mode(dir.path(), name, &tla, CFG, |at, code, v| {
            if forced_run(at) {
                assert_clean_forced_stop(at, code, v);
            } else {
                assert_eq!(code, Some(75), "{at}: {v}");
                assert_eq!(v["result"], "error", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
                assert_eq!(stopped_counts(v), (2, 2, 2), "{at}: {v}");
                assert_eq!(trace_xs(v), [0, 1], "{at}: {v}");
            }
        });
    }

    // Invariant: `x < 2 \/ ([1..2 -> S] \cup x) = x` with `S == {}` -> TLC exit 76
    let inv_tla = "---- MODULE InvLazyCupX ----\n\
                   EXTENDS Integers\n\
                   VARIABLE x\n\
                   S == {}\n\
                   Init == x = 0\n\
                   Next == x < 2 /\\ x' = x + 1\n\
                   Inv == x < 2 \\/ ([1..2 -> S] \\cup x) = x\n\
                   ====\n";
    let inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_every_mode(
        dir.path(),
        "InvLazyCupX",
        inv_tla,
        inv_cfg,
        |at, code, v| {
            if forced_run(at) {
                assert_clean_forced_stop(at, code, v);
            } else {
                assert_eq!(code, Some(76), "{at}: {v}");
                assert_eq!(v["result"], "error", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
                assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
                assert_eq!(stopped_counts(v), (3, 3, 3), "{at}: {v}");
                assert_eq!(trace_xs(v), [0, 1, 2], "{at}: {v}");
            }
        },
    );
}

/// Conditional expressions pairing `{}` with a lazy set of matching element kind (`[D -> R]`,
/// `[a : S]`, `S \X T`, `SUBSET S`) keep compiling and match TLC's exit 0 and counts across
/// every backend and storage mode
#[test]
fn conditional_lazy_sets_with_matching_member_kind_compile() {
    check_pass_cases(&[
        (
            "FuncCapIfLazy",
            "({[n \\in {1, 2} |-> 1]} \\cap (IF x = 0 THEN {} ELSE [{1, 2} -> {1}])) = {[n \\in {1, 2} |-> 1]}",
        ),
        (
            "RecDiffIfLazy",
            "({[a |-> 1]} \\ (IF x = 0 THEN {} ELSE [a : {1}])) = {}",
        ),
        (
            "TupleDiffIfLazy",
            "({<<1, 2>>} \\ (IF x = 0 THEN {} ELSE {1, 2} \\X {1, 2})) = {}",
        ),
        (
            "SubDiffIfLazy",
            "({{1}} \\ (IF x = 0 THEN {} ELSE SUBSET {1})) = {}",
        ),
    ]);
}

/// A membership test, `\cap` or `\` on an `IF` whose branches TLC holds differently works on
/// the branch the state chooses, in that branch's form: a non-set tested against a powerset
/// errs only where the powerset is chosen, and an operand that `\` never reaches raises nothing
#[test]
fn a_conditional_set_keeps_the_form_of_its_chosen_branch() {
    check_pass_cases(&[
        (
            "InChosenPowerset",
            "{1} \\in (IF x = 0 THEN {} ELSE SUBSET {1})",
        ),
        (
            "NotInChosenEmpty",
            "1 \\notin (IF x = 1 THEN {} ELSE SUBSET {1})",
        ),
        (
            "DiffChosenEmpty",
            "({1, 2} \\ (IF x = 0 THEN SUBSET {1} ELSE {})) = {1, 2}",
        ),
    ]);
    check_next_error_cases(&[
        (
            "NotInChosenPowerset",
            "1 \\notin (IF x = 0 THEN {} ELSE SUBSET {1})",
            75,
        ),
        (
            "DiffChosenPowerset",
            "({1, 2} \\ (IF x = 1 THEN SUBSET {1} ELSE {})) # {}",
            75,
        ),
        (
            "DiffChosenNonSet",
            "({1, 2} \\ (IF x = 0 THEN SUBSET {1} ELSE 3)) = {1, 2}",
            75,
        ),
    ]);
}

/// A reducible-empty `\cap` or `\` against an unlisted/lazy set (`{} \cap B`, `B \cap {}`,
/// `(1..0) \cap B`, `{} \ B`, `Blocked \cap Quorums(k)`) short-circuits to TLC's empty
/// `SetEnumValue`, which is listed and has zero members: membership tests (`\in` / `\notin`)
/// keep compiling and match TLC's exit 0 and counts on `jit`, `rustc`, `--compact`, `--spill`,
/// `auto` cold, and `interp`
#[test]
fn proven_empty_cap_and_diff_membership_compiles() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "CapFilterSub",
            "{q \\in SUBSET {1, 2} : q \\in ({} \\cap {y \\in SUBSET {1, 2} : x \\in y})} = {}",
        ),
        (
            "DiffFilterSub",
            "{x} \\notin ({} \\ {y \\in SUBSET {1, 2} : x \\in y})",
        ),
        (
            "RangeCapFilterSub",
            "{x} \\notin ((1..0) \\cap {y \\in SUBSET {1, 2} : x \\in y})",
        ),
        ("RecCapLazy", "[a |-> x] \\notin ({} \\cap [a : {x}])"),
        (
            "RevCapFilterSub",
            "{x} \\notin ({y \\in SUBSET {1, 2} : x \\in y} \\cap {})",
        ),
        (
            "LetCapFilterSub",
            "LET s == {} \\cap {y \\in SUBSET {1, 2} : x \\in y} IN {x} \\notin s",
        ),
    ];
    for (name, expr) in cases {
        let tla = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Integers, FiniteSets\n\
             VARIABLE x\n\
             Init == x = 1\n\
             Next == (x = 1 /\\ ({expr}) /\\ x' = 2)\n\
             ====\n"
        );
        check_every_mode(dir.path(), name, &tla, CFG, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (2, 2, 2), "{at}: {v}");
        });
    }

    let blocked_tla = "---- MODULE BlockedQuorums ----\n\
                       EXTENDS Integers, FiniteSets\n\
                       CONSTANT Blocked\n\
                       Proc == {1, 2, 3}\n\
                       Quorums(k) == {q \\in SUBSET Proc : Cardinality(q) > k}\n\
                       VARIABLE n\n\
                       Init == n = 0\n\
                       Next == n < 2 /\\ n' = n + 1\n\
                       Inv == {1, 2} \\notin (Blocked \\cap Quorums(n % 3))\n\
                       ====\n";
    let blocked_cfg =
        "CONSTANT Blocked = {}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_every_mode(
        dir.path(),
        "BlockedQuorums",
        blocked_tla,
        blocked_cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (3, 3, 3), "{at}: {v}");
        },
    );
}

/// `SelectSeq` converts its argument to a tuple before it looks at its length, so the empty
/// string is no empty sequence, whether the argument is known before the search or not
#[test]
fn select_seq_takes_an_empty_sequence_and_no_empty_string() {
    let fails = |distinct, generated| Ends::Fails {
        code: 255,
        kind: "next_evaluation",
        counts: (distinct, generated, 1),
    };
    for (what, init, next, want, refused) in [
        (
            "a literal string",
            "x = 0",
            r#"Len(SelectSeq("", LAMBDA v: x = v)) = 0"#,
            fails(1, 1),
            None,
        ),
        (
            "a string in a variable",
            r#"x = <<1>> \/ x = """#,
            "SelectSeq(x, LAMBDA v: v > 0) # <<0>>",
            fails(2, 3),
            Some("encoding_overflow"),
        ),
        (
            "a string beside a number",
            r#"x = "" \/ x = 5"#,
            "Len(SelectSeq(x, LAMBDA v: TRUE)) < 5",
            fails(2, 2),
            None,
        ),
        (
            "an empty tuple",
            "x = 0",
            "Len(SelectSeq(<<>>, LAMBDA v: x = v)) = 0",
            Ends::Passes(1, 2, 1),
            None,
        ),
        (
            "an empty function",
            "x = 0",
            r"Len(SelectSeq([i \in {} |-> i], LAMBDA v: x = v)) = 0",
            Ends::Passes(1, 2, 1),
            None,
        ),
        (
            "an empty tuple in a variable",
            r"x = <<1>> \/ x = <<>>",
            "SelectSeq(x, LAMBDA v: v > 0) # <<0>>",
            Ends::Passes(2, 4, 1),
            None,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == {init}\n\
             Next == {next} /\\ x' = x\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        every_run_ends(what, (&tla, cfg, &[]), want, refused);
    }
}
