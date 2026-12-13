//! Error-class parity for function constructors, `Nat`/`Int`/`STRING`/`Seq` membership, and
//! unsettled `Raise::Unknown` fail-closed handling (confirmed with TLC 2026.11.28, `-workers 1`).
//!
//! 1. TLC's `Tool.eval` eagerly materializes `[x \in S |-> e]` (`toFcnRcd`) whenever every bound
//!    set is `Reducible` and `KeepLazy` is unset (i.e. outside direct `f[k]` application). Under
//!    `CallStackTool`, `toFcnRcd` catches any `RuntimeException` from the body — including
//!    standard-module `EvalException` (exit 255) and false `Assert` (exit 14) — and wraps it in
//!    `FingerprintException` (exit 75). Direct application sets `KeepLazy` and preserves the
//!    body's own class; lazy domains (`SUBSET`) defer evaluation so body errors are refused.
//! 2. `Nat`, `Int`, `STRING`, and `Seq(S)` are `UserObj` module sets whose `member()` throws
//!    `EvalException` directly (exit 255 in `Next`), whereas composite sets (`SUBSET`, `\cup`,
//!    `[a : S]`, `[D -> R]`) wrap inner exceptions in `FingerprintException` (exit 75).
//! 3. Any `Next` error whose core-vs-module class cannot be proven statically (`Raise::Unknown`)
//!    is settled by tier 0 when within the bounded state cap and fails closed (exit 1) past it
//!    or on compiled-only backends, while `--dfid` answers TLC's exit 255 (which does not depend
//!    on core vs module).

use serde_json::Value;

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

const ALL_BACKENDS: [&str; 4] = [AUTO_COLD, "jit", "rustc", "interp"];

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().filter_map(|s| s["vars"]["x"].as_i64()).collect())
        .unwrap_or_default()
}

const DIV_FN: &str = "[i \\in {1,2} |-> IF i = 2 THEN 1 \\div (x - x) ELSE 0]";
const ASSERT_FN: &str = "[i \\in {1,2} |-> IF i = 2 THEN Assert(FALSE, \"boom\") ELSE 0]";
const ZERO_FN: &str = "[i \\in {1,2} |-> 0]";
const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const INTERN_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

crate::support::case_tests! {
    /// All 8 eager function-constructor shapes (`=`, variable assignment, `DOMAIN`, enclosing set,
    /// record field, operator call, `Cardinality`, and `Assert` variants) match TLC's exit 75 on
    /// `AUTO_COLD`, `jit`, and `rustc` (while `interp` refuses cleanly via `lazily`). Direct
    /// application preserves 255 / 14 / 0 on every backend, and a lazy `SUBSET` domain refuses on
    /// every backend.
    eager_func_cons_body_errors_exit_75_like_tlc, check_eager;
    cmp_div => (
        "CmpDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {DIV_FN} = {ZERO_FN})"),
    ),
    cmp_assert => (
        "CmpAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {ASSERT_FN} = {ZERO_FN})"),
    ),
    assign_div => (
        "AssignDiv",
        "x, f",
        &format!("x = 0 /\\ f = {ZERO_FN}"),
        format!("x < 3 /\\ x' = x + 1 /\\ f' = IF x = 1 THEN {DIV_FN} ELSE {ZERO_FN}"),
    ),
    assign_assert => (
        "AssignAssert",
        "x, f",
        &format!("x = 0 /\\ f = {ZERO_FN}"),
        format!("x < 3 /\\ x' = x + 1 /\\ f' = IF x = 1 THEN {ASSERT_FN} ELSE {ZERO_FN}"),
    ),
    domain_div => (
        "DomainDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => DOMAIN {DIV_FN} = {{1,2}})"),
    ),
    domain_assert => (
        "DomainAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => DOMAIN {ASSERT_FN} = {{1,2}})"),
    ),
    in_set_div => (
        "InSetDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {{{DIV_FN}}} = {{{ZERO_FN}}})"),
    ),
    in_set_assert => (
        "InSetAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {{{ASSERT_FN}}} = {{{ZERO_FN}}})"),
    ),
    rec_field_div => (
        "RecFieldDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => [a |-> {DIV_FN}] = [a |-> {ZERO_FN}])"),
    ),
    rec_field_assert => (
        "RecFieldAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => [a |-> {ASSERT_FN}] = [a |-> {ZERO_FN}])"),
    ),
    op_call_div => (
        "OpCallDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Id({DIV_FN}) = {ZERO_FN})"),
    ),
    op_call_assert => (
        "OpCallAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Id({ASSERT_FN}) = {ZERO_FN})"),
    ),
    card_div => (
        "CardDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Cardinality({{{DIV_FN}}}) = 1)"),
    ),
    card_assert => (
        "CardAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Cardinality({{{ASSERT_FN}}}) = 1)"),
    ),
}

fn check_eager((name, vars, init, next): (&str, &str, &str, String)) {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLES {vars}\nId(y) == y\nInit == {init}\nNext == {next}\n====\n"
    );
    let (p, f) = write_spec(dir.path(), name, &tla, CFG);
    for backend in ALL_BACKENDS {
        let extra = if backend == "interp" {
            vec!["--no-cache".to_string()]
        } else {
            Vec::new()
        };
        let (code, v) = check(&p, &f, backend, &extra);
        if backend == "interp" {
            // Tier 0 refuses eager function body errors cleanly via `lazily` rather than
            // misclassifying them as 255 or 14.
            assert_eq!(code, Some(1), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
        } else {
            assert_eq!(code, Some(75), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "error", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "next_evaluation",
                "{name} on {backend}: {v}"
            );
            assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
        }
    }
}

#[test]
fn eager_func_cons_body_errors_exit_75_like_tlc_direct_application() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Direct application sets KeepLazy in TLC: body keeps its own error class (255 / 14), and
    // an unreached arm raises no error (exit 0).
    for (name, expr, want_code, want_kind) in [
        (
            "ApplyDiv",
            format!("{DIV_FN}[2] = 0"),
            255,
            Some("next_evaluation"),
        ),
        (
            "ApplyAssert",
            format!("{ASSERT_FN}[2] = 0"),
            14,
            Some("assert"),
        ),
        ("ApplyOkArm", format!("{DIV_FN}[1] = 0"), 0, None),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {expr})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, CFG);
        for backend in ALL_BACKENDS {
            let extra = if backend == "interp" {
                vec!["--no-cache".to_string()]
            } else {
                Vec::new()
            };
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(want_code), "{name} on {backend}: {v}");
            if let Some(kind) = want_kind {
                assert_eq!(v["error"]["kind"], kind, "{name} on {backend}: {v}");
                assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
            } else {
                assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                assert_eq!(v["stats"]["distinct"], 4, "{name} on {backend}: {v}");
            }
        }
    }
}

#[test]
fn eager_func_cons_body_errors_exit_75_like_tlc_with_integer_checks() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Under `--tlc-ints`, integer arithmetic errors (`0^0`, 32-bit overflow) inside an eager
    // function constructor body still take TLC's fingerprint class (exit 75, not `EvalError::Int`
    // exit 255).
    for (name, body_arm) in [("PowInFn", "0 ^ 0"), ("OvfInFn", "2147483647 + x")] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [i \\in {{1,2}} |-> IF i = 2 THEN {body_arm} ELSE 0] = {ZERO_FN})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, CFG);
        for backend in ALL_BACKENDS {
            let mut extra = vec!["--tlc-ints".to_string()];
            if backend == "interp" {
                extra.push("--no-cache".to_string());
            }
            let (code, v) = check(&p, &f, backend, &extra);
            if backend == "interp" {
                assert_eq!(code, Some(1), "{name} on interp: {v}");
                assert_eq!(v["result"], "stopped", "{name} on interp: {v}");
            } else {
                assert_eq!(code, Some(75), "{name} on {backend}: {v}");
                assert_eq!(v["result"], "error", "{name} on {backend}: {v}");
                assert_eq!(
                    v["error"]["kind"], "next_evaluation",
                    "{name} on {backend}: {v}"
                );
                assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
            }
        }
    }
}

#[test]
fn eager_func_cons_body_errors_exit_75_like_tlc_lazy_domains() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Lazy domains (`SUBSET {1}` and `DOMAIN [f EXCEPT ...]` over a lazy `f`): TLC keeps
    // FcnLambdaValue lazy and drops `source` on replay (or skips the body on `DOMAIN`), so
    // both tier 0 and the compiled pipeline refuse cleanly rather than guessing.
    for (name, tla) in [
        (
            "LazySubsetBody",
            "---- MODULE LazySubsetBody ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [i \\in SUBSET {1} |-> IF i = {1} THEN 1 \\div (x - x) ELSE 0] = [i \\in SUBSET {1} |-> 0])\n====\n",
        ),
        (
            "DomExceptLazy",
            "---- MODULE DomExceptLazy ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nF == [s \\in SUBSET {1} |-> 0]\nG == [F EXCEPT ![{}] = 1]\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [y \\in DOMAIN G |-> IF y = {1} THEN 1 \\div (x - x) ELSE 0] = [y \\in DOMAIN G |-> 0])\n====\n",
        ),
    ] {
        let (p, f) = write_spec(dir.path(), name, tla, CFG);
        for backend in ALL_BACKENDS {
            let extra = if backend == "interp" {
                vec!["--no-cache".to_string()]
            } else {
                Vec::new()
            };
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(1), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
        }
    }
}

fn compact_args() -> Vec<String> {
    ["--compact", "1024"].map(String::from).to_vec()
}

fn dfid_args() -> Vec<String> {
    ["--dfid", "5"].map(String::from).to_vec()
}

crate::support::case_tests! {
    /// `Nat`, `Int`, `STRING`, and `Seq(S)` membership errors exit 255 even past the 50,000-state
    /// tier-0 recheck cap and across every backend and storage mode, composite sets demote inner
    /// module errors to 75, and an unsettled `Raise::Unknown` error settles within 50k states on
    /// `AUTO_COLD` but fails closed past 50k states and on compiled-only backends (while `--dfid`
    /// answers TLC's exit 255).
    membership_error_class_and_unknown_fail_closed, check_membership;
    mem_seq_nat => ("MemSeqNat", "<<\"a\">> \\in Seq(Nat)", 255),
    mem_int => ("MemInt", "\"a\" \\in Int", 255),
    mem_string => ("MemString", "1 \\in STRING", 255),
    mem_seq_non_seq => ("MemSeqNonSeq", "\"a\" \\in Seq(Nat)", 255),
    mem_subset_seq_nat => ("MemSubsetSeqNat", "{<<\"a\">>} \\in SUBSET Seq(Nat)", 75),
    mem_cup_nat => ("MemCupNat", "\"a\" \\in Nat \\cup {1}", 75),
    mem_cup_nat_int => ("MemCupNatInt", "\"a\" \\in (Nat \\cup Int)", 75),
    mem_filter_nat => ("MemFilterNat", "\"a\" \\in {n \\in Nat : n > 0}", 75),
    mem_filter_assert => (
        "MemFilterAssert",
        "1 \\in {n \\in Nat : Assert(FALSE, \"boom\")}",
        75,
    ),
    mem_rec_set_nat => ("MemRecSetNat", "[a |-> \"a\"] \\in [a : Nat]", 75),
    mem_func_set_nat => (
        "MemFuncSetNat",
        "[i \\in {1} |-> \"a\"] \\in [{1} -> Nat]",
        75,
    ),
}

fn check_membership((name, expr, bfs_exit): (&str, &str, i32)) {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {expr})\n====\n"
    );
    let (p, f) = write_spec(dir.path(), name, &tla, CFG);
    let spill_dir = dir.path().join(format!("spill_{name}"));
    let spill = [
        compact_args(),
        vec!["--spill".into(), spill_dir.to_string_lossy().into_owned()],
    ]
    .concat();
    for (label, backend, extra, want) in [
        ("auto_cold", AUTO_COLD, Vec::new(), bfs_exit),
        ("interp", "interp", vec!["--no-cache".into()], bfs_exit),
        ("jit", "jit", Vec::new(), bfs_exit),
        ("compact", "jit", compact_args(), bfs_exit),
        ("spill", "jit", spill, bfs_exit),
        ("rustc", "rustc", Vec::new(), bfs_exit),
        ("dfid", "jit", dfid_args(), 255),
    ] {
        let (code, v) = check(&p, &f, backend, &extra);
        if name == "MemFilterAssert" && label == "interp" {
            assert_eq!(code, Some(1), "{name} on {label}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {label}: {v}");
            continue;
        }
        assert_eq!(code, Some(want), "{name} on {label}: {v}");
        assert_eq!(v["result"], "error", "{name} on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "{name} on {label}: {v}"
        );
        assert_eq!(xs(&v), [0, 1], "{name} on {label}: {v}");
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_nat_past_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Past the 50,000-state tier-0 recheck cap: `"a" \in Nat` is statically classified as
    // `Raise::Module` (exit 255) across every compiled backend and storage mode.
    let nat_60k = "---- MODULE MemNatPast50k ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 70000 /\\ x' = x + 1 /\\ (x = 60000 => \"a\" \\in Nat)\n====\n";
    let (p, f) = write_spec(dir.path(), "MemNatPast50k", nat_60k, CFG);
    let spill_nat = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_nat60k")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    let compact_60k = vec!["--compact".into(), "16384".into()];
    for (label, backend, extra) in [
        ("auto_cold", AUTO_COLD, vec!["--no-trace".into()]),
        ("jit", "jit", vec!["--no-trace".into()]),
        (
            "compact",
            "jit",
            [compact_60k, vec!["--no-trace".into()]].concat(),
        ),
        (
            "spill",
            "jit",
            [spill_nat, vec!["--no-trace".into()]].concat(),
        ),
        ("rustc", "rustc", vec!["--no-trace".into()]),
    ] {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(255), "MemNatPast50k on {label}: {v}");
        assert_eq!(v["result"], "error", "MemNatPast50k on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "MemNatPast50k on {label}: {v}"
        );
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_interned_comparison() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Interned non-integer passed to a standard-module integer operator (`<`): `int_in`
    // propagates `Raise::Module` (exit 255) on every backend and storage mode.
    let intern_lt = "---- MODULE InternLt ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, v\nInit == x = 0 /\\ v = <<>>\nTypeOK == v \\in Seq(Seq(Nat))\nNext == x < 3 /\\ x' = x + 1 /\\ v' = (IF x = 0 THEN Append(v, <<>>) ELSE v) /\\ (x = 1 => v < 1)\n====\n";
    let (p, f) = write_spec(dir.path(), "InternLt", intern_lt, INTERN_CFG);
    let spill_lt = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_intern_lt")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    for (label, backend, extra) in [
        ("auto_cold", AUTO_COLD, Vec::new()),
        ("interp", "interp", vec!["--no-cache".into()]),
        ("jit", "jit", Vec::new()),
        ("compact", "jit", compact_args()),
        ("spill", "jit", spill_lt),
        ("rustc", "rustc", Vec::new()),
        ("dfid", "jit", dfid_args()),
    ] {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(255), "InternLt on {label}: {v}");
        assert_eq!(v["result"], "error", "InternLt on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "InternLt on {label}: {v}"
        );
        assert_eq!(xs(&v), [0, 1], "InternLt on {label}: {v}");
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_interned_loops() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Quantifier, CHOOSE, and SelectSeq loops over interned values:
    // - `LoopNat`: standard-module error (`e \in Nat`) precedes core error (`CHOOSE` over `{}`) -> 255
    // - `ChooseNat`: CHOOSE predicate raises standard-module error (`e \in Nat`) before no-witness -> 255
    // - `ChooseNoWitness`: CHOOSE predicate returns FALSE cleanly with no witness -> 75
    // - `SelectNonBool`: SelectSeq predicate returns non-boolean -> 255
    for (name, expr, want_exit) in [
        (
            "LoopNat",
            "\\A e \\in {s} : (e \\in Nat) \\/ ((CHOOSE y \\in {} : TRUE) = 0)",
            255,
        ),
        ("ChooseNat", "(CHOOSE e \\in {s} : e \\in Nat) = 0", 255),
        ("ChooseNoWitness", "(CHOOSE e \\in {s} : FALSE) = 0", 75),
        ("SelectNonBool", "SelectSeq(s, Id) = <<>>", 255),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = << <<>> >>\nTypeOK == s \\in Seq(Seq(Nat))\nId(e) == e\nNext == x < 3 /\\ x' = x + 1 /\\ s' = s /\\ (x = 1 => {expr})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, INTERN_CFG);
        for (label, backend, extra) in [
            ("auto_cold", AUTO_COLD, Vec::new()),
            ("interp", "interp", vec!["--no-cache".into()]),
            ("jit", "jit", Vec::new()),
            ("rustc", "rustc", Vec::new()),
        ] {
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(want_exit), "{name} on {label}: {v}");
            assert_eq!(v["result"], "error", "{name} on {label}: {v}");
            assert_eq!(
                v["error"]["kind"], "next_evaluation",
                "{name} on {label}: {v}"
            );
            assert_eq!(xs(&v), [0, 1], "{name} on {label}: {v}");
        }
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_unknown_within_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Unsettled `Raise::Unknown` (interned handle tested against `Seq({1, 2})`):
    // - within 50k states: `AUTO_COLD` and `interp` settle to TLC's exit 255; compiled-only
    //   BFS backends (`jit`, `compact`, `spill`, `rustc`) fail closed (exit 1); `--dfid` exits
    //   255 (core and module share exit 255 there).
    let unk_small = "---- MODULE UnknownSmall ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\nNext == x < 3 /\\ x' = x + 1 /\\ s' = (IF x = 0 THEN {s} ELSE s) /\\ (x = 1 => s \\in Seq({1, 2}))\n====\n";
    let (p, f) = write_spec(dir.path(), "UnknownSmall", unk_small, CFG);
    let spill_unk = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_unk_small")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    for (label, backend, extra, want_code, want_result) in [
        ("auto_cold", AUTO_COLD, Vec::new(), 255, "error"),
        ("interp", "interp", vec!["--no-cache".into()], 255, "error"),
        ("jit", "jit", Vec::new(), 1, "stopped"),
        ("compact", "jit", compact_args(), 1, "stopped"),
        ("spill", "jit", spill_unk, 1, "stopped"),
        ("rustc", "rustc", Vec::new(), 1, "stopped"),
        ("dfid", "jit", dfid_args(), 255, "error"),
    ] {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(want_code), "UnknownSmall on {label}: {v}");
        assert_eq!(v["result"], want_result, "UnknownSmall on {label}: {v}");
        if want_result == "error" {
            assert_eq!(xs(&v), [0, 1], "UnknownSmall on {label}: {v}");
        } else {
            assert_eq!(v["error"]["kind"], "runner", "UnknownSmall on {label}: {v}");
        }
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_unknown_past_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    let compact_60k = vec!["--compact".into(), "16384".into()];
    // past the 50,000-state tier-0 recheck cap: `AUTO_COLD` ALSO fails closed (exit 1)
    //   instead of letting an unsettled error class stand as 75.
    let unk_60k = "---- MODULE UnknownPast50k ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\nNext == x < 70000 /\\ x' = x + 1 /\\ s' = (IF x = 59999 THEN {s} ELSE s) /\\ (x = 60000 => s \\in Seq({1, 2}))\n====\n";
    let (p, f) = write_spec(dir.path(), "UnknownPast50k", unk_60k, CFG);
    let spill_unk60k = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_unk_60k")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    for (label, backend, extra) in [
        ("auto_cold", AUTO_COLD, vec!["--no-trace".into()]),
        ("jit", "jit", vec!["--no-trace".into()]),
        (
            "compact",
            "jit",
            [compact_60k, vec!["--no-trace".into()]].concat(),
        ),
        (
            "spill",
            "jit",
            [spill_unk60k, vec!["--no-trace".into()]].concat(),
        ),
        ("rustc", "rustc", vec!["--no-trace".into()]),
    ] {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(1), "UnknownPast50k on {label}: {v}");
        assert_eq!(v["result"], "stopped", "UnknownPast50k on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "runner",
            "UnknownPast50k on {label}: {v}"
        );
    }
}

/// `BagRemove(@, t)` and `BagAdd(@, ...)` inside an `EXCEPT` on a fingerprinted state
/// variable keep eager domains (`DomEagerness::Eager`) so the model compiles and matches TLC
/// (2 distinct, 3 generated, depth 2), while an earlier lazy `EXCEPT` update clears the
/// materialized guarantee so a later function constructor with a body error over `DOMAIN @`
/// is still refused
#[test]
fn except_bag_updates_keep_eager_domain_and_lazy_except_update_still_refuses() {
    let dir = tempfile::tempdir().expect("temp dir");
    let bag_except = "---- MODULE BagExcept ----\nEXTENDS Integers, Bags, BagsExt\nVARIABLES net\nNode == {0, 1}\nInit == net = [n \\in Node |-> IF n = 0 THEN SetToBag({[q |-> 0]}) ELSE EmptyBag]\nPass(n) == \\E t \\in DOMAIN net[n] :\n             LET q == IF n = 0 THEN 1 ELSE 0\n             IN  net' = [net EXCEPT ![n] = BagRemove(@, t), ![1 - n] = BagAdd(@, [q |-> q])]\nNext == \\E n \\in Node : Pass(n)\n====\n";
    let (spec, cfg) = write_spec(
        dir.path(),
        "BagExcept",
        bag_except,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in [AUTO_COLD, "interp", "jit", "rustc"] {
        let (code, v) = check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "BagExcept on {b}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (2, 3, 2),
            "BagExcept on {b}: {v}"
        );
    }

    let lazy_after_except = "---- MODULE LazyAfterExcept ----\nEXTENDS Integers\nVARIABLE f\nInit == f = [n \\in {0, 1} |-> [k \\in {1} |-> 0]]\nNext == \\E n \\in {0, 1} : f' = [f EXCEPT ![0] = [s \\in SUBSET {1} |-> 0], ![n] = [k \\in DOMAIN @ |-> 1 \\div 0]]\n====\n";
    let (p, c) = write_spec(
        dir.path(),
        "LazyAfterExcept",
        lazy_after_except,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in ["jit", "rustc"] {
        let (code, v) = check(&p, &c, b, &[]);
        assert_eq!(code, Some(1), "LazyAfterExcept on {b}: {v}");
        assert_eq!(v["result"], "stopped", "LazyAfterExcept on {b}: {v}");
    }

    // Under `KeepLazy` (e.g. `F(x)[1]` where `F` returns a tuple of a multi-bound function),
    // TLC keeps the nested multi-bound `FcnLambdaValue` unforced so its `DOMAIN` is a lazy
    // `SetOfTuplesValue` and the outer constructor's body `1 \div (x - x)` is never evaluated
    // (TLC: exit 0, 2 distinct, 2 generated, depth 2). Every backend must refuse (exit 1)
    // rather than wrongly raising exit 75
    let keep_lazy_multi = "---- MODULE KeepLazyMulti ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nF(n) == <<[a \\in {1}, b \\in {2} |-> n]>>\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1 /\\ Cardinality(DOMAIN [k \\in DOMAIN F(x)[1] |-> 1 \\div (x - x)]) = 1\n====\n";
    let (kp, kc) = write_spec(
        dir.path(),
        "KeepLazyMulti",
        keep_lazy_multi,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in [AUTO_COLD, "interp", "jit", "rustc"] {
        let (code, v) = check(&kp, &kc, b, &[]);
        assert_eq!(code, Some(1), "KeepLazyMulti on {b}: {v}");
        assert_eq!(v["result"], "stopped", "KeepLazyMulti on {b}: {v}");
    }
}

/// A checked bag argument keeps its domain through local names, calls and selection
#[test]
fn rebound_bag_domains_are_eager_on_all_storage_modes() {
    use crate::support::{Expect, Tlc, assert_every_run};
    assert_every_run("Rebound", &[], &Expect::everywhere(Tlc::Passed((3, 3, 3))));
}

/// The failing arithmetic operation has the module's exit even without integer diagnostics
#[test]
fn integer_module_faults_keep_the_source_state() {
    let dir = tempfile::tempdir().unwrap();
    for (name, expr) in [
        ("AddOverflow", "x + 1"),
        ("DivZero", "x \\div (x - x)"),
        ("DivMinimum", "(-x - 1) \\div (-1)"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 2147483647 /\\ y = 0\nNext == x' = x /\\ y' = {expr}\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        for (backend, flags) in ALL_BACKENDS
            .into_iter()
            .map(|b| (b, &[][..]))
            .chain([("interp", &["--tlc-ints".to_string()][..])])
        {
            let (code, v) = check(&spec, &cfg, backend, flags);
            assert_eq!(code, Some(255), "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"],
                if !flags.is_empty() && name != "DivZero" {
                    "int_overflow"
                } else {
                    "next_evaluation"
                },
                "{name} on {backend}: {v}"
            );
            assert_eq!(xs(&v), [2147483647], "{name} on {backend}: {v}");
            assert_eq!(v["trace"][0]["vars"]["y"], 0);
        }
    }
}

/// The unused branch reaches the machine minimum when evaluated speculatively
#[test]
fn unused_division_and_modulo_do_not_trap() {
    use crate::support::{Tlc, assert_report, check_modes};
    let tla = r#"---- MODULE M ----
EXTENDS Integers
VARIABLES x, d, y
Init == x = 1073741824 /\ d \in {-1, 1} /\ y = 0
Next == /\ UNCHANGED <<x, d>>
        /\ y' = IF y = 1 THEN (((x * x) * (-8)) \div d) + (((x * x) * (-8)) % d) ELSE 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    for backend in [AUTO_COLD, "jit", "rustc"] {
        for (at, (code, report)) in check_modes(tla, cfg, &[], backend) {
            assert_report(&at, code, report, &Tlc::Passed((2, 4, 1)));
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(dir.path(), "M", tla, cfg);
    let (code, report) = check(&spec, &cfg, "interp", &[]);
    assert_report("interp", code, report, &Tlc::Passed((2, 4, 1)));
}
