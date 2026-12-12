//! A state TLC cannot fingerprint: a set whose members TLC's order cannot compare, such as
//! `{1, TRUE}`, stops TLC with an error where a successor the search keeps holds it, and
//! stops it computing the initial states where an initial state does

use crate::support::{Verdict, assert_verdict, assert_verdict_past};

/// The module `M` with `vars`, `init` and `next`
fn spec(vars: &str, init: &str, next: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE {vars}\nInit == {init}\nNext == {next}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\n";

/// TLC: a successor holding `{1, TRUE}` fails to fingerprint (exit 75), whether the set is
/// written out or chosen as the state reads
#[test]
fn a_successor_holding_an_unordered_set_is_an_error() {
    assert_verdict(
        "literal",
        &spec("x", "x = {}", "x' = {1, TRUE}"),
        CFG,
        &[],
        Verdict::Error(75),
    );
    assert_verdict(
        "chosen",
        &spec(
            "x, s",
            "x = 0 /\\ s = {}",
            "x' = 1 /\\ s' = IF x = 0 THEN {1, TRUE} ELSE {}",
        ),
        CFG,
        &[],
        Verdict::Error(75),
    );
}

/// TLC: an initial state holding `{1, TRUE}` throws while it computes the initial states
/// (exit 255): tier 0 reproduces TLC's exit 255, and the compiled checks refuse rather than
/// answer
#[test]
fn an_initial_state_holding_an_unordered_set_is_refused() {
    for next in ["x' = x", "UNCHANGED x"] {
        assert_verdict_past(
            next,
            &spec("x", "x = {1, TRUE}", next),
            CFG,
            &[],
            Verdict::Refused,
            Verdict::Error(255),
        );
    }
}

enum ViewResult {
    Empty,
    FingerprintError,
    Constant,
}

crate::support::case_tests! {
    /// TLC evaluates constant-level `VIEW` definitions with `deepNormalize()` at startup and rejects
    /// them as constants (exit 151) only when `deepNormalize()` succeeds. Lazy set constructors with
    /// an empty factor and an unnormalizable sibling (e.g. `{FALSE, 1} \X {}`) fail `deepNormalize()`
    /// so TLC keeps the view as an expression, then enumerate cleanly to `{}` during fingerprinting
    /// (exit 0), whereas unnormalizable views whose runtime fingerprinting also fails stop with exit
    /// 75. Checked against TLC 2.19
    constant_view_deep_normalize_and_fingerprint_match_tlc, check_view;
    empty_right_factor => (r"{FALSE, 1} \X {}", ViewResult::Empty),
    empty_left_factor => (r"{} \X {FALSE, 1}", ViewResult::Empty),
    empty_range => (r"[{FALSE, 1} -> {}]", ViewResult::Empty),
    empty_domain => (r"[{} -> {FALSE, 1}]", ViewResult::Empty),
    empty_record_field => (r"[a: {}, b: {FALSE, 1}]", ViewResult::Empty),
    nested_product => (r"{{FALSE, 1} \X {}}", ViewResult::Empty),
    power_set_of_product => (r"SUBSET ({FALSE, 1} \X {})", ViewResult::Empty),
    union_with_product => (r"({FALSE, 1} \X {}) \cup {}", ViewResult::Empty),
    mixed_set => (r"{FALSE, 1}", ViewResult::FingerprintError),
    mixed_tuples => (r"{<<1>>, <<TRUE>>}", ViewResult::FingerprintError),
    power_set => (r"SUBSET {FALSE, 1}", ViewResult::FingerprintError),
    filter => (r"{y \in {FALSE, 1} : FALSE}", ViewResult::FingerprintError),
    empty_set => (r"{}", ViewResult::Constant),
    product => (r"{1} \X {}", ViewResult::Constant),
    natural_numbers => (r"Nat \X {}", ViewResult::Constant),
    sequences => (r"Seq({})", ViewResult::Constant),
    intersection => (r"{FALSE, 1} \cap {}", ViewResult::Constant),
}

fn check_view((expr, want): (&str, ViewResult)) {
    use crate::harness::{counts, json, run};
    use crate::support::{arg, write_spec};

    let view_spec = |expr: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nV == {expr}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW V\n";
    let run_view = |tla: &str, backend: &str, extra: &[&str]| {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        (out.status.code(), json(&out))
    };
    // VIEW models run on the rustc CPU runner (exact and --no-trace) and on the JIT
    match want {
        ViewResult::Empty => {
            let tla = view_spec(expr);
            for (mode, extra) in [("exact", &[][..]), ("no-trace", &["--no-trace"][..])] {
                let (code, v) = run_view(&tla, "rustc", extra);
                assert_eq!(code, Some(0), "{expr} on rustc {mode}: {v}");
                assert_eq!(v["result"], "ok", "{expr} on rustc {mode}: {v}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (1, 2), "{expr} on rustc {mode}: {v}");
            }
            let (code, v) = run_view(&tla, "jit", &[]);
            assert_eq!(code, Some(0), "{expr} on jit: {v}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (1, 2), "{expr} on jit: {v}");
        }
        ViewResult::FingerprintError => {
            let tla = view_spec(expr);
            for (mode, extra) in [("exact", &[][..]), ("no-trace", &["--no-trace"][..])] {
                let (code, v) = run_view(&tla, "rustc", extra);
                assert_eq!(code, Some(75), "{expr} on rustc {mode}: {v}");
            }
            let (code, v) = run_view(&tla, "jit", &[]);
            assert_eq!(code, Some(75), "{expr} on jit: {v}");
        }
        ViewResult::Constant => {
            assert_verdict(expr, &view_spec(expr), cfg, &[], Verdict::Error(151));
        }
    }
}
