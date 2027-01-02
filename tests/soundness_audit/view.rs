//! A cfg VIEW changes identity, not the variables of a counterexample. The separate
//! TLC display flag prints the states by it, or stops where TLC's text depends on Java's hash
//! order. It never prints a guessed projection or falls back to the raw state

use crate::evaluation_order::{Decline, assert_declined};
use crate::harness::{AUTO_COLD, active_backends, counts};
use crate::support::{BACKENDS, between, check, check_modes, stop_totals, tlc, write_module};
use serde_json::{Value, json};
use std::path::Path;

/// Checks `body` under `-view`, which prints the two states as `shown` or stops for the
/// `Err` reason, and on every backend without it, which reports `rows`
fn view(
    dir: &Path,
    name: &str,
    body: &str,
    cfg: &str,
    shown: Result<[&str; 2], &str>,
    rows: [Value; 2],
) {
    write_module(dir, name, body);
    let config = dir.join(format!("{name}.cfg"));
    std::fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nINVARIANT I\nVIEW V\n{cfg}"),
    )
    .unwrap();
    for b in [AUTO_COLD, "jit"] {
        let (code, text) = tlc(dir, b, &["-view", name]);
        match shown {
            Ok([first, second]) => {
                assert_eq!(code, Some(12), "{b} {name}: {text}");
                let states = between(&text, "State 1:", " states generated")
                    .lines()
                    .map(|l| match l.starts_with("State 2: <Next") {
                        true => "State 2: <Next>",
                        false => l,
                    })
                    .collect::<Vec<_>>()
                    .join("\n");
                assert_eq!(
                    states,
                    format!("State 1: <Initial predicate>\n{first}\nState 2: <Next>\n{second}"),
                    "{b} {name}: {text}"
                );
            }
            Err(why) => {
                assert_eq!(code, Some(1), "{b} {name}: {text}");
                assert!(text.contains(why), "{b} {name}: {text}");
                assert!(!text.contains("<Initial predicate>"), "{b} {name}: {text}");
            }
        }
    }
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, report) = check(&dir.join(format!("{name}.tla")), &config, b, &[]);
        assert_eq!(code, Some(12), "{b} {name}: {report}");
        assert_eq!(counts(&report), (2, 2, 2));
        assert_eq!(report["violation"]["property"], "I");
        if b != AUTO_COLD {
            assert_eq!(report["cpu_backend"], b);
        }
        let trace = report["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 2);
        for (row, vars) in trace.iter().zip(&rows) {
            assert_eq!(&row["vars"], vars, "{b} {name}: {report}");
        }
    }
}

/// TLC exits with 12 on all three. It prints a record in the order its operator writes the
/// fields, names the values of a tuple a variable holds, and names one of several constants by
/// the order of Java's hash set (TLC 2026.11.28 prints `F = 0`, `a = 0`, `b = 2` for the last)
#[test]
fn a_view_prints_as_tlc_or_stops() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_module(d, "Ops", "Rec(x) == [b |-> x, a |-> 0]");
    view(
        d,
        "ViewExternalRec",
        "EXTENDS Naturals, Ops\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nI == x = 0\nV == Rec(x)",
        "",
        Ok(["[b |-> 0, a |-> 0]", "[b |-> 1, a |-> 0]"]),
        [json!({"x":0}), json!({"x":1})],
    );
    view(
        d,
        "ViewTupleVar",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = <<0>>\nNext == x' = <<1>>\nI == x = <<0>>\nV == x",
        "",
        Ok(["/\\ x = 0\n", "/\\ x = 1"]),
        [json!({"x":[0]}), json!({"x":[1]})],
    );
    view(
        d,
        "ViewOrder",
        "EXTENDS Naturals\nVARIABLE a, b\nCONSTANT C, D, E, F\nInit == a = 0 /\\ b = 0\n\
         Next == a' = 1 /\\ b' = 1\nI == a = 0\nV == <<a, b, C, D, E, F>>",
        "CONSTANTS C = 2 D = 3 E = 4 F = 5\n",
        Err("VIEW V reads the constants C, D, E, F"),
        [json!({"a":0,"b":0}), json!({"a":1,"b":1})],
    );
}

/// A module whose VIEW is `V`, over `x` from 0, 1 and 2 up to 3
fn fingerprinted(view: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS T, U, M\nVARIABLE x\n\
         Init == x \\in 0..2\nNext == x < 3 /\\ x' = x + 1\n\
         V == {view}\n====\n"
    )
}

const FINGERPRINTED: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW V\n\
                             CONSTANTS T = a_1 U = b_1 M = m\n";

/// TLC sorts and lists every set in the value of a VIEW, so a set no order of comparisons sorts
/// and a set it cannot list are its errors, at the state whose view holds them
#[test]
fn a_view_tlc_cannot_fingerprint_is_its_error_on_every_backend() {
    let initial = [
        "{TRUE, x}",
        "{x, {}}",
        "{1..2, x}",
        "{{x}, 1, <<x>>}",
        "{{TRUE, x}}",
        "{T, x}",
        "{T, U, x}",
        "<<x, {T, U}>>",
        "<<x, {T, \"s\"}>>",
        "{<<x>>, T}",
        // the untyped model value comes first, so it is never between the others
        "{M, TRUE, x}",
        "<<x, {<<0, TRUE>>, <<1, 1>>, <<1, TRUE>>}>>",
        "<<x, {[a |-> 1, b |-> 0], [a |-> TRUE, b |-> 1]}>>",
        "<<x, {<<1>>, <<TRUE>>}>>",
        "<<x, {[a |-> 1], [a |-> TRUE]}>>",
        "<<x, Nat>>",
        "[a |-> x, b |-> [c |-> STRING]]",
        "<<x, Seq({1})>>",
        "LET s == {TRUE, x} IN s",
        "TLCEval({TRUE, x})",
        "<<{TRUE, x}, 1 \\div x>>",
    ];
    let later = [
        (
            "IF x = 1 THEN {TRUE, x} ELSE {x}",
            (2, 1),
            "view_evaluation",
        ),
        (
            "CASE x = 2 -> {\"a\", x} [] OTHER -> {x}",
            (3, 2),
            "view_evaluation",
        ),
        (
            "IF x = 3 THEN {TRUE, x} ELSE {x}",
            (6, 3),
            "next_evaluation",
        ),
    ];
    let cases = (initial.iter().map(|&v| (v, (1, 0), "view_evaluation"))).chain(later);
    let backends = active_backends(&["jit", "interp", AUTO_COLD, "rustc"]);
    for (at, (v, totals, kind)) in cases.enumerate() {
        let sampled = |b: &&str| *b != "rustc" || at % 8 == 0;
        for b in backends.iter().copied().filter(sampled) {
            for (run, (code, report)) in check_modes(&fingerprinted(v), FINGERPRINTED, &[], b) {
                let at = format!("{v} on {run}: {report}");
                assert_eq!(code, Some(75), "{at}");
                assert_eq!(report["error"]["kind"], kind, "{at}");
                let stopped = stop_totals(&report);
                assert_eq!(
                    (stopped["generated"].as_u64(), stopped["distinct"].as_u64()),
                    (Some(totals.0), Some(totals.1)),
                    "{at}"
                );
            }
        }
    }
}

/// A clashing pair TLC never compares leaves the view whole, which the compiled backends
/// answer or leave to the interpreter
#[test]
fn a_view_with_a_clash_tlc_may_not_meet_keeps_tlcs_answer() {
    for (v, declined) in [
        // a tuple is compared by its first elements first
        (
            "<<x, {<<0, 1>>, <<1, TRUE>>}>>",
            Some(Decline::Incomparable),
        ),
        ("<<x, {{1}, {TRUE, FALSE}}>>", Some(Decline::Incomparable)),
        // in this order TLC places x after M and never compares it with T
        (
            "{T, M, x}",
            Some(Decline::Identity(
                "a set of members TLC may compare by receiver",
            )),
        ),
        // no set is sorted
        ("<<x, TRUE \\in {TRUE, x}>>", None),
        ("<<x, {T, M}>>", None),
    ] {
        for b in ["jit", "interp", AUTO_COLD] {
            for (run, (code, report)) in check_modes(&fingerprinted(v), FINGERPRINTED, &[], b) {
                let at = format!("{v} on {run}");
                if let (Some(why), "jit") = (declined, b) {
                    assert_declined(&at, code, &report, why);
                    continue;
                }
                assert_eq!(code, Some(0), "{at}: {report}");
                assert_eq!(counts(&report), (6, 4, 2), "{at}: {report}");
            }
        }
    }
}

/// A state kept under a VIEW still holds its sets as its step built them, here unions of model
/// values nothing has listed. TLC `-workers 1` exits 12 with 5 states generated, 5 distinct,
/// depth 3, and prints the three states. Recovering them compares values, not forms: TLC's walk
/// builds the same states, so a difference in form is no other state
#[test]
fn a_trace_through_unlisted_sets_is_recovered_under_a_view() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_module(
        dir.path(),
        "HiddenCount",
        "EXTENDS Naturals\nCONSTANT S\nVARIABLES s, n\n\
         Init == s = {} /\\ n = 0\n\
         Next == \\E v \\in S \\ s : s' = s \\cup {v} /\\ n' = n + 1\n\
         V == s\nI == n < 2",
    );
    let config = dir.path().join("HiddenCount.cfg");
    for set in ["{a, b, c}", "{1, 2, 3}", "{\"a\", \"b\", \"c\"}"] {
        let cfg = format!("CONSTANT S = {set}\nINIT Init\nNEXT Next\nINVARIANT I\nVIEW V\n");
        std::fs::write(&config, cfg).unwrap();
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let at = format!("{b} {set}");
            let tla = dir.path().join("HiddenCount.tla");
            let (code, report) = check(&tla, &config, b, &[]);
            assert_eq!(code, Some(12), "{at}: {report}");
            assert_eq!(counts(&report), (5, 5, 3), "{at}: {report}");
            assert_eq!(report["violation"]["property"], "I", "{at}: {report}");
            let trace = report["trace"].as_array().expect("a trace");
            let held = |s: &Value| {
                (
                    s["vars"]["s"].as_array().unwrap().len(),
                    s["vars"]["n"].clone(),
                )
            };
            let held: Vec<_> = trace.iter().map(held).collect();
            assert_eq!(
                held,
                [(0, json!(0)), (1, json!(1)), (2, json!(2))],
                "{at}: {report}"
            );
        }
    }
}
