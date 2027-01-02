//! How many initial states TLC counts where an invariant fails to evaluate on the first. Its
//! second pass over `Init` goes past an error raised on a tuple, record or set that pass built,
//! counting the states after it, and stops at any other. Equality raises through each part of
//! the left value around the two it cannot compare. Every answer is TLC's (tla2tools.jar, one
//! worker), and a count of the other kind fails

use crate::support::{Run, Tlc, assert_report, check_every_run, stop_totals};
use serde_json::json;

/// How `Init` comes by `s`, an invariant that fails to evaluate on it, the states TLC generates
/// and the value of `s` in the state it prints
struct Case {
    init: &'static str,
    invariant: &'static str,
    generated: u64,
    s: &'static str,
}

const fn case(
    init: &'static str,
    invariant: &'static str,
    generated: u64,
    s: &'static str,
) -> Case {
    Case {
        init,
        invariant,
        generated,
        s,
    }
}

const UPDATE: &str = "[s EXCEPT ![k] = @] = s";

const CASES: [Case; 15] = [
    case("s = <<0>>", UPDATE, 2, "[0]"),
    case("s = S0", UPDATE, 1, "[0]"),
    case("s = Append(<<0>>, 1)", UPDATE, 1, "[0, 1]"),
    case(r"s = <<>> \o <<0>>", UPDATE, 2, "[0]"),
    case("s = Id(<<0>>)", "s[k] = 0", 2, "[0]"),
    case("s = <<<<0>>>>[1]", UPDATE, 2, "[0]"),
    case("s = <<S0, Id(<<0>>)>>", "s[1][k] = 0", 1, "[[0], [0]]"),
    // no function keeps a source, and a tuple in one does
    case("s = [i \\in {1} |-> <<0>>]", "s[1][k] = 0", 2, "[[0]]"),
    case("s = <<0>>", r#"s /= <<"a">>"#, 2, "[0]"),
    case(
        r"s = [i \in {1} |-> <<0>>]",
        r#"s /= [i \in {1} |-> <<"a">>]"#,
        2,
        "[[0]]",
    ),
    case(
        r"s = [i \in {1} |-> S0]",
        r#"s /= [i \in {1} |-> <<"a">>]"#,
        1,
        "[[0]]",
    ),
    case(
        r"s \in [1..1 -> {<<0>>}]",
        r#"s /= [i \in {1} |-> <<"a">>]"#,
        2,
        "[[0]]",
    ),
    // a sorted set asks the element tested, and the constant set holds no source
    case("s = M0", r#"<<"a">> \notin s"#, 2, "[[0]]"),
    case("s = M0", r#"ST \notin s"#, 1, "[[0]]"),
    case("s = S0", r#"s \notin {<<"a">>}"#, 2, "[0]"),
];

#[test]
fn a_failing_initial_state_counts_the_later_ones_tlc_counts() {
    for Case {
        init,
        invariant,
        generated,
        s,
    } in &CASES
    {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Integers, Sequences
CONSTANTS A, B
VARIABLES k, s
S0 == <<0>>
M0 == {{<<0>>}}
ST == <<"a">>
Id(x) == x
Init == k \in {{A, B}} /\ {init}
Next == UNCHANGED <<k, s>>
Inv == {invariant}
====
"#
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n\
                   CONSTANTS A = A B = B\n";
        for (run, code, report) in check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{init} under {invariant} on {run:?}");
            let declines = match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => false,
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => code == Some(1),
            };
            if declines {
                assert_report(&at, code, report, &Tlc::Unsupported);
                continue;
            }
            let report = assert_report(&at, code, report, &Tlc::Evaluation);
            let totals = stop_totals(&report);
            assert_eq!(totals["generated"], *generated, "{at}: {report}");
            assert_eq!(totals["distinct"], 1, "{at}: {report}");
            let s: serde_json::Value = serde_json::from_str(s).expect("the value of s");
            let trace = report["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 1, "{at}: {report}");
            assert_eq!(trace[0]["vars"], json!({ "k": "A", "s": s }), "{at}");
        }
    }
}
