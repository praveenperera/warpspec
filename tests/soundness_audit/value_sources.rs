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

/// What TLC says of an initial state it cannot sort, permute or fingerprint
#[derive(Clone, Copy)]
enum Unsettled {
    /// Exit 75, with the initial states it generated
    After(u64),
    /// Exit 255 and no counts, as printing the state fails too
    Unprintable,
}

/// Before TLC keeps a state it sorts every variable, one the VIEW leaves out too, and then
/// permutes and fingerprints it. The error that stops it counts the later initial states where
/// it leaves a value the second pass built, and an entry of a function built before the pass
/// is none
#[test]
fn an_initial_state_tlc_cannot_fingerprint_stops_as_tlc_does() {
    const OMITTED: &str = "VIEW X\n";
    const SYMMETRY: &str = "SYMMETRY Perms\n";
    for (f, setting, want) in [
        ("R", "", Unsettled::After(1)),
        ("<<R>>", "", Unsettled::After(2)),
        ("<<R>>", SYMMETRY, Unsettled::After(2)),
        ("<<B>>", "", Unsettled::After(2)),
        ("<<B>>", SYMMETRY, Unsettled::After(1)),
        (r"[i \in Nat |-> 1]", "", Unsettled::After(1)),
        (
            r#"[N EXCEPT ![1] = {1, "a"}]"#,
            OMITTED,
            Unsettled::After(2),
        ),
        (r#"{1, "a"}"#, OMITTED, Unsettled::Unprintable),
        (r#"SUBSET {1, "a"}"#, "", Unsettled::Unprintable),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLES f, x
Perms == Permutations({{p1, p2}})
X == x
R[i \in 0..2] == IF i = 0 THEN 1 \div 0 ELSE R[i - 1]
B[i \in 0..2] == IF i = 0 THEN {{1, "a"}} ELSE B[i - 1]
N[i \in 0..2] == IF i = 0 THEN p1 ELSE N[i - 1]
Init == x \in 0..1 /\ f = {f}
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED f
====
"#
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANTS p1 = p1 p2 = p2\n{setting}"
        );
        for (run, code, report) in check_every_run(&tla, &cfg, &[], &[]) {
            let at = format!("{f} under {setting:?} on {run:?}");
            let declines = match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => false,
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => code == Some(1),
            };
            if declines {
                assert_report(&at, code, report, &Tlc::Unsupported);
                continue;
            }
            match want {
                Unsettled::After(generated) => {
                    assert_eq!(code, Some(75), "{at}: {report}");
                    let totals = stop_totals(&report);
                    assert_eq!(totals["generated"], generated, "{at}: {report}");
                    assert_eq!(totals["distinct"], 0, "{at}: {report}");
                }
                Unsettled::Unprintable => {
                    assert_eq!(code, Some(255), "{at}: {report}");
                    assert!(report["violation"].is_null(), "{at}: {report}");
                }
            }
        }
    }
}

/// An error certain on the first initial state, out of a value that leaves open whether TLC's
/// second pass built it. Every engine that answers reports the error with no totals, not its
/// own count or 0
#[test]
fn an_error_whose_later_states_are_undecided_has_no_totals() {
    for (s, view, held, generated) in [
        ("<<1>>", "UNION {1, s}", json!([1]), 2),
        ("<<1>>", "{s, {1, s}}", json!([1]), 2),
        (
            "{1}",
            r"\E S \in {{s}, {s, <<2>>}} : 1 \in S",
            json!([1]),
            1,
        ),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers
CONSTANTS A, B
VARIABLES k, s
Init == k \in {{A, B}} /\ s = {s}
Next == UNCHANGED <<k, s>>
Shown == <<k, {view}>>
====
"
        );
        let cfg = "INIT Init\nNEXT Next\nVIEW Shown\nCHECK_DEADLOCK FALSE\n\
                   CONSTANTS A = A B = B\n";
        for (run, code, report) in check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{view} on {run:?}, where TLC generates {generated}");
            let compiled = match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => false,
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => true,
            };
            assert_eq!(code, Some(if compiled { 1 } else { 75 }), "{at}: {report}");
            let result = if compiled { "stopped" } else { "error" };
            assert_eq!(report["result"], result, "{at}: {report}");
            for totals in ["stats", "stopped_bfs", "compiled_bfs"] {
                assert!(report[totals].is_null(), "{totals} on {at}: {report}");
            }
            if compiled {
                assert!(report["trace"].is_null(), "{at}: {report}");
                continue;
            }
            assert_eq!(report["error"]["kind"], "init_evaluation", "{at}: {report}");
            assert_eq!(report["trace"].as_array().map(Vec::len), Some(1), "{at}");
            assert_eq!(
                report["trace"][0]["vars"],
                json!({"k": "A", "s": held}),
                "{at}"
            );
            let notes = report["notes"].as_array().expect("notes");
            let said = (notes.iter().filter_map(|note| note.as_str()))
                .any(|note| note.starts_with("State counts are unknown."));
            assert!(said, "{at}: {report}");
        }
    }
}
