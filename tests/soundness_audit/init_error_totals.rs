//! What a check reports after an evaluation error on an initial state. TLC's second pass over
//! `Init` stops at a `RuntimeException`, and goes past a `FingerprintException`, counting every
//! later initial state. A value's operation raises the second where its call-stack tool gave the
//! value a source. It gives one to the tuples, records and sets the pass builds and to what
//! `\cup` and `DOMAIN` return, and none to a function it builds. So an error a function raises
//! itself, or one of its scalar or function parts does, has the same totals however the spec is
//! written, unless `{} \cup f` returned the function. One leaving through a tuple, record or set
//! can change when the set holding it is named in a definition, which TLC computes at startup
//! with no source.
//!
//! Every case was checked with TLC 2026.11.28 twice, with Init's set written in place and named.
//! The interpreter and the default check give TLC's answer for each. Checks stopped on functions whose totals never move, and answered with
//! the totals of an unsourced value where a tuple inside a function raises the error. The whole
//! table runs in `crates/interp/tests/init_error_totals.rs`, and these on every engine

use serde_json::Value;

use crate::harness::counts;
use crate::support::{Run, Tlc, assert_report, check_every_run};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// Module `M` whose `x` starts in `set`, written in Init or `named` in a definition
fn module(set: &str, inv: &str, named: bool) -> String {
    let (definition, init) = match named {
        true => (format!("S == {set}\n"), "S"),
        false => (String::new(), set),
    };
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\n{definition}\
         Init == x \\in {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

/// Asserts a run of `at` reports the error on an initial state with the distinct and generated
/// totals `want`
fn assert_totals(at: &str, code: Option<i32>, v: &Value, want: (u64, u64)) {
    assert_report(at, code, v.clone(), &Tlc::Evaluation);
    assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
    let (distinct, generated) = want;
    assert_eq!(counts(v), (distinct, generated, 1), "{at}: {v}");
}

/// Asserts a run of `at` stopped with a typed refusal and no part of an answer
fn assert_refused(at: &str, code: Option<i32>, v: &Value) {
    // the value core's own refusals, such as a comparison of unlike keys, are `unsettled`
    if v["error"]["reason"] != "unsettled" {
        assert_report(at, code, v.clone(), &Tlc::Unsupported);
        return;
    }
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    for answer in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
        assert!(
            v[answer].is_null(),
            "{answer} is part of an answer: {at}: {v}"
        );
    }
}

/// Checks the case on every run with its set written in place and named. The interpreter and the
/// default check give `want`, and a forced compiled run gives the same or refuses for a reason of
/// its own
fn check(name: &str, set: &str, inv: &str, want: [(u64, u64); 2]) {
    for (named, want) in [false, true].into_iter().zip(want) {
        for (run, code, v) in check_every_run(&module(set, inv, named), CFG, &[], &[]) {
            let at = format!(
                "{name} with its set {} on {run:?}",
                ["in place", "named"][usize::from(named)]
            );
            match run {
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc if code == Some(1) => {
                    assert_refused(&at, code, &v);
                }
                _ => assert_totals(&at, code, &v, want),
            }
        }
    }
}

/// The case has TLC's totals `want`, distinct then generated, however its set is written
fn stays(name: &str, set: &str, inv: &str, want: (u64, u64)) {
    check(name, set, inv, [want; 2]);
}

/// The functions `(0 :> 1)` and `(0 :> 2)`
const FUNCTIONS: &str = r"{[i \in {0} |-> 1], [i \in {0} |-> 2]}";

/// A function refuses a key, a comparison or an update itself, or a scalar part of it does
#[test]
fn an_error_a_function_raises_has_tlcs_totals() {
    let three = r"{[i \in {0} |-> 1], [i \in {0} |-> 2], [i \in {0} |-> 3]}";
    stays("a missing key", three, "x[0] /= 2 \\/ x[9] = 0", (2, 2));
    let value = r#"x = [i \in {0} |-> "a"]"#;
    stays("a value", FUNCTIONS, value, (1, 1));
    let update = r#"[x EXCEPT !["a"] = 1] = x"#;
    stays("an update", FUNCTIONS, update, (1, 1));
    // the method's own error replaces the one a record it compares raises through its source
    let combined = "((<<1, 2>> :> 1) @@ ([a |-> 0] :> 2)) # x";
    stays("a combination", three, combined, (1, 1));
}

/// A tuple inside the function holds a source where the pass built it, which the check took for
/// none
#[test]
fn an_error_a_tuple_inside_a_function_raises_counts_by_where_it_was_built() {
    let of_tuples = r"{[i \in {0} |-> <<1>>], [i \in {0} |-> <<2>>]}";
    let value = r#"x = [i \in {0} |-> <<"a">>]"#;
    check("a tuple value", of_tuples, value, [(1, 2), (1, 1)]);
    let keys = r"{[i \in {<<0>>} |-> 1], [i \in {<<1>>} |-> 1]}";
    let inv = r#"x = [i \in {<<"a">>} |-> 1]"#;
    check("a tuple key", keys, inv, [(1, 2), (1, 1)]);
}

/// TLC sorts a function's keys as it builds one, and a record refuses a tuple there. The check
/// passed
#[test]
fn a_function_on_keys_tlc_cannot_sort_is_an_error() {
    let inv = r"[k \in {[a |-> 0], <<1, 2>>} |-> 0] # [k \in {1} |-> 0]";
    stays("unsorted keys", "{1, 2}", inv, (1, 2));
}

/// `{} \cup f` returns `f` itself with a source, so its error counts every initial state. The
/// check counted to the failing one
#[test]
fn an_error_a_function_a_union_returned_raises_counts_every_state() {
    let three = r"{[i \in {5, 6} |-> k] : k \in 1..3}";
    let inv = r#"({} \cup x) = [i \in {5, 6} |-> "a"]"#;
    stays("a returned function", three, inv, (1, 3));
}

/// A recursive function keeps the functions its entries build unbuilt, whose keys TLC then never
/// sorts. The check reported the error of that sort
#[test]
fn a_function_held_unbuilt_sorts_no_keys() {
    let inv = r"LET h[i \in {1, 2}] == IF i = 1 THEN [k \in {[a |-> 0], <<1, 2>>} |-> x] ELSE h[1] IN h # <<>>";
    for named in [false, true] {
        for (run, code, v) in check_every_run(&module("1..3", inv, named), CFG, &[], &[]) {
            let at = format!("named: {named} on {run:?}");
            match run {
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc if code == Some(1) => {
                    assert_refused(&at, code, &v);
                }
                _ => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(counts(&v), (3, 6, 1), "{at}: {v}");
                }
            }
        }
    }
}

/// A scalar of a set refuses a value of another kind itself, and TLC refuses a cast to an integer
/// before it runs a value's operation
#[test]
fn an_error_no_source_reaches_stops_the_count() {
    let subsets = r"{s \in SUBSET (1..3) : s /= {}}";
    stays("two sets", subsets, r#"x = {"a"}"#, (1, 1));
    stays("a sum", FUNCTIONS, "x + 1 = 2", (1, 1));
    stays(
        "an updated record",
        "[a : 1..3]",
        "[x EXCEPT !.a = 1] = 5",
        (1, 1),
    );
}

/// TLC fails printing `SUBSET f` for a function `f`, through the source of that set. The check
/// took it for a set TLC prints and counted to the failing state
#[test]
fn an_error_printing_a_subset_counts_every_state() {
    let inv = r"\A y \in {1} : y = SUBSET x";
    stays("a subset of a function", "[{5} -> 1..3]", inv, (1, 3));
}

/// TLC makes the parts a set of functions, records or tuples lists, and the tuple a function of
/// several arguments is applied to, with no source. The check stopped on each
#[test]
fn a_value_tlc_makes_with_no_source_stops_the_count() {
    stays("a part", "[1..2 -> SUBSET {1, 2}]", "x[1] = 5", (1, 1));
    let messages = "[msgs : SUBSET [to : 1..2], n : 1..2]";
    let named = r"\A m \in x.msgs : m = 5";
    stays("a bound name", messages, named, (3, 3));
    let table = r"{[i, j \in 1..2 |-> k] : k \in 0..2}";
    stays("a pair key", table, "x[1] = 0", (1, 1));
}

/// `EXCEPT` at a key a tuple does not hold fails through the source of that tuple, which the pass
/// built where Init holds the set and startup built where a definition does. The check counted one
/// state for both
#[test]
fn an_update_of_a_tuple_counts_by_where_it_was_built() {
    let update = r#"[x EXCEPT !["a"] = 1] = x"#;
    check("an update", "{<<1>>, <<2>>}", update, [(1, 2), (1, 1)]);
}

/// TLC keeps a filter or a function constructor over a value that is no set lazy, and it holds no
/// source where a later operation lists or applies it. The check stopped where the other operand
/// did hold one, and on most uses of such a function
#[test]
fn a_closure_over_no_set_raises_with_no_source() {
    let function = r"[i \in x |-> i]";
    stays("applied", "1..3", &format!("{function}[9] = 1"), (1, 1));
    stays("compared", "1..3", &format!("{function} = 5"), (1, 1));
    let filter = r"{i \in x : i = 1}";
    stays("its own", "1..3", &format!("{filter} = {{9}}"), (1, 1));
    stays(
        "the left operand's",
        "1..3",
        &format!("{{9}} = {filter}"),
        (1, 3),
    );
}

/// A Java method prints an argument it refuses, a filter it cannot list as written, and
/// `ToString` fails listing it. The check stopped on each
#[test]
fn a_java_method_refusing_an_unlisted_filter_stops_the_count() {
    let filter = r"{i \in x : i = 1}";
    stays("a length", "1..3", &format!("Len({filter}) = 1"), (1, 1));
    let text = format!(r#"ToString(<<{filter}>>) = "a""#);
    stays("its text", "1..3", &text, (1, 1));
    stays("its print", "1..3", &format!("PrintT({filter})"), (1, 1));
}

/// TLC compares a function it kept unbuilt through the one it builds, whose values hold a source.
/// The check counted to the failing state where TLC counts every state
#[test]
fn a_value_an_unbuilt_function_gives_keeps_its_source() {
    let unbuilt = r"[i \in SUBSET {1} |-> <<1>>] = [i \in SUBSET {1} |-> 5]";
    stays("an unbuilt function", "1..2", unbuilt, (1, 2));
}

/// `\cup` with an empty set gives a number a source, which every use of that object meets. TLC
/// makes each number from 0 to 9 once
#[test]
fn a_shared_number_keeps_the_source_a_union_gave_it() {
    let shared = r#"({} \cup 9) = 9 /\ UNION {{9}, {"a"}} = {}"#;
    stays("a number TLC keeps", "1..2", shared, (1, 2));
}

/// Which uses of a larger number are one object is not followed. The error is certain, so every
/// engine that answers reports it with no totals. TLC gives 1 distinct state of 1
#[test]
fn a_shared_number_that_may_hold_a_source_leaves_the_totals_unknown() {
    let shared = r#"({} \cup 10) = 10 /\ UNION {{10}, {"a"}} = {}"#;
    for named in [false, true] {
        for (run, code, v) in check_every_run(&module("1..2", shared, named), CFG, &[], &[]) {
            let at = format!("named {named} on {run:?}");
            match run {
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc if code == Some(1) => {
                    assert_refused(&at, code, &v);
                    continue;
                }
                _ => {
                    assert_report(&at, code, v.clone(), &Tlc::Evaluation);
                }
            }
            for totals in ["stats", "stopped_bfs", "compiled_bfs"] {
                assert!(v[totals].is_null(), "{totals} on {at}: {v}");
            }
            let notes = v["notes"].as_array().expect("notes");
            let said = (notes.iter().filter_map(|note| note.as_str()))
                .any(|note| note.starts_with("State counts are unknown."));
            assert!(said, "{at}: {v}");
        }
    }
}
