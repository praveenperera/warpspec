//! TLC prints a state's set by sorting it and printing each member, and prints a function it
//! can convert by its entries. A set enumeration, union, powerset or product holding lazy
//! functions once stopped every backend with a refusal where TLC prints the state and its
//! error. TLC 2026.11.28 gives every answer here

use serde_json::Value;

use crate::support::{BACKENDS, check_modes, stopped_counts};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The runs of a model whose invariant has no true CASE arm at its one initial state, where
/// `init` gives `var0` its value
fn runs(init: &str) -> Vec<(String, (Option<i32>, Value))> {
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLES var0, step\n\
         F == [x \\in {{\"v1\"}} |-> \"1\"]\n\
         Init == var0 {init} /\\ step = 0\n\
         Next == step < 1 /\\ step' = step + 1 /\\ var0' = var0\n\
         Inv == CASE step > 3 -> TRUE\n====\n"
    );
    (BACKENDS.into_iter().chain(["interp"]))
        .flat_map(|backend| check_modes(&tla, CFG, &[], backend))
        .collect()
}

fn assert_shown(init: &str, shown: &str) {
    for (mode, (code, v)) in runs(init) {
        let at = format!("{init} on {mode}: {v}");
        assert_eq!(code, Some(75), "{at}");
        assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}");
        let trace = v["trace"].as_array().unwrap_or_else(|| panic!("{at}"));
        assert_eq!(trace.len(), 1, "{at}");
        assert_eq!(trace[0]["tla"]["var0"], shown, "{at}");
    }
}

#[test]
fn an_applied_tuples_set_of_functions_is_shown() {
    assert_shown(r"\in <<{{<<F>>}}>>[1]", r#"{<<[v1 |-> "1"]>>}"#);
}

#[test]
fn a_set_of_functions_is_shown_sorted_and_without_repeats() {
    assert_shown(
        r#"\in <<{{F, [x \in {"v0"} |-> "2"], F}}>>[1]"#,
        r#"{[v1 |-> "1"], [v0 |-> "2"]}"#,
    );
}

#[test]
fn functions_inside_a_functions_entries_are_shown() {
    assert_shown(
        r"= <<{[x \in 1..2 |-> {[y \in {x} |-> y]}]}>>[1]",
        "{<<{<<1>>}, {(2 :> 2)}>>}",
    );
}

#[test]
fn lazy_sets_over_functions_are_shown_listed() {
    assert_shown(
        r#"= <<{<<F>>} \cup {<<[x \in {"a"} |-> 1]>>}>>[1]"#,
        r#"{<<[a |-> 1]>>, <<[v1 |-> "1"]>>}"#,
    );
    assert_shown("= <<SUBSET {F}>>[1]", r#"{{}, {[v1 |-> "1"]}}"#);
    assert_shown(r"= <<{<<F>>} \X {1}>>[1]", r#"{<<<<[v1 |-> "1"]>>, 1>>}"#);
}

/// TLC prints the infinite function as the lambda it was written as, which warpspec does not
/// keep, so it stops without any part of an answer
#[test]
fn an_infinite_function_in_a_set_is_refused() {
    for (mode, (code, v)) in runs(r"\in <<{{[x \in Nat |-> x]}}>>[1]") {
        assert_eq!(code, Some(1), "{mode}: {v}");
        assert!(v["trace"].is_null(), "{mode}: {v}");
        assert!(v["violation"].is_null(), "{mode}: {v}");
    }
}
