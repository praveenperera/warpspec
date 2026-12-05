//! A function's domain against TLC's (TLC 2026.11.28). TLC keeps the domain a function was
//! built on, an interval as `a..b` and any other set listed, and tier 0 once held every
//! function on `1..n` as a tuple, so `ToString(DOMAIN x)` printed `1..2` for
//! `[i \in {1, 2} |-> 0]` and passed an invariant TLC fails; the compiled tiers refuse
//! `ToString` of an integer set

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn a_function_keeps_the_form_of_the_domain_it_was_built_on() {
    let tier0_only = |want| Expect {
        tier0: want,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    // x = <<0, 0>> built on {1, 2}, whose domain TLC prints as {1, 2}
    let init = [json!({ "x": [0, 0] })];
    let cases = [
        ("DomainFalsePass", Tlc::Violated("Inv", &init)),
        ("DomainStyle", Tlc::Passed((1, 2, 1))),
        // every form TLC gives a domain, in constants and across a state's steps
        ("DomainForms", Tlc::Passed((4, 5, 4))),
    ];
    for (module, want) in cases {
        assert_every_run(module, &[], &tier0_only(want));
        assert_promoted(module, &want);
    }
}
