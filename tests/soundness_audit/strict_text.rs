//! `ToString` against TLC's (TLC 2026.11.28). TLC's `ToString` lists a set it holds described
//! before it writes it and fails where listing or counting the set fails, as for
//! `ToString(Nat \ {x})`. Tier 0 once wrote such a set as an expression, as an error message
//! does, so the interpreter, a cold check and a fallback from a compiled refusal passed a spec
//! TLC stops on. Past TLC's enumBound, or for `SUBSET S` with 7 or more members in `S`, TLC
//! writes the expression in its own form, which the generator refuses rather than list

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn to_string_of_a_set_tlc_cannot_list_is_tlcs_error_on_every_run() {
    // `Nat \ {x}` depends on the state, which the generator refuses, so tier 0 answers on
    // the default backend whether cold, warm or promoted
    let tier0_answers = Expect {
        tier0: Tlc::Evaluation,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    assert_every_run("ToStringDynamic", &[], &tier0_answers);
    let v = assert_promoted("ToStringDynamic", &Tlc::Evaluation);
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    for module in [
        "ToStringCupNat",
        "ToStringSubsetNat",
        "ToStringFunSetNat",
        "ToStringRecSetNat",
        "ToStringProductNat",
        "ToStringSeqDiff",
        "ToStringFunSetNonSet",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
}

#[test]
fn to_string_of_a_large_described_set_is_written_as_tlc_writes_it_or_refused() {
    // the invariant compares each string with TLC's, so a listed set would fail it
    let tier0_answers = Expect {
        tier0: Tlc::Passed((1, 2, 1)),
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    assert_every_run("ToStringAsWritten", &[], &tier0_answers);
    let v = assert_promoted("ToStringAsWritten", &Tlc::Passed((1, 2, 1)));
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
}
