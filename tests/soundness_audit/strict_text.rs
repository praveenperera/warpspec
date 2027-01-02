//! `ToString` against TLC's (TLC 2026.11.28). TLC's `ToString` lists a set it holds described
//! before it writes it and fails where listing or counting the set fails, as for
//! `ToString(Nat \ {x})`. Tier 0 once wrote such a set as an expression, as an error message
//! does, so the interpreter, a cold check and a fallback from a compiled refusal passed a spec
//! TLC stops on. Past TLC's enumBound, or for `SUBSET S` with 7 or more members in `S`, TLC
//! writes the expression in its own form, which the compiler can preserve

use crate::gen_error_class::Answer;
use crate::support::{
    Expect, Tlc, assert_every_run, assert_promoted, assert_report, for_each_fixture_run,
};

#[test]
fn to_string_of_a_set_tlc_cannot_list_is_tlcs_error_on_every_run() {
    let answer = Answer::new(75, (1, 1, 1)).trace(&["x = 0"]);
    for module in [
        "ToStringDynamic",
        "ToStringCupNat",
        "ToStringSubsetNat",
        "ToStringFunSetNat",
        "ToStringRecSetNat",
        "ToStringProductNat",
        "ToStringSeqDiff",
        "ToStringFunSetNonSet",
    ] {
        for_each_fixture_run(module, &[], |run, code, v| {
            let at = format!("{module} on {run:?}");
            answer.assert(&at, code, &v);
            assert_report(&at, code, v, &Tlc::Evaluation);
        });
        assert_promoted(module, &Tlc::Evaluation);
    }
}

#[test]
fn to_string_of_a_large_described_set_is_written_as_tlc_writes_it() {
    // the invariant compares each string with TLC's, so a listed set would fail it
    assert_every_run(
        "ToStringAsWritten",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    let v = assert_promoted("ToStringAsWritten", &Tlc::Passed((1, 2, 1)));
    assert_eq!(v["tier0"]["outcome"], "promoted", "{v}");
}
