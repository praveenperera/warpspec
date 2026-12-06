//! The SPECIFICATION's conjuncts as TLC reads them at startup (`processConfigSpec`, TLC
//! 2026.11.28): it follows a LET to its body and an operator's application to its body with
//! the arguments in place, splits the conjunctions it reaches, and stops with exit 151 on a
//! FALSE or a FALSE constant there, while a part of state level joins the initial predicate.
//! Tier 0 once put `LET F == FALSE IN F` and `Id(FALSE)` in Init whole, searched no initial
//! state and passed where TLC stops, and the compiled tiers passed them beside an invariant

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn a_false_conjunct_behind_let_or_an_application_stops_as_tlc_stops() {
    fn tier0(want: Tlc<'_>) -> Expect<'_> {
        Expect {
            tier0: want,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        }
    }
    for (module, name) in [
        ("SpecLetFalse", "FALSE"),
        ("SpecIdFalse", "FALSE"),
        ("SpecLetSplitFalse", "FALSE"),
        ("SpecLetConstFalse", "C"),
        ("SpecLetFalseTyped", "FALSE"),
        ("SpecIdFalseTyped", "FALSE"),
    ] {
        let message = format!("The spec is trivially false because {name} is false.");
        assert_every_run(module, &[], &tier0(Tlc::Config(&message)));
        assert_promoted(module, &Tlc::Config(&message));
    }
    // a LET of state level is an initial predicate whole: its FALSE leaves no initial state
    assert_every_run("SpecLetStateFalse", &[], &tier0(Tlc::Passed((0, 0, 0))));
    // Id(3) is an initial predicate that is not a Boolean
    assert_every_run("SpecIdNum", &[], &tier0(Tlc::InitEvaluation));
    // the TRUE part is dropped and the state part joins Init
    assert_every_run(
        "SpecLetSplitTrue",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    // TLC words a constant that is not a Boolean its own way, so every tier refuses it
    assert_every_run("SpecLetConstNum", &[], &Expect::everywhere(Tlc::Refused));
}
