//! The SPECIFICATION's conjuncts as TLC reads them at startup (`processConfigSpec`, TLC
//! 2026.11.28): it follows a LET to its body and an operator's application to its body with
//! the arguments in place, splits the conjunctions it reaches, and stops with exit 151 on a
//! FALSE or a FALSE constant there, while a part of state level joins the initial predicate.
//! Tier 0 once put `LET F == FALSE IN F` and `Id(FALSE)` in Init whole, searched no initial
//! state and passed where TLC stops, and the compiled tiers passed them beside an invariant;
//! the generator now splits the SPECIFICATION as TLC does too. TLC's lookup of a LET
//! definition whose body is a numeral or a string is the value its startup gave the literal,
//! which cannot be a spec (exit 151); tier 0 once read the literal as an initial predicate
//! and exited 75, and the compiled tiers refused it

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted, assert_tlc_adapter};

#[test]
fn a_false_conjunct_behind_let_or_an_application_stops_as_tlc_stops() {
    for (module, name) in [
        ("SpecLetFalse", "FALSE"),
        ("SpecIdFalse", "FALSE"),
        ("SpecLetSplitFalse", "FALSE"),
        ("SpecLetConstFalse", "C"),
        ("SpecLetFalseTyped", "FALSE"),
        ("SpecIdFalseTyped", "FALSE"),
    ] {
        let message = format!("The spec is trivially false because {name} is false.");
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Config(&message)));
        assert_promoted(module, &Tlc::Config(&message));
    }
    // a LET of state level is an initial predicate whole: its FALSE leaves no initial state,
    // where the compiled tiers find no type for x and refuse
    assert_every_run(
        "SpecLetStateFalse",
        &[],
        &Expect {
            tier0: Tlc::Passed((0, 0, 0)),
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    // Id(3) is an initial predicate that is not a Boolean
    assert_every_run(
        "SpecIdNum",
        &[],
        &Expect {
            tier0: Tlc::InitEvaluation,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    // the TRUE part is dropped and the state part joins Init
    assert_every_run(
        "SpecLetSplitTrue",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    // TLC stops on N, which is not a Boolean, with its own words (exit 151); tier 0 refuses
    // it, so a cold default check gets the compiled tiers' answer
    assert_every_run(
        "SpecLetConstNum",
        &[],
        &Expect {
            tier0: Tlc::Refused,
            compiled: Tlc::Config("The operator N, which equals 3, cannot be used as a spec"),
            compact: Tlc::Config("The operator N, which equals 3, cannot be used as a spec"),
        },
    );
}

#[test]
fn a_let_literal_in_the_specification_is_tlcs_cfg_error() {
    for (module, message) in [
        (
            "SpecLetCfg",
            "The operator C, which equals 4, cannot be used as a spec",
        ),
        (
            "SpecLetStr",
            "The operator S, which equals \"s\", cannot be used as a spec",
        ),
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Config(message)));
        assert_promoted(module, &Tlc::Config(message));
        assert_tlc_adapter(module, 151, &[message]);
    }
    // a LET definition of `1 + 3` is no literal, so TLC reads it through to an initial
    // predicate that is not a Boolean (exit 75), where the compiled tiers find no type for x
    assert_every_run(
        "SpecLetSum",
        &[],
        &Expect {
            tier0: Tlc::InitEvaluation,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
}
