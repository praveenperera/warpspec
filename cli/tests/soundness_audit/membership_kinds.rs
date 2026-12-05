//! Membership of a value TLC cannot compare with a set's members (TLC 2026.11.28). TLC tests a
//! value against `Nat`, `Int`, `STRING`, a nonempty interval or a listed set only when it is
//! of the members' kind or an untyped model value, and stops otherwise, as on
//! `FALSE \in 0..1000001`. The generator once answered FALSE, so the compiled tiers and a warm
//! check passed where TLC and a cold check stopped, and it still did for a value it knew while
//! compiling, as each state of `Init` is (`InitPredicateListed`)

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn a_value_of_another_kind_is_tlcs_error_on_every_run() {
    for module in [
        "IntervalKind",
        "NatKind",
        "StringKind",
        "EnumIntervalKind",
        "ListedKindBool",
        "ListedKindInt",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    // Init itself tests 2 against {"a"}, where the generator knows each value while compiling
    assert_every_run(
        "InitPredicateListed",
        &[],
        &Expect::everywhere(Tlc::InitEvaluation),
    );
    assert_promoted("InitPredicateListed", &Tlc::InitEvaluation);
    // where a disjunct before it holds, TLC never tests 1 against {"a"}, as once every
    // variable is assigned it evaluates the rest of Init as a Boolean
    assert_every_run(
        "InitShortCircuit",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    assert_promoted("InitShortCircuit", &Tlc::Passed((1, 2, 1)));
    // an empty interval holds no value, which TLC answers without comparing; tier 0, which
    // cannot tell how TLC built the set, refuses it
    let compiled_answers = Expect {
        tier0: Tlc::Refused,
        compiled: Tlc::Passed((2, 4, 1)),
        compact: Tlc::Passed((2, 4, 1)),
    };
    assert_every_run("EmptyIntervalKind", &[], &compiled_answers);
    // TLC puts the Reducible operand first in `Nat \cup {"hello"}`, so `0 \in` and `\cap {0}`
    // fail with TLC's comparison error (exit 75), while `"hello" \in` and `0 \in (Nat \cup STRING)`
    // pass on every backend and under forced promotion
    let tier0_only_eval = Expect {
        tier0: Tlc::Evaluation,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    assert_every_run("UnionBlocks", &[], &tier0_only_eval);
    assert_promoted("UnionBlocks", &Tlc::Evaluation);
    assert_every_run("UnionBlocksIn", &[], &Expect::everywhere(Tlc::Evaluation));
    assert_promoted("UnionBlocksIn", &Tlc::Evaluation);
    for module in ["UnionBlocksHi", "UnionBlocksNatStr"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
        assert_promoted(module, &Tlc::Passed((1, 2, 1)));
    }
}

/// A set enumeration of several kinds, which TLC cannot sort, is searched in the order
/// written, each member asked to equal the value until one does, wherever a definition, a
/// LET or an argument names it: TLC keeps a definition's value only once it sorts it. Tier 0
/// once sorted a named set and refused it, and the generator, which lists sets sorted,
/// answered FALSE or TRUE where TLC stops on a member it reaches first
#[test]
fn a_set_tlc_cannot_sort_is_searched_as_written() {
    for module in ["NamedMixed", "LetMixed", "ArgMixed"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
        assert_promoted(module, &Tlc::Passed((1, 2, 1)));
    }
    let first = [serde_json::json!({"x": 0})];
    // `2 \in {1, "a"}`, `"a" \in S` with S == {1, "a"}, and `<<"a">> \in {<<1>>}`
    for module in ["MixedStop", "NamedMixedStop", "NestedKindStop"] {
        let want = Tlc::Successor(75, "next_evaluation", &first);
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
    // x \in {0, 1, "a"} holds for 0 and 1 and stops TLC at x = 2
    let trace = [0, 1, 2].map(|x| serde_json::json!({ "x": x }));
    let want = Tlc::Successor(75, "next_evaluation", &trace);
    assert_every_run("RuntimeMixedStop", &[], &Expect::everywhere(want));
    assert_promoted("RuntimeMixedStop", &want);
}

/// A set enumeration TLC builds in each state is never sorted, so `x \in {...}` compares
/// its members as written even where they read the state, stopping on a member of another
/// kind, inside a tuple too, unless one before it equals `x`. The compiled tiers once passed
/// `x \notin {1, s}` for a string `s` and `<<x>> \notin {<<1>>, <<s>>}`, where TLC stops
#[test]
fn a_set_built_from_the_state_is_searched_as_written() {
    // `x \notin {1, s}`, `x \notin {s, "c"}` and `<<x>> \notin {<<1>>, <<s>>}` on x = 0,
    // s = "a"
    for module in ["StateMixed", "StateKindTail", "StateTupleMixed"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    // `x \in {x, s}` finds x before it reaches s
    assert_every_run(
        "StateFoundFirst",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    // `x' \notin {x, x' = 1}` compares 1 with 0, then with TRUE
    let first = [serde_json::json!({"x": 0})];
    let want = Tlc::Successor(75, "next_evaluation", &first);
    assert_every_run("StateNextMixed", &[], &Expect::everywhere(want));
    assert_promoted("StateNextMixed", &want);
}

/// TLC normalizes every cfg value before it evaluates anything, so a cfg set it cannot sort,
/// such as `{1_x, 2_x}` of two differently typed model values, stops it with exit 255 even
/// where the spec never reads it. The generator once compiled such a spec and passed it
#[test]
fn a_cfg_set_tlc_cannot_sort_is_refused_on_every_run() {
    assert_every_run("CfgUnsortable", &[], &Expect::everywhere(Tlc::Refused));
}
