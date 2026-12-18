//! Which of its two level questions TLC asks where: SANY's level (`OpDefNode.getLevel`) for
//! an INVARIANT, which skips an argument or LET definition the body never reads, and its own
//! bound (`getLevelBound`) for a PROPERTY's `[]`, which counts every one; a tableau node
//! below temporal level is one atom at its parts' highest level (`LNConj.getLevel`), not
//! SANY's level of the node

use crate::support::{Verdict, assert_verdict, assert_verdicts};

/// The module `M` with `defs`, `x` counting 0 to 3 and round again
fn spec(defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nIgnore(a) == TRUE\n{defs}\n====\n"
    )
}

/// TLC: SANY's level of each is a state level, so TLC checks it as an invariant and finds
/// it violated at `x = 2` (exit 12), never reading the primed variable
#[test]
fn an_invariant_is_refused_only_by_what_its_body_reads() {
    use super::temporal_shape::{Expected, check_temporal_case};
    check_temporal_case(r"Op(L) ~> []<><<x' # x>>_x", "", Expected::Pass);
    check_temporal_case(r"Op(LAMBDA p : x) ~> []<><<x' # x>>_x", "", Expected::Pass);
    check_temporal_case(r"Op(L) ~> WF_x(x' = x)", "", Expected::Pass);
    check_temporal_case(r"Op(LC) ~> []<><<x' # x>>_x", "", Expected::Pass);
    check_temporal_case(r"FALSE ~> []<><<x' # x>>_x", "", Expected::Pass);
    check_temporal_case(r"Op(L) ~> []<>(x = 1)", "", Expected::Pass);
    for pred in ["Pred", "LAMBDA p : x = p"] {
        check_temporal_case(
            &format!("(SelectSeq(<<>>, {pred}) # <<>>) ~> []<><<x' # x>>_x"),
            "",
            Expected::TemporalError,
        );
    }
    for defs in ["Inv == Ignore(x') /\\ x < 2", "Inv == LET u == x' IN x < 2"] {
        assert_verdict(
            defs,
            &spec(defs),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &[],
            Verdict::Violated(12, "Inv"),
        );
    }
}

/// TLC bounds the LET's action level into the `[]`'s operand, so checks `P` as a temporal
/// property over the behavior rather than as an invariant: "Temporal property P was
/// violated" (exit 12) with 4 distinct states and 4 generated; `--compact` skips liveness
/// and explores the whole graph
#[test]
fn an_unused_let_counts_toward_a_property_bound() {
    let defs = "P == [](LET u == x' IN x < 2)";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Violated(12, "P"),
        Verdict::Ok(4, 5),
    );
}

/// TLC checks `[]P` in a PROPERTY as an invariant only where its bound on `P` is a state
/// level; `Hidden(x < 2)` counts the argument `Ignore` never reads, and TLC translates the
/// call at its body's level, an action, which it refuses under `[]` (exit 255)
#[test]
fn a_call_hiding_an_action_is_no_invariant() {
    let defs = "Hidden(ap) == ap /\\ Ignore(x')\nP == []Hidden(x < 2)";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Error(255),
        Verdict::Ok(4, 5),
    );
}

/// TLC keeps a negation below temporal level as one atom at its operand's level, an action
/// here, which it refuses under `[]` (exit 255)
#[test]
fn a_negated_action_part_stays_an_action() {
    let defs = "P == [](~(x < 2 /\\ Ignore(x')))";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Error(255),
        Verdict::Ok(4, 5),
    );
}

/// TLC takes a parameter bound to an argument at SANY's level of the argument, a state
/// level since `Ignore` reads nothing, so it checks `[]Wrap(...)` and finds it violated
/// (exit 12)
#[test]
fn a_parameter_is_its_arguments_sany_level() {
    let defs = "Wrap(p) == p\nP == []Wrap(x < 2 /\\ Ignore(x'))";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Violated(12, "P"),
        Verdict::Ok(4, 5),
    );
}

/// TLC translates `x < 2 /\ Ignore(x')` to one action atom, the highest level of its parts,
/// though SANY's level of the conjunction is a state level, and refuses the action under
/// `[]`: "Temporal formulas containing actions must be of forms <>[]A or []<>A." (exit 255)
#[test]
fn a_node_with_an_action_part_is_an_action_atom() {
    let defs = "P == [](x < 2 /\\ Ignore(x'))";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Error(255),
        Verdict::Ok(4, 5),
    );
}

/// TLC binds a LET definition as a definition, not an argument, and translates it at its
/// body's level, an action here, which it refuses under `[]` (exit 255)
#[test]
fn a_let_definition_is_its_bodys_translated_level() {
    for defs in [
        "P == [](LET u == x < 2 /\\ Ignore(x') IN u)",
        "P == [](LET u == x < 2 /\\ Ignore(x') IN ~u)",
    ] {
        assert_verdicts(
            defs,
            &spec(defs),
            "INIT Init\nNEXT Next\nPROPERTY P\n",
            &[],
            Verdict::Error(255),
            Verdict::Ok(4, 5),
        );
    }
}

/// A part TLC keeps as a state formula keeps its node at a state level, though TLC's bound
/// on the node counts an unused primed argument or LET definition: each holds (exit 0, 4
/// distinct, 5 generated), and its negation is violated (exit 12)
#[test]
fn a_kept_state_part_keeps_its_node_a_state_predicate() {
    for defs in [
        "Wrap(a) == Ignore(x)\nP == []Wrap(x')",
        "P == [](LET A == x' IN Ignore(x))",
        "P == [](Ignore(x) /\\ (LET A == x' IN TRUE))",
    ] {
        assert_verdict(
            defs,
            &spec(defs),
            "INIT Init\nNEXT Next\nPROPERTY P\n",
            &[],
            Verdict::Ok(4, 5),
        );
    }
    let defs = "P == [](~(LET A == x' IN Ignore(x)))";
    assert_verdicts(
        defs,
        &spec(defs),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        Verdict::Violated(12, "P"),
        Verdict::Ok(4, 5),
    );
}
