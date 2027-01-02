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

#[test]
fn higher_order_let_properties_preserve_the_operators_level() {
    use crate::gen_error_class::EVERY_BACKEND;
    use crate::support::{check, left_to_interpreter, stop_totals, write_spec};

    let dir = tempfile::tempdir().unwrap();
    for (name, formula, unsupported) in [
        ("Prop1", "LET P(v) == <>(x = v) IN []Apply(P, 1)", true),
        ("Prop2", "LET P(v) == x = v IN <>Apply(P, 1)", false),
        ("Prop3", "LET P(v) == <>(x = v) IN <>Apply(P, 1)", false),
        (
            "Rec",
            "LET RECURSIVE P(_) P(v) == IF v = 0 THEN x = 1 ELSE P(v-1) IN <>Apply(P, 1)",
            false,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Apply(Op(_), v) == Op(v)
{name} == {formula}
====
"
        );
        let cfg = format!("INIT Init\nNEXT Next\nPROPERTY {name}\nCHECK_DEADLOCK FALSE\n");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
        for b in EVERY_BACKEND {
            let (code, v) = check(&spec, &conf, b, &[]);
            if left_to_interpreter(name, (b, &[]), unsupported, code, &v) {
                continue;
            }
            if name == "Prop1" {
                assert_eq!(code, Some(75), "{b}: {v}");
                assert_eq!(v["error"]["kind"], "evaluation");
                assert_eq!(v["error"]["invariant"], name);
                let totals = stop_totals(&v);
                assert_eq!(totals["generated"], 1);
                assert_eq!(totals["distinct"], 1);
                assert_eq!(totals["queue"], 1);
                assert_eq!(v["trace"][0]["vars"]["x"], 0);
            } else {
                assert_eq!(code, Some(13), "{b} {name}: {v}");
                assert_eq!(v["violation"]["kind"], "temporal");
                assert_eq!(v["violation"]["property"], name);
                assert_eq!(crate::harness::counts(&v), (2, 3, 2));
                let lasso = &v["lasso_trace"];
                assert_eq!(lasso["stem"], serde_json::json!([]));
                assert_eq!(lasso["cycle"].as_array().unwrap().len(), 1);
                assert_eq!(lasso["cycle"][0]["vars"]["x"], 0);
                assert_eq!(lasso["back_to"]["action"], "Stuttering");
            }
        }
    }
}

/// TLC sorts a conjunct of a SPECIFICATION it does not unfold by its own bound, which counts
/// each definition of a LET in it, used or not. One that defines an action makes the conjunct an
/// action, which TLC refuses to handle (exit 151), though only an ENABLED reads it. One that
/// defines a temporal formula makes it a temporal assumption, so it prunes no initial state. A
/// LET TLC reaches by unfolding counts nothing, and neither does an action passed to an operator
/// TLC unfolds. WarpSpec sorted them by SANY's level, as 0.4.0 did, and took each for an
/// initial predicate
#[test]
fn a_let_definition_counts_toward_the_bound_of_a_specification_conjunct() {
    use crate::support::{check, write_spec};

    let instance = "---- MODULE D ----\nVARIABLES c, d\nNever == LET S == c' = 1 /\\ d' = 2 IN ~ENABLED S\n====\n";
    let other = "P(k) == INSTANCE D WITH c <- k, d <- k\nI == INSTANCE D WITH c <- x, d <- x\n";
    let defs = "Never == LET S == x' = 1 IN ~ENABLED S\nUnused == LET S == x' = 1 IN x # 0
Later == LET S == []<>(x = 1) IN x # 1\nAny(a) == a\nCan(a) == ENABLED a\n";
    let action = None;
    for (init, want) in [
        ("x = 0 /\\ ~Never", action),
        ("x = 0 /\\ ~Unused", action),
        ("x = 0 /\\ ~P(x)!Never", action),
        ("x = 0 /\\ ~I!Never", action),
        (
            "x = 0 /\\ \\A i \\in 0..1 : LET S == x' = i IN ENABLED S",
            action,
        ),
        // TLC unfolds these to the ENABLED
        ("x = 0 /\\ LET S == x' = 1 IN ENABLED S", Some((4, 5, 4))),
        ("x = 0 /\\ Can(x' = 1)", Some((4, 5, 4))),
        ("x = 0 /\\ Any(x = 0)", Some((4, 5, 4))),
        // every initial state is kept, where the predicate holds in `x = 1` alone
        ("x \\in 0..2 /\\ ~Later", Some((4, 7, 2))),
    ] {
        let tla = spec(&format!(
            "{other}{defs}Start == {init}\nSpec == Start /\\ [][Next]_x"
        ));
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(dir.path().join("D.tla"), instance).expect("write D");
        let (tla, cfg) = write_spec(dir.path(), "M", &tla, "SPECIFICATION Spec\n");
        for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{init} on {backend}: {v}");
            match want {
                None => {
                    assert_eq!((code, &v["result"]), (Some(151), &"stopped".into()), "{at}");
                    let message = v["error"]["message"].as_str().expect("a message");
                    let why = "TLC cannot handle this conjunct of the spec";
                    assert!(message.contains(why), "{at}");
                }
                // the JIT evaluates no ENABLED in an initial predicate
                Some(_) if backend == "jit" && init.contains("x'") => {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                }
                Some(answer) => {
                    assert_eq!((code, &v["result"]), (Some(0), &"ok".into()), "{at}");
                    assert_eq!(crate::harness::counts(&v), answer, "{at}");
                }
            }
        }
    }
}
