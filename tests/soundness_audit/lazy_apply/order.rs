//! A longer key of a function a LET keeps, in each place a check evaluates one. Where the operation
//! that builds the function comes before the key on every path, a compiled search looks the whole
//! key up, where none can come before it the search binds the first parts, and elsewhere it stops

use serde_json::json;

use super::{SHARED_CFG, check_long_key_under};
use crate::evaluation_order::Answer;

/// A LET function over sets TLC lists, and its longer key
const ONE: &str = r"LET F == [i \in {1}, j \in {1} |-> 0] IN";
const LONG: &str = "F[<<1, 1, 2>>] = 0";
/// One over a set TLC does not list, which a copy of it can build in its place
const POWER: &str = r"LET F == [i \in SUBSET {1}, j \in {1} |-> 0] IN F = F /\ F[<<{}, 1, 2>>] = 0";
const STEP: &str = r"x < 2 /\ x' = x + 1";

fn model(name: &str, next: &str, test: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLE x\nTest == {test}\nInit == x = 0\nNext == {next}\nInv == TRUE\n====\n"
    )
}

/// The order of the operations in a check decides what it finds. TLC 2026.11.28 gives each answer
#[test]
fn a_long_key_follows_the_order_of_a_check() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (pass, trace) = (
        Answer::passed((3, 3, 3)),
        [json!({"x":"0"}), json!({"x":"1"})],
    );
    let first = |exit| Answer::invariant_error(exit, "Test", (1, 1, 1), &trace[..1]);
    let second = Answer::invariant_error(76, "Test", (2, 2, 2), &trace);
    for (name, test, want) in [
        ("OrderLast", format!(r"{LONG} /\ F = F"), pass),
        ("OrderNever", format!(r"(x = 7 /\ F = F) \/ {LONG}"), pass),
        (
            "OrderTwo",
            format!(r"LET G == [i \in {{1}}, j \in {{1}} |-> 0] IN G = G /\ {LONG}"),
            pass,
        ),
        ("OrderOr", format!(r"(x = 0 \/ F = F) /\ {LONG}"), second),
        (
            "OrderIf",
            format!(r"IF x = 0 THEN {LONG} ELSE F = F /\ {LONG}"),
            second,
        ),
        (
            "OrderOrBoth",
            format!(r"(F # F \/ F = F) /\ {LONG}"),
            first(75),
        ),
        ("OrderImplies", format!("F = F => {LONG}"), first(75)),
        (
            "OrderQuant",
            format!(r"\A k \in {{1, 2}} : {LONG} /\ F = F"),
            first(255),
        ),
    ] {
        let tla = model(name, STEP, &format!("{ONE} {test}"));
        let cfg = SHARED_CFG.replace("INVARIANT Inv", "INVARIANT Test");
        check_long_key_under(dir.path(), name, &tla, &cfg, Ok(want));
    }
}

/// A constraint, a property and a VIEW keep the value of a LET as an invariant does, also where
/// they read no state, and a primed expression keeps none. TLC 2026.11.28 gives each answer
#[test]
fn a_long_key_finds_what_a_constraint_property_or_view_built() {
    let dir = tempfile::tempdir().expect("temp dir");
    let trace = [json!({"x":"0"}), json!({"x":"1"})];
    let built = format!(r"{ONE} F = F /\ {LONG}");
    let next = Answer::error(75, "next_evaluation", (1, 2, 1), &trace);
    for (name, entry, test, want) in [
        (
            "UnderConstraint",
            "CONSTRAINT",
            built.clone(),
            Answer::error(75, "init_evaluation", (0, 1, 1), &trace[..1]),
        ),
        (
            "UnderConstraintLate",
            "CONSTRAINT",
            format!(r"x = 0 \/ ({built})"),
            next,
        ),
        (
            "UnderActionConstraint",
            "ACTION_CONSTRAINT",
            built.clone(),
            next,
        ),
        (
            "UnderProperty",
            "PROPERTY",
            format!("[][{built}]_x"),
            Answer::error(75, "action_property_evaluation", (2, 2, 2), &trace),
        ),
        (
            "UnderView",
            "VIEW",
            format!("<<x, {built}>>"),
            Answer::error(75, "view_evaluation", (0, 1, 1), &trace[..1]),
        ),
        (
            "UnderPrime",
            "PROPERTY",
            format!("[][({built})']_x"),
            Answer::passed((3, 3, 3)),
        ),
    ] {
        let tla = model(name, STEP, &test);
        let cfg = format!("{SHARED_CFG}{entry} Test\n");
        check_long_key_under(dir.path(), name, &tla, &cfg, Ok(want));
    }
}

/// TLC drops a LET or a label that leads a part of a temporal formula, so each use in the part
/// evaluates the definition again. One inside a state predicate keeps its value. TLC 2026.11.28
/// gives each answer
#[test]
fn a_let_that_leads_a_temporal_part_keeps_no_function() {
    const READS: &str = r"LET F == [i \in {1}, j \in {1} |-> x - x] IN";
    let dir = tempfile::tempdir().expect("temp dir");
    let built = format!(r"F = F /\ {LONG}");
    let trace = [json!({"x":"0"})];
    let pass = Answer::passed((3, 3, 3));
    let error = Answer::error(255, "liveness_evaluation", (2, 2, 2), &trace);
    for (name, test, want) in [
        ("TemporalLet", format!("<>[]({READS} {built})"), pass),
        ("TemporalRepeated", format!("[]<>({READS} {built})"), pass),
        (
            "TemporalLabel",
            format!("<>[](lab :: ({READS} {built}))"),
            pass,
        ),
        (
            "TemporalEqual",
            format!("<>[]({READS} ({built}) = TRUE)"),
            pass,
        ),
        (
            "TemporalNested",
            format!("<>[]({READS} LET G == F IN G = G /\\ G[<<1, 1, 2>>] = 0)"),
            pass,
        ),
        (
            "TemporalInAnd",
            format!(r"<>[](x \in Nat /\ ({READS} {built}))"),
            error,
        ),
        (
            "TemporalInEqual",
            format!("<>[](({READS} {built}) = TRUE)"),
            error,
        ),
    ] {
        let tla = model(name, STEP, &test).replace(
            "Inv ==",
            "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nInv ==",
        );
        let cfg =
            SHARED_CFG.replace("INIT Init\nNEXT Next", "SPECIFICATION Spec") + "PROPERTY Test\n";
        check_long_key_under(dir.path(), name, &tla, &cfg, Ok(want));
    }
}

/// TLC takes a step that failed again with a tool that copies each unbuilt function, so the error
/// does not come back and TLC exits 255 with the states the second pass goes on to. The compiled
/// search records none past the error and stops. TLC 2026.11.28 gives each answer
#[test]
fn a_step_that_fails_once_counts_the_states_of_its_second_pass() {
    let dir = tempfile::tempdir().expect("temp dir");
    let trace = [json!({"x":"0"}), json!({"x":"1"})];
    let guard = Answer::error(255, "next_evaluation", (2, 1, 1), &trace[..1]);
    let constraint = Answer::error(255, "next_evaluation", (2, 2, 1), &trace);
    for (name, entry, next, test, want) in [
        (
            "StepGuard",
            "",
            r"x < 2 /\ (Test = TRUE) /\ x' = x + 1",
            POWER.to_string(),
            guard,
        ),
        (
            "StepEnabled",
            "",
            r"x < 2 /\ ENABLED (Test /\ x' = 1) /\ x' = x + 1",
            POWER.to_string(),
            guard,
        ),
        (
            "StepConstraint",
            "CONSTRAINT Test\n",
            STEP,
            format!(r"x = 0 \/ ({POWER})"),
            constraint,
        ),
        (
            "StepActionConstraint",
            "ACTION_CONSTRAINT Test\n",
            STEP,
            POWER.to_string(),
            constraint,
        ),
        (
            "StepProperty",
            "PROPERTY Test\n",
            STEP,
            format!("[][{POWER}]_x"),
            Answer::error(13, "action_property_evaluation", (2, 2, 2), &trace),
        ),
    ] {
        let tla = model(name, next, &test);
        check_long_key_under(
            dir.path(),
            name,
            &tla,
            &format!("{SHARED_CFG}{entry}"),
            Ok(want),
        );
    }
}
