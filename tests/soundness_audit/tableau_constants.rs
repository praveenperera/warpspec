//! A Boolean constant beside a state predicate in a temporal PROPERTY (`P \/ <>TRUE`). TLC
//! keeps the constant in the tableau as a state predicate of its own (`LNBool`): a particle
//! holding FALSE is still consistent (`TBPar.isLocallyConsistent` only rejects a predicate
//! beside its negation), and a node evaluates its predicates in order, stopping at the first
//! false one (`TBGraphNode.isConsistent`). TLC tests every initial node on each initial state
//! and every node on each new successor, so a predicate that fails in any node it reaches is
//! TLC's error (exit 255), though no behavior reaches that node. Dropping such particles as
//! inconsistent once gave a pass (0), an invariant violation (12) or a deadlock (75) there.
//! TLC translates an IF whose guard it computes, a LET and a quantifier over no values as
//! what they hold, so `(IF TRUE THEN TRUE ELSE x = 0) \/ <>Bad` is `TRUE \/ <>Bad`, which
//! folds to TRUE and never reads Bad, while a call or a disjunction stays one predicate.
//! TLC computes an IF guard on the empty state whatever its level, catching any failure, and
//! computes every domain of a quantifier before it enumerates any: `TRUE \/ x = 0` picks the
//! THEN branch, so a failing ELSE branch is never evaluated, while `\A i \in {}, j \in {x} :
//! P` reads a variable and leaves both branches. The compiled backends once read such guards
//! by level or past the empty domain, stopping with 255 where TLC reports a violation or
//! passing where TLC stops with 255. TLC's answers and counts are from TLC 2026.11.28

use crate::support::{BACKENDS, check, write_spec};
use serde_json::{Value, json};

#[derive(Clone, Copy)]
enum Outcome {
    Pass,
    InitError,
    InitErrorWithState,
    ExpansionError,
    Stutter(&'static [i64]),
    Tautology,
}

/// One PROPERTY with TLC's exit and counts: generated, distinct and left on the queue
struct Case {
    name: &'static str,
    next: &'static str,
    inv: &'static str,
    prop: &'static str,
    outcome: Outcome,
    counts: (u64, u64, u64),
}

const CYCLE: &str = "x' = (x + 1) % 3";

const CASES: &[Case] = &[
    Case {
        name: "a failing predicate before an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(<<x>>[2] = 1) \\/ <>TRUE",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate after an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE \\/ (<<x>>[2] = 1)",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "an always over a failing predicate beside an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](<<x>>[2] = 1) \\/ <>TRUE",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "an eventually TRUE beside an always over a failing predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE \\/ [](<<x>>[2] = 1)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a modulus by zero beside an eventually TRUE, with a later invariant violation",
        next: "x' = (x + 1) % 4 \\/ x' = x",
        inv: "x # 2",
        prop: "(1 = x % x) \\/ <>TRUE",
        outcome: Outcome::InitError,
        counts: (1, 1, 1),
    },
    Case {
        name: "a modulus by zero beside an eventually TRUE, with a later deadlock",
        next: "CASE x = 0 -> x' = 1",
        inv: "x < 5",
        prop: "(1 = x % x) \\/ <>TRUE",
        outcome: Outcome::InitError,
        counts: (1, 1, 1),
    },
    Case {
        name: "a predicate failing on a later state beside an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF x = 1 THEN <<x>>[2] = 1 ELSE TRUE) \\/ <>TRUE",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "an always over a failing predicate or eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((<<x>>[2] = 1) \\/ <>TRUE)",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate beside an always TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(<<x>>[2] = 1) \\/ []TRUE",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "a predicate failing on a later state beside an eventually FALSE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF x = 1 THEN <<x>>[2] = 1 ELSE TRUE) /\\ <>FALSE",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a failing predicate or eventually TRUE inside a disjunction",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>(x = 5) \\/ ((<<x>>[2] = 1) \\/ <>TRUE)",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate beside a conjunction with an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(x = 0 /\\ <>TRUE) \\/ (<<x>>[2] = 1)",
        outcome: Outcome::InitErrorWithState,
        counts: (1, 1, 1),
    },
    Case {
        name: "an IF whose guard is TRUE picking TRUE, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE THEN TRUE ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a \\A over no values beside an always",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {} : x = i) \\/ []Bad)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a LET whose body is an IF picking TRUE, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((LET a == TRUE IN IF a THEN TRUE ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "an IF picking TRUE beside an eventually, a tautology",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF TRUE THEN TRUE ELSE x = 0) \\/ <>(x = 1)",
        outcome: Outcome::Tautology,
        counts: (0, 0, 0),
    },
    Case {
        name: "an eventually TRUE alone",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a \\E over no values beside an eventually failing predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\E i \\in {} : x = i) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF picking a disjunction stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE THEN x = 0 \\/ x # 0 ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call of an IF picking TRUE stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](T \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a quantifier over an empty domain beside one TLC cannot compute stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {}, j \\in {x} : x = i) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a quantifier over an empty domain holding one over a variable folds",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {} : \\A j \\in {x} : x = i) \\/ <>Bad)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a call of a temporal disjunction with TRUE stays temporal",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](T2 \\/ <>Bad)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a call whose argument is a LET with a state definition stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((LET F(a) == TRUE IN F(LET A == x = 0 IN TRUE)) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call whose argument is a LET with a state definition beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "(LET F(a) == TRUE IN F(LET A == x = 0 IN TRUE)) \\/ <>(x = 1)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a nested quantifier over an empty domain, a tautology",
        next: CYCLE,
        inv: "x < 4",
        prop: "\\A i \\in {1} : \\A j \\in {} : <>(x = i + j)",
        outcome: Outcome::Tautology,
        counts: (0, 0, 0),
    },
    // TLC evaluates an IF guard on the empty state and catches any exception: it builds the
    // one branch a Boolean picks, else the guard and both branches. It computes every domain
    // of a quantifier before it enumerates any, so a guard reading a variable in a domain
    // past an empty one cannot be computed
    Case {
        name: "an IF guard reading a variable in a domain past an empty one, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF \\A i \\in {}, j \\in {x} : x = i THEN TRUE ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard \\E reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF \\E i \\in {}, j \\in {x} : x = i THEN x = 0 ELSE TRUE) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call of a guard reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF Q THEN TRUE ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "a set-builder guard reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF {i : i \\in {}, j \\in {x}} = {} THEN TRUE ELSE x = 0) \\/ <>Bad)",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard TLC cannot compute between temporal branches",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF \\A i \\in {}, j \\in {x} : x = i THEN <>TRUE ELSE <>Bad",
        outcome: Outcome::ExpansionError,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard TLC cannot compute, picking no constant, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF \\A i \\in {}, j \\in {x} : x = i THEN TRUE ELSE x = 0) \\/ <>(x = 1)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    // a guard TLC computes on the empty state picks its branch whatever its level, so a
    // constant part of the other branch that fails is never evaluated
    Case {
        name: "a state-level guard TLC computes to TRUE, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF TRUE \\/ x = 0 THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes to TRUE, with a failing ELSE branch, passing",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF TRUE \\/ x = 0 THEN <>TRUE ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes to FALSE, with a failing THEN branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF FALSE /\\ x = 0 THEN <>(1 \\div 0 = 0) ELSE <>(x = 1)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes, below an always",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE \\/ x = 0 THEN x = 0 ELSE 1 \\div 0 = 0) \\/ <>(x = 1))",
        outcome: Outcome::Stutter(&[0, 1, 2]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a guard \\A over no values TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF \\A i \\in {} : x = i THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a guard LET with a state definition TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (LET a == x IN TRUE) THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a call of a state-level guard TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF G THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a temporal IF guard TLC short-circuits to TRUE, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (TRUE \\/ <>(x = 0)) THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        outcome: Outcome::Stutter(&[]),
        counts: (4, 3, 0),
    },
    Case {
        name: "a temporal IF guard TLC short-circuits to FALSE, with a failing THEN branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (FALSE /\\ <>(x = 0)) THEN <>(1 \\div 0 = 0) ELSE <>TRUE",
        outcome: Outcome::Pass,
        counts: (4, 3, 0),
    },
];

fn spec(c: &Case) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLES x\nInit == x = 0\nNext == {}\nSpec == Init /\\ [][Next]_<<x>>\nInv == {}\nBad == <<x>>[2] = 1\nT == IF TRUE THEN TRUE ELSE x = 0\nT2 == TRUE \\/ <>(x = 1)\nG == TRUE \\/ x = 0\nQ == \\A i \\in {{}}, j \\in {{x}} : TRUE\nProp == {}\n====\n",
        c.next, c.inv, c.prop
    )
}

const CFG: &str = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";

#[test]
fn a_boolean_constant_beside_a_predicate_keeps_tlc_s_tableau_nodes() {
    for c in CASES {
        for backend in std::iter::once("interp").chain(BACKENDS.iter().copied()) {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, cfg) = write_spec(dir.path(), "M", &spec(c), CFG);
            let (code, v) = check(&p, &cfg, backend, &["--no-cache".to_string()]);
            let at = format!("{} on {backend}", c.name);
            let want = match c.outcome {
                Outcome::Pass => 0,
                Outcome::Stutter(stem) => {
                    let lasso = &v["lasso_trace"];
                    assert_eq!(xs(&lasso["stem"]), stem, "{at}: {v}");
                    assert_eq!(xs(&lasso["cycle"]), [0], "{at}: {v}");
                    assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
                    13
                }
                Outcome::InitError | Outcome::InitErrorWithState | Outcome::ExpansionError => {
                    let kind = if matches!(c.outcome, Outcome::ExpansionError) {
                        "liveness_evaluation"
                    } else {
                        "temporal_evaluation"
                    };
                    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
                    if matches!(c.outcome, Outcome::InitError) {
                        assert!(v["trace"].is_null(), "{at}: {v}");
                    } else {
                        assert_eq!(xs(&v["trace"]), [0], "{at}: {v}");
                    }
                    255
                }
                Outcome::Tautology => {
                    assert_eq!(code, Some(77), "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "tautology", "{at}: {v}");
                    for field in [
                        "stats",
                        "stopped_bfs",
                        "compiled_bfs",
                        "trace",
                        "violation",
                        "lasso_trace",
                    ] {
                        assert!(v[field].is_null(), "{at}: {v}");
                    }
                    continue;
                }
            };
            assert_eq!(code, Some(want), "{at}: {v}");
            let stats = crate::harness::closing(&v);
            let (generated, distinct, queue) = c.counts;
            assert_eq!(stats["distinct"], distinct, "{at}: {v}");
            assert_eq!(stats["generated"], generated, "{at}: {v}");
            assert_eq!(stats["queue"], queue, "{at}: {v}");
        }
    }
}

fn xs(trace: &Value) -> Vec<i64> {
    trace
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["vars"]["x"].as_i64().unwrap())
        .collect()
}

pub(super) fn refused(code: Option<i32>, v: &Value, at: &str) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(
        v["error"]["kind"],
        crate::harness::refusal_kind(v),
        "{at}: {v}"
    );
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    for field in [
        "stats",
        "trace",
        "violation",
        "lasso_trace",
        "simulation",
        "stopped_bfs",
        "compiled_bfs",
        "runner",
    ] {
        assert!(v[field].is_null(), "{at}: {v}");
    }
    assert_eq!(v["prints"], json!([]), "{at}: {v}");
}

/// Expected outcome when a temporal assumption or guard folds before the search
#[derive(Clone, Copy)]
enum Fold {
    Refused(i32),
    Tautology,
    InvalidAction,
    Stutter,
    Pass,
}

const FOLDS: &[(&str, &str, &str, Fold)] = &[
    (
        "a call whose body folds to TRUE but whose level bound is temporal",
        "",
        "[](T \\/ <>Bad)",
        Fold::InvalidAction,
    ),
    (
        "an eventually TRUE beside an assumption that folds to FALSE",
        " /\\ ~(TRUE \\/ <>(x = 0))",
        "<>TRUE",
        Fold::Tautology,
    ),
    (
        "an eventually beside an assumption that folds to FALSE",
        " /\\ ~(TRUE \\/ <>(x = 0))",
        "<>(x = 1)",
        Fold::Tautology,
    ),
    (
        "a conjunction whose parts fold to TRUE but whose level bound is temporal",
        "",
        "(TRUE /\\ (IF TRUE THEN TRUE ELSE <>(x = 1))) \\/ <>(x = 1)",
        Fold::InvalidAction,
    ),
    (
        "a temporal formula passed to an operator as an argument",
        "",
        "P(<>TRUE)",
        Fold::Refused(255),
    ),
    (
        "an assumption that is a quantifier over no values",
        " /\\ (\\E i \\in {} : WF_x(Next))",
        "<>(x = 1)",
        Fold::Tautology,
    ),
    (
        "an assumption holding an action outside an always eventually",
        " /\\ (([][Next]_x) => WF_x(Next))",
        "<>(x = 1)",
        Fold::InvalidAction,
    ),
    (
        "an IF guard that runs TLCSet, which TLC runs as it builds the tableau",
        "",
        "IF TLCSet(1, 2) THEN <>(x = 1) ELSE <>(x = 2)",
        Fold::Refused(255),
    ),
    (
        "an IF guard that stops TLC's search, which TLC runs as it builds the tableau",
        "",
        "IF TLCSet(\"exit\", TRUE) THEN <>TRUE ELSE <>(x = 2)",
        Fold::Refused(0),
    ),
    (
        "an IF guard that prints, which TLC prints as it builds the tableau",
        "",
        "IF PrintT(\"g\") THEN <>(x = 1) ELSE <>(x = 2)",
        Fold::Refused(13),
    ),
    (
        "an IF guard that reads TLCGet in a domain past an empty one",
        "",
        "IF (\\A i \\in {}, j \\in {TLCGet(1)} : TRUE) THEN <>TRUE ELSE <>(1 \\div 0 = 0)",
        Fold::Refused(255),
    ),
    (
        "an IF guard whose ENABLED reads only the state it tries",
        "",
        "IF ENABLED (x' = 0 /\\ x' = 1) THEN <>(1 \\div 0 = 0) ELSE <>(x = 1)",
        Fold::Stutter,
    ),
    (
        "a state IF guard whose ENABLED reads only the state it tries",
        "",
        "[]((IF ENABLED (x' = 0 /\\ x' = 0) THEN TRUE ELSE x = 0) \\/ <>Bad)",
        Fold::Pass,
    ),
    (
        "an IF guard whose ENABLED reads the current state",
        "",
        "IF ENABLED Next THEN <>(x = 1) ELSE <>(x = 2)",
        Fold::Stutter,
    ),
];

#[test]
fn folding_temporal_guards_preserves_errors_and_stuttering() {
    for &(name, assume, prop, outcome) in FOLDS {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLES x\nInit == x = 0\nNext == {CYCLE}\nSpec == Init /\\ [][Next]_x{assume}\nBad == <<x>>[2] = 1\nT == IF TRUE THEN (IF TRUE THEN TRUE ELSE x = 0) ELSE <>(x = 1)\nP(a) == a \\/ <>(x = 2)\nProp == {prop}\n====\n"
        );
        for backend in std::iter::once("interp").chain(BACKENDS.iter().copied()) {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, cfg) = write_spec(
                dir.path(),
                "M",
                &tla,
                "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
            );
            let (code, v) = check(&p, &cfg, backend, &["--no-cache".to_string()]);
            let at = format!("{name} on {backend}");
            assert_eq!(v["prints"], json!([]), "{at}: {v}");
            match outcome {
                Fold::Refused(tlc) => refused(code, &v, &format!("{at}, where TLC exits {tlc}")),
                Fold::Tautology | Fold::InvalidAction => {
                    let (exit, kind) = if matches!(outcome, Fold::Tautology) {
                        (77, "tautology")
                    } else {
                        (255, "temporal_evaluation")
                    };
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
                    if matches!(outcome, Fold::InvalidAction) {
                        assert_eq!(
                            v["error"]["message"],
                            "Temporal formulas containing actions must be of forms <>[]A or []<>A.",
                            "{at}: {v}"
                        );
                    }
                    for field in [
                        "stats",
                        "stopped_bfs",
                        "compiled_bfs",
                        "trace",
                        "violation",
                        "lasso_trace",
                    ] {
                        assert!(v[field].is_null(), "{at}: {v}");
                    }
                }
                Fold::Stutter | Fold::Pass => {
                    assert_eq!(crate::harness::counts(&v), (3, 4, 3), "{at}: {v}");
                    if matches!(outcome, Fold::Stutter) {
                        assert_eq!(code, Some(13), "{at}: {v}");
                        let lasso = &v["lasso_trace"];
                        assert!(xs(&lasso["stem"]).is_empty(), "{at}: {v}");
                        assert_eq!(xs(&lasso["cycle"]), [0], "{at}: {v}");
                        assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
                    } else {
                        assert_eq!(code, Some(0), "{at}: {v}");
                        assert!(v["lasso_trace"].is_null(), "{at}: {v}");
                    }
                }
            }
        }
    }
}

/// TLC passes the register case with fp 3 (3 generated, 2 distinct) and raises with
/// fp 0 (2/2, trace [0]). The safety tableau fails on the interval (exit 12, 2/1)
#[test]
fn uncertain_temporal_checks_stop_without_an_answer() {
    for (init, next, prop) in [
        (
            r"x = 0 /\ TLCSet(1,0)",
            "x' = 1",
            r#"<>[][IF x' = x THEN PrintT("stutter") ELSE (1 \div 0 = 0)]_x"#,
        ),
        (
            r"x = 0 /\ TLCSet(1,0)",
            "x' = 1",
            r#"<>[][IF x' = x THEN (PrintT("PRINT_A") /\ Assert(FALSE,"A")) ELSE (PrintT("PRINT_B") /\ Assert(FALSE,"B"))]_x"#,
        ),
        (
            r"x = 0 /\ TLCSet(1,0)",
            "x' = 1",
            r"<>[][IF x' = x THEN (TLCSet(1,1) /\ (1 \div 0 = 0)) ELSE 1 \div 0 = 0]_x",
        ),
        (
            r"x = 0 /\ TLCSet(1,0)",
            r"x' \in 1..2",
            r"<>[][PrintT(x') /\ x' >= x]_x",
        ),
        (
            r"x = 0 /\ TLCSet(1,0)",
            "x' = 1",
            r"<>[][IF x' = x THEN TLCSet(1,1) ELSE (TLCGet(1) = 1 \/ 1 \div 0 = 0)]_x",
        ),
        ("x = {2}", "x' = 2..2", r#"[][](ToString(x) = "{2}")"#),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == {init}\nNext == {next}\nProp == {prop}\n====\n"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for backend in ["interp"].into_iter().chain(BACKENDS) {
            let (code, report) = check(&spec, &cfg, backend, &["--no-cache".into()]);
            refused(code, &report, &format!("{prop} on {backend}"));
        }
    }
}

/// An action atom that prints, writes a register and raises on its one stuttering row answers as
/// TLC does: the print, then the error with the initial state. TLC 2026.11.28 prints `0`, then
/// `1` as it evaluates the atom again to build the call stack; that pass is diagnostic, so the
/// check prints `0` once
#[test]
fn an_action_atom_that_prints_writes_and_raises_once_keeps_tlc_s_answer() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1,0)\nNext == x' = x\nProp == <>[][x' = x /\\ PrintT(TLCGet(1)) /\\ TLCSet(1,TLCGet(1)+1) /\\ (1 \\div 0 = 0)]_x\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    );
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        let (code, v) = check(&spec, &cfg, backend, &["--no-cache".into()]);
        let at = backend;
        // the compiled search checks no temporal PROPERTY that prints
        if matches!(backend, "jit" | "rustc") {
            refused(code, &v, at);
            continue;
        }
        assert_eq!(code, Some(255), "{at}: {v}");
        assert_eq!(crate::harness::closing(&v)["generated"], 2, "{at}: {v}");
        assert_eq!(crate::harness::closing(&v)["distinct"], 1, "{at}: {v}");
        assert_eq!(v["prints"], json!(["0"]), "{at}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}: {v}");
    }
}

/// TLC's liveness step regenerates each successor of a kept state and tests its tableau on the
/// concrete successor, so an identity VIEW that keeps `{2}` still meets `2..2`, whose `ToString`
/// differs. TLC 2026.11.28 reports the violation with the initial state alone, 2 generated and
/// 1 distinct
#[test]
fn identity_view_tests_each_regenerated_successor_as_tlc_does() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        r#"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = {2}
Next == x' = 2..2
V == x
Prop == [][](ToString(x) = "{2}")
====
"#,
        "INIT Init\nNEXT Next\nVIEW V\nPROPERTY Prop\n",
    );
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        let (code, v) = check(&spec, &cfg, backend, &["--no-cache".into()]);
        // no compiled search keeps the Java class a set's text depends on
        if matches!(backend, "jit" | "rustc") {
            refused(code, &v, backend);
            continue;
        }
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(
            crate::harness::closing(&v)["generated"],
            2,
            "{backend}: {v}"
        );
        assert_eq!(crate::harness::closing(&v)["distinct"], 1, "{backend}: {v}");
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(1),
            "{backend}: {v}"
        );
        assert_eq!(v["trace"][0]["vars"]["x"], json!([2]), "{backend}: {v}");
        assert_eq!(v["prints"], json!([]), "{backend}: {v}");
    }
}
