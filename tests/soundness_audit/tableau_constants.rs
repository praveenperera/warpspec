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

/// One PROPERTY with TLC's exit and counts: generated, distinct and left on the queue
struct Case {
    name: &'static str,
    next: &'static str,
    inv: &'static str,
    prop: &'static str,
    exit: i32,
    /// Tier 0's exit: TLC's error where an atom TLC evaluates on the state it expands raises
    /// it, and a refusal (1) where it reaches an atom error TLC's node may short-circuit past
    /// or cannot plan the PROPERTY
    tier0: i32,
    counts: (u64, u64, u64),
}

const CYCLE: &str = "x' = (x + 1) % 3";

const CASES: &[Case] = &[
    Case {
        name: "a failing predicate before an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(<<x>>[2] = 1) \\/ <>TRUE",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate after an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE \\/ (<<x>>[2] = 1)",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "an always over a failing predicate beside an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](<<x>>[2] = 1) \\/ <>TRUE",
        exit: 0,
        tier0: 1,
        counts: (4, 3, 0),
    },
    Case {
        name: "an eventually TRUE beside an always over a failing predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE \\/ [](<<x>>[2] = 1)",
        exit: 0,
        tier0: 1,
        counts: (4, 3, 0),
    },
    Case {
        name: "a modulus by zero beside an eventually TRUE, with a later invariant violation",
        next: "x' = (x + 1) % 4 \\/ x' = x",
        inv: "x # 2",
        prop: "(1 = x % x) \\/ <>TRUE",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "a modulus by zero beside an eventually TRUE, with a later deadlock",
        next: "CASE x = 0 -> x' = 1",
        inv: "x < 5",
        prop: "(1 = x % x) \\/ <>TRUE",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "a predicate failing on a later state beside an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF x = 1 THEN <<x>>[2] = 1 ELSE TRUE) \\/ <>TRUE",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "an always over a failing predicate or eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((<<x>>[2] = 1) \\/ <>TRUE)",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate beside an always TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(<<x>>[2] = 1) \\/ []TRUE",
        exit: 255,
        tier0: 255,
        counts: (1, 1, 1),
    },
    Case {
        name: "a predicate failing on a later state beside an eventually FALSE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF x = 1 THEN <<x>>[2] = 1 ELSE TRUE) /\\ <>FALSE",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a failing predicate or eventually TRUE inside a disjunction",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>(x = 5) \\/ ((<<x>>[2] = 1) \\/ <>TRUE)",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "a failing predicate beside a conjunction with an eventually TRUE",
        next: CYCLE,
        inv: "x < 4",
        prop: "(x = 0 /\\ <>TRUE) \\/ (<<x>>[2] = 1)",
        exit: 255,
        tier0: 1,
        counts: (1, 1, 1),
    },
    Case {
        name: "an IF whose guard is TRUE picking TRUE, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE THEN TRUE ELSE x = 0) \\/ <>Bad)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a \\A over no values beside an always",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {} : x = i) \\/ []Bad)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a LET whose body is an IF picking TRUE, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((LET a == TRUE IN IF a THEN TRUE ELSE x = 0) \\/ <>Bad)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "an IF picking TRUE beside an eventually, a tautology",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF TRUE THEN TRUE ELSE x = 0) \\/ <>(x = 1)",
        exit: 77,
        tier0: 1,
        counts: (0, 0, 0),
    },
    Case {
        name: "an eventually TRUE alone",
        next: CYCLE,
        inv: "x < 4",
        prop: "<>TRUE",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a \\E over no values beside an eventually failing predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\E i \\in {} : x = i) \\/ <>Bad)",
        exit: 255,
        tier0: 255,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF picking a disjunction stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE THEN x = 0 \\/ x # 0 ELSE x = 0) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call of an IF picking TRUE stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](T \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a quantifier over an empty domain beside one TLC cannot compute stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {}, j \\in {x} : x = i) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a quantifier over an empty domain holding one over a variable folds",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((\\A i \\in {} : \\A j \\in {x} : x = i) \\/ <>Bad)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a call of a temporal disjunction with TRUE stays temporal",
        next: CYCLE,
        inv: "x < 4",
        prop: "[](T2 \\/ <>Bad)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a call whose argument is a LET with a state definition stays one predicate",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((LET F(a) == TRUE IN F(LET A == x = 0 IN TRUE)) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call whose argument is a LET with a state definition beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "(LET F(a) == TRUE IN F(LET A == x = 0 IN TRUE)) \\/ <>(x = 1)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a nested quantifier over an empty domain, a tautology",
        next: CYCLE,
        inv: "x < 4",
        prop: "\\A i \\in {1} : \\A j \\in {} : <>(x = i + j)",
        exit: 77,
        tier0: 1,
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
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard \\E reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF \\E i \\in {}, j \\in {x} : x = i THEN x = 0 ELSE TRUE) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a call of a guard reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF Q THEN TRUE ELSE x = 0) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "a set-builder guard reading a variable in a domain past an empty one",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF {i : i \\in {}, j \\in {x}} = {} THEN TRUE ELSE x = 0) \\/ <>Bad)",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard TLC cannot compute between temporal branches",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF \\A i \\in {}, j \\in {x} : x = i THEN <>TRUE ELSE <>Bad",
        exit: 255,
        tier0: 1,
        counts: (2, 2, 1),
    },
    Case {
        name: "an IF guard TLC cannot compute, picking no constant, beside an eventually",
        next: CYCLE,
        inv: "x < 4",
        prop: "(IF \\A i \\in {}, j \\in {x} : x = i THEN TRUE ELSE x = 0) \\/ <>(x = 1)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    // a guard TLC computes on the empty state picks its branch whatever its level, so a
    // constant part of the other branch that fails is never evaluated
    Case {
        name: "a state-level guard TLC computes to TRUE, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF TRUE \\/ x = 0 THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes to TRUE, with a failing ELSE branch, passing",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF TRUE \\/ x = 0 THEN <>TRUE ELSE <>(1 \\div 0 = 0)",
        exit: 0,
        tier0: 0,
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes to FALSE, with a failing THEN branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF FALSE /\\ x = 0 THEN <>(1 \\div 0 = 0) ELSE <>(x = 1)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a state-level guard TLC computes, below an always",
        next: CYCLE,
        inv: "x < 4",
        prop: "[]((IF TRUE \\/ x = 0 THEN x = 0 ELSE 1 \\div 0 = 0) \\/ <>(x = 1))",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a guard \\A over no values TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF \\A i \\in {} : x = i THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a guard LET with a state definition TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (LET a == x IN TRUE) THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a call of a state-level guard TLC computes, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF G THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a temporal IF guard TLC short-circuits to TRUE, with a failing ELSE branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (TRUE \\/ <>(x = 0)) THEN <>(x = 1) ELSE <>(1 \\div 0 = 0)",
        exit: 13,
        tier0: 13,
        counts: (4, 3, 0),
    },
    Case {
        name: "a temporal IF guard TLC short-circuits to FALSE, with a failing THEN branch",
        next: CYCLE,
        inv: "x < 4",
        prop: "IF (FALSE /\\ <>(x = 0)) THEN <>(1 \\div 0 = 0) ELSE <>TRUE",
        exit: 0,
        tier0: 0,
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
        let backends = BACKENDS.iter().map(|&b| (b, c.exit));
        for (backend, want) in std::iter::once(("interp", c.tier0)).chain(backends) {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, cfg) = write_spec(dir.path(), "M", &spec(c), CFG);
            let (code, v) = check(&p, &cfg, backend, &["--no-cache".to_string()]);
            let at = format!("{} on {backend}", c.name);
            assert_eq!(code, Some(want), "{at}: {v}");
            let stats = match want {
                1 => {
                    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
                    continue;
                }
                77 => {
                    assert_eq!(v["error"]["kind"], "tautology", "{at}: {v}");
                    continue;
                }
                255 => {
                    assert!(
                        ["temporal_evaluation", "liveness_evaluation"]
                            .contains(&v["error"]["kind"].as_str().unwrap_or_default()),
                        "{at}: {v}"
                    );
                    // tier 0 stops itself, the compiled pipeline after a hand-off
                    if v["stopped_bfs"].is_null() {
                        &v["compiled_bfs"]
                    } else {
                        &v["stopped_bfs"]
                    }
                }
                _ => &v["stats"],
            };
            let (generated, distinct, queue) = c.counts;
            assert_eq!(stats["distinct"], distinct, "{at}: {v}");
            if want != 13 {
                assert_eq!(stats["generated"], generated, "{at}: {v}");
            }
            if want == 255 {
                assert_eq!(stats["queue"], queue, "{at}: {v}");
            }
        }
    }
}

/// Where TLC's answer comes from a part it wraps as an action, or from assumptions that fold
/// to FALSE, every engine refuses rather than pass: the PROPERTY and TLC's exit
const REFUSED: &[(&str, &str, &str, i32)] = &[
    (
        "a call whose body folds to TRUE but whose level bound is temporal",
        "",
        "[](T \\/ <>Bad)",
        255,
    ),
    (
        "an eventually TRUE beside an assumption that folds to FALSE",
        " /\\ ~(TRUE \\/ <>(x = 0))",
        "<>TRUE",
        77,
    ),
    (
        "an eventually beside an assumption that folds to FALSE",
        " /\\ ~(TRUE \\/ <>(x = 0))",
        "<>(x = 1)",
        77,
    ),
    (
        "a conjunction whose parts fold to TRUE but whose level bound is temporal",
        "",
        "(TRUE /\\ (IF TRUE THEN TRUE ELSE <>(x = 1))) \\/ <>(x = 1)",
        255,
    ),
    (
        "a temporal formula passed to an operator as an argument",
        "",
        "P(<>TRUE)",
        255,
    ),
    (
        "an assumption that is a quantifier over no values",
        " /\\ (\\E i \\in {} : WF_x(Next))",
        "<>(x = 1)",
        77,
    ),
    (
        "an assumption holding an action outside an always eventually",
        " /\\ (([][Next]_x) => WF_x(Next))",
        "<>(x = 1)",
        255,
    ),
    (
        "an IF guard that runs TLCSet, which TLC runs as it builds the tableau",
        "",
        "IF TLCSet(1, 2) THEN <>(x = 1) ELSE <>(x = 2)",
        255,
    ),
    (
        "an IF guard that stops TLC's search, which TLC runs as it builds the tableau",
        "",
        "IF TLCSet(\"exit\", TRUE) THEN <>TRUE ELSE <>(x = 2)",
        0,
    ),
    (
        "an IF guard that prints, which TLC prints as it builds the tableau",
        "",
        "IF PrintT(\"g\") THEN <>(x = 1) ELSE <>(x = 2)",
        13,
    ),
    (
        "an IF guard that reads TLCGet in a domain past an empty one",
        "",
        "IF (\\A i \\in {}, j \\in {TLCGet(1)} : TRUE) THEN <>TRUE ELSE <>(1 \\div 0 = 0)",
        255,
    ),
    (
        "an IF guard whose ENABLED reads only the state it tries",
        "",
        "IF ENABLED (x' = 0 /\\ x' = 1) THEN <>(1 \\div 0 = 0) ELSE <>(x = 1)",
        13,
    ),
    (
        "a state IF guard whose ENABLED reads only the state it tries",
        "",
        "[]((IF ENABLED (x' = 0 /\\ x' = 0) THEN TRUE ELSE x = 0) \\/ <>Bad)",
        0,
    ),
    (
        "an IF guard whose ENABLED reads the current state",
        "",
        "IF ENABLED Next THEN <>(x = 1) ELSE <>(x = 2)",
        13,
    ),
];

#[test]
fn a_part_tlc_wraps_as_an_action_or_a_false_assumption_is_refused() {
    for &(name, assume, prop, tlc) in REFUSED {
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
            let at = format!("{name} on {backend}, where TLC exits {tlc}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
        }
    }
}
