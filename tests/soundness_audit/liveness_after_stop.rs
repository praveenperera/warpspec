//! TLC runs a state's liveness step (`LiveCheck.addNextState`) even once an error stopped the
//! state's expansion: `Worker.run` records the error, then evaluates the step atoms on the
//! successors it kept so far and the stutter, the fairness `ENABLED` and other source atoms on
//! the state, and the tableau atoms on the new successors. Where that step raises too, TLC
//! clears `keepCallStack`, so it never replays the state, and exits with the code it recorded
//! at the stop: 255 for an error computing a successor or in a CONSTRAINT (14 for a false
//! Assert), 76 for an invariant's error, kept or pruned, with the totals at the stop, and 13
//! for a `[][A]_v` conjunct's. A `WF_vars(A)` whose `ENABLED A` raises on the stopped state
//! once gave the replay's exit (75) or its totals. Only an error TLC's retry of the step under
//! `CallStackTool` finds a call stack for clears it: a predicate whose value is not a Boolean,
//! rejected once evaluation returns, leaves the replay. Under a VIEW the tableau atoms are read
//! on every successor Next generated. TLC's answers are from TLC 2026.11.28

use serde_json::Value;

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

/// Each backend's exit: interp, a cold check, jit and rustc
type Exits = [(&'static str, i32); 4];

/// Every engine either gives TLC's verdict or refuses (exit 1). The compiled searches check
/// no temporal or action PROPERTY, so jit and rustc refuse each case here
const fn exits(interp: i32, auto: i32, jit: i32, rustc: i32) -> Exits {
    [
        ("interp", interp),
        (AUTO_COLD, auto),
        ("jit", jit),
        ("rustc", rustc),
    ]
}

/// A spec with TLC's exit and its totals: generated, distinct and left on the queue. Each
/// trace TLC prints is `x = 0` then `x = 1`
struct Case {
    name: &'static str,
    /// The module's definitions after `VARIABLE x`, `vars` and `Init == x = 0`
    defs: &'static str,
    cfg: &'static str,
    exits: Exits,
    counts: (u64, u64, u64),
}

const LIVE: &str = "SPECIFICATION Spec\nPROPERTY Live\n";

const CASES: &[Case] = &[
    Case {
        name: "an error computing a successor, with WF over the same action",
        defs: "Next == CASE x = 0 -> x' = 1\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\n\
               Live == <>(x = 1)",
        cfg: LIVE,
        exits: exits(255, 255, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error computing a successor, with SF over another action",
        defs: "A == x < 3 /\\ x' = x + 1\n\
               B == CASE x = 0 -> x' = 0\n\
               Next == A \\/ B\n\
               Spec == Init /\\ [][Next]_vars /\\ SF_vars(B)\n\
               Live == <>(x = 3)",
        cfg: LIVE,
        exits: exits(255, 255, 1, 1),
        counts: (4, 3, 1),
    },
    Case {
        name: "a step atom raising only on a successor kept before the error",
        defs: "A == x < 2 /\\ x' = x + 1\n\
               B == CASE x = 0 -> x' = 0\n\
               Next == A \\/ B\n\
               D == x' = 2 /\\ (CASE x = 0 -> TRUE)\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(A)\n\
               Live == []<><<D>>_vars",
        cfg: LIVE,
        exits: exits(255, 255, 1, 1),
        counts: (4, 3, 1),
    },
    Case {
        name: "an undefined primed variable computing a successor",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               B == x = 1 /\\ x' > 3 /\\ x' = 0\n\
               C == CASE x = 0 -> x' = 0\n\
               Next == A \\/ B\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: LIVE,
        exits: exits(255, 255, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error in a CONSTRAINT",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               C == CASE x = 1 -> x' = 0\n\
               Next == A\n\
               Cons == CASE x = 0 -> TRUE\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: "SPECIFICATION Spec\nCONSTRAINT Cons\nPROPERTY Live\n",
        exits: exits(255, 255, 1, 1),
        counts: (2, 1, 0),
    },
    Case {
        name: "a false Assert computing a successor",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               B == x = 1 /\\ Assert(FALSE, \"boom\") /\\ x' = 0\n\
               C == CASE x = 0 -> x' = 0\n\
               Next == A \\/ B\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: LIVE,
        exits: exits(14, 14, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "a CONSTRAINT that gives no Boolean",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               C == CASE x = 1 -> x' = 0\n\
               Next == A\n\
               Cons == IF x = 0 THEN TRUE ELSE 3\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: "SPECIFICATION Spec\nCONSTRAINT Cons\nPROPERTY Live\n",
        exits: exits(255, 255, 1, 1),
        counts: (2, 1, 0),
    },
    Case {
        name: "an invariant's error on a pruned successor",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               C == CASE x = 1 -> x' = 0\n\
               Next == A\n\
               Inv == CASE x = 0 -> TRUE\n\
               Cons == x = 0\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: "SPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT Cons\nPROPERTY Live\n",
        exits: exits(76, 76, 1, 1),
        counts: (2, 1, 0),
    },
    Case {
        name: "an invariant's error on a kept successor, with no replay to keep the next",
        defs: "Next == x < 3 /\\ x' \\in {1, 2}\n\
               C == CASE x = 5 -> x' = 0\n\
               Inv == CASE x # 1 -> TRUE\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 2)",
        cfg: "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Live\n",
        exits: exits(76, 76, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "an invariant's error on a kept successor, whose replay keeps the next",
        defs: "Next == x < 3 /\\ x' \\in {1, 2}\n\
               C == x = 5 /\\ x' = 0\n\
               Inv == CASE x # 1 -> TRUE\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 2)",
        cfg: "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Live\n",
        exits: exits(76, 76, 1, 1),
        counts: (2, 3, 1),
    },
    Case {
        name: "an error in a [][A]_v conjunct",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               C == CASE x = 1 -> x' = 0\n\
               Next == A\n\
               AP == [][CASE x' = 0 -> TRUE]_vars\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: "SPECIFICATION Spec\nPROPERTY Live\nPROPERTY AP\n",
        exits: exits(13, 13, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error computing a successor, with no fairness to raise",
        defs: "Next == CASE x = 0 -> x' = 1\n\
               Spec == Init /\\ [][Next]_vars\n\
               Live == <>(x = 1)",
        cfg: LIVE,
        exits: exits(75, 75, 1, 1),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error computing a successor, with WF and no PROPERTY to check",
        defs: "Next == CASE x = 0 -> x' = 1\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)",
        cfg: "SPECIFICATION Spec\n",
        exits: exits(75, 75, 1, 1),
        counts: (2, 2, 0),
    },
];

/// Tier 0's totals where it stopped, the compiled search's, or the interpreter's own
fn totals(v: &Value) -> &Value {
    [&v["stopped_bfs"], &v["compiled_bfs"]]
        .into_iter()
        .find(|t| !t.is_null())
        .unwrap_or(&v["stats"])
}

fn spec(defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nvars == <<x>>\nInit == x = 0\n{defs}\n====\n"
    )
}

#[test]
fn an_error_in_the_liveness_step_after_a_stop_skips_tlc_s_replay() {
    for case in CASES {
        for (backend, want) in case.exits {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, c) = write_spec(dir.path(), "M", &spec(case.defs), case.cfg);
            let (code, v) = check(&p, &c, backend, &["--no-cache".to_string()]);
            let at = format!("{} on {backend}", case.name);
            assert_eq!(code, Some(want), "{at}: {v}");
            if want == 1 {
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                continue;
            }
            let bfs = totals(&v);
            let (generated, distinct, queue) = case.counts;
            assert_eq!(
                (&bfs["generated"], &bfs["distinct"], &bfs["queue"]),
                (&generated.into(), &distinct.into(), &queue.into()),
                "{at}: {v}"
            );
            let xs: Vec<&Value> = v["trace"]
                .as_array()
                .map(|t| t.iter().map(|s| &s["vars"]["x"]).collect())
                .unwrap_or_default();
            assert_eq!(xs, [&Value::from(0), &Value::from(1)], "{at}: {v}");
        }
    }
}

/// A whole module with TLC's exit, totals, and the length of its trace
struct Whole {
    name: &'static str,
    tla: &'static str,
    cfg: &'static str,
    /// Flags beyond the backend's, where `{dir}` is the spec's directory
    args: &'static [&'static str],
    exits: Exits,
    counts: (u64, u64, u64),
    trace: usize,
}

const WF_RAISING: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == CASE x = 0 -> x' = 1
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Live == <>(x = 1)
====
";

const WHOLE: &[Whole] = &[
    // the CLI refuses --coverage and --dump-dot before any engine searches, so no engine
    // answers without the labeled search behind them
    Whole {
        name: "WF raising after an error computing a successor, under --coverage",
        tla: WF_RAISING,
        cfg: LIVE,
        args: &["--coverage"],
        exits: exits(1, 1, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    Whole {
        name: "WF raising after an error computing a successor, under --dump-dot",
        tla: WF_RAISING,
        cfg: LIVE,
        args: &["--dump-dot", "{dir}/states.dot"],
        exits: exits(1, 1, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // TLC rejects a predicate's value that is not a Boolean once evaluation returns
    // (`LNStateAST.eval`), so its retry under `CallStackTool` finds no call stack, keeps
    // `keepCallStack` and replays the state: the replay's exit, 75. The compiled models
    // refuse a variable holding a Boolean and an integer
    Whole {
        name: "a predicate whose value is not a Boolean after an error computing a successor",
        tla: "---- MODULE M ----
EXTENDS Naturals
VARIABLE x, p
vars == <<x, p>>
Init == x = 0 /\\ p = TRUE
Next == CASE x = 0 -> x' = 1 /\\ p' = 3
Spec == Init /\\ [][Next]_vars
Live == []<>p
====
",
        cfg: LIVE,
        args: &[],
        exits: exits(75, 75, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // `[A]_v` is one action to TLC, `A \/ UNCHANGED v`, so an A that is not a Boolean on the
    // stutter fails inside the evaluator, leaves a call stack and skips the replay
    Whole {
        name: "a [A]_v whose A is not a Boolean after an error computing a successor",
        tla: "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == CASE x = 0 -> x' = 1
Spec == Init /\\ [][Next]_vars
A == IF x = 1 THEN x' ELSE TRUE
Live == <>[][A]_x
====
",
        cfg: "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        args: &[],
        exits: exits(255, 255, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // `<<A>>_v` compares v's two values once both evaluations return (`LNAction.eval`), so
    // values that cannot be compared leave no call stack, and TLC replays: 75
    Whole {
        name: "a <<A>>_v whose v cannot be compared across a kept step after an error",
        tla: "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == \\/ x = 0 /\\ x' = 1
        \\/ x = 1 /\\ x' = 2
        \\/ x = 1 /\\ x' = CHOOSE v \\in {} : TRUE
        \\/ x = 2 /\\ UNCHANGED x
Spec == Init /\\ [][Next]_vars
v == IF x = 2 THEN TRUE ELSE x
Live == []<><<x > 5>>_v
====
",
        cfg: "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        args: &[],
        exits: exits(75, 75, 1, 1),
        counts: (3, 3, 1),
        trace: 2,
    },
    // under a VIEW TLC reads the tableau on each successor Next generated: (2, 1) shares
    // (2, 0)'s view but raises, so TLC skips its replay. Tier 0 cannot tell whether TLC's
    // node reaches the atom, so every engine refuses
    Whole {
        name: "a tableau atom raising on a successor of a seen view after an error",
        tla: "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Next == \\/ x = 0 /\\ x' = 2 /\\ y' = 0
        \\/ x = 0 /\\ x' = 2 /\\ y' = 1
        \\/ x = 0 /\\ x' = 3 /\\ y' = CHOOSE v \\in {} : TRUE
        \\/ x # 0 /\\ UNCHANGED vars
Spec == Init /\\ [][Next]_vars
V == x
Live == <>((y = 1) => (1 \\div (y - 1) = 0))
====
",
        cfg: "SPECIFICATION Spec\nVIEW V\nPROPERTY Live\n",
        args: &[],
        exits: exits(1, 1, 1, 1),
        counts: (3, 2, 1),
        trace: 1,
    },
    // under a SYMMETRY TLC still runs its liveness step on the stopped state, where WF's
    // ENABLED raises. Tier 0 checks the temporal PROPERTIES by a second search over every
    // state, so it records no graph to run that step on, and every engine refuses
    Whole {
        name: "WF raising after an error computing a successor, under a SYMMETRY",
        tla: "---- MODULE M ----
EXTENDS TLC
CONSTANTS a, b
VARIABLES x, y
vars == <<x, y>>
Sym == Permutations({a, b})
Init == x = a /\\ y = 0
Next == \\/ y = 0 /\\ x' = b /\\ y' = 1
        \\/ y = 1 /\\ (CASE x = a -> x' = a /\\ y' = 2)
C == CASE y = 0 -> x' = a /\\ y' = 0
Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)
Live == <>(y = 1)
====
",
        cfg: "CONSTANTS a = a b = b\nSPECIFICATION Spec\nPROPERTY Live\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
        args: &[],
        exits: exits(1, 1, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // under a SYMMETRY a false invariant stops the search, and TLC's liveness step on the
    // stopped state raises the property's \div by zero on the violating successor with no
    // runtime operator in the spec: TLC prints the call stack after the trace and exits 12.
    // Tier 0's reduced search records no graph to run that step on, and the compiled
    // searches check no temporal property here, so every engine refuses
    Whole {
        name: "a liveness atom raising after a false invariant, under a SYMMETRY",
        tla: "---- MODULE M ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES x, y
vars == <<x, y>>
Sym == Permutations({a, b})
Init == x = a /\\ y = 0
Next == y < 1 /\\ x' = b /\\ y' = y + 1
Inv == y = 0
Spec == Init /\\ [][Next]_vars
Live == <>(1 \\div (1 - y) = 5)
====
",
        cfg: "CONSTANTS a = a b = b\nSPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Live\nSYMMETRY Sym\n",
        args: &[],
        exits: exits(1, 1, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // the same under a deadlock, where WF's ENABLED raises on the deadlocked state: TLC
    // prints the call stack after the trace and exits 11
    Whole {
        name: "WF raising on a deadlocked state, under a SYMMETRY",
        tla: "---- MODULE M ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES x, y
vars == <<x, y>>
Sym == Permutations({a, b})
Init == x = a /\\ y = 0
Next == y < 1 /\\ x' = b /\\ y' = y + 1
C == x' = x /\\ y' = 1 \\div (1 - y)
Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)
Live == <>(y = 1)
====
",
        cfg: "CONSTANTS a = a b = b\nSPECIFICATION Spec\nPROPERTY Live\nSYMMETRY Sym\n",
        args: &[],
        exits: exits(1, 1, 1, 1),
        counts: (2, 2, 0),
        trace: 2,
    },
    // TLC's integer overflow evaluating the invariant on a pruned successor, where WF's
    // ENABLED raises in the liveness step after it: the step clears the call stack, so no
    // replay raises the overflow again and TLC reports the invariant
    Whole {
        name: "an invariant's integer overflow on a pruned successor with WF raising, under --tlc-ints",
        tla: "---- MODULE M ----
EXTENDS Integers
VARIABLE x
vars == <<x>>
Init == x = 0
Next == x < 1 /\\ x' = x + 1
C == CASE x = 1 -> x' = 0
Cons == x = 0
Inv == x = 0 \\/ (2147483647 + x > 0)
Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)
Live == <>(x = 1)
====
",
        cfg: "SPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT Cons\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        args: &["--tlc-ints"],
        exits: exits(76, 76, 1, 1),
        counts: (2, 1, 0),
        trace: 2,
    },
];

#[test]
fn tlc_s_liveness_step_after_a_stop_follows_its_call_stack() {
    for case in WHOLE {
        for (backend, want) in case.exits {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, c) = write_spec(dir.path(), "M", case.tla, case.cfg);
            let d = dir.path().display().to_string();
            let mut args = vec!["--no-cache".to_string()];
            args.extend(case.args.iter().map(|a| a.replace("{dir}", &d)));
            let (code, v) = check(&p, &c, backend, &args);
            let at = format!("{} on {backend}", case.name);
            assert_eq!(code, Some(want), "{at}: {v}");
            if want == 1 {
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                continue;
            }
            let bfs = totals(&v);
            let (generated, distinct, queue) = case.counts;
            assert_eq!(
                (&bfs["generated"], &bfs["distinct"], &bfs["queue"]),
                (&generated.into(), &distinct.into(), &queue.into()),
                "{at}: {v}"
            );
            let len = v["trace"].as_array().map_or(0, Vec::len);
            assert_eq!(len, case.trace, "{at}: {v}");
        }
    }
}

/// A raising solution before a safety hit ends TLC's liveness step and skips its replay of
/// Next, which prints once. With the safety hit first, TLC runs the raising solution too and
/// reports its error and the violation beside Next's, so every engine refuses
#[test]
fn a_raising_solution_decides_whether_next_prints_again() {
    for (prop, prints) in [
        (r"(~<>(x = 0)) /\ ([]<>(1 \div x = 0))", None),
        (r"([]<>(1 \div x = 0)) /\ (~<>(x = 0))", Some(1)),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let tla = spec(&format!(
            r#"Next == x' = 1 \/ (PrintT("NEXT_ERR") /\ x' = 1 \div 0)
Prop == {prop}"#
        ));
        let (p, c) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for backend in ["interp"].into_iter().chain(crate::support::BACKENDS) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            let Some(prints) = prints.filter(|_| !matches!(backend, "jit" | "rustc")) else {
                super::tableau_constants::refused(code, &v, backend);
                continue;
            };
            assert_eq!(code, Some(255), "{backend}: {v}");
            assert_eq!(v["stats"]["generated"], 2, "{v}");
            assert_eq!(v["stats"]["distinct"], 2, "{v}");
            assert_eq!(v["stats"]["queue"], 1, "{v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
            assert_eq!(v["trace"][0]["vars"]["x"], 0);
            assert_eq!(
                v["prints"],
                serde_json::json!(vec![r#""NEXT_ERR""#; prints]),
                "{v}"
            );
        }
    }
}

/// `Worker.run` runs the liveness step after every stop, so a temporal print follows the trace
/// of a false invariant, a deadlock or a violated `[][A]_v` too. Where TLC prints a liveness
/// error's call stack after that trace, the stack is diagnostic and the answer stands; where it
/// prints the step's prints in the order its set of successors hashes them, every engine
/// refuses. TLC's answers are from TLC 2026.11.28
#[test]
fn the_liveness_step_prints_after_a_stop_without_a_call_stack() {
    const INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Live\n";
    const BFS: &str = "INIT Init\nNEXT Next\nPROPERTY Live\n";
    // the definitions, cfg, TLC's exit, totals (generated, distinct) and prints
    type Answered = (
        &'static str,
        &'static str,
        i32,
        (u64, u64),
        &'static [&'static str],
    );
    let answered: [Answered; 4] = [
        // TLC prints the invariant's trace, then the `\div` error's call stack from the liveness
        // step, and exits 12
        (
            "Next == x' = 1\nInv == x = 0\nLive == <>[][x' \\div (1 - x') = 0]_x",
            INV,
            12,
            (2, 2),
            &[],
        ),
        (
            "Next == x' = 1\nInv == x = 0\nLive == <>[](PrintT(x))",
            INV,
            12,
            (2, 2),
            &["0"],
        ),
        (
            "Next == x = 0 /\\ x' = 1\nLive == <>[](PrintT(x))",
            BFS,
            11,
            (2, 2),
            &["0", "1"],
        ),
        (
            "Next == x' = 1\nLive == [][x' = x]_x /\\ <>[](PrintT(x))",
            BFS,
            13,
            (2, 2),
            &["0"],
        ),
    ];
    let refused = ["Next == x' = 1\nInv == x = 0\nLive == <>[][PrintT(<<x, x'>>)]_x"];
    let cases = answered
        .iter()
        .map(|&(defs, cfg, exit, counts, prints)| (defs, cfg, Some((exit, counts, prints))))
        .chain(refused.iter().map(|&defs| (defs, INV, None)));
    for (defs, cfg, answer) in cases {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(dir.path(), "M", &spec(defs), cfg);
        for backend in ["interp"].into_iter().chain(crate::support::BACKENDS) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            let at = format!("{defs} on {backend}");
            // the compiled search checks no temporal property
            let Some((exit, (generated, distinct), prints)) =
                answer.filter(|_| !matches!(backend, "jit" | "rustc"))
            else {
                super::tableau_constants::refused(code, &v, &at);
                continue;
            };
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["stats"]["generated"], generated, "{at}: {v}");
            assert_eq!(v["stats"]["distinct"], distinct, "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
            let xs: Vec<Value> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(
                xs,
                [serde_json::json!(0), serde_json::json!(1)],
                "{at}: {v}"
            );
        }
    }
}

/// A printing ALIAS, a printing POSTCONDITION and a printing temporal PROPERTY
const ALIAS: &str = "Al == [x |-> x, p |-> PrintT(<<\"ALIAS\", x>>)]";
const POST: &str = "Post == PrintT(<<\"POST\", TLCGet(\"stats\").distinct>>)";
const LIVE_PRINT: &str = "Live == <>[](PrintT(<<\"LIVE\", x>>))";

/// What a stop's liveness step prints comes after the trace, its recovery's prints, the ALIAS
/// rows and the POSTCONDITIONs' output. TLC then prints what Next or the invariant prints again
/// as it expands the stopped state to rebuild the call stack; that expansion is diagnostic, so
/// these lists leave its prints out and the check prints each once. TLC's answers are from TLC
/// 2026.11.28, one worker, `-fp 0`, on these modules
#[test]
fn the_liveness_step_prints_after_the_trace_and_its_finalizers() {
    const NEXT_ERR: &str =
        "Next == PrintT(\"STEP\") /\\ IF x = 1 THEN PrintT(\"ERR\") /\\ x' = 1 \\div 0 ELSE x' = 1";
    const FINALIZED: &str = "ALIAS Al\nPOSTCONDITION Post\n";
    // the definitions, the cfg, TLC's exit and its prints, each with the trace 0, 1 and the
    // totals 2 generated, 2 distinct, 0 left on the queue
    let cases: [(String, String, i32, &[&str]); 6] = [
        (
            format!("Next == PrintT(\"NEXT\") /\\ x' = 1\nInv == x = 0\n{LIVE_PRINT}"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Live\n".into(),
            12,
            &[r#""NEXT""#, r#""NEXT""#, r#""NEXT""#, r#"<<"LIVE", 0>>"#],
        ),
        (
            format!(
                "Next == PrintT(\"NEXT\") /\\ x' = 1\nInv == x = 0\n{ALIAS}\n{POST}\n{LIVE_PRINT}"
            ),
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Live\n{FINALIZED}"),
            12,
            &[
                r#""NEXT""#,
                r#"<<"ALIAS", 0>>"#,
                r#""NEXT""#,
                r#"<<"ALIAS", 1>>"#,
                r#""NEXT""#,
                r#"<<"ALIAS", 0>>"#,
                r#"<<"ALIAS", 1>>"#,
                r#"<<"POST", 2>>"#,
                r#"<<"LIVE", 0>>"#,
            ],
        ),
        // a deadlock
        (
            format!("Next == PrintT(\"NEXT\") /\\ x = 0 /\\ x' = 1\n{ALIAS}\n{POST}\n{LIVE_PRINT}"),
            format!("INIT Init\nNEXT Next\nPROPERTY Live\n{FINALIZED}"),
            11,
            &[
                r#""NEXT""#,
                r#"<<"LIVE", 0>>"#,
                r#""NEXT""#,
                r#"<<"ALIAS", 0>>"#,
                r#""NEXT""#,
                r#"<<"ALIAS", 1>>"#,
                r#""NEXT""#,
                r#"<<"ALIAS", 0>>"#,
                r#"<<"ALIAS", 1>>"#,
                r#"<<"POST", 2>>"#,
                r#"<<"LIVE", 1>>"#,
            ],
        ),
        // an error in Next
        (
            format!("{NEXT_ERR}\n{LIVE_PRINT}"),
            "INIT Init\nNEXT Next\nPROPERTY Live\n".into(),
            255,
            &[
                r#""STEP""#,
                r#"<<"LIVE", 0>>"#,
                r#""STEP""#,
                r#""ERR""#,
                r#""STEP""#,
                r#""STEP""#,
                r#"<<"LIVE", 1>>"#,
            ],
        ),
        (
            format!("{NEXT_ERR}\n{ALIAS}\n{POST}\n{LIVE_PRINT}"),
            format!("INIT Init\nNEXT Next\nPROPERTY Live\n{FINALIZED}"),
            255,
            &[
                r#""STEP""#,
                r#"<<"LIVE", 0>>"#,
                r#""STEP""#,
                r#""ERR""#,
                r#"<<"ALIAS", 0>>"#,
                r#""STEP""#,
                r#"<<"ALIAS", 1>>"#,
                r#""STEP""#,
                r#"<<"ALIAS", 0>>"#,
                r#"<<"ALIAS", 1>>"#,
                r#"<<"POST", 2>>"#,
                r#"<<"LIVE", 1>>"#,
            ],
        ),
        // an invariant's error, which runs no POSTCONDITION
        (
            format!(
                "Next == PrintT(\"STEP\") /\\ x' = 1\n\
                 Inv == IF x = 1 THEN PrintT(\"IERR\") /\\ 1 \\div 0 = 0 ELSE TRUE\n\
                 {ALIAS}\n{LIVE_PRINT}"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Live\nALIAS Al\n".into(),
            76,
            &[
                r#""STEP""#,
                r#""IERR""#,
                r#"<<"ALIAS", 0>>"#,
                r#""STEP""#,
                r#"<<"ALIAS", 1>>"#,
                r#"<<"LIVE", 0>>"#,
            ],
        ),
    ];
    for (defs, cfg, exit, prints) in &cases {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(dir.path(), "M", &spec(defs), cfg);
        for backend in ["interp"].into_iter().chain(crate::support::BACKENDS) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            let at = format!("{defs} on {backend}");
            // the compiled search checks no temporal property
            if matches!(backend, "jit" | "rustc") {
                super::tableau_constants::refused(code, &v, &at);
                continue;
            }
            assert_eq!(code, Some(*exit), "{at}: {v}");
            assert_eq!(
                (
                    &v["stats"]["generated"],
                    &v["stats"]["distinct"],
                    &v["stats"]["queue"]
                ),
                (&2.into(), &2.into(), &0.into()),
                "{at}: {v}"
            );
            assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
            let xs: Vec<&Value> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| &s["vars"]["x"])
                .collect();
            assert_eq!(xs, [&Value::from(0), &Value::from(1)], "{at}: {v}");
        }
    }
}

/// TLC's liveness step runs every solution before it reports the safety-temporal violation
/// one of them met. Where the rest print or raise, or the step follows another stop, TLC
/// prints more than one error, so every engine refuses; with nothing more to evaluate the
/// violation stands, under an ALIAS too. TLC's answers are from TLC 2026.11.28, one worker,
/// `-fp 0`
#[test]
fn a_safety_temporal_violation_waits_for_the_rest_of_the_liveness_step() {
    const BFS: &str = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    // TLC exits 12 with the trace x = 0, or y = 10 under the ALIAS, and 2 generated, 2
    // distinct, 1 left on the queue
    let answered = [
        (
            "Next == x' = 1\nProp == (~<>(x = 0)) /\\ (<>[](x = 1))",
            BFS,
            serde_json::json!({"x": 0}),
        ),
        (
            "Next == x' = 1\nProp == (~<>(x = 0)) /\\ (<>[](x = 1))\nAl == [y |-> x + 10]",
            "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS Al\n",
            serde_json::json!({"y": 10}),
        ),
    ];
    let refused = [
        // TLC prints <<"LIVE", 0>> before the violation
        (
            "Next == x' = 1\nProp == (~<>(x = 0)) /\\ (<>[](PrintT(<<\"LIVE\", x>>)))",
            BFS,
        ),
        // TLC reports the \div error, then the violation
        (
            "Next == x' = 1\nProp == (~<>(x = 0)) /\\ (<>[](1 \\div (x - x) = 0))",
            BFS,
        ),
        // TLC reports the false invariant, prints <<"LIVE", 0>>, then reports P1 violated
        (
            "Next == x' = 1\nInv == x = 0\nP1 == ~<>(x = 0)\nP2 == <>[](PrintT(<<\"LIVE\", x>>))",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTIES P1 P2\n",
        ),
    ];
    let cases = answered
        .into_iter()
        .map(|(defs, cfg, shown)| (defs, cfg, Some(shown)))
        .chain(refused.iter().map(|&(defs, cfg)| (defs, cfg, None)));
    for (defs, cfg, answer) in cases {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(dir.path(), "M", &spec(defs), cfg);
        for backend in ["interp"].into_iter().chain(crate::support::BACKENDS) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            let at = format!("{defs} on {backend}");
            let Some(shown) = answer
                .as_ref()
                .filter(|_| !matches!(backend, "jit" | "rustc"))
            else {
                super::tableau_constants::refused(code, &v, &at);
                continue;
            };
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}: {v}");
            assert_eq!(
                (
                    &v["stats"]["generated"],
                    &v["stats"]["distinct"],
                    &v["stats"]["queue"]
                ),
                (&2.into(), &2.into(), &1.into()),
                "{at}: {v}"
            );
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}: {v}");
            assert_eq!(&v["trace"][0]["vars"], shown, "{at}: {v}");
        }
    }
}
