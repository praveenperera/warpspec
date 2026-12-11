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

/// Every engine either gives TLC's verdict or refuses (exit 1)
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(14, 14, 14, 14),
        counts: (2, 2, 0),
    },
    Case {
        // the compiled models refuse a CONSTRAINT that gives no Boolean on a successor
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
        exits: exits(76, 76, 76, 76),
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
        exits: exits(76, 76, 76, 76),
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
        exits: exits(76, 76, 76, 76),
        counts: (2, 3, 1),
    },
    Case {
        // tier 0 refuses a `[][A]_v` conjunct's error in a breadth-first search
        name: "an error in a [][A]_v conjunct",
        defs: "A == x < 1 /\\ x' = x + 1\n\
               C == CASE x = 1 -> x' = 0\n\
               Next == A\n\
               AP == [][CASE x' = 0 -> TRUE]_vars\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(C)\n\
               Live == <>(x = 1)",
        cfg: "SPECIFICATION Spec\nPROPERTY Live\nPROPERTY AP\n",
        exits: exits(1, 13, 13, 13),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error computing a successor, with no fairness to raise",
        defs: "Next == CASE x = 0 -> x' = 1\n\
               Spec == Init /\\ [][Next]_vars\n\
               Live == <>(x = 1)",
        cfg: LIVE,
        exits: exits(75, 75, 75, 75),
        counts: (2, 2, 0),
    },
    Case {
        name: "an error computing a successor, with WF and no PROPERTY to check",
        defs: "Next == CASE x = 0 -> x' = 1\n\
               Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)",
        cfg: "SPECIFICATION Spec\n",
        exits: exits(75, 75, 75, 75),
        counts: (2, 2, 0),
    },
];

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
            // tier 0's totals where it stopped, the compiled search's otherwise
            let bfs = match &v["stopped_bfs"] {
                Value::Null => &v["compiled_bfs"],
                at => at,
            };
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
    // the labeled search behind --coverage and --dump-dot runs TLC's liveness step at the
    // stop as the plain search does
    Whole {
        name: "WF raising after an error computing a successor, under --coverage",
        tla: WF_RAISING,
        cfg: LIVE,
        args: &["--coverage"],
        exits: exits(255, 255, 255, 255),
        counts: (2, 2, 0),
        trace: 2,
    },
    Whole {
        name: "WF raising after an error computing a successor, under --dump-dot",
        tla: WF_RAISING,
        cfg: LIVE,
        args: &["--dump-dot", "{dir}/states.dot"],
        exits: exits(255, 255, 255, 255),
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
        exits: exits(255, 255, 255, 255),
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
        exits: exits(75, 75, 75, 75),
        counts: (3, 3, 1),
        trace: 2,
    },
    // under a VIEW TLC reads the tableau on each successor Next generated: (2, 1) shares
    // (2, 0)'s view but raises, so TLC skips its replay. Tier 0 cannot tell whether TLC's
    // node reaches the atom, so it refuses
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
        exits: exits(1, 255, 255, 255),
        counts: (3, 2, 1),
        trace: 1,
    },
    // under a SYMMETRY TLC still runs its liveness step on the stopped state, where WF's
    // ENABLED raises. Tier 0 checks the temporal PROPERTIES by a second search over every
    // state, so it records no graph to run that step on and refuses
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
        exits: exits(1, 255, 255, 255),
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
        exits: exits(76, 76, 76, 76),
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
            let bfs = match &v["stopped_bfs"] {
                Value::Null => &v["compiled_bfs"],
                at => at,
            };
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
