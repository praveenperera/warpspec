//! How TLC's liveness checking meets a state's successors and recovers a counterexample.
//! Under a VIEW its liveness step keeps each state's successors in a set keyed by the
//! successor's own fingerprint, not its view's (`LiveCheck.addNextState`), so a second
//! successor equal to an earlier one, or the stutter behind a generated self-loop, is never
//! read: the first copy keeps its representation and level, and a step to the stutter reads
//! its next state at the source's own level. TLC then recovers a lasso by
//! running Init and Next again, each step from a state at its depth in the lasso (the first
//! at 1), the closing step from the last state too, and names the violated property by
//! reading each lasso state at its depth and a step's next state at the depth of the state it
//! steps to, repeating what these print and write to its registers. The check once read the
//! stutter behind `x' = 2..2` from `{2}` and raised TLC's error where TLC passes, read the
//! stutter's next state one level deeper and passed where TLC raises its error, ran every
//! recovered step at level 1, printing or matching what TLC does not, read the lasso's states
//! at whatever level the search left, and kept the search's register writes where TLC's
//! recovery writes them again.
//!
//! TLC's liveness printer recovers a lasso's stem and the cycle's first state before its
//! first ALIAS row, then each later state just before the row of the state ahead of it, names
//! the property, prints the trace and only then recovers the closing step; it prints the
//! trace to a state that violates a safety part of a property the same way, with no stem and
//! with no closing step. The check once ran the whole recovery and the closing step before
//! the first ALIAS row, and printed none of a safety-temporal violation's recovery and
//! refused its ALIAS and POSTCONDITION.
//!
//! After a liveness error's trace TLC expands the state again only to rebuild a call stack.
//! What Next prints there is diagnostic, so each case below lists Next's prints once, without
//! that last expansion's. Where Next or a successor check reads runtime state, that expansion
//! may fail where the search did not and TLC exits 14, so the check refuses those specs.
//!
//! When TLC's safety-temporal checker reaches a state it already expanded with a new tableau
//! node, it reads that state's atoms again and, unless they meet the violation first, runs
//! Next on it again, in the order of its own state set. The check repeated none of it and
//! dropped what that Next prints; it now refuses such a revisit where the atoms, Next, the
//! VIEW or a constraint reach a runtime operator, and answers where they do not.
//!
//! The compiled searches check no temporal property and refuse
//! each case; a cold default check answers on tier 0. TLC's answers are from TLC 2026.11.28,
//! one worker, `-fp 0`

use serde_json::{Value, json};

use crate::harness::AUTO_COLD;
use crate::support::{check, check_every_run, totals, write_spec};

/// TLC's answer for one spec: its exit, totals (generated, distinct), the values of `x` its
/// trace or lasso shows as a JSON array, and what it prints, in order
struct Answer {
    exit: i32,
    counts: (u64, u64),
    states: &'static str,
    prints: &'static [&'static str],
}

/// A module `M` over `VARIABLE x` with `defs` after it, its cfg, and TLC's answer, or None
/// where every engine refuses
struct Case {
    name: &'static str,
    defs: &'static str,
    cfg: &'static str,
    answer: Option<Answer>,
}

const BFS: &str = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
const VIEW: &str = "INIT Init\nNEXT Next\nVIEW V\nPROPERTY Prop\n";
const ALIAS: &str = "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS A\n";
const ALIASPOST: &str = "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS A\nPOSTCONDITION Post\n";
const SPECAP: &str = "SPECIFICATION Spec\nPROPERTY Prop\nALIAS A\nPOSTCONDITION Post\n";

/// The case whose search uses nothing a compiled one declines: the interpreter evaluates its
/// ALIAS and POSTCONDITION once the search has ended
const ALIAS_RECORDS: &str =
    "TLC's CounterExample of a safety-temporal violation holds the ALIAS's records";

const CASES: &[Case] = &[
    Case {
        name: "a self-loop to a state equal to its source hides the stutter under a VIEW",
        defs: "Init == x = {2}\n\
               Next == x' = 2..2\n\
               V == x\n\
               Prop == (x = {2}) \\/ <>(ToString(x) = \"{2}\" /\\ 1 \\div (Cardinality(x) - 1) = 0)",
        cfg: VIEW,
        answer: Some(Answer {
            exit: 0,
            counts: (2, 1),
            states: "[]",
            prints: &[],
        }),
    },
    // TLC 2026.11.28 passes with 5 generated and 2 distinct, but the stutter's evaluation
    // interns `"{1}"` and the successor's interns `"2..2"`, in an order TLC's fingerprints
    // decide, and TLC's string order and hashes follow that order, so the check refuses
    Case {
        name: "a later successor equal to an earlier one is not read under a VIEW",
        defs: "Init == x = {1}\n\
               Next == x' = 2..2 \\/ x' = {2}\n\
               V == x\n\
               Prop == (x = {1}) \\/ <>(ToString(x) = \"{2}\" /\\ 1 \\div (Cardinality(x) - 1) = 0)",
        cfg: VIEW,
        answer: None,
    },
    Case {
        name: "the first of two equal successors is the one read under a VIEW",
        defs: "Init == x = {1}\n\
               Next == x' = {2} \\/ x' = 2..2\n\
               V == x\n\
               Prop == (x = {1}) \\/ <>(ToString(x) = \"{2}\" /\\ 1 \\div (Cardinality(x) - 1) = 0)",
        cfg: VIEW,
        answer: Some(Answer {
            exit: 255,
            counts: (3, 2),
            states: "[[1]]",
            prints: &[],
        }),
    },
    Case {
        name: "the implicit stutter's next state is at its source's level",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 1)\n\
               Prop == <>[][1 \\div (TLCGet(\"level\")' - TLCGet(\"level\")) = 1 \\/ x = 9]_x",
        cfg: BFS,
        answer: Some(Answer {
            exit: 255,
            counts: (2, 2),
            states: "[0]",
            prints: &[],
        }),
    },
    Case {
        name: "a recovered step runs at the depth of the state it leaves",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1)\n\
               \\/ (x = 1 /\\ x' = 2 /\\ PrintT(<<\"N\", TLCGet(\"level\")>>))\n\
               \\/ (x = 2 /\\ x' = 2)\n\
               Prop == <>(x = 99)",
        cfg: BFS,
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &["<<\"N\", 2>>", "<<\"N\", 2>>"],
        }),
    },
    Case {
        name: "the closing step runs at the depth of the lasso's last state",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2)\n\
               \\/ (x = 2 /\\ TLCGet(\"level\") = 3 /\\ x' = 1)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: "SPECIFICATION Spec\nPROPERTY Prop\n",
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[],
        }),
    },
    Case {
        name: "naming the property reads the first lasso state at level 1",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 1)\n\
               Prop == <>((x = 0 /\\ TLCGet(\"level\") # 1 /\\ PrintT(<<\"BAD\", x>>)) \\/ x = 99)",
        cfg: BFS,
        answer: Some(Answer {
            exit: 13,
            counts: (3, 2),
            states: "[0,1]",
            prints: &[],
        }),
    },
    Case {
        name: "naming the property reads each step's states at their depths",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2) \\/ (x = 2 /\\ x' = 1)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == []<><<PrintT(<<\"S\", x, x', TLCGet(\"level\"), TLCGet(\"level\")'>>) /\\ x = 9>>_x",
        cfg: "SPECIFICATION Spec\nPROPERTY Prop\n",
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "<<\"S\", 0, 1, 1, 2>>",
                "<<\"S\", 1, 2, 2, 3>>",
                "<<\"S\", 2, 1, 3, 4>>",
                "<<\"S\", 0, 1, 1, 2>>",
                "<<\"S\", 1, 2, 2, 3>>",
                "<<\"S\", 2, 1, 3, 2>>",
            ],
        }),
    },
    // TLC prints "Init" again recovering the lasso, which the check walks live
    Case {
        name: "a printing Init beside a safety part TLC's recovery runs again",
        defs: "Init == PrintT(\"Init\") /\\ x = 1\n\
               Next == x = 1 /\\ x' = 1\n\
               Prop == (~<>(x = 0)) /\\ <>(x = 99)",
        cfg: BFS,
        answer: Some(Answer {
            exit: 13,
            counts: (2, 1),
            states: "[1]",
            prints: &["\"Init\"", "\"Init\""],
        }),
    },
    // TLC's recovery runs Init's write again, so its POSTCONDITION prints <<"POST", 0>>
    Case {
        name: "a register write TLC's recovery makes again",
        defs: "Init == TLCSet(1, 0) /\\ x = 1\n\
               Next == x = 1 /\\ x' = 1 /\\ TLCSet(1, TLCGet(1) + 1)\n\
               Post == PrintT(<<\"POST\", TLCGet(1)>>)\n\
               Prop == (~<>(x = 0)) /\\ <>(x = 99)",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\nPOSTCONDITION Post\n",
        answer: Some(Answer {
            exit: 13,
            counts: (2, 1),
            states: "[1]",
            prints: &["<<\"POST\", 0>>"],
        }),
    },
    // TLC prints "Init" again recovering the lasso
    Case {
        name: "a printing Init under a VIEW",
        defs: "Init == PrintT(\"Init\") /\\ x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 0)\n\
               V == x\n\
               Prop == <>(x = 99)",
        cfg: VIEW,
        answer: None,
    },
    // TLC's recovery evaluates no invariant, so each prints once
    Case {
        name: "a printing invariant TLC's recovery never runs",
        defs: "Init == x = 1\n\
               Next == x = 1 /\\ x' = 1\n\
               Inv == PrintT(<<\"INV\", x>>)\n\
               Prop == (~<>(x = 0)) /\\ <>(x = 99)",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: Some(Answer {
            exit: 13,
            counts: (2, 1),
            states: "[1]",
            prints: &["<<\"INV\", 1>>"],
        }),
    },
    Case {
        name: "a printing invariant under a VIEW",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 0)\n\
               V == x\n\
               Inv == PrintT(<<\"INV\", x>>)\n\
               Prop == <>(x = 99)",
        cfg: "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: Some(Answer {
            exit: 13,
            counts: (3, 2),
            states: "[0]",
            prints: &["<<\"INV\", 0>>", "<<\"INV\", 1>>"],
        }),
    },
    Case {
        name: "a liveness error prints Next once, not again for TLC's call-stack expansion",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1 /\\ PrintT(<<\"N\", x>>)) \\/ (x = 1 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               \\/ (x = 2 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               Prop == []<>(1 \\div (x - 2) = 0 \\/ TRUE)",
        cfg: BFS,
        answer: Some(Answer {
            exit: 255,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"N\", 2>>",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
            ],
        }),
    },
    Case {
        name: "a liveness error recovers under the ALIAS rows, and TLC runs no POSTCONDITION",
        defs: "ASSUME TLCSet(1, 0)\n\
               Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == (x = 0 /\\ x' = 1 /\\ PrintT(<<\"N\", x>>)) \\/ (x = 1 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               \\/ (x = 2 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>) /\\ TLCSet(1, 1))\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, TLCGet(1)>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(1)>>)\n\
               Prop == []<>(1 \\div (x - 2) = 0 \\/ TRUE)",
        cfg: ALIASPOST,
        answer: Some(Answer {
            exit: 255,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"N\", 2>>",
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"A\", 0, 1>>",
                "<<\"A\", 1, 1>>",
                "<<\"N\", 1>>",
                "<<\"A\", 2, 1>>",
            ],
        }),
    },
    Case {
        name: "a liveness error on the initial state's step prints Next once",
        defs: "Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == x < 2 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x>>)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x>>)]\n\
               Prop == []<><<1 \\div (x' - 1) = 0 \\/ TRUE>>_x",
        cfg: ALIAS,
        answer: Some(Answer {
            exit: 255,
            counts: (2, 2),
            states: "[0]",
            prints: &["\"I\"", "<<\"N\", 0>>"],
        }),
    },
    Case {
        name: "a liveness error at depth 2 recovers under the ALIAS",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == x' = x + 1 /\\ x < 3 /\\ PrintT(<<\"N\", x>>)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x>>)]\n\
               Prop == []<>(1 \\div (x - 1) = 0 \\/ TRUE)",
        cfg: ALIAS,
        answer: Some(Answer {
            exit: 255,
            counts: (3, 3),
            states: "[0,1]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"I\", 0>>",
                "<<\"A\", 0>>",
                "<<\"N\", 0>>",
                "<<\"A\", 1>>",
            ],
        }),
    },
    // TLC's call-stack expansion of the state after the liveness error's trace fails the
    // Assert and TLC exits 14; Next reads a register, so the check refuses it
    Case {
        name: "a call-stack expansion whose Assert fails where the search's did not, exit 14",
        defs: "ASSUME TLCSet(1, 0)\n\
               Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2)\n\
               \\/ (x = 2 /\\ x' = 2 /\\ TLCSet(1, TLCGet(1) + 1) /\\ Assert(TLCGet(1) < 2, \"boom\"))\n\
               Prop == []<>(1 \\div (x - 2) = 0 \\/ TRUE)",
        cfg: BFS,
        answer: None,
    },
    Case {
        name: "a safety-temporal violation's recovery runs Init and Next again",
        defs: "Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == (x = 0 /\\ x' = 1 /\\ PrintT(<<\"N\", x>>)) \\/ (x = 1 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               \\/ (x = 2 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 2))",
        cfg: BFS,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"N\", 2>>",
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
            ],
        }),
    },
    Case {
        name: "a safety-temporal violation's ALIAS rows interleave with its recovery, then its POSTCONDITION",
        defs: "ASSUME TLCSet(1, 0)\n\
               Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == (x = 0 /\\ x' = 1 /\\ PrintT(<<\"N\", x>>))\n\
               \\/ (x = 1 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>) /\\ TLCSet(1, TLCGet(1) + 1))\n\
               \\/ (x = 2 /\\ x' = 2 /\\ PrintT(<<\"N\", x>>))\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, TLCGet(1)>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(1), TLCGet(\"stats\").distinct>>)\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 2))",
        cfg: ALIASPOST,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"N\", 2>>",
                "\"I\"",
                "<<\"N\", 0>>",
                "<<\"A\", 0, 1>>",
                "<<\"N\", 1>>",
                "<<\"A\", 1, 2>>",
                "<<\"A\", 2, 2>>",
                "<<\"POST\", 2, 3>>",
            ],
        }),
    },
    Case {
        name: "a safety-temporal violation's ALIAS reads each state at its depth, the last paired with itself",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == (x < 3 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>)) \\/ (x = 3 /\\ x' = 3)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, x', TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 3))",
        cfg: ALIASPOST,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 4),
            states: "[0,1,2]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 2, 3>>",
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"A\", 0, 1, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"A\", 1, 2, 2>>",
                "<<\"A\", 2, 2, 3>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    Case {
        name: "a safety-temporal violation on an initial state",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == (x < 3 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>)) \\/ (x = 3 /\\ x' = 3)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, x', TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Prop == (~<>(x = 0)) /\\ (<>[](x = 3))",
        cfg: ALIASPOST,
        answer: Some(Answer {
            exit: 12,
            counts: (2, 2),
            states: "[0]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"I\", 0>>",
                "<<\"A\", 0, 0, 1>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    // TLC's liveness checker records the counterexample under the ALIAS, `[x |-> 0, a |-> TRUE]`
    Case {
        name: ALIAS_RECORDS,
        defs: "Init == x = 0\n\
               Next == (x < 2 /\\ x' = x + 1) \\/ (x = 2 /\\ x' = 2)\n\
               A == [x |-> x, a |-> TRUE]\n\
               Post == PrintT(Cardinality(CounterExample.state))\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 2))",
        cfg: ALIASPOST,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &["3"],
        }),
    },
    // TLC's own lookup of `Trace` reads past the states its liveness checker holds and raises
    // on every state after the first
    Case {
        name: "Trace in the ALIAS of a safety-temporal violation, whose lookup TLC reads past its states",
        defs: "Init == x = 0\n\
               Next == (x < 3 /\\ x' = x + 1) \\/ (x = 3 /\\ x' = 3)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, Cardinality(DOMAIN Trace)>>)]\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 3))",
        cfg: ALIAS,
        answer: None,
    },
    // TLC evaluates the property again to name it, reading the register then; nothing writes
    // it after the ASSUMEs, so that pass reads what the search read
    Case {
        name: "a safety-temporal property reading a register, which TLC evaluates again naming it",
        defs: "ASSUME TLCSet(1, 0)\n\
               Init == x = 0\n\
               Next == (x < 3 /\\ x' = x + 1) \\/ (x = 3 /\\ x' = 3)\n\
               Prop == (~<>(x = 2 /\\ TLCGet(1) = 0)) /\\ (<>[](x = 3))",
        cfg: BFS,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 4),
            states: "[0,1,2]",
            prints: &[],
        }),
    },
    Case {
        name: "a lasso's stem is recovered before its ALIAS rows, each later state before the row ahead of it, and the closing step last",
        defs: "ASSUME TLCSet(1, 0)\n\
               Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == (x < 4 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>) /\\ TLCSet(1, TLCGet(1) + 1))\n\
               \\/ (x = 4 /\\ x' = 2 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>))\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, TLCGet(1), TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(1), TLCGet(\"level\")>>)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (6, 5),
            states: "[0,1,2,3,4]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 3, 4>>",
                "<<\"N\", 3, 4>>",
                "<<\"N\", 3, 4>>",
                "<<\"N\", 3, 4>>",
                "<<\"N\", 4, 5>>",
                "<<\"N\", 4, 5>>",
                "<<\"N\", 4, 5>>",
                "<<\"N\", 4, 5>>",
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"A\", 0, 18, 1>>",
                "<<\"A\", 1, 18, 2>>",
                "<<\"N\", 2, 3>>",
                "<<\"A\", 2, 19, 3>>",
                "<<\"N\", 3, 4>>",
                "<<\"A\", 3, 20, 4>>",
                "<<\"A\", 4, 20, 5>>",
                "<<\"N\", 4, 5>>",
                "<<\"POST\", 20, 0>>",
            ],
        }),
    },
    Case {
        name: "an ALIAS's register writes reach the recovery steps after its row",
        defs: "ASSUME TLCSet(2, 0)\n\
               Init == x = 0\n\
               Next == (x < 3 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x, TLCGet(2)>>)) \\/ (x = 3 /\\ x' = 1 /\\ PrintT(<<\"N\", x, TLCGet(2)>>))\n\
               A == [x |-> x, a |-> TLCSet(2, TLCGet(2) + 10)]\n\
               Post == PrintT(<<\"POST\", TLCGet(2)>>)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (5, 4),
            states: "[0,1,2,3]",
            prints: &[
                "<<\"N\", 0, 0>>",
                "<<\"N\", 0, 0>>",
                "<<\"N\", 0, 0>>",
                "<<\"N\", 0, 0>>",
                "<<\"N\", 1, 0>>",
                "<<\"N\", 1, 0>>",
                "<<\"N\", 1, 0>>",
                "<<\"N\", 1, 0>>",
                "<<\"N\", 2, 0>>",
                "<<\"N\", 2, 0>>",
                "<<\"N\", 2, 0>>",
                "<<\"N\", 2, 0>>",
                "<<\"N\", 3, 0>>",
                "<<\"N\", 3, 0>>",
                "<<\"N\", 3, 0>>",
                "<<\"N\", 3, 0>>",
                "<<\"N\", 0, 0>>",
                "<<\"N\", 1, 10>>",
                "<<\"N\", 2, 20>>",
                "<<\"N\", 3, 40>>",
                "<<\"POST\", 40>>",
            ],
        }),
    },
    Case {
        name: "a cycle through the initial state recovers each state before the row ahead of it",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == x' = (x + 1) % 3 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, x', TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"A\", 0, 1, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"A\", 1, 2, 2>>",
                "<<\"A\", 2, 0, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    Case {
        name: "a lasso ending in a stutter has no closing step",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == (x < 2 /\\ x' = x + 1 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>)) \\/ (x = 2 /\\ x' = 2 /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>))\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, x', TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 1, 2>>",
                "<<\"N\", 2, 3>>",
                "<<\"N\", 2, 3>>",
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 1, 2>>",
                "<<\"A\", 0, 1, 1>>",
                "<<\"A\", 1, 2, 2>>",
                "<<\"A\", 2, 2, 3>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    Case {
        name: "a one-state lasso",
        defs: "Init == x = 0 /\\ PrintT(<<\"I\", TLCGet(\"level\")>>)\n\
               Next == x' = x /\\ PrintT(<<\"N\", x, TLCGet(\"level\")>>)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, x', TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               Prop == <>(x = 99)",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (2, 1),
            states: "[0]",
            prints: &[
                "<<\"I\", 0>>",
                "<<\"N\", 0, 1>>",
                "<<\"N\", 0, 1>>",
                "<<\"I\", 0>>",
                "<<\"A\", 0, 0, 1>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    Case {
        name: "a lasso's property is named after its ALIAS rows and before the closing step",
        defs: "Init == x = 0\n\
               Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2) \\/ (x = 2 /\\ x' = 1)\n\
               Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
               A == [x |-> x, a |-> PrintT(<<\"A\", x, TLCGet(\"level\")>>)]\n\
               Post == PrintT(<<\"POST\", TLCGet(\"level\")>>)\n\
               Prop == []<><<PrintT(<<\"S\", x, x', TLCGet(\"level\"), TLCGet(\"level\")'>>) /\\ x = 9>>_x",
        cfg: SPECAP,
        answer: Some(Answer {
            exit: 13,
            counts: (4, 3),
            states: "[0,1,2]",
            prints: &[
                "<<\"S\", 0, 1, 1, 2>>",
                "<<\"S\", 1, 2, 2, 3>>",
                "<<\"S\", 2, 1, 3, 4>>",
                "<<\"A\", 0, 1>>",
                "<<\"A\", 1, 2>>",
                "<<\"A\", 2, 3>>",
                "<<\"S\", 0, 1, 1, 2>>",
                "<<\"S\", 1, 2, 2, 3>>",
                "<<\"S\", 2, 1, 3, 2>>",
                "<<\"POST\", 0>>",
            ],
        }),
    },
    // TLC's safety-temporal checker meets the violation on the step back to `x = 0` after it
    // runs Next on `x = 2` again, printing `<<"N", 2>>` once more before its recovery
    Case {
        name: "a safety-temporal check that runs a printing Next again on a state it expanded",
        defs: "Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == PrintT(<<\"N\", x>>) /\\ x' = (x + 1) % 3\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 1))",
        cfg: BFS,
        answer: None,
    },
    // TLC prints `<<"N", 0>>`, `<<"N", 1>>`, `<<"N", 1>>`, `<<"N", 2>>`, `<<"N", 0>>` and exits 0
    Case {
        name: "a holding safety-temporal property whose check runs a printing Next again",
        defs: "Init == x = 0\n\
               Next == PrintT(<<\"N\", x>>) /\\ x' = (x + 1) % 3\n\
               Prop == [](x = 1 => [](x # 5))",
        cfg: BFS,
        answer: Some(Answer {
            exit: 0,
            counts: (4, 3),
            states: "[]",
            prints: &[
                "<<\"N\", 0>>",
                "<<\"N\", 1>>",
                "<<\"N\", 1>>",
                "<<\"N\", 2>>",
                "<<\"N\", 0>>",
            ],
        }),
    },
    Case {
        name: "a safety-temporal violation on a step back to an expanded state, with a pure Next",
        defs: "Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == x' = (x + 1) % 3\n\
               Prop == (~<>(x = 2)) /\\ (<>[](x = 1))",
        cfg: BFS,
        answer: Some(Answer {
            exit: 12,
            counts: (4, 3),
            states: "[0,1,2,0]",
            prints: &["\"I\"", "\"I\""],
        }),
    },
    Case {
        name: "a holding safety-temporal property with a pure Next",
        defs: "Init == x = 0 /\\ PrintT(\"I\")\n\
               Next == x' = (x + 1) % 3\n\
               Prop == [](x = 1 => [](x # 5))",
        cfg: BFS,
        answer: Some(Answer {
            exit: 0,
            counts: (4, 3),
            states: "[]",
            prints: &["\"I\""],
        }),
    },
];

/// The values of `x` a report's trace or lasso shows, in order
fn shown(v: &Value) -> Vec<Value> {
    let lasso = &v["lasso_trace"];
    let steps: Vec<&Value> = if lasso.is_null() {
        v["trace"].as_array().into_iter().flatten().collect()
    } else {
        ["stem", "cycle"]
            .iter()
            .flat_map(|k| lasso[*k].as_array().into_iter().flatten())
            .collect()
    };
    steps.iter().map(|s| s["vars"]["x"].clone()).collect()
}

#[test]
fn lasso_recovery_and_view_successors_follow_tlc() {
    for case in CASES {
        let dir = tempfile::tempdir().unwrap();
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC, TLCExt\nVARIABLE x\n{}\n====\n",
            case.defs
        );
        let (p, c) = write_spec(dir.path(), "M", &tla, case.cfg);
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            let at = format!("{} on {backend}", case.name);
            // every other case uses ToString, PrintT, TLCSet, TLCGet, ALIAS, or POSTCONDITION as
            // compiled searches decline while AUTO_COLD answers on tier 0
            let declined = matches!(backend, "jit" | "rustc") && case.name != ALIAS_RECORDS;
            let Some(want) = case.answer.as_ref().filter(|_| !declined) else {
                super::tableau_constants::refused(code, &v, &at);
                continue;
            };
            assert_eq!(code, Some(want.exit), "{at}: {v}");
            let bfs = totals(&v);
            assert_eq!(bfs["generated"], want.counts.0, "{at}: {v}");
            assert_eq!(bfs["distinct"], want.counts.1, "{at}: {v}");
            assert_eq!(v["prints"], json!(want.prints), "{at}: {v}");
            let states: Value = serde_json::from_str(want.states).unwrap();
            assert_eq!(json!(shown(&v)), states, "{at}: {v}");
            if want.exit == 255 {
                assert_eq!(
                    v["error"]["message"], r"The second argument of \div is 0.",
                    "{at}: {v}"
                );
                assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}: {v}");
            }
        }
    }
}

/// What TLC's `CounterExample` holds of one failure
struct Recorded {
    name: &'static str,
    cfg: &'static str,
    exit: i32,
    /// The states before the cycle and in it, where the failure is a lasso
    lasso: Option<(usize, usize)>,
    /// Generated and distinct states
    counts: (u64, u64),
    /// TLC's own lines
    prints: &'static str,
}

const RECORDED_SPEC: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Up == x < 2 /\ x' = x + 1
Down(i) == x = 2 /\ x' = i
Init == x = 0
ToMiddle == Up \/ Down(1)
ToFirst == Up \/ Down(0)
Middle == Init /\ [][ToMiddle]_x /\ WF_x(ToMiddle)
First == Init /\ [][ToFirst]_x /\ WF_x(ToFirst)
Stutter == Init /\ [][Up]_x /\ WF_x(Up)
Sits == Init /\ [][Up \/ Down(2)]_x
Still == Init /\ [][x = 7 /\ x' = 8]_x
Never == <>(x = 5)
Next == ToMiddle
Bare == Init /\ [][Next /\ x < 5]_x /\ WF_x(Next)
NotTwo == (~<>(x = 2)) /\ (<>[](x = 2))
Small == x < 2
Shown == [x |-> x, twice |-> 2 * x]
Raises == [x |-> 4 \div (x - 1)]
Primed == [x |-> x, after |-> x']
Loud == IF PrintT(<<"shown", x>>) THEN Raises ELSE <<>>
Steps == {<<e[1], e[2].name, e[2].location.beginLine, e[3]>> : e \in CounterExample.action}
Post == /\ PrintT(Steps)
        /\ PrintT(CounterExample.state)
        /\ PrintT(ToTrace(CounterExample))
        /\ PrintT({e[2] : e \in {d \in CounterExample.action : d[1][1] = 3}})
====
"#;

/// TLC 2026.11.28's answers, one worker. A lasso's counterexample holds the raw states and one
/// more step, its closing one, by the action that takes it; a finite violation's holds the
/// ALIAS's records
const RECORDED: &[Recorded] = &[
    Recorded {
        name: "back to the middle",
        cfg: "SPECIFICATION Middle\nPROPERTY Never\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((1, 2)),
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "Down", 5, <<2, [x |-> 1]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 1],
    parameters |-> <<"i">> ] }"#,
    },
    Recorded {
        name: "back to the first state",
        cfg: "SPECIFICATION First\nPROPERTY Never\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((0, 3)),
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "Down", 5, <<1, [x |-> 0]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 0],
    parameters |-> <<"i">> ] }"#,
    },
    Recorded {
        name: "stuttering after an action",
        cfg: "SPECIFICATION Stutter\nPROPERTY Never\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((2, 1)),
        counts: (3, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "Up", 4, <<3, [x |-> 2]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "Up",
    location |->
        [ beginLine |-> 4,
          beginColumn |-> 7,
          endLine |-> 4,
          endColumn |-> 25,
          module |-> "M" ] ] }"#,
    },
    Recorded {
        name: "stuttering on an initial state",
        cfg: "SPECIFICATION Still\nPROPERTY Never\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((0, 1)),
        counts: (1, 1),
        prints: r#"{<<<<1, [x |-> 0]>>, "UnnamedAction", 0, <<1, [x |-> 0]>>>>}
{<<1, [x |-> 0]>>}
<<[x |-> 0]>>
{}"#,
    },
    Recorded {
        name: "an ALIAS changes a lasso's rows, not its counterexample",
        cfg: "SPECIFICATION Middle\nPROPERTY Never\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((1, 2)),
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "Down", 5, <<2, [x |-> 1]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 1],
    parameters |-> <<"i">> ] }"#,
    },
    Recorded {
        name: "an ALIAS that raises on a lasso",
        cfg: "SPECIFICATION Middle\nPROPERTY Never\nALIAS Raises\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((1, 2)),
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "Down", 5, <<2, [x |-> 1]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 1],
    parameters |-> <<"i">> ] }"#,
    },
    Recorded {
        name: "a finite temporal violation",
        cfg: "SPECIFICATION Sits\nPROPERTY NotTwo\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 12,
        lasso: None,
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{}"#,
    },
    Recorded {
        name: "an ALIAS a finite temporal violation records",
        cfg: "SPECIFICATION Sits\nPROPERTY NotTwo\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 12,
        lasso: None,
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0, twice |-> 0]>>, "Up", 4, <<2, [x |-> 1, twice |-> 2]>>>>,
  <<<<2, [x |-> 1, twice |-> 2]>>, "Up", 4, <<3, [x |-> 2, twice |-> 4]>>>> }
{ <<1, [x |-> 0, twice |-> 0]>>,
  <<2, [x |-> 1, twice |-> 2]>>,
  <<3, [x |-> 2, twice |-> 4]>> }
<<[x |-> 0, twice |-> 0], [x |-> 1, twice |-> 2], [x |-> 2, twice |-> 4]>>
{}"#,
    },
    Recorded {
        name: "an ALIAS that raises on a finite temporal violation",
        cfg: "SPECIFICATION Sits\nPROPERTY NotTwo\nALIAS Raises\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 12,
        lasso: None,
        counts: (4, 3),
        prints: r#"{<<<<1, [x |-> -4]>>, "Up", 4, <<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>>>, <<<<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>, "Up", 4, <<3, [x |-> 4]>>>>}
{<<1, [x |-> -4]>>, <<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>, <<3, [x |-> 4]>>}
<<[x |-> -4], [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."], [x |-> 4]>>
{}"#,
    },
    Recorded {
        name: "an invariant with a split Next",
        cfg: "SPECIFICATION Middle\nINVARIANT Small\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 12,
        lasso: None,
        counts: (3, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "Up", 4, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "Up", 4, <<3, [x |-> 2]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{}"#,
    },
    Recorded {
        name: "an invariant under an ALIAS",
        cfg: "SPECIFICATION Middle\nINVARIANT Small\nALIAS Shown\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 12,
        lasso: None,
        counts: (3, 3),
        prints: r#"{ <<<<1, [x |-> 0, twice |-> 0]>>, "Up", 4, <<2, [x |-> 1, twice |-> 2]>>>>,
  <<<<2, [x |-> 1, twice |-> 2]>>, "Up", 4, <<3, [x |-> 2, twice |-> 4]>>>> }
{ <<1, [x |-> 0, twice |-> 0]>>,
  <<2, [x |-> 1, twice |-> 2]>>,
  <<3, [x |-> 2, twice |-> 4]>> }
<<[x |-> 0, twice |-> 0], [x |-> 1, twice |-> 2], [x |-> 2, twice |-> 4]>>
{}"#,
    },
    Recorded {
        name: "a step no definition names, in a spec that defines Next",
        cfg: "SPECIFICATION Bare\nPROPERTY Never\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
        exit: 13,
        lasso: Some((1, 2)),
        counts: (4, 3),
        prints: r#"{ <<<<1, [x |-> 0]>>, "UnnamedAction", 16, <<2, [x |-> 1]>>>>,
  <<<<2, [x |-> 1]>>, "UnnamedAction", 16, <<3, [x |-> 2]>>>>,
  <<<<3, [x |-> 2]>>, "UnnamedAction", 16, <<2, [x |-> 1]>>>> }
{<<1, [x |-> 0]>>, <<2, [x |-> 1]>>, <<3, [x |-> 2]>>}
<<[x |-> 0], [x |-> 1], [x |-> 2]>>
{ [ name |-> "UnnamedAction",
    location |->
        [ beginLine |-> 16,
          beginColumn |-> 20,
          endLine |-> 16,
          endColumn |-> 32,
          module |-> "M" ] ] }"#,
    },
];

/// A POSTCONDITION that read a temporal violation's `CounterExample`, or the actions of a Next
/// that TLC splits, stopped the check with no answer
#[test]
fn a_postcondition_reads_the_counterexample_tlc_records() {
    for case in RECORDED {
        for (run, code, v) in check_every_run(RECORDED_SPEC, case.cfg, &[], &[]) {
            let at = format!("{} on {run:?}: {v}", case.name);
            assert_eq!(code, Some(case.exit), "{at}");
            let totals = totals(&v);
            assert_eq!(totals["generated"], case.counts.0, "{at}");
            assert_eq!(totals["distinct"], case.counts.1, "{at}");
            let printed: Vec<&str> = v["prints"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}"))
                .iter()
                .filter_map(Value::as_str)
                .collect();
            assert_eq!(printed.join("\n"), case.prints, "{at}");
            let violation = &v["violation"];
            match case.lasso {
                Some((stem, cycle)) => {
                    assert_eq!(violation["property"], "Never", "{at}");
                    let lasso = json!({"stem": stem, "cycle": cycle});
                    assert_eq!(violation["lasso"], lasso, "{at}");
                    assert_eq!(json!(shown(&v)), states(case.cfg, stem + cycle), "{at}");
                }
                None => {
                    let property = if case.cfg.contains("Small") {
                        "Small"
                    } else {
                        "NotTwo"
                    };
                    assert_eq!(violation["property"], property, "{at}");
                    assert_eq!(json!(shown(&v)), states(case.cfg, 3), "{at}");
                }
            }
        }
    }
}

/// TLC 2026.11.28's answers under `-simulate num=3 -depth 9`, each exit 13 by `Never`: the
/// SPECIFICATION, the ALIAS, and what the check prints. The simulator records a lasso by what the
/// ALIAS gave each state it showed, evaluated once, and a stutter by no action
const SIMULATED: &[(&str, &str, &str)] = &[
    (
        "Middle",
        "Shown",
        r#"{ <<<<1, [x |-> 0, twice |-> 0]>>, "Up", 4, <<2, [x |-> 1, twice |-> 2]>>>>,
  <<<<2, [x |-> 1, twice |-> 2]>>, "Up", 4, <<3, [x |-> 2, twice |-> 4]>>>>,
  <<<<3, [x |-> 2, twice |-> 4]>>, "Down", 5, <<2, [x |-> 1, twice |-> 2]>>>> }
{ <<1, [x |-> 0, twice |-> 0]>>,
  <<2, [x |-> 1, twice |-> 2]>>,
  <<3, [x |-> 2, twice |-> 4]>> }
<<[x |-> 0, twice |-> 0], [x |-> 1, twice |-> 2], [x |-> 2, twice |-> 4]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 1],
    parameters |-> <<"i">> ] }"#,
    ),
    (
        "Stutter",
        "Shown",
        r#"{ <<<<1, [x |-> 0, twice |-> 0]>>, "Up", 4, <<2, [x |-> 1, twice |-> 2]>>>>,
  <<<<2, [x |-> 1, twice |-> 2]>>, "Up", 4, <<3, [x |-> 2, twice |-> 4]>>>>,
  << <<3, [x |-> 2, twice |-> 4]>>,
     "UnnamedAction",
     0,
     <<3, [x |-> 2, twice |-> 4]>> >> }
{ <<1, [x |-> 0, twice |-> 0]>>,
  <<2, [x |-> 1, twice |-> 2]>>,
  <<3, [x |-> 2, twice |-> 4]>> }
<<[x |-> 0, twice |-> 0], [x |-> 1, twice |-> 2], [x |-> 2, twice |-> 4]>>
{ [ name |-> "UnnamedAction",
    location |->
        [ beginLine |-> 0,
          beginColumn |-> 0,
          endLine |-> 0,
          endColumn |-> 0,
          module |-> "--TLA+ BUILTINS--" ] ] }"#,
    ),
    (
        "Middle",
        "Loud",
        r#"<<"shown", 0>>
<<"shown", 1>>
<<"shown", 2>>
{<<<<1, [x |-> -4]>>, "Up", 4, <<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>>>, <<<<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>, "Up", 4, <<3, [x |-> 4]>>>>, <<<<3, [x |-> 4]>>, "Down", 5, <<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>>>}
{<<1, [x |-> -4]>>, <<2, [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."]>>, <<3, [x |-> 4]>>}
<<[x |-> -4], [x |-> 1, _ALIASEvalError |-> "The second argument of \\div is 0."], [x |-> 4]>>
{ [ name |-> "Down",
    location |->
        [ beginLine |-> 5,
          beginColumn |-> 12,
          endLine |-> 5,
          endColumn |-> 26,
          module |-> "M" ],
    context |-> [i |-> 1],
    parameters |-> <<"i">> ] }"#,
    ),
];

/// The report of simulating [`RECORDED_SPEC`] by `spec` under `alias`
fn simulated(spec: &str, alias: &str, backend: &str) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = format!(
        "SPECIFICATION {spec}\nPROPERTY Never\nALIAS {alias}\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n"
    );
    let (spec, cfg) = write_spec(dir.path(), "M", RECORDED_SPEC, &cfg);
    let walk = ["--simulate", "--num-traces", "3", "--depth", "9"].map(String::from);
    check(&spec, &cfg, backend, &walk)
}

/// A POSTCONDITION read no counterexample of a simulated lasso under an ALIAS
#[test]
fn a_simulated_lasso_records_what_its_alias_showed() {
    for (spec, alias, prints) in SIMULATED {
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = simulated(spec, alias, backend);
            let at = format!("{spec} under {alias} on {backend}: {v}");
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["property"], "Never", "{at}");
            let printed = v["prints"].as_array().unwrap_or_else(|| panic!("{at}"));
            let printed: Vec<&str> = printed.iter().filter_map(Value::as_str).collect();
            assert_eq!(printed.join("\n"), *prints, "{at}");
        }
    }
}

/// TLC's simulator gives a lasso's ALIAS the state before as its next state, and none on the
/// first, where reading it is a NullPointerException. No counterexample of TLC's holds its
/// values, so the POSTCONDITION is refused
#[test]
fn a_simulated_lasso_s_primed_alias_is_not_recorded() {
    for backend in ["interp", AUTO_COLD] {
        let (_, v) = simulated("Middle", "Primed", backend);
        let why = "under an ALIAS that reads the next state";
        assert!(v.to_string().contains(why), "{backend}: {v}");
        assert_eq!(v["prints"], json!([]), "{backend}: {v}");
    }
}

/// The values of `x` in the first `n` states, which `Raises` shows its own way
fn states(cfg: &str, n: usize) -> Value {
    match cfg.contains("Raises") {
        true => json!([-4, 1, 4]),
        false => json!((0..n).collect::<Vec<_>>()),
    }
}
