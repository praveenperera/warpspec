//! TLC's liveness step as one schedule (`LiveCheck.addNextState` and `revisit`), run on the
//! interpreter and a cold default check, which answers by the interpreter here:
//!
//! - a successor the step reaches that the search already expanded is revisited in TLC's
//!   order, its stutter, its actions one at a time, CONSTRAINT, VIEW, with no count added,
//!   so a CONSTRAINT's register write there changes a later invariant's value
//! - each evaluation of the step runs once, live, and a row of evaluations commits only where
//!   its effects cannot depend on the order TLC's fingerprints give the successors
//! - what TLC repeats after a stop (a call-stack retry, the naming of a safety-temporal
//!   property, trace recovery) is refused only where the execution plan shows it can print,
//!   write or see other values
//! - trace recovery walks Init and Next one action at a time and stops after the action that
//!   gave the state, and the ALIAS reads the states as the recovery built them
//!
//! Every answer below is TLC 2026.11.28's (`tools/tla2tools.jar`, `-workers 1 -fp 0`); a refusal
//! stands where TLC's answer depends on its fingerprint order

#[path = "liveness_schedule/joined_parts.rs"]
mod joined_parts;

use serde_json::Value;

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

/// What a check of one case must give
enum Answer {
    /// TLC's exit, distinct and generated states, the states of the trace or lasso by the
    /// field `key` (JSON, stem then cycle; none to accept any valid witness) and the prints
    Exit {
        code: i32,
        distinct: u64,
        generated: u64,
        key: &'static str,
        states: Option<&'static str>,
        prints: &'static str,
    },
    /// A refusal with no answer
    Refused,
}

struct Case {
    name: &'static str,
    body: &'static str,
    cfg: &'static str,
    answer: Answer,
}

const fn exit(
    code: i32,
    distinct: u64,
    generated: u64,
    states: Option<&'static str>,
    prints: &'static str,
) -> Answer {
    Answer::Exit {
        code,
        distinct,
        generated,
        key: "x",
        states,
        prints,
    }
}

const CONSTRAINT_WRITES: &str = "VARIABLE x\nASSUME TLCSet(1,0)\nInit == x = 0\nNext == x' = (x+1) % 3\nC == x # 1 \\/ TLCSet(1,TLCGet(1)+1)\nInv == x # 2 \\/ TLCGet(1) = 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n";

const ALIAS_WRITES: &str = "VARIABLE x\nASSUME TLCSet(1,0)\nA == [x |-> x, a |-> TLCSet(1,1)]\nInit == x=0\nNext == IF x<2 THEN x'=x+1 ELSE x'=2\n";

const ACTIONS: &str = "VARIABLE x\nInit == x=0\nA == x'=1 /\\ PrintT(<<\"A\",x>>)\nB == PrintT(<<\"B\",x>>) /\\ x'=1\nNext == A \\/ B\n";

const CASES: &[Case] = &[
    // the revisit of x = 0 from x = 2 runs the CONSTRAINT on x = 1 again, a write the
    // invariant on x = 2 then reads
    Case {
        name: "RevisitWrites",
        body: "Prop == [](x=0 => <>[](x<3))\n",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: exit(12, 3, 3, Some("[0,1,2]"), "[]"),
    },
    Case {
        name: "RevisitWritesFair",
        body: "Prop == [](x=0 => <>[](x<3))\n",
        cfg: "SPECIFICATION Spec\nCONSTRAINT C\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: exit(12, 3, 3, Some("[0,1,2]"), "[]"),
    },
    // with no tableau there is nothing to revisit
    Case {
        name: "NoRevisit",
        body: "Prop == []<>(x<3)\n",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: exit(0, 3, 4, None, "[]"),
    },
    Case {
        name: "RevisitPrints",
        body: "C == PrintT(<<\"C\",x>>)\nProp == [](x=0 => <>[](x<3))\n",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT C\nPROPERTY Prop\n",
        answer: exit(
            0,
            3,
            4,
            None,
            r#"["<<\"C\", 0>>","<<\"C\", 1>>","<<\"C\", 1>>","<<\"C\", 2>>","<<\"C\", 0>>"]"#,
        ),
    },
];

const ORDERED: &[Case] = &[
    // each state prints once whatever order the step's rows run in
    Case {
        name: "SourcePrints",
        body: "VARIABLE x\nInit == x=0\nNext == x' \\in 0..2\nProp == <>[](PrintT(<<\"src\",x>>) /\\ x>=0)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(
            0,
            3,
            10,
            None,
            r#"["<<\"src\", 0>>","<<\"src\", 1>>","<<\"src\", 2>>"]"#,
        ),
    },
    Case {
        name: "SourceRaises",
        body: "VARIABLE x\nInit == x=0\nNext == x' \\in 0..2\nProp == <>[](1 \\div x=0)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(255, 3, 4, Some("[0]"), "[]"),
    },
    // TLC gives 255 under -fp 0 and 0 under -fp 3: the stutter's write decides the other edge
    Case {
        name: "StepRegisterOrder",
        body: "VARIABLE x\nInit == x=0 /\\ TLCSet(1,0)\nNext == x'=1\nProp == <>[][IF x'=x THEN TLCSet(1,1) ELSE (TLCGet(1)=1 \\/ 1 \\div 0=0)]_x\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: Answer::Refused,
    },
    // the step's two edges print different lines, in TLC's fingerprint order
    Case {
        name: "StepPrintOrder",
        body: "VARIABLE x\nInit == x=0 /\\ TLCSet(1,0)\nNext == x'=1\nProp == <>[][PrintT(x') /\\ x'>=x]_x\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: Answer::Refused,
    },
    // the same line from each edge, so the order does not show
    Case {
        name: "StepSamePrint",
        body: "VARIABLE x\nInit == x=0 /\\ TLCSet(1,0)\nNext == x'=1\nProp == <>[][PrintT(x) /\\ x'>=x]_x\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(0, 2, 3, None, r#"["0","0","1"]"#),
    },
    // each edge bumps a counter register; bumps of naturals give one total in every order
    Case {
        name: "CounterBumps",
        body: "VARIABLE x\nASSUME TLCSet(42,0)\nInit == x=0\nNext == x'=(x+1)%3 /\\ TLCSet(42, TLCGet(42)+1)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(x=1)\nPost == PrintT(TLCGet(42))\n",
        cfg: "SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\n",
        answer: exit(0, 3, 4, None, r#"["12"]"#),
    },
    // TLC prints 270 under -fp 0, but a write that reads the state gives another total in
    // another order
    Case {
        name: "CounterOfState",
        body: "VARIABLE x\nASSUME TLCSet(42,0)\nInit == x=0\nNext == x'=(x+1)%3 /\\ TLCSet(42, TLCGet(42)*2+x)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(x=1)\nPost == PrintT(TLCGet(42))\n",
        cfg: "SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\n",
        answer: Answer::Refused,
    },
    // TLC prints 12, but Next reads the counter apart from its bump, so the value it reads
    // in between is not proven the same in every order
    Case {
        name: "CounterReadApart",
        body: "VARIABLE x\nASSUME TLCSet(42,0)\nInit == x=0\nNext == x'=(x+1)%3 /\\ TLCSet(42, TLCGet(42)+1) /\\ TLCGet(42) < 1000\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == []<>(x=1)\nPost == PrintT(TLCGet(42))\n",
        cfg: "SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\n",
        answer: Answer::Refused,
    },
    // Init fills the TLCCache entry before the step, so each edge finds the same value
    Case {
        name: "CacheFilledBefore",
        body: "VARIABLE x\nC(a) == TLCCache(a, 0)\nInit == x = 0 /\\ C(5) = 5\nNext == IF x = 0 THEN (x' = 2 \\/ x' = 1) ELSE x' = 1\nProp == <>(x # 0 /\\ C(x) = 5)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(13, 3, 5, Some("[0]"), "[]"),
    },
    // the first edge to run fills the entry the other finds, in TLC's fingerprint order
    Case {
        name: "CacheFilledInStep",
        body: "VARIABLE x\nC(a) == TLCCache(a, 0)\nInit == x = 0\nNext == IF x = 0 THEN (x' = 2 \\/ x' = 1) ELSE x' = 1\nProp == <>(x # 0 /\\ C(x) = x)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: Answer::Refused,
    },
];

const AFTER_STOP: &[Case] = &[
    // the ALIAS writes the register the [][A]_v conjunct reads, so TLC's second expansion of
    // the state fails (exit 14) where the search's did not
    Case {
        name: "RetryReadsAliasWrite",
        body: "Prop == (\\A i \\in {1} : [][Assert(TLCGet(i)=0,\"boom\") /\\ x'>=x]_x) /\\ []<>(1 \\div (x-2)=0 \\/ TRUE)\n",
        cfg: "INIT Init\nNEXT Next\nALIAS A\nPROPERTY Prop\n",
        answer: Answer::Refused,
    },
    // nothing written after the search, so the retry fails as the search did
    Case {
        name: "RetryReadsNoWrite",
        body: "Prop == (\\A i \\in {1} : [][Assert(TLCGet(i)=0,\"boom\") /\\ x'>=x]_x) /\\ []<>(1 \\div (x-2)=0 \\/ TRUE)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(255, 3, 4, Some("[0,1,2]"), "[]"),
    },
    Case {
        name: "RetryTemporalRead",
        body: "Prop == \\A i \\in {1} : []<>(TLCGet(i)=0 /\\ (1 \\div (x-2)=0 \\/ TRUE))\n",
        cfg: "INIT Init\nNEXT Next\nALIAS A\nPROPERTY Prop\n",
        answer: exit(255, 3, 4, Some("[0,1,2]"), "[]"),
    },
    // TLC reports the error on x = 0, then computes Init again, printing I0 again, then I1
    Case {
        name: "InitRetryPrints",
        body: "VARIABLE x\nInit == x \\in 0..1 /\\ PrintT(<<\"I\",x>>)\nNext == x'=x\nProp == <>(1 \\div x=0)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(
            255,
            2,
            2,
            None,
            r#"["<<\"I\", 0>>","<<\"I\", 0>>","<<\"I\", 1>>"]"#,
        ),
    },
    Case {
        name: "StepPrintsOnce",
        body: "VARIABLE x\nInit == x=0\nNext == x'=x\nProp == []<>(PrintT(<<\"P\",x>>) /\\ 1 \\div x=0)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(255, 1, 2, Some("[0]"), r#"["<<\"P\", 0>>"]"#),
    },
    // the step after the invariant's stop raises, whose call stack TLC prints after the trace
    Case {
        name: "StackAfterInvariant",
        body: "VARIABLE x\nInit == x=0\nNext == x'=1\nInv == x=0\nProp == []<>(1 \\div x=0)\n",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
        answer: exit(12, 2, 2, Some("[0,1]"), "[]"),
    },
    // naming the safety-temporal property reads a register only an ASSUME wrote
    Case {
        name: "NamingReadsAssumed",
        body: "VARIABLE x\nASSUME TLCSet(1,0)\nInit == x=0\nNext == x'=x\nProp == ~<>(x=0 /\\ TLCGet(1)=0)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(12, 1, 2, Some("[0]"), "[]"),
    },
];

const RECOVERY: &[Case] = &[
    // the recovery builds 2..2 where the search kept {2} for the same fingerprint
    Case {
        name: "AliasOnRecovered",
        body: "VARIABLE x\nASSUME TLCSet(1,0)\nInit == x={}\nNext == IF x={} THEN x'=(IF TLCGet(1)=0 THEN {2} ELSE 2..2) ELSE TLCSet(1,1) /\\ x'=x\nProp == <>(x={3})\nA == [v |-> ToString(x), q |-> PrintT(<<\"A\",ToString(x)>>)]\n",
        cfg: "INIT Init\nNEXT Next\nALIAS A\nPROPERTY Prop\n",
        answer: Answer::Exit {
            code: 13,
            distinct: 2,
            generated: 3,
            key: "v",
            states: Some(r#"["{}","2..2"]"#),
            prints: r#"["<<\"A\", \"{}\">>","<<\"A\", \"2..2\">>"]"#,
        },
    },
    // the recovery of x = 1 runs A, finds it, and never enters B
    Case {
        name: "ActionBoundaryLasso",
        body: "Prop == <>(x=2)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(
            13,
            2,
            5,
            Some("[0,1]"),
            r#"["<<\"A\", 0>>","<<\"B\", 0>>","<<\"A\", 1>>","<<\"B\", 1>>","<<\"A\", 0>>"]"#,
        ),
    },
    Case {
        name: "ActionBoundarySafety",
        body: "Prop == ~<>(x=1)\n",
        cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        answer: exit(
            12,
            2,
            5,
            Some("[0,1]"),
            r#"["<<\"A\", 0>>","<<\"B\", 0>>","<<\"A\", 1>>","<<\"B\", 1>>","<<\"A\", 0>>"]"#,
        ),
    },
];

/// The states of the report's trace, or of its lasso's stem then cycle, by field `key`
fn states(v: &Value, key: &str) -> Value {
    let rows = |part: &Value| -> Vec<Value> {
        part.as_array()
            .map(|a| a.iter().map(|s| s["vars"][key].clone()).collect())
            .unwrap_or_default()
    };
    let mut all = rows(&v["trace"]);
    all.extend(rows(&v["lasso_trace"]["stem"]));
    all.extend(rows(&v["lasso_trace"]["cycle"]));
    Value::Array(all)
}

/// Checks every case, with its own module text after `prefix`, on both interpreter paths
fn run<'a>(cases: impl IntoIterator<Item = &'a Case>, prefix: &str) {
    let dir = tempfile::tempdir().expect("a temp dir");
    for case in cases {
        let tla = format!(
            "---- MODULE {} ----\nEXTENDS Integers, FiniteSets, TLC, Sequences, TLCExt\n{prefix}{}====\n",
            case.name, case.body
        );
        let (tla, cfg) = write_spec(dir.path(), case.name, &tla, case.cfg);
        for backend in ["interp", AUTO_COLD] {
            let at = format!("{} [{backend}]", case.name);
            let (code, v) = check(&tla, &cfg, backend, &["--threads".into(), "1".into()]);
            match &case.answer {
                Answer::Refused => {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    assert!(v["stats"].is_null(), "{at}: {v}");
                    assert!(v["violation"].is_null(), "{at}: {v}");
                }
                Answer::Exit {
                    code: want,
                    distinct,
                    generated,
                    key,
                    states: want_states,
                    prints,
                } => {
                    assert_eq!(code, Some(*want), "{at}: {v}");
                    assert_eq!(
                        crate::harness::closing(&v)["distinct"],
                        *distinct,
                        "{at}: {v}"
                    );
                    assert_eq!(
                        crate::harness::closing(&v)["generated"],
                        *generated,
                        "{at}: {v}"
                    );
                    if let Some(s) = want_states {
                        let s: Value = serde_json::from_str(s).expect("states JSON");
                        assert_eq!(states(&v, key), s, "{at}: {v}");
                    }
                    let p: Value = serde_json::from_str(prints).expect("prints JSON");
                    assert_eq!(v["prints"], p, "{at}: {v}");
                }
            }
        }
    }
}

#[test]
fn revisits_follow_tlcs_schedule() {
    let printing = |c: &&Case| c.name == "RevisitPrints";
    run(CASES.iter().filter(|c| !printing(c)), CONSTRAINT_WRITES);
    run(
        CASES.iter().filter(printing),
        "VARIABLE x\nInit == x = 0\nNext == x' = (x+1) % 3\n",
    );
}

#[test]
fn a_liveness_row_commits_only_where_its_order_does_not_show() {
    run(ORDERED, "");
}

#[test]
fn what_tlc_repeats_after_a_stop_is_refused_only_where_it_can_differ() {
    let retry = |c: &&Case| c.name.starts_with("Retry");
    run(AFTER_STOP.iter().filter(retry), ALIAS_WRITES);
    run(AFTER_STOP.iter().filter(|c| !retry(c)), "");
}

#[test]
fn recovery_stops_at_the_action_boundary_and_shows_its_own_states() {
    run(&RECOVERY[..1], "");
    run(&RECOVERY[1..], ACTIONS);
}
