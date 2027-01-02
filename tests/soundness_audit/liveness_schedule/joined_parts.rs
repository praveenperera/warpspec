//! TLC's disjunctive normal form of the negated PROPERTIES (`LNDisj.toDNF`, `LNConj.toDNF`,
//! `Liveness.processLiveness`): every `[]<>` disjunct joins one `[]<>` of their disjunction,
//! the last disjunct, whose operands are read in order up to the first true one. The
//! PROPERTIES a counterexample violates are named by `Liveness.findViolatedProperties`,
//! which reports an error there and goes on.
//!
//! Every answer below is TLC's (rev faafd17, `-workers 1 -fp 0`)

use serde_json::{Value, json};

use crate::support::{case_tests, check_every_run, totals};

struct Case {
    fair: &'static str,
    body: &'static str,
    props: &'static str,
    exit: i32,
    counts: (u64, u64),
    names: &'static [&'static str],
    errors: &'static [&'static str],
    states: &'static [i64],
    back: Option<u64>,
}

fn values(rows: &Value) -> Vec<i64> {
    (rows.as_array().into_iter().flatten())
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

fn check(case: Case) {
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x{}\n{}\n====\n",
        case.fair, case.body
    );
    let cfg = format!("SPECIFICATION Spec\nPROPERTIES {}\n", case.props);
    for (run, code, v) in check_every_run(&tla, &cfg, &[], &["--threads", "1"]) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(case.exit), "{at}");
        let t = totals(&v);
        assert_eq!(t["generated"], case.counts.0, "{at}");
        assert_eq!(t["distinct"], case.counts.1, "{at}");
        let lasso = &v["lasso_trace"];
        let mut states = values(&v["trace"]);
        if !lasso.is_null() {
            states = values(&lasso["stem"]);
            states.extend(values(&lasso["cycle"]));
        }
        assert_eq!(states, case.states, "{at}");
        assert_eq!(lasso["back_to"]["state"].as_u64(), case.back, "{at}");
        if case.exit == 255 {
            assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}");
        }
        if case.names.is_empty() {
            assert!(v["violation"].is_null(), "{at}");
            continue;
        }
        let property = v["violation"]["property"].as_str().expect(&at);
        assert!(case.names.contains(&property), "{at}");
        let named = &v["violated_properties"];
        if case.names.len() == 1 && case.errors.is_empty() {
            assert!(named.is_null(), "{at}");
        } else {
            assert_eq!(
                named,
                &json!({"names": case.names, "errors": case.errors}),
                "{at}"
            );
        }
    }
}

case_tests! {
    joined, check;
    a_true_operand_hides_the_fault_after_it => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>[](1 \div x # 1)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[r#"The second argument of \div is 0."#],
        states: &[0],
        back: Some(1),
    },
    a_fault_before_the_true_operand_is_raised => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>[](1 \div x # 1)"#,
        props: "Q P",
        exit: 255,
        counts: (2, 2),
        names: &[],
        errors: &[],
        states: &[0],
        back: None,
    },
    a_false_operand_reads_the_fault_after_it => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 2)
Q == <>[](1 \div x # 1)"#,
        props: "P Q",
        exit: 255,
        counts: (2, 2),
        names: &[],
        errors: &[],
        states: &[0],
        back: None,
    },
    the_fault_stays_hidden_on_a_later_state => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 2)
Q == <>[](1 \div (x - 2) # 1)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[r#"The second argument of \div is 0."#],
        states: &[0, 1, 2],
        back: Some(1),
    },
    parts_of_one_property_are_joined => Case {
        fair: r#""#,
        body: r#"P == ~([]<>(x = 0) \/ []<>(1 \div x = 1))"#,
        props: "P",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[],
        states: &[0],
        back: Some(1),
    },
    parts_of_one_property_keep_their_order => Case {
        fair: r#""#,
        body: r#"P == ~([]<>(1 \div x = 1) \/ []<>(x = 0))"#,
        props: "P",
        exit: 255,
        counts: (2, 2),
        names: &[],
        errors: &[],
        states: &[0],
        back: None,
    },
    a_constant_true_part_hides_what_follows => Case {
        fair: r#""#,
        body: r#"P == ~([]<>(x = 0) \/ []<>TRUE \/ []<>(1 \div x = 1))"#,
        props: "P",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[],
        states: &[0],
        back: Some(1),
    },
    a_constant_false_part_is_skipped => Case {
        fair: r#""#,
        body: r#"P == ~([]<>FALSE \/ []<>(x = 0) \/ []<>(1 \div x = 1))"#,
        props: "P",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[],
        states: &[0],
        back: Some(1),
    },
    an_action_part_after_a_state_part_is_read_on_steps => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>[][1 \div x' # 1]_x"#,
        props: "P Q",
        exit: 255,
        counts: (4, 3),
        names: &[],
        errors: &[],
        states: &[0, 1, 2],
        back: None,
    },
    an_action_part_before_a_state_fault => Case {
        fair: r#""#,
        body: r#"P == <>[][x' # 0]_x
Q == <>[](1 \div x # 1)"#,
        props: "P Q",
        exit: 255,
        counts: (2, 2),
        names: &[],
        errors: &[],
        states: &[0],
        back: None,
    },
    the_joined_part_comes_after_other_solutions => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>(x = 5)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0],
        back: Some(1),
    },
    another_solution_runs_before_the_joined_part => Case {
        fair: r#""#,
        body: r#"P == <>[](1 \div x # 1)
Q == ~<>(x = 0)"#,
        props: "P Q",
        exit: 12,
        counts: (2, 2),
        names: &[r#"Q"#],
        errors: &[r#"The second argument of \div is 0."#],
        states: &[0],
        back: None,
    },
    every_violated_property_is_named_in_cfg_order => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>(x = 5)
R == <>[](x > 0)"#,
        props: "R P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"R"#, r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0],
        back: Some(1),
    },
    properties_sharing_a_tableau_are_all_named => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == []<>(x = 5)
Q == <>[](x # 1)
R == []<>(x = 5)"#,
        props: "P Q R",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#, r#"R"#],
        errors: &[],
        states: &[0, 1, 2],
        back: Some(1),
    },
    a_finite_violation_names_every_property => Case {
        fair: r#""#,
        body: r#"P == ~<>(x = 2)
Q == ~<>(x > 1)"#,
        props: "P Q",
        exit: 12,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0, 1, 2, 0],
        back: None,
    },
    a_non_boolean_while_naming_is_reported => Case {
        fair: r#""#,
        body: r#"P == <>[](x # 0)
Q == <>[](IF x = 0 THEN x ELSE TRUE)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[r#"A state predicate was evaluated to a non-boolean value."#],
        states: &[0],
        back: Some(1),
    },
    weak_fairness_beside_joined_parts => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == <>[](x # 1)
Q == <>[](1 \div (x - 1) # 1)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[r#"The second argument of \div is 0."#],
        states: &[0, 1, 2],
        back: Some(1),
    },
    weak_fairness_with_a_hidden_initial_fault => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == <>[](x # 0)
Q == <>[](1 \div x # 1)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#],
        errors: &[r#"The second argument of \div is 0."#],
        states: &[0, 1, 2],
        back: Some(1),
    },
    strong_fairness_beside_joined_parts => Case {
        fair: r#" /\ SF_x(Next)"#,
        body: r#"P == <>[](x # 1)
Q == <>[](x # 2)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0, 1, 2],
        back: Some(1),
    },
    a_leads_to_solution_comes_first => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == <>[](x # 1)
Q == (x = 1 ~> x = 5)"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0, 1, 2, 0],
        back: Some(2),
    },
    an_action_property_beside_the_joined_part => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == <>[](x # 1)
Q == []<><<x' = 5>>_x"#,
        props: "P Q",
        exit: 13,
        counts: (4, 3),
        names: &[r#"P"#, r#"Q"#],
        errors: &[],
        states: &[0, 1, 2],
        back: Some(1),
    },
    joined_parts_that_hold => Case {
        fair: r#" /\ WF_x(Next)"#,
        body: r#"P == <>[](x >= 0)
Q == []<><<x' # x>>_x"#,
        props: "P Q",
        exit: 0,
        counts: (4, 3),
        names: &[],
        errors: &[],
        states: &[],
        back: None,
    },
}
