//! TLC 2026.11.28: action entry, key order and method operand checks

use std::fs;
use warpspec_interp::{
    AfterAssigned, InitStep, Limits, NextCause, Options, Report, Verdict, check,
};

fn run(body: &str, after_assigned: AfterAssigned) -> Report {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_order_{}_{}",
        std::process::id(),
        std::thread::current().name().unwrap()
    ));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("Order.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(
        &spec,
        format!(
            "---- MODULE Order ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\n{body}\n====\n"
        ),
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    let opts = Options {
        after_assigned,
        ..Options::default()
    };
    let result = check(&spec, &cfg, &opts, Limits::default());
    fs::remove_dir_all(dir).unwrap();
    result.unwrap()
}

fn passed(body: &str) -> Report {
    let report = run(body, AfterAssigned::Test);
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
    report
}

#[test]
fn the_last_assignment_changes_action_entry_but_not_value_calls() {
    let body = r"Step(a) == x' = a \/ x' = a
Init == x = 0 /\ (TRUE \/ TRUE)
Next == Step(x) /\ Step(x) /\ (IF Step(x) THEN TRUE ELSE FALSE)";
    for (option, generated) in [(AfterAssigned::Test, 3), (AfterAssigned::Walk, 5)] {
        let r = run(body, option);
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!((r.stats.generated, r.stats.distinct), (generated, 1));
    }
}

#[test]
fn init_builds_before_the_key_but_next_walks_the_selected_body() {
    let r = run(
        r#"Init == [i \in {0} |-> x = i][Print("key",0)]
Next == UNCHANGED x"#,
        AfterAssigned::Test,
    );
    assert!(matches!(
        r.verdict,
        Verdict::InitError {
            at: InitStep::Predicate,
            ..
        }
    ));
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.prints.len()),
        (0, 0, 0)
    );
    passed(
        r"Init == x = 0
Next == (IF x = 0 THEN [i \in {0} |-> x' = i] ELSE [i \in {1} |-> FALSE])[0]",
    );
}

#[test]
fn unused_operator_and_lambda_arguments_do_not_run_but_function_keys_do() {
    let r = passed(
        r#"Ignore(a) == TRUE
Use(P(_), b) == P(b)
Init == x = 0
Next == /\ Ignore(Print("no", x))
        /\ Use(LAMBDA a : IF x = 0 THEN TRUE ELSE a, 1 \div x = 1)
        /\ x' = [i \in Print("domain",1..2) |-> Print("entry",i-1)][Print("key",1)]"#,
    );
    assert_eq!(
        r.prints,
        [
            vec![r#""domain""#, "1..2"],
            vec![r#""key""#, "1"],
            vec![r#""entry""#, "0"]
        ]
    );
    module_error(
        r"Init == x = 1
Next == x' = [i \in {1} |-> 1][1 \div (x-1)]",
    );
}

#[test]
fn recursive_calls_and_repeated_applications_share_the_startup_domain() {
    let r = passed(
        r#"F[n \in Print("domain", 0..2)] == IF n = 0 THEN 0 ELSE F[n-1] + 1
Init == x = F[2]
Next == x' = F[2]"#,
    );
    assert_eq!(r.startup_prints, 1);
    assert_eq!(r.prints, [vec![r#""domain""#, "0..2"]]);
}

fn module_error(body: &str) {
    let r = run(body, AfterAssigned::Test);
    assert!(
        matches!(
            r.verdict,
            Verdict::NextError {
                cause: NextCause::Module,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
    let trace = r.trace.unwrap().json;
    assert_eq!(trace["trace"].as_array().unwrap().len(), 1);
    assert_eq!(trace["trace"][0]["vars"]["x"], 1);
}

#[test]
fn java_distinguishes_values_callable_operators_and_literal_replacements() {
    let r = passed(
        r#"Init == x = 1
Next == TLCSet(0, Print("value", x)) /\ x' = TLCGet(0)"#,
    );
    assert_eq!(r.prints, [vec![r#""value""#, "1"]]);
    passed(
        r"Op(a) == 1
Init == x = <<>>
Next == x' = SelectSeq(x, Op)",
    );
    passed(
        r"Init == x = <<1>>
Next == x' = SelectSeq(x, LAMBDA a : a = 1)",
    );
    module_error("Op(a) == 1\nInit == x = 1\nNext == x' = SelectSeq(<<x>>, Op)");
    module_error("Init == x = 1\nNext == x' = SortSeq(<<>>, LAMBDA a,b : 1)");
}

#[test]
fn ordinary_operator_substitution_keeps_a_literal_body_callable() {
    let r = run(
        r#"Use(P(_), n) == P(n)
Op(n) == 1
Init == x = 0
Next == x' = Use(Op, Print("unused", x))"#,
        AfterAssigned::Test,
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.prints.len()),
        (3, 2, 0)
    );
}

#[test]
fn one_function_site_can_walk_and_test_in_the_same_step() {
    let r = run(
        r"Init == x = 0
Next == /\ (TRUE \/ x' = 0)
        /\ [i \in {0} |-> (x' = i \/ x' = i)][0]",
        AfterAssigned::Test,
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (4, 1));
}

#[test]
fn recursive_actions_walk_before_assignment_and_test_after_it() {
    let r = run(
        r#"F[n \in Print("domain", {0,1,2})] == IF n = 0 THEN TRUE \/ TRUE ELSE F[n-1]
Init == F[Print("key",2)] /\ x = 0
Next == F[Print("key",2)] /\ x' = x /\ F[Print("key",0)]"#,
        AfterAssigned::Test,
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.startup_prints),
        (4, 1, 1)
    );
    assert_eq!(
        r.prints,
        [
            vec![r#""domain""#, "{0, 1, 2}"],
            vec![r#""key""#, "2"],
            vec![r#""key""#, "2"],
            vec![r#""key""#, "0"],
            vec![r#""key""#, "0"],
        ]
    );
}

#[test]
fn a_recursive_key_outside_the_saved_domain_fails_at_the_source_state() {
    let r = run(
        r#"F[n \in Print("domain", {0,1,2})] == IF n = 0 THEN 0 ELSE F[n-2] + 1
Init == x = 1
Next == x' = F[x]"#,
        AfterAssigned::Test,
    );
    assert!(matches!(
        r.verdict,
        Verdict::NextError {
            cause: NextCause::Eval,
            ..
        }
    ));
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.startup_prints),
        (1, 1, 1)
    );
    assert_eq!(r.prints, [vec![r#""domain""#, "{0, 1, 2}"]]);
    assert_eq!(r.trace.unwrap().json["trace"][0]["vars"]["x"], 1);
}
