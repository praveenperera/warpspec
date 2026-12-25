//! TLC 2026.11.28: action entry, key order and method operand checks

use std::fs;
use warpspec_interp::{
    AfterAssigned, InitDiagnostic, InitStep, Limits, NextCause, Options, PrintPhase, Report, Stop,
    Verdict, check,
};

fn run(body: &str, after_assigned: AfterAssigned) -> Report {
    run_configured(body, after_assigned, "")
}

fn run_configured(body: &str, after_assigned: AfterAssigned, config: &str) -> Report {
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
    fs::write(&cfg, format!("INIT Init\nNEXT Next\n{config}")).unwrap();
    let opts = Options {
        after_assigned,
        ..Options::default()
    };
    let result = check(&spec, &cfg, &opts, Limits::default());
    fs::remove_dir_all(dir).unwrap();
    result.unwrap()
}

/// How many prints startup made
fn startup_prints(r: &Report) -> usize {
    let startup = [PrintPhase::Constants, PrintPhase::Assumptions];
    startup.map(|at| r.prints.in_phase(at).len()).iter().sum()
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
        r.prints.values(),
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
    assert_eq!(startup_prints(&r), 1);
    assert_eq!(r.prints.values(), [vec![r#""domain""#, "0..2"]]);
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
    assert_eq!(r.prints.values(), [vec![r#""value""#, "1"]]);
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
        (r.stats.generated, r.stats.distinct, startup_prints(&r)),
        (4, 1, 1)
    );
    assert_eq!(
        r.prints.values(),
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
        (r.stats.generated, r.stats.distinct, startup_prints(&r)),
        (1, 1, 1)
    );
    assert_eq!(r.prints.values(), [vec![r#""domain""#, "{0, 1, 2}"]]);
    assert_eq!(r.trace.unwrap().json["trace"][0]["vars"]["x"], 1);
}

#[test]
fn repeated_init_applications_share_register_writes() {
    let r = run_configured(
        r"Op(f) == f[0] /\ f[0]
Init == TLCSet(0, 0) /\ Op([i \in {0, 1} |-> TLCSet(0, TLCGet(0) + 1)]) /\ x = TLCGet(0)
Next == UNCHANGED x
Inv == x = 2",
        AfterAssigned::Test,
        "INVARIANT Inv\n",
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 1));
}

#[test]
fn init_builds_an_argument_once_before_both_keys() {
    let r = passed(
        r#"Op(f) == f[Print("k1", 0)] /\ f[Print("k2", 0)]
Init == Op([i \in {0, 1} |-> Print(i, TRUE)]) /\ x = 0
Next == UNCHANGED x"#,
    );
    assert_eq!(
        r.prints.values(),
        [
            vec!["0", "TRUE"],
            vec!["1", "TRUE"],
            vec![r#""k1""#, "0"],
            vec![r#""k2""#, "0"],
        ]
    );
}

#[test]
fn init_keeps_recursive_and_unreduced_entries_until_after_the_key() {
    let r = passed(
        r#"F[n \in 0..1] == IF n = 0 THEN Print(n, TRUE) ELSE F[n-1]
Init == F[Print("key",0)] /\ [i \in Nat |-> Print(i, TRUE)][Print("nat",1)] /\ x = 0
Next == UNCHANGED x"#,
    );
    assert_eq!(
        r.prints.values(),
        [
            vec![r#""key""#, "0"],
            vec!["0", "TRUE"],
            vec![r#""nat""#, "1"],
            vec!["1", "TRUE"],
        ]
    );
}

#[test]
fn non_boolean_init_application_reports_the_predicate() {
    let r = run(
        r"Init == <<1>>[1] /\ x = 0
Next == UNCHANGED x",
        AfterAssigned::Test,
    );
    assert!(matches!(
        r.verdict,
        Verdict::InitError {
            at: InitStep::Predicate,
            ..
        }
    ));
    assert_eq!((r.stats.generated, r.stats.distinct), (0, 0));
    assert!(matches!(
        r.init_diagnostic,
        Some(InitDiagnostic::Predicate { nested: true, .. })
    ));
}

fn check_raw(body: &str) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_order_raw_{}_{}",
        std::process::id(),
        std::thread::current().name().unwrap()
    ));
    let _ = fs::remove_dir_all(&dir);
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
    let result = check(&spec, &cfg, &Options::default(), Limits::default());
    fs::remove_dir_all(dir).unwrap();
    result
}

/// A function on a set TLC does not reduce stays unbuilt, so each true disjunct of the entry an
/// action applies is a state of its own
#[test]
fn an_unbuilt_constant_function_forks_in_actions() {
    for body in [
        r"F == [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]
Init == F[{}] /\ x = 0
Next == UNCHANGED x",
        r"F == [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]
Init == x = 0
Next == F[{}] /\ x' = 0",
        r"F == [i \in [a : {0, 1}] |-> TRUE \/ TRUE]
Init == x = 0
Next == F[[a |-> 0]] /\ x' = 0",
    ] {
        let r = check_raw(body).unwrap_or_else(|stop| panic!("{body}: {stop:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{body}");
        assert_eq!((r.stats.generated, r.stats.distinct), (3, 1), "{body}");
    }
}

/// A register keeps a function unbuilt until some other use builds it, so an action applying one
/// is refused rather than counted as if it were built
#[test]
fn stored_unbuilt_functions_refuse_in_actions_instead_of_dropping_forks() {
    for body in [
        r"Init == TLCSet(0, [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]) /\ x = 0
Next == TLCGet(0)[{}] /\ x' = 0",
        r"ASSUME TLCSet(0, [i \in SUBSET {0, 1} |-> TRUE \/ TRUE])
Init == x = 0
Next == TLCGet(0)[{}] /\ x' = 0",
        r"LOCAL INSTANCE TLCExt
ASSUME TLCSet(0, [i \in SUBSET {0, 1} |-> TRUE \/ TRUE])
Init == x = 0
Next == TLCGetOrDefault(0, 2)[{}] /\ x' = 0",
    ] {
        let err = check_raw(body).expect_err(body);
        assert!(matches!(err, Stop::Unsupported(_)), "{body}: {err:?}");
    }
}

#[test]
fn overlong_tuple_key_on_action_lambda_refuses_instead_of_domain_error() {
    let err = check_raw(
        r"Init == x = 0
Next == [i, j \in {0, 1} |-> x' = i + j][<<0, 1, 2>>]",
    )
    .expect_err("over-long tuple key must refuse rather than raise a false domain error");
    assert!(matches!(err, Stop::Unsupported(_)), "{err:?}");
}

#[test]
fn labeled_function_constructor_walks_as_action_target() {
    passed(
        r"Init == x = 0
Next == (L :: [i \in {0} |-> x' = i])[0]",
    );
}

#[test]
fn subset_filter_fallback_restores_effects_after_member_error() {
    let report = passed(
        r#"Init == /\ x = 0
        /\ {} \in {E \in SUBSET {0, 1} : \A e \in E : 1 \div e = 1}
        /\ PrintT("after")
Next == UNCHANGED x"#,
    );
    assert_eq!(
        report.prints.in_phase(PrintPhase::Initial),
        vec![vec!["\"after\""]]
    );
}

/// TLC's action walk of an unbuilt `FcnLambdaValue` ignores `EXCEPT` updates (`Tool.getNextStates`
/// walks `fcn.body` directly), so applying an updated unbuilt function in an action must refuse
/// rather than honor the `EXCEPT` update and answer differently from TLC
#[test]
fn updated_unbuilt_function_in_action_refuses_instead_of_honoring_except() {
    for body in [
        r"P == {1, 2}
F == [S \in SUBSET P |-> FALSE]
Init == x = 0
Next == [F EXCEPT ![{1}] = TRUE][{1}] /\ x' = x + 1",
        r"P == {1, 2}
F == [S \in SUBSET P |-> TRUE]
Init == x = 0
Next == [F EXCEPT ![{1}] = FALSE][{1}] /\ x' = (x + 1) % 2",
        r"P == {1, 2}
F == [S \in SUBSET P |-> FALSE]
G == [F EXCEPT ![{1}] = TRUE]
Init == x = 0
Next == G[{1}] /\ x' = x + 1",
        r"Init == x = 0
Next == [[i \in {1, 2} |-> FALSE] EXCEPT ![1] = TRUE][1] /\ x' = (x + 1) % 2",
    ] {
        let err = check_raw(body).expect_err(body);
        assert!(matches!(err, Stop::Unsupported(_)), "{body}: {err:?}");
    }
    // neighboring supported case: a constant function over a reducible domain is built at
    // startup with `EvalControl.Clear`, so EXCEPT updates it normally in actions
    let r = check_raw(
        r"F == [i \in {1, 2} |-> FALSE]
Init == x = 0
Next == [F EXCEPT ![1] = TRUE][1] /\ x' = (x + 1) % 2",
    )
    .expect("reducible constant function updated with EXCEPT must pass");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (3, 2));
}

/// Comparing a lazy function calls `toFcnRcd()` and mutates `FcnLambdaValue.fcnRcd` in place in
/// TLC, so later action applications read the built value instead of walking `TRUE \/ TRUE` again
#[test]
fn lazy_function_materialized_in_place_stops_forking() {
    for (body, generated) in [
        (
            r"A(r) == r.f[{}] /\ r.f = r.f /\ r.f[{}] /\ x' = 0
Init == x = 0
Next == x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
            3,
        ),
        (
            r"A(r) == r.f[{}] /\ r.f = r.f /\ r.f[{}] /\ x' = 0
Init == x = 0
Next == A([f |-> [S \in SUBSET {x} |-> TRUE \/ TRUE]])",
            3,
        ),
        (
            r"A(r) == r.f[{}] /\ r.f[{}] /\ x' = 0
Init == x = 0
Next == x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
            5,
        ),
    ] {
        let r = check_raw(body).unwrap_or_else(|stop| panic!("{body}: {stop:?}"));
        assert_eq!(r.verdict, Verdict::Passed, "{body}");
        assert_eq!(
            (r.stats.generated, r.stats.distinct),
            (generated, 1),
            "{body}"
        );
    }
    // when the unbuilt function is built before the action application or captured across
    // states by the startup action split, refuse cleanly rather than answer differently from TLC
    for body in [
        r"A(r) == r.f = r.f /\ r.f[{}] /\ x' = 0
Init == x = 0
Next == x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
        r"A(r) == r.f[{}] /\ r.f = r.f /\ r.f[{}] /\ x' = 0
Init == x = 0
Next == A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
    ] {
        let err = check_raw(body).expect_err(body);
        assert!(matches!(err, Stop::Unsupported(_)), "{body}: {err:?}");
    }
}
