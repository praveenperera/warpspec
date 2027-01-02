//! TLC 2026.11.28: action entry, key order and method operand checks

use std::fs;
use warpspec_interp::{
    AfterAssigned, InitDiagnostic, InitStep, InitialContext, InvariantErrorAt, Limits, NextCause,
    NonBooleanInit, Options, PrintPhase, Pruner, Report, Stop, Verdict, check,
};

fn run(body: &str, after_assigned: AfterAssigned) -> Report {
    run_configured(body, after_assigned, "")
}

fn run_configured(body: &str, after_assigned: AfterAssigned, config: &str) -> Report {
    try_run(body, after_assigned, config).unwrap()
}

fn try_run(body: &str, after_assigned: AfterAssigned, config: &str) -> Result<Report, Stop> {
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
            "---- MODULE Order ----\nEXTENDS Integers, TLC, Sequences, FiniteSets, Bags\nVARIABLE x\n{body}\n====\n"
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
    result
}

fn refuses(body: &str, config: &str) {
    let err = try_run(body, AfterAssigned::Test, config).expect_err(body);
    assert!(matches!(err, Stop::Unsupported(_)), "{body}: {err:?}");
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
fn conversion_changes_domain_membership_and_which_key_the_body_receives() {
    let check = |definition: &str, inv: &str, config: &str| {
        run_configured(
            &format!("{definition}\nInit == x = 0\nNext == x' = x\nInv == {inv}"),
            AfterAssigned::Test,
            &format!("INVARIANT Inv\n{config}"),
        )
    };
    let subset = "CONSTANT m\nF == [s \\in SUBSET {1} |-> 0]";
    let config = "CONSTANT m = m";
    let r = check(subset, r"m \notin DOMAIN F", config);
    assert!(matches!(
        r.verdict,
        Verdict::InvariantError {
            at: InvariantErrorAt::Initial(_),
            ..
        }
    ));
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
    assert_eq!(r.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
    let converted = check(subset, r"F = F /\ m \notin DOMAIN F", config);
    let functions = r"F == [s \in [{1} -> {0}] |-> ToString(DOMAIN s)]";
    let direct = check(functions, r#"x = 0 /\ F[<<0>>] = "1..1""#, "");
    for r in [converted, direct] {
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (2, 1, 1)
        );
        assert!(r.trace.is_none() && r.prints.is_empty());
    }
    let r = check(functions, r#"x = 0 /\ F = F /\ F[<<0>>] = "1..1""#, "");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(r.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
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
        Some(InitDiagnostic::Predicate {
            form: NonBooleanInit::Applied,
            ..
        })
    ));
}

#[test]
fn stored_unbuilt_functions_give_actions_every_path() {
    for (body, generated) in [
        (
            r"F == [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]
Init == F[{}] /\ x = 0
Next == UNCHANGED x",
            3,
        ),
        (
            r"F == [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]
Init == x = 0
Next == F[{}] /\ x' = 0",
            3,
        ),
        (
            r"F == [i \in [a : {0, 1}] |-> TRUE \/ TRUE]
Init == x = 0
Next == F[[a |-> 0]] /\ x' = 0",
            3,
        ),
        (
            r"Init == TLCSet(0, [i \in SUBSET {0, 1} |-> TRUE \/ TRUE]) /\ x = 0
Next == TLCGet(0)[{}] /\ x' = 0",
            3,
        ),
        (
            r"G == [s \in 1..2 |-> [t \in SUBSET {1} |-> TRUE \/ TRUE]]
Init == x = 0
Next == G[1][{}] /\ x' = x",
            3,
        ),
        (
            r"F == [s \in SUBSET {1} |-> TRUE \/ TRUE]
Init == x = 0 /\ F = F
Next == F[{}] /\ x' = x",
            2,
        ),
    ] {
        let report = run(body, AfterAssigned::Test);
        assert_eq!(report.verdict, Verdict::Passed, "{body}");
        let counts = (report.stats.generated, report.stats.distinct);
        assert_eq!(counts, (generated, 1), "{body}");
    }
}

#[test]
fn overlong_tuple_key_on_action_lambda_refuses_instead_of_domain_error() {
    refuses(
        r"Init == x = 0
Next == [i, j \in {0, 1} |-> x' = i + j][<<0, 1, 2>>]",
        "",
    );
    passed(
        r"Init == x = 1
Next == [i, j \in {0, 1} |-> x' = i + j][<<0, 1>>]",
    );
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

#[test]
fn module_arguments_can_print_a_nested_union_that_cannot_be_sorted() {
    for expr in [
        r"BagCardinality(1 :> ((SUBSET {1}) \cup {TRUE}))",
        r"Cardinality(<<((SUBSET {1}) \cup {TRUE})>>)",
    ] {
        module_error(&format!("Init == x = 1\nNext == x' = {expr}"));
    }
}

#[test]
fn except_preserves_the_unlisted_domain_and_its_repeated_keys() {
    for (domain, key) in [(r"P \cup P", "{}"), (r"(P \cup P) \X {0}", "<<{},0>>")] {
        let r = run(
            &format!(
                r"P == SUBSET {{1,2}}
Init == x = {key}
Next == x' \in DOMAIN [[t \in {domain} |-> 1] EXCEPT ![{key}] = 2]"
            ),
            AfterAssigned::Test,
        );
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (33, 4, 2)
        );
    }
}

#[test]
fn conversion_refuses_a_domain_with_repeated_or_reordered_keys() {
    let spec = r"P == SUBSET {1, 2}
F == [s \in (P \cup P) \ {{1, 2}} |-> 1]
Init == x = {}
Next == F = F /\ x' \in DOMAIN";
    for domain in ["F", "[F EXCEPT ![{}] = 2]"] {
        refuses(&format!("{spec} {domain}"), "");
    }
    // both walks have four keys, but the first violation moves from {3} to {}
    refuses(
        r"P == SUBSET {1, 2}
F == [s \in ({{3}} \cup P) \ {{1, 2}} |-> 1]
Init == x = {2}
Next == F = F /\ x' \in DOMAIN F
Inv == x = {2}",
        "INVARIANT Inv",
    );
}

#[test]
fn conversion_refuses_an_except_miss_or_bound_error() {
    refuses(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 1]
Init == x = 0
Next == F = F /\ ([F EXCEPT ![1] = 2] = F) /\ x' = 1",
        "",
    );
    refuses(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == F = F /\ [F EXCEPT ![{2}] = 1][{}] = 0 /\ x' = x",
        "",
    );
    passed(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == [F EXCEPT ![{2}] = 1][{}] = 0 /\ x' = x",
    );
}

#[test]
fn conversion_refuses_domain_membership_and_short_keys_before_testing_the_bounds() {
    refuses(
        r"CONSTANT m
P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == F = F /\ m \notin DOMAIN F /\ x' = x",
        "CONSTANT m = m",
    );
    refuses(
        r"P == SUBSET {1}
F == [s \in P \cup P, t \in {0} |-> 0]
Init == x = 0
Next == F = F /\ [F EXCEPT ![<<{}>>] = 1] = F /\ x' = x",
        "",
    );
}

#[test]
fn conversion_allows_reuse_and_lookup_but_not_tuple_conversion() {
    passed(
        r"P == SUBSET {1, 2}
F == [s \in P \cup P |-> 0]
Init == x = F
Next == x' = F",
    );
    passed(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == F = F /\ F = F /\ x' = x",
    );
    passed(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == F = F /\ F[{}] = 0 /\ x' = x",
    );
    refuses(
        r"P == SUBSET {1}
F == [s \in P \cup P |-> 0]
Init == x = 0
Next == F = F /\ x' = Len(F)",
        "",
    );
}

#[test]
fn a_shared_finite_function_and_its_state_copy_have_the_same_domain() {
    for target in ["F", "f"] {
        let r = run(
            &format!(
                r"VARIABLE f
F == [s \in SUBSET {{1, 2}} |-> 0]
Init == x = {{}} /\ f = F
Next == x' \in DOMAIN {target} /\ f' = [{target} EXCEPT ![{{}}] = 1]"
            ),
            AfterAssigned::Test,
        );
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (21, 5, 2)
        );
    }
    refuses(
        r"VARIABLE f
P == SUBSET {1, 2}
F == [s \in P \cup P |-> 0]
Init == x = {} /\ f = F
Next == x' \in DOMAIN F /\ f' = [F EXCEPT ![{}] = 1]",
        "",
    );
}

#[test]
fn finite_graphs_support_domain_membership_and_lookup_after_comparison() {
    for (body, config) in [
        (
            r"F == [s \in [{1} -> {0,1}] |-> 0]
Init == x = 0
Next == F = F /\ F[<<0>>] = 0 /\ x' = x",
            "",
        ),
        (
            r"F == [s \in [a : {0,1}] |-> 0]
Init == x = 0
Next == F = F /\ F[[a |-> 0]] = 0 /\ x' = x",
            "",
        ),
        (
            r"CONSTANT m
F == [s \in SUBSET {1} |-> 0]
Init == x = 0
Next == F = F /\ m \notin DOMAIN F /\ x' = x",
            "CONSTANT m = m",
        ),
        (
            r"Init == x = 0
Next == x' = x
Inv == LET F == [s \in SUBSET {0,1,2} |-> Cardinality(s)] IN F = F /\ F[{0}] = 1",
            "INVARIANT Inv",
        ),
    ] {
        let r = run_configured(body, AfterAssigned::Test, config);
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (2, 1, 1)
        );
    }
}

#[test]
fn a_constant_function_can_supply_the_same_keys_for_each_vote() {
    let r = run_configured(
        r"VARIABLE votes
Q == {1,2}
Zero == [q \in SUBSET Q |-> 0]
Init == x = 0 /\ votes = Zero
Next == /\ x' = x
        /\ (UNCHANGED votes \/ \E q \in DOMAIN Zero : votes[q] = 0 /\ votes' = [votes EXCEPT ![q] = 1])
Inv == \E s \in DOMAIN Zero : TRUE",
        AfterAssigned::Test,
        "INVARIANT Inv",
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (49, 16, 5)
    );
}

#[test]
fn a_printed_relation_keeps_its_product_keys() {
    let r = passed(
        r"R == [e \in {0,1} \X {0,1} |-> e[1] # e[2]]
Init == PrintT(R) /\ x = 0
Next == R = R /\ R[<<0,1>>] = TRUE /\ x' = x",
    );
    assert_eq!(
        r.prints.values(),
        [vec![
            "(<<0, 0>> :> FALSE @@ <<0, 1>> :> TRUE @@ <<1, 0>> :> TRUE @@ <<1, 1>> :> FALSE)"
        ]]
    );
}

#[test]
fn conversion_must_not_choose_how_to_apply_an_overlong_key() {
    refuses(
        r"Init == x = 0
Next == (LET F == [s \in SUBSET {1}, j \in {1} |-> TRUE] IN F = F /\ F[<<{},1,2>>]) /\ x' = x",
        "",
    );
    refuses(
        r"Init == x = 0
Next == UNCHANGED x
Inv == LET F == [s \in SUBSET {1}, j \in {1} |-> 0] IN F = F /\ F[<<{},1,2>>] = 0",
        "INVARIANT Inv",
    );
    for prefix in ["", r"F = F /\"] {
        refuses(
            &format!(
                r"F == [i \in SUBSET {{1}}, j \in {{1}} |-> 0]
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ({prefix} F[<<{{}},1,2>>] = 0)"
            ),
            "INVARIANT Inv CHECK_DEADLOCK FALSE",
        );
    }
}

fn domain_step(expr: &str) -> String {
    format!(
        r"Init == x = 0
Next == (x = 0 /\ x' = {expr}) \/ UNCHANGED x"
    )
}

#[test]
fn a_non_set_bound_defers_entries_but_not_other_bounds() {
    for function in [
        r"[i \in x |-> 1]",
        r"[i \in 0 |-> 1]",
        r"[i \in <<1>> |-> 1]",
        r"[i \in {1}, j \in 0 |-> 1]",
        r"[i \in 0, j \in {1} |-> 1]",
        r"[i \in 0 |-> 1 \div 0]",
        r"[i \in 0 |-> PrintT(42)]",
    ] {
        let r = run(
            &domain_step(&format!("Head(<<1, {function}>>)")),
            AfterAssigned::Test,
        );
        assert_eq!(r.verdict, Verdict::Passed, "{function}");
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (4, 2, 2)
        );
        assert!(r.trace.is_none() && r.prints.is_empty());
    }

    let r = run(
        &domain_step(r"Head(<<1, [i \in 0, j \in Print(42,{1}) |-> PrintT(7)]>>)"),
        AfterAssigned::Test,
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (4, 2, 2)
    );
    assert_eq!(r.prints.values(), [vec!["42", "{1}"]]);
}

#[test]
fn domain_returns_the_non_set_bound_without_listing_it() {
    for expr in [
        r"DOMAIN [i \in 0 |-> 1]",
        r"DOMAIN Head(<<[i \in 0 |-> 1]>>)",
    ] {
        let r = run(&domain_step(expr), AfterAssigned::Test);
        assert_eq!(r.verdict, Verdict::Passed, "{expr}");
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (3, 1, 1)
        );
        assert!(r.trace.is_none());
    }
    // TLC falls back to the syntax tree when it cannot print the graph, which names a numeral
    // by itself. The next state then fails comparing the text with 0
    let r = run(
        &domain_step(r"ToString([i \in 0 |-> 1])"),
        AfterAssigned::Test,
    );
    assert!(
        matches!(
            r.verdict,
            Verdict::NextError {
                cause: NextCause::Eval,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (3, 2, 2)
    );
    let trace = &r.trace.expect("a trace").json["trace"];
    assert_eq!(trace.as_array().map(Vec::len), Some(2));
    assert_eq!(trace[1]["vars"]["x"], r"[i \in 0 |-> <expression 1>]");
}

#[test]
fn a_non_set_bound_fails_on_lookup_or_conversion() {
    let update = r"[[i \in 0 |-> 1] EXCEPT ![1] = 2]";
    for (expr, generated) in [
        (r"[i \in 0 |-> 1][1]", 1),
        (r"Head(<<[i \in 0 |-> 1]>>)[1]", 1),
        (r"[i \in {1}, j \in 0 |-> 1][1,1]", 1),
        (r"([i \in 0 |-> 1] = [i \in 0 |-> 1])", 1),
        (update, 1),
        (&format!("Head(<<1, {update}>>)"), 1),
        (&format!("{update}[1]"), 1),
        (&format!(r"({update} = [i \in 0 |-> 1])"), 1),
        // fingerprinting forces the graph after counting the successor
        (r"[i \in 0 |-> 1]", 2),
        (r"[i \in {}, j \in 0 |-> 1]", 2),
        // a reducible bound still evaluates the body at construction
        (r"Head(<<1, [i \in {1} |-> 1 \div 0]>>)", 1),
    ] {
        let r = run(&domain_step(expr), AfterAssigned::Test);
        assert!(
            matches!(
                r.verdict,
                Verdict::NextError {
                    cause: NextCause::Eval,
                    ..
                }
            ),
            "{expr}: {:?}",
            r.verdict
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (generated, 1, 1),
            "{expr}"
        );
        let trace = r.trace.unwrap().json;
        assert_eq!(trace["trace"].as_array().unwrap().len(), 1);
        assert_eq!(trace["trace"][0]["vars"]["x"], 0);
    }
}

#[test]
fn bag_to_set_forces_the_graph_where_the_call_runs() {
    for bound in ["0", "<<1>>", r#""s""#, "m", r"{1}, j \in 0", "Nat"] {
        let bag = format!(r"BagToSet([i \in {bound} |-> 1])");
        let discarded = format!("Head(<<1, {bag}>>)");
        let check = |body: &str, cfg: &str, totals, states: &[i64]| {
            let r = run_configured(
                &format!("CONSTANT m\n{body}"),
                AfterAssigned::Test,
                &format!("CONSTANT m = m\n{cfg}"),
            );
            assert_eq!(
                (r.stats.generated, r.stats.distinct, r.stats.depth),
                totals,
                "{body}"
            );
            if states.is_empty() {
                assert!(r.trace.is_none(), "{body}");
            } else {
                let trace = r.trace.unwrap().json;
                let steps = trace["trace"].as_array().unwrap();
                assert_eq!(steps.len(), states.len(), "{body}");
                for (step, x) in steps.iter().zip(states) {
                    assert_eq!(step["vars"]["x"], *x, "{body}");
                }
            }
            r.verdict
        };
        let init = format!("Init == x = {discarded}\nNext == UNCHANGED x");
        assert!(matches!(
            check(&init, "", (0, 0, 0), &[]),
            Verdict::InitError {
                at: InitStep::Predicate,
                ..
            }
        ));
        for next in [
            domain_step(&discarded),
            format!("K == {discarded}\n{}", domain_step("K")),
        ] {
            assert!(matches!(
                check(&next, "", (1, 1, 1), &[0]),
                Verdict::NextError {
                    cause: NextCause::Eval,
                    ..
                }
            ));
        }
        let step = "Init == x = 0\nNext == x' = 1";
        let property = format!("{step}\nP == [][{bag} = 1]_x");
        assert!(matches!(
            check(&property, "PROPERTY P", (2, 2, 2), &[0, 1]),
            Verdict::ActionPropertyError {
                cause: NextCause::Eval,
                ..
            }
        ));
        let constraint = format!("{step}\nC == {bag} = 1");
        assert!(matches!(
            check(&constraint, "ACTION_CONSTRAINT C", (2, 1, 1), &[0, 1]),
            Verdict::NextError {
                cause: NextCause::ConstraintEval(Pruner::ActionConstraint),
                ..
            }
        ));
    }
}

#[test]
fn bag_to_set_reads_the_converted_domain_without_checking_counts() {
    passed(
        r#"Init == x = 0
Check(B) == BagToSet(B) = {{}, {1}, {2}} /\ BagToSet(B) = {{}, {1}, {2}}
Next == x' = x /\ Check([i \in (SUBSET {1}) \cup (SUBSET {2}) |-> "ignored"])"#,
    );
}

#[test]
fn a_domain_miss_shows_the_function_or_refuses_its_effects() {
    let r = run(
        r"Init == x = 0
Next == x' = [i \in 1..2 |-> i + 10][x + 5]",
        AfterAssigned::Test,
    );
    let Verdict::NextError {
        cause: NextCause::Eval,
        message,
        ..
    } = r.verdict
    else {
        panic!("{:?}", r.verdict);
    };
    assert_eq!(
        message.to_string(),
        "In applying the function\n<<11, 12>>,\nthe first argument is:\n5\nwhich is not in its domain.\n"
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));

    for body in [
        r#"F == [s \in SUBSET {1} |-> PrintT(<<"b", s>>)]
Init == x = 0
Next == F[{2}] /\ x' = x"#,
        r#"Init == x = 0
Next == x' = [s \in SUBSET {1} |-> PrintT(<<"b", s>>)][{2}]"#,
        r#"Init == x = 0
Next == [s \in SUBSET {1} |-> PrintT(<<"b", s>>)][{2}] /\ x' = x"#,
    ] {
        refuses(body, "");
    }
}

#[test]
fn an_unlisted_lambda_rejects_a_key_outside_its_bound() {
    let r = run(
        r"Init == x = 0
Next == x' = [i \in SUBSET {1} |-> 0][{2}]",
        AfterAssigned::Test,
    );
    assert!(
        matches!(
            r.verdict,
            Verdict::NextError {
                cause: NextCause::Eval,
                ..
            }
        ),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
    assert_eq!(r.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
}

#[test]
fn an_unlisted_bound_rejects_a_model_key_before_conversion() {
    let config = "INVARIANT Inv CHECK_DEADLOCK FALSE CONSTANT m = m";
    let spec = |prefix: &str, key: &str| {
        format!(
            r"CONSTANT m
P == SUBSET {{1}}
F == [i \in P \cup P |-> 0]
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ({prefix} [F EXCEPT ![{key}] = 1][{{}}] = 0)"
        )
    };
    let r = run_configured(&spec("", "m"), AfterAssigned::Test, config);
    assert!(matches!(
        r.verdict,
        Verdict::InvariantError {
            at: InvariantErrorAt::Successor(_),
            ..
        }
    ));
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (2, 2, 2)
    );
    let trace = r.trace.unwrap().json;
    assert_eq!(trace["trace"][0]["vars"]["x"], 0);
    assert_eq!(trace["trace"][1]["vars"]["x"], 1);
    // a converted union with repeated keys still lacks evidence for indexed use
    refuses(&spec(r"F = F /\", "m"), config);
    refuses(&spec(r"F = F /\", "{2}"), config);
    let r = run_configured(&spec("", "{2}"), AfterAssigned::Test, config);
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (2, 2, 2)
    );
}

#[test]
fn projection_through_a_call_and_record_update_forces_only_the_selected_key() {
    for key in [0, 1] {
        let r = run_configured(
            &format!(
                r"Init == x = 1
Next == UNCHANGED x
Pass(a) == a
Wrap(a) == LET r == [keep |-> a, n |-> 0] IN [r EXCEPT !.n = @ + 1].keep
Inv == Wrap(Pass([i \in 0..1 |-> x \div (1 - i)]))[{key}] = x"
            ),
            AfterAssigned::Test,
            "INVARIANT Inv",
        );
        if key == 0 {
            assert_eq!(r.verdict, Verdict::Passed);
            assert_eq!((r.stats.generated, r.stats.distinct), (2, 1));
        } else {
            assert!(
                matches!(
                    r.verdict,
                    Verdict::InvariantError {
                        at: InvariantErrorAt::Initial(_),
                        ..
                    }
                ),
                "{:?}",
                r.verdict
            );
            assert_eq!((r.stats.generated, r.stats.distinct), (1, 1));
            assert!(
                matches!(r.init_diagnostic, Some(InitDiagnostic::Evaluation {context, ..}) if *context == InitialContext::Predicate)
            );
        }
    }
}
