//! How operators and functions are applied, from real startup snapshots through specialization

use std::sync::Arc;
use warpspec_abi::FaultCause;
use warpspec_gen::pipeline::core_ir::{
    Action, CoreVal, Generated, Judge, VerifiedCore, verify_core,
};
use warpspec_gen::pipeline::lower::LowerError;
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
};
use warpspec_interp::{
    AfterAssigned, CompilerInput, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot,
    startup,
};
use warpspec_sema::evaluation::Startup;

const REQUEST: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

fn frozen(body: &str, after_assigned: AfterAssigned) -> Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Order.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!(
            "---- MODULE Order ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\n{body}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    let opts = Options {
        after_assigned,
        ..Options::default()
    };
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(opts, Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search")
            };
            Ok(ready.snapshot().unwrap().clone())
        },
    )
    .unwrap()
}

/// The verified region program of `input`, or why a pass before it declines
fn compiled<'a, 's>(input: &'a CompilerInput<'s>) -> Result<VerifiedCore<'a, 's>, DeclineReason> {
    let core = analyze(input, CompileOptions::default())
        .and_then(|facts| Ok(infer_schema(facts)?))
        .and_then(specialize);
    match core {
        Ok(core) => Ok(verify_core(core).unwrap()),
        Err(LowerError::Declined(why)) => Err(why),
        Err(other) => panic!("a pass failed: {other}"),
    }
}

fn generates(input: &CompilerInput<'_>, action: &Action, n: i32) {
    assert_eq!(
        *action,
        Action::Generate(Generated::Complete {
            state: vec![CoreVal::Static(input.startup.tree.int(n))],
            judge: Judge::Keep,
        })
    );
}

/// Whether the first action does nothing but raise an error of a standard module
fn raises(core: &VerifiedCore<'_, '_>) -> bool {
    let program = core.program();
    let mut action = &program.next[0].body;
    if let Action::Do(_, end) = action {
        action = end;
    }
    let Action::Raise(site) = action else {
        return false;
    };
    (program.sites.iter()).any(|s| s.id == *site && s.fault().cause() == FaultCause::ModuleError)
}

#[test]
fn a_constant_predicate_cannot_fork_an_incomplete_state() {
    let snap = frozen(
        r"Either == TRUE \/ TRUE
Init == Either /\ x = 0
Next == Either /\ x' = 1",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().init, 0);
    generates(&input, &core.program().next[0].body, 1);
}

#[test]
fn one_operator_has_separate_action_and_value_entries() {
    for (after, count) in [(AfterAssigned::Test, 2), (AfterAssigned::Walk, 4)] {
        let snap = frozen(
            r"Step(a) == x' = a \/ x' = a
Init == x = 0 /\ (TRUE \/ TRUE)
Next == Step(0) /\ Step(0) /\ (IF Step(0) THEN TRUE ELSE FALSE)",
            after,
        );
        let input = snap.compiler_input(REQUEST).unwrap();
        let core = compiled(&input).unwrap();
        generates(&input, &core.program().init, 0);
        fn leaves(action: &Action) -> usize {
            match action {
                Action::Generate(_) => 1,
                Action::Choose(xs) => xs.iter().map(leaves).sum(),
                other => panic!("unexpected successor {other:?}"),
            }
        }
        assert_eq!(leaves(&core.program().next[0].body), count);
    }
}

#[test]
fn a_constructor_binds_the_key_before_entering_an_action() {
    let snap = frozen(
        r"Init == x = 0
Next == [i \in {1} |-> x' = i][1]",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().next[0].body, 1);
}

#[test]
fn function_keys_are_eager_but_operator_and_lambda_arguments_are_deferred() {
    declines_effect(
        r#"Ignore(a) == TRUE
Init == Ignore(Print("no", 1)) /\ x = 0
Next == UNCHANGED x"#,
    );
    let snap = frozen(
        r#"Ignore(a) == TRUE
Use(P(_), b) == P(b)
Init == /\ Ignore(1 \div 0)
        /\ Use(LAMBDA a : IF TRUE THEN TRUE ELSE a, 1 \div 0 = 1)
        /\ x = <<7>>[1]
Next == UNCHANGED x"#,
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().init, 7);
}

#[test]
fn recursive_entries_use_the_saved_domain_not_its_printing_expression() {
    // startup printed the domain, so no walk may evaluate its expression again
    let snap = frozen(
        r#"F[n \in Print("domain", {0,1,2})] == IF n = 0 THEN 0 ELSE F[n-1] + 1
Init == x = F[2]
Next == x' = F[2]"#,
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    assert_eq!(input.output.prints, [vec![r#""domain""#, "{0, 1, 2}"]]);
    let owner = input.program.op_named("F").unwrap();
    assert_eq!(input.program.ops[owner].startup, Startup::Domain);
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().init, 2);
    generates(&input, &core.program().next[0].body, 2);
}

#[test]
fn java_checks_literal_operators_only_when_the_method_uses_them() {
    for (test, gives_boolean) in [
        ("Op", false),
        ("LAMBDA a : 1", false),
        ("LAMBDA a : a = 1", true),
    ] {
        let snap = frozen(
            &format!("Op(a) == 1\nInit == x = 0\nNext == x' = Len(SelectSeq(<<1>>, {test}))"),
            AfterAssigned::Test,
        );
        let input = snap.compiler_input(REQUEST).unwrap();
        let core = compiled(&input).unwrap();
        assert_eq!(raises(&core), !gives_boolean, "{test}");
    }
    // SortSeq casts its operator before it looks at the sequence, SelectSeq only at a member
    let snap = frozen(
        "Init == x = 1\nNext == x' = Len(SortSeq(<<>>, LAMBDA a,b : 1))",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    assert!(raises(&compiled(&input).unwrap()));
    accepts("Op(a) == 1\nInit == x = 0\nNext == x' = Len(SelectSeq(<<>>, Op))");
}

#[test]
fn an_ordinary_operator_parameter_does_not_convert_a_literal_definition() {
    let snap = frozen(
        r"Use(P(_), n) == P(n)
Op(n) == 1
Init == x = 0
Next == x' = Use(Op, 1 \div x)",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().next[0].body, 1);
}

#[test]
fn unproven_dynamic_action_targets_decline_instead_of_building_the_function() {
    declines_identity(
        r"Init == x = 0
Next == (IF x = 0 THEN [i \in {0} |-> x' = i] ELSE [i \in {1} |-> FALSE])[0]",
    );
}

#[test]
fn one_function_site_enters_both_partial_and_complete_successors() {
    let snap = frozen(
        r"Init == x = 0
Next == /\ (TRUE \/ x' = 0)
        /\ [i \in {0} |-> (x' = i \/ x' = i)][0]",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    let Action::Choose(branches) = &core.program().next[0].body else {
        panic!()
    };
    let [Action::Choose(partial), bound] = branches.as_slice() else {
        panic!()
    };
    assert_eq!(partial.len(), 2);
    for action in partial.iter().chain([bound]) {
        generates(&input, action, 0);
    }
}

#[test]
fn java_operands_are_checked_where_the_method_calls_them() {
    for (args, result) in [
        ("<<>>, Op", Some(0)),
        ("<<1>>, Op", None),
        ("<<1,2>>, LAMBDA a : a = 1", Some(1)),
    ] {
        let snap = frozen(
            &format!("Op(a) == 1\nInit == x = 0\nNext == x' = Len(SelectSeq({args}))"),
            AfterAssigned::Test,
        );
        let input = snap.compiler_input(REQUEST).unwrap();
        let core = compiled(&input).unwrap();
        match result {
            Some(n) => generates(&input, &core.program().next[0].body, n),
            None => assert!(raises(&core)),
        }
    }
}

#[test]
fn recursive_actions_enter_the_same_saved_domain() {
    // TLC may already have built F where a second step applies it, so which entries it walks
    // as actions depends on the run
    declines_identity(
        r"F[n \in {0,1,2}] == IF n = 0 THEN TRUE \/ TRUE ELSE F[n-1]
Init == F[2] /\ x = 0
Next == F[2] /\ x' = 0 /\ F[0]",
    );
}

#[test]
fn java_operands_at_one_forwarding_site_are_checked_for_each_caller() {
    let caller = |init: &str, next: &str| {
        format!(
            "Use(s, P(_)) == SelectSeq(s, P)\nOp(a) == 1\nInit == x = Len(Use({init}))\nNext == x' = Len(Use({next}))"
        )
    };
    let test = "LAMBDA a : a = 1";
    accepts(&caller("<<>>, Op", &format!("<<1>>, {test}")));
    let snap = frozen(&caller("<<>>, Op", "<<1>>, Op"), AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    assert!(raises(&compiled(&input).unwrap()));
}

#[test]
fn the_domain_precedes_the_eager_key_and_only_one_entry_runs() {
    use warpspec_gen::pipeline::core_ir::{Effect, Stmt};

    let snap = frozen(
        r"Init == x = 0
Next == x' = [i \in {Print(10,1),2} |-> Print(30,0)][Print(20,1)]",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    let Action::Do(stmts, end) = &core.program().next[0].body else {
        panic!()
    };
    let labels: Vec<_> = stmts
        .iter()
        .map(|stmt| match stmt {
            Stmt::Effect {
                effect: Effect::Print { label, .. },
                ..
            } => label.clone(),
            _ => panic!("unexpected statement {stmt:?}"),
        })
        .collect();
    assert_eq!(
        labels,
        [10, 20, 30].map(|n| CoreVal::Static(input.startup.tree.int(n)))
    );
    generates(&input, end, 0);
}

/// Asserts that the pipeline declines `body` for a reason `why` accepts
fn declines_for(body: &str, why: impl Fn(&DeclineReason) -> bool) {
    let snap = frozen(body, AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    let result = compiled(&input);
    assert!(result.as_ref().is_err_and(why), "{body}: {result:?}");
}

fn declines_identity(body: &str) {
    declines_for(body, |d| {
        matches!(d, DeclineReason::IdentitySensitive { .. })
    });
}

fn declines_effect(body: &str) {
    declines_for(body, |d| {
        matches!(d, DeclineReason::UnsupportedEffect { .. })
    });
}

fn declines(body: &str) {
    declines_for(body, |d| {
        matches!(d, DeclineReason::UnsupportedFeature { .. })
    });
}

#[test]
fn keep_lazy_reaches_nested_constructors_before_the_key() {
    let snap = frozen(
        r"Init == x = 0
Next == x' = [a |-> [i \in {0,1} |-> IF i = 0 THEN 0 ELSE 1 \div 0]].a[0]",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let core = compiled(&input).unwrap();
    generates(&input, &core.program().next[0].body, 0);

    for expression in [
        r"Head(<< [i \in {0,1} |-> IF i = 0 THEN 0 ELSE 1 \div 0] >>)[0]",
        r"Wrap([i \in {0,1} |-> 1 \div i])[1]",
        r"LET t == <<0, [i \in {0,1} |-> 1 \div i]>> IN t[1]",
    ] {
        declines(&format!(
            "Wrap(a) == <<0, a>>\nInit == x = 0\nNext == x' = {expression}"
        ));
    }
    // TLC prints the key alone
    declines_effect(
        r#"Init == x = 0
Next == x' = <<0, [i \in {0,1} |-> Print("entry", i)]>>[Print("key", 1)]"#,
    );
    // TLC never evaluates an entry no key asks for, which only an entry that may fail shows
    for expression in [
        r"[a |-> [i \in {0,1} |-> i]].a[0]",
        r"Head(<< [i \in {0,1} |-> i] >>)[0]",
        r"<<0, [i \in {0,1} |-> i]>>[1]",
        r#"[a |-> 0, b |-> [i \in {0,1} |-> i]]["a"]"#,
        r"Wrap([i \in {0,1} |-> i])[1]",
        r"LET t == <<0, [i \in {0,1} |-> i]>> IN t[1]",
    ] {
        accepts(&format!(
            "Wrap(a) == <<0, a>>\nInit == x = 0\nNext == x' = {expression}"
        ));
    }
}

#[test]
fn a_shared_target_is_read_in_each_callers_frame() {
    let spec =
        |a: &str, b: &str| format!("Op(f) == f[1]\nInit == x = 0\nNext == x' = Op({a}) + Op({b})");
    accepts(&spec("<<x>>", "<<0>>"));
    let lazy = r"[i \in {1,2} |-> i-1]";
    accepts(&spec("<<x>>", lazy));
    accepts(&spec(lazy, "<<x>>"));
    // `Op` applies the constructor its argument is, so TLC never reaches the failing entry
    let fails = r"[i \in {1,2} |-> 1 \div (2-i)]";
    accepts(&spec("<<x>>", fails));
    accepts(&spec(fails, "<<x>>"));
}

/// Asserts that the pipeline accepts `body`
fn accepts(body: &str) {
    let snap = frozen(body, AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    compiled(&input).unwrap();
}

#[test]
fn init_reduction_depends_on_the_evaluated_domain() {
    let spec = |domain: &str, key: &str| {
        format!(
            "Init == [i \\in (LET D == {domain} IN D) |-> TRUE][{key}] /\\ x = 0\nNext == UNCHANGED x"
        )
    };
    for domain in ["{0,1}", "0..1", "IF TRUE THEN {0} ELSE Nat"] {
        let snap = frozen(&spec(domain, "0"), AfterAssigned::Test);
        let input = snap.compiler_input(REQUEST).unwrap();
        let core = compiled(&input).unwrap();
        generates(&input, &core.program().init, 0);
    }
    // the function stays unbuilt over a set TLC does not list, and only the entry applied runs
    accepts(&spec("SUBSET {0,1}", "{}"));
    accepts(&spec("Nat", "0"));
}

#[test]
fn nested_application_keys_and_conditions_do_not_inherit_outer_target_control() {
    for body in [
        r"Init == x = 0
Next == x' = << <<7>> >>[IF [i \in {1} |-> i] = [i \in {1} |-> i] THEN 1 ELSE 1][1]",
        r"Init == x = 0
Next == x' = [a \in {1} |-> <<7>>][IF [i \in {1} |-> i] = [i \in {1} |-> i] THEN 1 ELSE 1][1]",
    ] {
        let snap = frozen(body, AfterAssigned::Test);
        let input = snap.compiler_input(REQUEST).unwrap();
        let core = compiled(&input).unwrap();
        generates(&input, &core.program().next[0].body, 7);
    }
}
