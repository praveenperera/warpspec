//! Application proofs from real startup snapshots, through specialization

use std::sync::Arc;
use warpspec_gen::pipeline::analysis::{Application, Proof, Selection, Solved, analyze};
use warpspec_gen::pipeline::core_ir::{Action, CoreVal, Generated, Judge, verify_core};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::specialize::specialize;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
};
use warpspec_interp::{
    AfterAssigned, CompilerInput, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot,
    startup,
};
use warpspec_sema::evaluation::{Entry, JavaOperator, Startup};
use warpspec_sema::hir::{Expr, ExprKind};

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

fn body<'a>(input: &'a CompilerInput<'_>, name: &str) -> &'a Expr {
    &input.program.ops[input.program.op_named(name).unwrap()].body
}

fn rhs(e: &Expr) -> &Expr {
    let ExprKind::Eq(_, rhs) = &e.kind else {
        panic!("expected assignment: {e:?}")
    };
    rhs
}

fn solved<'a, 's>(input: &'a CompilerInput<'s>) -> Solved<'a, 's> {
    analyze(input, CompileOptions::default()).unwrap()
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

#[test]
fn one_operator_has_separate_action_and_value_entries() {
    for (after, entry, count) in [
        (AfterAssigned::Test, Entry::BoundNext, 2),
        (AfterAssigned::Walk, Entry::EnumerateNext, 4),
    ] {
        let snap = frozen(
            r"Step(a) == x' = a \/ x' = a
Init == x = 0 /\ (TRUE \/ TRUE)
Next == Step(0) /\ Step(0) /\ (IF Step(0) THEN TRUE ELSE FALSE)",
            after,
        );
        let input = snap.compiler_input(REQUEST).unwrap();
        let s = solved(&input);
        let ExprKind::And(init) = &body(&input, "Init").kind else {
            panic!()
        };
        let ExprKind::And(next) = &body(&input, "Next").kind else {
            panic!()
        };
        assert!(matches!(
            s.application(init[0].id(), Entry::Init),
            Ok(Application::Walk)
        ));
        assert!(matches!(
            s.application(init[1].id(), Entry::BoundInit),
            Ok(Application::Predicate)
        ));
        let ExprKind::And(next) = &next[0].kind else {
            panic!()
        };
        assert!(matches!(
            s.application(next[0].id(), Entry::PartialNext),
            Ok(Application::LazyOperator(_))
        ));
        assert!(matches!(
            (after, s.application(next[1].id(), entry)),
            (AfterAssigned::Test, Ok(Application::Predicate))
                | (AfterAssigned::Walk, Ok(Application::LazyOperator(_)))
        ));
        let step = body(&input, "Step").id();
        assert!(matches!(
            s.application(step, Entry::PartialNext),
            Ok(Application::Walk)
        ));
        assert!(matches!(
            s.application(step, Entry::Value),
            Ok(Application::Value)
        ));
        assert!(matches!(
            s.application(step, Entry::Init),
            Err(DeclineReason::UnsupportedFeature { .. })
        ));
        let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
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
    let s = solved(&input);
    assert!(matches!(
        s.application(body(&input, "Next").id(), Entry::PartialNext),
        Ok(Application::Selected(Selection::Constructor { .. }))
    ));
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
    generates(&input, &core.program().next[0].body, 1);
}

#[test]
fn function_keys_are_eager_but_operator_and_lambda_arguments_are_deferred() {
    let snap = frozen(
        r#"Ignore(a) == TRUE
Use(P(_), b) == P(b)
Init == /\ Ignore(Print("no", 1))
        /\ Use(LAMBDA a : IF TRUE THEN TRUE ELSE a, 1 \div 0 = 1)
        /\ x = <<7>>[1]
Next == UNCHANGED x"#,
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let s = solved(&input);
    let ExprKind::And(init) = &body(&input, "Init").kind else {
        panic!()
    };
    for e in &init[..2] {
        assert!(matches!(
            s.application(e.id(), Entry::Init),
            Ok(Application::LazyOperator(_))
        ));
        let ExprKind::Call(_, args) = &e.kind else {
            panic!()
        };
        assert_eq!(s.proof(args.last().unwrap().id()), Proof::Unreached);
    }
    assert!(matches!(
        s.application(body(&input, "Use").id(), Entry::Init),
        Ok(Application::LazyOperator(_))
    ));
    let app = rhs(&init[2]);
    assert!(matches!(
        s.application(app.id(), Entry::Value),
        Ok(Application::EagerFunction(..))
    ));
    let ExprKind::App(_, keys) = &app.kind else {
        panic!()
    };
    assert!(matches!(
        s.proof(keys[0].id()),
        Proof::Proven {
            may_fault: false,
            ..
        }
    ));
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
    generates(&input, &core.program().init, 7);
}

#[test]
fn recursive_entries_use_the_saved_domain_not_its_printing_expression() {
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
    let s = solved(&input);
    let ExprKind::FuncCons(binds, call) = &body(&input, "F").kind else {
        panic!()
    };
    assert_eq!(s.proof(binds[0].set.id()), Proof::Unreached);
    for e in [rhs(body(&input, "Init")), rhs(body(&input, "Next")), call] {
        let Application::Selected(Selection::SavedDomain {
            owner: id, domain, ..
        }) = s.application(e.id(), Entry::Value).unwrap()
        else {
            panic!()
        };
        assert_eq!(*id, owner);
        assert_eq!(
            domain,
            input.startup.rec_doms[owner.index()].as_ref().unwrap()[0]
                .as_ref()
                .unwrap()
        );
    }
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
    generates(&input, &core.program().init, 2);
    generates(&input, &core.program().next[0].body, 2);
}

#[test]
fn java_checks_literal_operators_only_when_the_method_uses_them() {
    for (test, kind) in [
        ("Op", JavaOperator::Literal),
        ("LAMBDA a : 1", JavaOperator::Literal),
        ("LAMBDA a : a = 1", JavaOperator::Callable),
    ] {
        let snap = frozen(
            &format!("Op(a) == 1\nInit == x = SelectSeq(<<1>>, {test})\nNext == UNCHANGED x"),
            AfterAssigned::Test,
        );
        let input = snap.compiler_input(REQUEST).unwrap();
        let s = solved(&input);
        let app = rhs(body(&input, "Init"));
        assert!(
            matches!(s.application(app.id(), Entry::Value), Ok(Application::SelectSeq(_, actual, _)) if *actual == kind)
        );
        assert!(
            matches!(s.proof(app.id()), Proof::Proven { may_fault, .. } if may_fault == (kind == JavaOperator::Literal))
        );
    }
    let snap = frozen(
        "Init == x = 1\nNext == x' = SortSeq(<<>>, LAMBDA a,b : 1)",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    assert!(matches!(
        analyze(&input, CompileOptions::default()),
        Err(DeclineReason::UnsupportedFeature { .. })
    ));
    let snap = frozen(
        "Init == TLCSet(0, 3) /\\ x = 1\nNext == UNCHANGED x",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let s = solved(&input);
    let ExprKind::And(xs) = &body(&input, "Init").kind else {
        panic!()
    };
    assert!(matches!(
        s.application(xs[0].id(), Entry::Value),
        Ok(Application::EagerOperands(..))
    ));
    assert!(matches!(s.proof(xs[0].id()), Proof::Proven { effects, .. } if effects.any()));
}

#[test]
fn an_ordinary_operator_parameter_does_not_convert_a_literal_definition() {
    let snap = frozen(
        r#"Use(P(_), n) == P(n)
Op(n) == 1
Init == x = 0
Next == x' = Use(Op, Print("unused", x))"#,
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let s = solved(&input);
    assert!(matches!(
        s.application(body(&input, "Use").id(), Entry::Value),
        Ok(Application::LazyOperator(_))
    ));
    assert!(!s.analysis().uses_runtime_effects);
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
    generates(&input, &core.program().next[0].body, 1);
}

#[test]
fn unproven_dynamic_action_targets_decline_instead_of_building_the_function() {
    let snap = frozen(
        r"Init == x = 0
Next == (IF x = 0 THEN [i \in {0} |-> x' = i] ELSE [i \in {1} |-> FALSE])[0]",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    assert!(matches!(
        analyze(&input, CompileOptions::default()),
        Err(DeclineReason::UnsupportedFeature { .. })
    ));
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
    let s = solved(&input);
    let ExprKind::And(xs) = &body(&input, "Next").kind else {
        panic!()
    };
    let site = xs[1].id();
    assert!(matches!(
        s.application(site, Entry::PartialNext),
        Ok(Application::Selected(Selection::Constructor { .. }))
    ));
    assert!(matches!(
        s.application(site, Entry::BoundNext),
        Ok(Application::Predicate)
    ));
    assert!(matches!(
        s.application(site, Entry::Value),
        Ok(Application::Selected(Selection::Constructor { .. }))
    ));
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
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
fn specialization_consumes_the_java_operand_proof() {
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
        let specialized = specialize(infer_schema(solved(&input)).unwrap());
        match result {
            Some(n) => {
                let core = verify_core(specialized.unwrap()).unwrap();
                generates(&input, &core.program().next[0].body, n);
            }
            None => assert!(matches!(
                specialized,
                Err(DeclineReason::UnsupportedFeature { .. })
            )),
        }
    }
}

#[test]
fn recursive_actions_prove_each_entry_against_the_same_domain() {
    let snap = frozen(
        r#"F[n \in Print("domain", {0,1,2})] == IF n = 0 THEN TRUE \/ TRUE ELSE F[n-1]
Init == F[2] /\ x = 0
Next == F[2] /\ x' = 0 /\ F[0]"#,
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    let s = solved(&input);
    let ExprKind::FuncCons(binds, call) = &body(&input, "F").kind else {
        panic!()
    };
    assert_eq!(s.proof(binds[0].set.id()), Proof::Unreached);
    let owner = input.program.op_named("F").unwrap();
    let saved = input.startup.rec_doms[owner.index()].as_ref().unwrap()[0]
        .as_ref()
        .unwrap();
    for entry in [Entry::Init, Entry::PartialNext, Entry::Value] {
        assert!(matches!(s.application(call.id(), entry),
            Ok(Application::Selected(Selection::SavedDomain { domain, .. })) if domain == saved));
    }
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
    for action in [&core.program().init, &core.program().next[0].body] {
        let Action::Choose(choices) = action else {
            panic!("{action:?}")
        };
        assert_eq!(choices.len(), 2);
        for choice in choices {
            generates(&input, choice, 0);
        }
    }
}

#[test]
fn conflicting_java_operands_at_one_forwarding_site_decline() {
    let snap = frozen(
        r"Use(P(_)) == SelectSeq(<<>>, P)
Op(a) == 1
Init == x = Use(Op)
Next == x' = Use(LAMBDA a : a = 1)",
        AfterAssigned::Test,
    );
    let input = snap.compiler_input(REQUEST).unwrap();
    assert!(matches!(
        analyze(&input, CompileOptions::default()),
        Err(DeclineReason::UnsupportedFeature { .. })
    ));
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
    let s = solved(&input);
    let app = rhs(body(&input, "Next"));
    let Application::Selected(Selection::Constructor {
        bind, key, body, ..
    }) = s.application(app.id(), Entry::Value).unwrap()
    else {
        panic!()
    };
    for e in [&bind.set, *key, *body] {
        assert!(matches!(s.proof(e.id()), Proof::Proven { effects, .. } if effects.any()));
    }
    let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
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

fn declines(body: &str) {
    let snap = frozen(body, AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    let result = analyze(&input, CompileOptions::default());
    assert!(
        matches!(result, Err(DeclineReason::UnsupportedFeature { .. })),
        "{body}: {result:?}"
    );
}

#[test]
fn keep_lazy_reaches_nested_constructors_before_the_key() {
    for expression in [
        r"[a |-> [i \in {0,1} |-> IF i = 0 THEN 0 ELSE 1 \div 0]].a[0]",
        r"Head(<< [i \in {0,1} |-> IF i = 0 THEN 0 ELSE 1 \div 0] >>)[0]",
        r#"<<0, [i \in {0,1} |-> Print("entry", i)]>>[Print("key", 1)]"#,
        r"Wrap([i \in {0,1} |-> 1 \div i])[1]",
        r"LET t == <<0, [i \in {0,1} |-> 1 \div i]>> IN t[1]",
    ] {
        declines(&format!(
            "Wrap(a) == <<0, a>>\nInit == x = 0\nNext == x' = {expression}"
        ));
    }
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
fn a_shared_target_is_proven_in_each_callers_frame() {
    let spec =
        |a: &str, b: &str| format!("Op(f) == f[1]\nInit == x = 0\nNext == x' = Op({a}) + Op({b})");
    let snap = frozen(&spec("<<x>>", "<<0>>"), AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    let s = solved(&input);
    assert!(matches!(
        s.application(body(&input, "Op").id(), Entry::Value),
        Ok(Application::EagerFunction(..))
    ));
    let lazy = r"[i \in {1,2} |-> i-1]";
    accepts(&spec("<<x>>", lazy));
    accepts(&spec(lazy, "<<x>>"));
    let fails = r"[i \in {1,2} |-> 1 \div (2-i)]";
    declines(&spec("<<x>>", fails));
    declines(&spec(fails, "<<x>>"));
}

/// Asserts that the pipeline accepts `body`
fn accepts(body: &str) {
    let snap = frozen(body, AfterAssigned::Test);
    let input = snap.compiler_input(REQUEST).unwrap();
    verify_core(specialize(infer_schema(solved(&input)).unwrap()).unwrap()).unwrap();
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
        let s = solved(&input);
        let ExprKind::And(parts) = &body(&input, "Init").kind else {
            panic!()
        };
        assert!(matches!(
            s.application(parts[0].id(), Entry::Init),
            Ok(Application::EagerFunction(..))
        ));
        let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
        generates(&input, &core.program().init, 0);
    }
    // TLC keeps a function over a set it does not list unbuilt, in an initial predicate too
    for (domain, key) in [("Nat", "0"), ("SUBSET {0,1}", "{}")] {
        let snap = frozen(&spec(domain, key), AfterAssigned::Test);
        let input = snap.compiler_input(REQUEST).unwrap();
        let result = analyze(&input, CompileOptions::default());
        assert!(
            matches!(result, Err(DeclineReason::IdentitySensitive { .. })),
            "{domain}: {result:?}"
        );
    }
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
        let s = solved(&input);
        let core = verify_core(specialize(infer_schema(s).unwrap()).unwrap()).unwrap();
        generates(&input, &core.program().next[0].body, 7);
    }
}
