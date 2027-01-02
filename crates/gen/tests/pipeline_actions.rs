//! The action and check order frozen by startup, through analysis and verified Core

use std::sync::Arc;

use warpspec_gen::pipeline::analysis::PipelineFacts;
use warpspec_gen::pipeline::core_ir::{
    Action, CoreVal, CoreVerifyError, Generated, Judge, VerifiedCore, verify_core, verify_program,
};
use warpspec_gen::pipeline::lower::LowerError;
use warpspec_gen::pipeline::passes::{self, lower, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    Bounds, CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    ProbePlatform,
};
use warpspec_interp::{
    CompilerInput, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup,
};
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::Int;
use warpspec_sema::startup::{
    ActionArgs, CAPTURED_ARGUMENTS, CapturedBinding, CapturedOperator, CapturedScope,
    DeferredBinding,
};

const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

fn frozen(body: &str, checks: &str) -> Arc<StartupSnapshot> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Actions.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE Actions ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{checks}\n")).unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected a search")
            };
            Ok(ready.snapshot().unwrap().clone())
        },
    )
    .unwrap()
}

/// The analysis of `input`, or why it declines
fn analyze<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
) -> Result<PipelineFacts<'i, 's>, DeclineReason> {
    passes::analyze(input, options).map_err(|e| match e {
        LowerError::Declined(why) => why,
        other => panic!("the analysis failed: {other}"),
    })
}

fn core<'a, 's>(input: &'a CompilerInput<'s>) -> VerifiedCore<'a, 's> {
    let solved = analyze(input, CompileOptions::default()).unwrap();
    let layout = infer_schema(solved).unwrap();
    verify_core(specialize(layout).unwrap()).unwrap()
}

#[test]
fn identical_names_keep_their_own_arguments_scopes_and_actions() {
    let snap = frozen(
        r"Init == x = 0
Step(i) == x' = i
Next == Step(Print(2,2)) \/ Step(1)",
        "",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    assert_eq!(input.output.prints, [vec!["2", "2"]]);
    let verified = core(&input);
    let layout = verified.layout();
    assert_eq!(
        layout.plan().schema.vars[0].bounds,
        Bounds::IntRange {
            min: 0,
            max: 2,
            open_low: false,
            open_high: false
        }
    );
    let p = verified.program();
    assert_eq!(p.next.len(), 2);
    assert_eq!(p.next[0].source, p.next[1].source);
    for (i, n) in [2, 1].into_iter().enumerate() {
        let slot = &p.next[i];
        let value = input.startup.tree.int(n);
        assert_eq!(slot.name, "Step");
        assert_eq!(slot.tlc_action_id as usize, i);
        assert_eq!(slot.split, input.actions[i].split);
        assert_eq!(slot.source, input.actions[i].expr.id());
        assert_eq!(slot.args, ActionArgs::Values(vec![Ok(value.clone())]));
        assert_eq!(
            slot.scope.frames,
            [vec![CapturedBinding::Value(Ok(value.clone()))]]
        );
        assert_eq!(
            slot.body,
            Action::Generate(Generated::Complete {
                state: vec![Some(CoreVal::Static(value))],
                judge: Judge::Keep(Vec::new())
            })
        );
    }
    let mut bad = p.clone();
    bad.next[0].args = bad.next[1].args.clone();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::ActionPlan(0))
    );
    let mut bad = p.clone();
    bad.next[1].scope = CapturedScope::default();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::ActionPlan(1))
    );
    let mut bad = p.clone();
    bad.next[1].tlc_action_id = 0;
    assert_eq!(
        verify_program(bad).unwrap_err(),
        CoreVerifyError::ActionPlan(1)
    );
    let mut bad = p.clone();
    bad.next[1].source = input.plan.next.as_ref().unwrap().id();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::ActionPlan(1))
    );
    let mut bad = p.clone();
    bad.next[1].split = 0;
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::ActionPlan(1))
    );
    let mut bad = p.clone();
    bad.next.pop();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::ActionPlan(1))
    );
    let package = lower(verified).unwrap();
    assert!(!package.lir().unwrap().meta.runtime);
}

#[test]
fn nested_captures_keep_their_lexical_depth() {
    let snap = frozen(
        r"Init == x = 0
Next == \E i \in 1..2 : LET v == i * 10 IN \E j \in {3} : x' = v + j",
        "",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let verified = core(&input);
    let p = verified.program();
    assert_eq!(p.next.len(), 2);
    for (slot, n) in p.next.iter().zip([13, 23]) {
        assert_eq!(slot.args, ActionArgs::None);
        assert_eq!(
            slot.body,
            Action::Generate(Generated::Complete {
                state: vec![Some(CoreVal::Static(input.startup.tree.int(n)))],
                judge: Judge::Keep(Vec::new())
            })
        );
    }
    assert_eq!(
        verified.layout().plan().schema.vars[0].bounds,
        Bounds::IntRange {
            min: 0,
            max: 23,
            open_low: false,
            open_high: false
        }
    );
}

#[test]
fn duplicate_and_promoted_checks_keep_startup_order() {
    let snap = frozen(
        r"Init == x = 0
Step(i) == x' = i
Next == Step(2) \/ Step(1)
Safe == x <= 2
Bounded == []Safe
Range == \A k \in {1,3} : [](x <= k)",
        "INVARIANT Safe Safe\nPROPERTY Bounded Range",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let verified = core(&input);
    let p = verified.program();
    let range = "line 9, col 27 to line 9, col 36 of module Actions";
    assert_eq!(
        p.invariants
            .iter()
            .map(|c| (c.property.as_str(), c.name.as_str()))
            .collect::<Vec<_>>(),
        [
            ("Safe", "Safe"),
            ("Safe", "Safe"),
            ("Safe", "Safe"),
            ("Range", range),
            ("Range", range),
        ]
    );
    assert_ne!(p.invariants[3].scope, p.invariants[4].scope);
    for (i, check) in p.invariants.iter().enumerate() {
        let active = &input.checks.invariants[i];
        assert_eq!(check.index, i);
        assert_eq!(check.source, active.expr.id());
        assert_eq!(check.scope, active.scope);
    }
    let mut bad = p.clone();
    bad.invariants.swap(0, 1);
    assert_eq!(
        verify_program(bad).unwrap_err(),
        CoreVerifyError::CheckPlan(0)
    );
    let mut bad = p.clone();
    bad.invariants[3].scope = bad.invariants[4].scope.clone();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::CheckPlan(3))
    );
    let mut bad = p.clone();
    bad.invariants[2].name = "Bounded".into();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::CheckPlan(2))
    );
    let mut bad = p.clone();
    bad.invariants.pop();
    assert_eq!(
        bad.verify_startup(&input),
        Err(CoreVerifyError::CheckPlan(4))
    );
    let package = lower(verified).unwrap();
    let module = package.lir().unwrap();
    assert_eq!(
        module.meta.invariant_names,
        ["Safe", "Safe", "Safe", range, range]
    );
    let it = Interp::new(module).unwrap();
    let check = |x| {
        it.call(
            "invariants_hold",
            &mut [Value::Array(vec![Value::int(Int::U64, x)])],
            None,
        )
        .unwrap()
        .bits()
        .unwrap()
    };
    assert_eq!((check(0), check(2)), (0, 4));
}

#[test]
fn unrepresentable_action_captures_decline_before_the_initial_solve() {
    // solving Init would instead decline the register read as an unsupported effect
    let snap = frozen(
        r"Init == x = TLCGet(1)
Step(s) == x' = 0
Next == Step(1) \/ Step(Nat)",
        "",
    );
    for request in [VERDICT, CompileRequest::probe(ProbePlatform::Cpu)] {
        let input = snap.compiler_input(request).unwrap();
        let CapturedBinding::Value(Err(err)) = &input.actions[1].scope.frames[0][0] else {
            panic!("Nat has no canonical form")
        };
        assert_eq!(
            analyze(&input, CompileOptions::default()).unwrap_err(),
            DeclineReason::StartupAdmission {
                slot: "action Step at split 1 capture 0:0".into(),
                err: err.clone()
            }
        );
    }
    // one more operator argument than a scope may capture
    let names = |f: &dyn Fn(usize) -> String| {
        let all: Vec<String> = (0..=CAPTURED_ARGUMENTS).map(f).collect();
        all.join(", ")
    };
    let (params, args) = (names(&|i| format!("F{i}(_)")), names(&|_| "Inc".to_owned()));
    let snap = frozen(
        &format!(
            "Init == x = TLCGet(1)\nInc(n) == n + 1\nUse({params}) == x' = F0(0)\nNext == Use({args})"
        ),
        "",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    assert_eq!(
        input.actions[0].scope.frames[0].last(),
        Some(&CapturedBinding::Deferred(DeferredBinding::Operator))
    );
    assert!(matches!(
        analyze(&input, CompileOptions::default()),
        Err(DeclineReason::UnsupportedFeature { .. })
    ));
}

#[test]
fn promoted_property_with_let_capture_compiles_and_checks() {
    let snap = frozen(
        r"Init == x = 0
Next == x < 3 /\ x' = x + 1
PropLet == LET k == 1 IN [](x <= k)
PropQuantLet == \A i \in 1..2 : LET k == i * 2 IN [](x <= k)",
        "PROPERTY PropLet\nPROPERTY PropQuantLet",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let verified = core(&input);
    let package = lower(verified).unwrap();
    let module = package.lir().unwrap();
    let it = Interp::new(module).unwrap();
    let check = |x| {
        it.call(
            "invariants_hold",
            &mut [Value::Array(vec![Value::int(Int::U64, x)])],
            None,
        )
        .unwrap()
        .bits()
        .unwrap()
    };
    // x = 0, 1 satisfy k = 1, 2, 4; x = 2 violates PropLet (invariant index 1)
    assert_eq!((check(0), check(1), check(2)), (0, 0, 1));
}

#[test]
fn a_property_argument_compiles_in_the_scope_it_was_written_in() {
    let snap = frozen(
        r"Init == x = 0
Next == x < 3 /\ x' = x + 1
Most(v, n) == [](v <= n)
Scaled(k) == Most(x * k, 4)
L == Scaled(2)",
        "PROPERTY L",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let package = lower(core(&input)).unwrap();
    let it = Interp::new(package.lir().unwrap()).unwrap();
    let check = |x| {
        it.call(
            "invariants_hold",
            &mut [Value::Array(vec![Value::int(Int::U64, x)])],
            None,
        )
        .unwrap()
        .bits()
        .unwrap()
    };
    assert_eq!((check(0), check(2), check(3)), (0, 0, 1));
}

/// A definition, a LAMBDA and a LET definition reach a split action and a property as the
/// operators they are, each in the scope it was written in
#[test]
fn an_operator_argument_compiles_in_the_scope_it_was_written_in() {
    for (passed, captured) in [
        ("Use(Inc)", "global"),
        (r"\A k \in {2} : Use(LAMBDA v : v + k - 1)", "lambda"),
        ("LET k == 1 S(v) == v + k IN Use(S)", "definition"),
    ] {
        let snap = frozen(
            &format!(
                "Init == x = 0
Inc(n) == n + 1
Use(F(_)) == [](F(x) <= 3)
Step(F(_)) == x' = F(x)
Next == {}
L == {passed}",
                passed.replace("Use", "Step").replace(r"\A", r"\E")
            ),
            "PROPERTY L",
        );
        let input = snap.compiler_input(VERDICT).unwrap();
        for scope in [&input.actions[0].scope, &input.checks.invariants[0].scope] {
            let [CapturedBinding::Operator(op, _)] = scope.frames[0].as_slice() else {
                panic!("{passed}: {scope:?}");
            };
            let kind = match op {
                CapturedOperator::Global(_) => "global",
                CapturedOperator::Lambda(_) => "lambda",
                CapturedOperator::Definition(_) => "definition",
            };
            assert_eq!(kind, captured, "{passed}");
        }
        let package = lower(core(&input)).unwrap();
        let it = Interp::new(package.lir().unwrap()).unwrap();
        let check = |x| {
            it.call(
                "invariants_hold",
                &mut [Value::Array(vec![Value::int(Int::U64, x)])],
                None,
            )
            .unwrap()
            .bits()
            .unwrap()
        };
        // x + 1 <= 3
        assert_eq!((check(0), check(2), check(3)), (0, 0, 1), "{passed}");
    }
}

#[test]
fn a_recursion_over_lazy_arguments_captures_a_bounded_scope() {
    fn arguments(scope: &CapturedScope) -> usize {
        let inner = scope.frames.iter().flatten().map(|b| match b {
            CapturedBinding::Argument(_, scope) | CapturedBinding::Operator(_, scope) => {
                1 + arguments(scope)
            }
            CapturedBinding::Value(_) | CapturedBinding::Deferred(_) => 0,
        });
        inner.sum()
    }
    // each of the sixty calls passes on both arguments of the one before
    let snap = frozen(
        r"Init == x = 0
Next == x < 3 /\ x' = x + 1
RECURSIVE Turn(_, _, _)
Turn(n, a, b) == IF n = 0 THEN [](a + b >= 0) ELSE Turn(n - 1, b, a)
L == Turn(60, x, x + 1)",
        "PROPERTY L",
    );
    let input = snap.compiler_input(VERDICT).unwrap();
    let atoms = &input.temporal.as_ref().unwrap().state;
    assert_eq!(
        atoms
            .iter()
            .map(|a| arguments(&a.scope))
            .collect::<Vec<_>>(),
        [CAPTURED_ARGUMENTS]
    );
    assert!(matches!(
        analyze(&input, CompileOptions::default()),
        Err(DeclineReason::UnsupportedFeature { .. })
    ));
}

#[test]
fn verify_startup_rejects_probe_program_for_verdict_input() {
    let snap = frozen(
        r"CONSTANTS a, b
Init == x = 0
Next == x < 1 /\ x' = x + 1
Key == x
Sym == Permutations({a, b})
Live == <>(x = 1)",
        "CONSTANTS a = a b = b\nVIEW Key\nSYMMETRY Sym\nPROPERTY Live",
    );
    let probe_input = snap
        .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
        .unwrap();
    let verdict_input = snap.compiler_input(VERDICT).unwrap();
    let probe_core = core(&probe_input);
    assert_eq!(
        probe_core.program().verify_startup(&verdict_input),
        Err(CoreVerifyError::CheckPlan(
            verdict_input.checks.invariants.len()
        ))
    );
}
