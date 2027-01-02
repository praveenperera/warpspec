//! The cfg's entries as startup steps: what each field takes, the order TLC processes them in,
//! and the expression and cfg entry each step keeps

use warpspec_sema::Level;
use warpspec_sema::binding::{InitialBindings, LoadedModules, SpecProcessor};
use warpspec_sema::cfg::from_config;
use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::{Expr, OpId};
use warpspec_sema::plan::{
    BehaviorRequest, BehaviorSelection, CfgOp, CheckPlan, ConfigFault, ConfigField, ConfigSteps,
    DefinitionSite, Destination, RootTarget, StartupError, StartupPlan, StartupStep,
    UnpairedInvariant,
};
use warpspec_syntax::cfg::{Config, Name, parse};
use warpspec_syntax::{Library, Snapshot};

const OPERATORS: usize = 4;

fn op(i: usize) -> OpId {
    OpId::from_index(i)
}

fn definition(i: usize) -> Result<RootTarget, StartupError> {
    Ok(RootTarget::Definition {
        op: op(i),
        level: Level::State,
    })
}

/// The bindings of a spec with nothing for the cfg to replace
fn bindings() -> InitialBindings {
    let root = std::path::Path::new("R.tla");
    let text = b"---- MODULE R ----\nVARIABLE x\n====\n";
    let snapshot = Snapshot::recorded(root, [(root, text.as_slice())]);
    let library = Library::default();
    let checked = snapshot.check(&library);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let loaded = snapshot.tlc_loaded_modules(&library, false).unwrap();
    let modules = LoadedModules::of(&checked.spec().unwrap(), &loaded).unwrap();
    let cfg = from_config(Config::default()).unwrap();
    SpecProcessor::plan(modules, &cfg.base, &cfg.scoped_values).unwrap()
}

fn sealed(steps: ConfigSteps, walked: usize) -> StartupPlan {
    let mut walk = steps.ordered(OPERATORS, std::iter::empty::<&CfgOp>());
    for at in 0..walked {
        let site = DefinitionSite {
            at,
            op: op(0),
            slot: DefinitionSlot::of(1, 1),
            destination: Destination::Declaration,
        };
        walk.define(site, true);
    }
    walk.finish(bindings())
}

fn check_plan(startup: StartupPlan, invariants: Vec<(String, Expr)>) -> CheckPlan {
    CheckPlan {
        init: None,
        next: None,
        invariants,
        view: None,
        symmetry: None,
        fairness: Vec::new(),
        assumes: Vec::new(),
        startup,
        alias: None,
        postconditions: Vec::new(),
    }
}

/// Selects each INVARIANT of `cfg`, where `found` says what its name stands for, and gives the
/// expressions of those that name a definition
fn invariants(
    cfg: &Config,
    steps: &mut ConfigSteps,
    found: impl Fn(&Name) -> Result<RootTarget, StartupError>,
) -> Vec<(String, Expr)> {
    let mut expressions = Vec::new();
    for name in &cfg.invariants {
        if let Some(selected) = steps.select(ConfigField::Invariant, name, found(name)) {
            expressions.push((name.name.clone(), Expr::bool(true)));
            steps.schedule(selected, StartupStep::Invariant);
        }
    }
    expressions
}

/// An invariant keeps its own expression and cfg entry whatever comes between it and the
/// others: definitions TLC computes first, an entry the cfg makes TRUE and one it cannot take
#[test]
fn an_invariant_step_keeps_its_expression_among_steps_without_one() {
    let cfg = parse("R.cfg", "INVARIANTS A True Missing\n  B\nVIEW V\n").unwrap();
    for walked in [0, 3] {
        let mut steps = ConfigSteps::default();
        let view = cfg.view.as_ref().unwrap();
        let selected = steps
            .select(ConfigField::View, view, definition(3))
            .unwrap();
        steps.schedule(selected, StartupStep::View);
        let expressions = invariants(&cfg, &mut steps, |name| match name.as_str() {
            "A" => definition(1),
            "B" => definition(2),
            "True" => Ok(RootTarget::Value {
                is_true: true,
                shown: "TRUE".into(),
            }),
            _ => Ok(RootTarget::Undefined),
        });
        let ids: Vec<_> = expressions.iter().map(|(_, e)| e.id()).collect();
        let plan = check_plan(sealed(steps, walked), expressions);

        let scheduled: Vec<_> = plan.scheduled().unwrap().collect();
        assert!(
            (scheduled[..walked].iter())
                .all(|s| matches!(s.step, StartupStep::Define(..)) && s.source.is_none())
        );
        let [a, always, missing, b, behavior, v] = &scheduled[walked..] else {
            panic!("{scheduled:?}");
        };
        assert_eq!(a.invariant.map(|(n, e)| (n, e.id())), Some(("A", ids[0])));
        assert_eq!(b.invariant.map(|(n, e)| (n, e.id())), Some(("B", ids[1])));
        assert!(matches!(always.step, StartupStep::ConstantInvariant(n) if n == "True"));
        assert!(matches!(behavior.step, StartupStep::RequireBehavior { .. }));
        assert!(behavior.source.is_none());
        assert!(matches!(v.step, StartupStep::View(r) if r.op == op(3)));
        let StartupStep::Fail(StartupError::Config(error)) = missing.step else {
            panic!("{missing:?}");
        };
        assert_eq!(error.fault, ConfigFault::Undefined);
        assert_eq!(
            error.message,
            "The invariant Missing specified in the configuration file\nis not defined in the specification."
        );
        for (step, name) in [(a, 0), (always, 1), (missing, 2), (b, 3)] {
            let source = step.source.unwrap();
            assert_eq!(source.field, ConfigField::Invariant);
            assert_eq!(source.range, cfg.invariants[name].range);
            assert_eq!(step.invariant.is_some(), matches!(name, 0 | 3));
        }
        assert_eq!(v.source.unwrap().field, ConfigField::View);
    }
}

/// A plan whose expressions are not the ones its steps were scheduled for gives no pairing
#[test]
fn unpaired_invariants_are_reported_rather_than_read_by_position() {
    let cfg = parse("R.cfg", "INVARIANTS A B\n").unwrap();
    let plan = || {
        let mut steps = ConfigSteps::default();
        let expressions = invariants(&cfg, &mut steps, |_| definition(1));
        (sealed(steps, 0), expressions)
    };
    let (startup, mut short) = plan();
    short.pop();
    assert_eq!(
        check_plan(startup, short).scheduled().err(),
        Some(UnpairedInvariant::Count {
            scheduled: 2,
            expressions: 1
        })
    );
    let (startup, mut swapped) = plan();
    swapped.reverse();
    assert_eq!(
        check_plan(startup, swapped).scheduled().err(),
        Some(UnpairedInvariant::Name {
            scheduled: "A".into(),
            expression: "B".into()
        })
    );
}

/// TLC processes the fields in its own order, whatever the cfg's, and only then asks whether
/// the check needs the behavior the cfg left out
#[test]
fn an_absent_init_is_asked_for_between_the_properties_and_the_constraints() {
    let text = "CONSTRAINT C\nPROPERTY P\nNEXT N\nINVARIANT I\n";
    let cfg = parse("R.cfg", text).unwrap();
    let mut steps = ConfigSteps::default();
    let selected = steps
        .select(ConfigField::Constraint, &cfg.constraints[0], definition(0))
        .unwrap();
    steps.schedule(selected, |r| StartupStep::Constraint(r, Ok(0)));
    let selected = steps
        .select(ConfigField::Property, &cfg.properties[0], definition(1))
        .unwrap();
    steps.schedule(selected, |r| StartupStep::Property(r, 0..1));
    let BehaviorRequest::Predicates { init: None, next } = steps.request_behavior(&cfg) else {
        panic!("only NEXT is given");
    };
    let selected = steps
        .select(ConfigField::Next, next.unwrap(), definition(2))
        .unwrap();
    steps.schedule(selected, |r| {
        StartupStep::Behavior(BehaviorSelection::Next(r))
    });
    invariants(&cfg, &mut steps, |_| definition(3));
    let steps = sealed(steps, 0).steps;
    assert!(
        matches!(
            steps.as_slice(),
            [
                StartupStep::Invariant(_),
                StartupStep::Behavior(BehaviorSelection::Next(_)),
                StartupStep::Property(..),
                StartupStep::RequireBehavior {
                    skipped_steps: false
                },
                StartupStep::Constraint(..),
            ]
        ),
        "{steps:?}"
    );
}

#[test]
fn the_behavior_asked_for_follows_from_the_fields_given() {
    let request = |text: &str| {
        let cfg = parse("R.cfg", text).unwrap();
        let mut steps = ConfigSteps::default();
        let request = format!("{:?}", steps.request_behavior(&cfg));
        (request, steps.behavior)
    };
    let (absent, steps) = request("CHECK_DEADLOCK FALSE\n");
    assert_eq!(absent, "Absent");
    assert!(matches!(
        steps.as_slice(),
        [StartupStep::Behavior(BehaviorSelection::Absent)]
    ));
    for text in [
        "SPECIFICATION S\nINIT I\n",
        "NEXT N\nSPECIFICATION S\n",
        "INIT I\nNEXT N\nSPECIFICATION S\n",
    ] {
        let (conflicting, steps) = request(text);
        assert_eq!(conflicting, "Conflicting", "{text}");
        assert!(
            matches!(
                steps.as_slice(),
                [StartupStep::Fail(StartupError::Config(e))] if e.fault == ConfigFault::General
            ),
            "{text}"
        );
    }
    for text in ["SPECIFICATION S\n", "INIT I\n", "INIT I\nNEXT N\n"] {
        assert!(request(text).1.is_empty(), "{text}");
    }
}

/// What each field says of a name that is no definition without parameters
#[test]
fn each_field_has_its_own_answer_for_an_entry_it_cannot_take() {
    use ConfigField as F;
    let cfg = parse("R.cfg", "INVARIANT X\n").unwrap();
    let name = &cfg.invariants[0];
    let value = |is_true| RootTarget::Value {
        is_true,
        shown: if is_true { "TRUE" } else { "3" }.into(),
    };
    let error = |field, found| {
        let mut steps = ConfigSteps::default();
        assert!(steps.select(field, name, Ok(found)).is_none());
        let steps = sealed(steps, 0).steps.into_iter();
        let mut failures = steps.filter_map(|step| match step {
            StartupStep::Fail(StartupError::Config(e)) => Some((Some(e.fault), e.message)),
            StartupStep::Fail(StartupError::ConstantCheck(m) | StartupError::Unsupported(m)) => {
                Some((None, m))
            }
            StartupStep::RequireBehavior { .. } => None,
            other => panic!("{other:?}"),
        });
        let failure = failures.next();
        assert!(failures.next().is_none());
        failure
    };
    for (field, found, fault, message) in [
        (
            F::Init,
            RootTarget::Parameterized,
            Some(ConfigFault::TakesArguments),
            "TLC requires initial predicate not to take any argument, but one was given: X",
        ),
        (
            F::Property,
            RootTarget::Parameterized,
            Some(ConfigFault::TakesArguments),
            "TLC requires X not to take any argument.",
        ),
        (
            F::Specification,
            RootTarget::Undefined,
            Some(ConfigFault::Undefined),
            "The name X specified in the configuration file\nis not defined in the specification.",
        ),
        (
            F::Specification,
            value(true),
            Some(ConfigFault::HasValue),
            "The value of X is equal to TRUE",
        ),
        (
            F::Next,
            value(true),
            Some(ConfigFault::IsConstant),
            "The next state action X cannot be a constant.",
        ),
        (
            F::ActionConstraint,
            value(false),
            None,
            "The action constraint of X is equal to 3",
        ),
        (
            F::Symmetry,
            value(true),
            None,
            "the SYMMETRY X, which names a value rather than a definition",
        ),
        (
            F::View,
            RootTarget::Skipped,
            None,
            "the VIEW X named in the cfg, which a standard module the interpreter skips may define",
        ),
    ] {
        assert_eq!(
            error(field, found),
            Some((fault, message.to_owned())),
            "{field:?}"
        );
    }
    assert_eq!(error(F::Constraint, value(true)), None);
}
