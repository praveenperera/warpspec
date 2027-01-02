//! TLC 40a7882, one worker. Set WARPSPEC_TEST_BIN to a built CLI to check its process
//! exit codes in addition to the interpreter's verdicts, counts and counterexamples

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use serde_json::{Value, json};
use warpspec_interp::{
    CompileRequest, InitTotals, Limits, Options, PrintLog, PrintPhase, ProbePlatform, PropertyKind,
    Report, RunConfig, StartupOutcome, Stop, TableauError, Verdict, check, startup,
};
use warpspec_sema::startup::{ActionCheck, CheckKind, TemporalTest};
use warpspec_value::{ArithmeticFault, FaultClass, TlcError};

struct Model(PathBuf);

impl Model {
    fn new(formula: &str) -> Self {
        Self::configured(formula, "x = 0", "x' = 1", "INIT Init\nNEXT Next")
    }

    fn configured(formula: &str, init: &str, next: &str, config: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "warpspec-schedule-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        let model = Self(dir.join("T.tla"));
        fs::write(
            &model.0,
            format!(
                r"---- MODULE T ----
EXTENDS Integers, TLC, FiniteSets
VARIABLE x
Init == {init}
Next == {next}
A == x' = 1
Off == FALSE /\ A
Stay == x' = x
Bad == 1 \div x
Pair == <<x, x+1>>
Rec == [v |-> x]
P == x = 0
Prop == {formula}
V == x
Collapsed == IF x < 2 THEN 0 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Reached == <>(x = 2)
Step == <><<x' = x + 1>>_x
Folded == IF FALSE THEN <>FALSE ELSE FALSE
Sure == IF TRUE THEN TRUE ELSE <>FALSE
FalseSpec == Init /\ [][Next]_x /\ Folded
StepSpec == Init /\ [][Next]_x /\ Step
BadLater == <>(x = 2 /\ 1 \div (x - 1) = 1)
====
"
            ),
        )
        .unwrap();
        fs::write(
            model.0.with_extension("cfg"),
            format!("{config}\nPROPERTY Prop\n"),
        )
        .unwrap();
        model
    }

    fn run(&self, exit: i32) -> Result<Report, Stop> {
        self.with_workers(exit, 1)
    }

    fn with_workers(&self, exit: i32, workers: u32) -> Result<Report, Stop> {
        let cfg = self.0.with_extension("cfg");
        // the CLI owns exit codes and depends on this library, so Cargo cannot link it here
        if let Some(bin) = std::env::var_os("WARPSPEC_TEST_BIN") {
            let output = Command::new(bin)
                .arg("check")
                .arg(&self.0)
                .arg(&cfg)
                .args([
                    "--cpu",
                    "--cpu-backend",
                    "interp",
                    "--threads",
                    &workers.to_string(),
                    "--json",
                ])
                .output()
                .unwrap();
            let report: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(output.status.code(), Some(exit), "{report}");
            assert_eq!(report["exit_code"], exit);
        }
        check(
            &self.0,
            &cfg,
            &Options {
                workers,
                ..Options::default()
            },
            Limits::default(),
        )
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(self.0.parent().unwrap());
    }
}

fn xs(rows: &Value) -> Vec<Value> {
    rows.as_array()
        .unwrap()
        .iter()
        .map(|r| r["vars"]["x"].clone())
        .collect()
}

/// What `at` printed, one list of values a print
fn phase(prints: &PrintLog, at: PrintPhase) -> Vec<Vec<String>> {
    prints.in_phase(at).iter().map(|p| p.to_vec()).collect()
}

/// What the search printed, its initial states included
fn searched(prints: &PrintLog) -> Vec<Vec<String>> {
    let [mut initial, search] =
        [PrintPhase::Initial, PrintPhase::Search].map(|at| phase(prints, at));
    initial.extend(search);
    initial
}

fn run(formula: &str, exit: i32, counts: (u64, u64), trace: &[i64]) -> Verdict {
    let r = Model::new(formula)
        .run(exit)
        .unwrap_or_else(|e| panic!("{formula}: {e:?}"));
    assert_eq!((r.stats.generated, r.stats.distinct), counts, "{formula}");
    let actual = r.trace.as_ref().map(|t| xs(&t.json["trace"]));
    assert_eq!(
        actual,
        (!trace.is_empty()).then(|| trace.iter().map(|v| json!(v)).collect()),
        "{formula}"
    );
    r.verdict
}

fn passes(formula: &str) {
    assert_eq!(run(formula, 0, (3, 2), &[]), Verdict::Passed, "{formula}");
}

fn stutters(formula: &str, at: i64) {
    let verdict = run(formula, 13, (3, 2), &[]);
    let Verdict::LivenessViolated { properties, lasso } = verdict else {
        panic!("{formula}: {verdict:?}");
    };
    assert_eq!(properties, "Prop");
    let stem = if at == 0 { vec![] } else { vec![json!(0)] };
    assert_eq!(xs(&lasso.json["stem"]), stem, "{formula}");
    assert_eq!(xs(&lasso.json["cycle"]), [json!(at)], "{formula}");
    assert_eq!(lasso.json["back_to"]["state"], stem.len() + 1);
    assert_eq!(lasso.json["back_to"]["action"], "Stuttering");
}

fn graph_error(formula: &str, atom: &str, raised: FaultClass) {
    let exit = if raised == FaultClass::Assert {
        14
    } else {
        255
    };
    let verdict = run(formula, exit, (2, 2), &[0]);
    let Verdict::LivenessError {
        atom: at, error, ..
    } = &verdict
    else {
        panic!("{formula}: {verdict:?}");
    };
    assert_eq!(
        (at.as_str(), error.class()),
        (format!("Prop: {atom}").as_str(), raised),
        "{formula}"
    );
}

const MIXED: &str =
    r"TRUE /\ P /\ (\A i \in {0,1} : [](x >= i - 1)) /\ [][A]_x /\ []WF_x(Off) /\ (L :: []P)";

#[test]
fn startup_freezes_each_occurrence_before_folding() {
    let model = Model::new(MIXED);
    let report = startup(
        &model.0,
        &model.0.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search")
            };
            let snapshot = ready.snapshot().unwrap();
            let input = snapshot
                .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
                .unwrap();
            let kinds: Vec<_> = input.checks.all().map(|(kind, _)| kind).collect();
            assert_eq!(
                kinds,
                [
                    CheckKind::Invariant,
                    CheckKind::Invariant,
                    CheckKind::Init,
                    CheckKind::Action,
                    CheckKind::Temporal,
                    CheckKind::Temporal
                ]
            );
            let graph = input.temporal.as_ref().unwrap();
            assert_eq!(graph.schedule.solutions.len(), 2);
            assert_eq!(
                graph.schedule.solutions[0].action_checks,
                [ActionCheck::Wf {
                    enabled: 0,
                    step: 0
                }]
            );
            assert_eq!(graph.schedule.tableau_atoms, [1]);
            assert_eq!(graph.schedule.source_atoms, [0]);
            assert!(matches!(
                graph.step[0].test,
                TemporalTest::Angle {
                    enabled: Some(0),
                    ..
                }
            ));
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        },
    )
    .unwrap();
    assert_eq!(
        report.report.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property: "Prop".into()
        }
    );
}

#[test]
fn startup_initial_invariant_and_step_failures_stay_distinct() {
    assert!(matches!(
        Model::new("FALSE").run(151),
        Err(Stop::ConstantCheck { .. })
    ));
    assert!(matches!(Model::new("A").run(151), Err(Stop::Config(_))));
    for (f, kind, counts, trace) in [
        ("x = 1", PropertyKind::Initial, (1, 1), &[0][..]),
        ("[][Stay]_x", PropertyKind::Action, (2, 2), &[0, 1][..]),
    ] {
        assert_eq!(
            run(f, 13, counts, trace),
            Verdict::PropertyViolated {
                kind,
                property: "Prop".into()
            }
        );
    }
    for (f, name) in [
        ("[]P", "P"),
        (r"[](TRUE /\ P)", "Prop"),
        ("[](ENABLED <<A>>_x)", "Prop"),
        (r"P /\ []P /\ [][Stay]_x /\ <>P", "P"),
        (r"WF_Bad(Off) /\ []P", "P"),
    ] {
        assert_eq!(
            run(f, 12, (2, 2), &[0, 1]),
            Verdict::Violated {
                invariant: name.into()
            }
        );
    }
    assert_eq!(
        run(r"\A i \in {0,1} : [](x = i)", 12, (1, 1), &[0]),
        Verdict::Violated {
            invariant: "line 13, col 26 to line 13, col 34 of module T".into()
        }
    );
}

/// TLC decides such a PROPERTY as it expands the first state (exit 12), before the liveness
/// check of the whole graph and before `Next` fails on the state after it
#[test]
fn a_property_that_folds_to_false_is_violated_as_the_first_state_is_expanded() {
    let formulas = [
        "IF FALSE THEN <>FALSE ELSE FALSE",
        "IF FALSE THEN [](x < 1) ELSE FALSE",
        "IF FALSE THEN <>(x = 1) ELSE 1 = 2",
        "IF TRUE THEN FALSE ELSE <>(x = 1)",
        r"L :: ([](x >= 0) /\ FALSE)",
        r"L :: (1 = 2 /\ [](x < 9))",
        // these keep a state predicate or a box in the tableau
        "IF FALSE THEN <>FALSE ELSE x = 1",
        "IF x = 1 THEN <>(x = 1) ELSE FALSE",
        "L :: ([]([]FALSE))",
        r"\E i \in {} : <>(x = i)",
        r"~(TRUE \/ <>(x = 1))",
    ];
    // generated, distinct and queued states as TLC counts them where it stops
    let nexts = [
        (r"x < 2 /\ x' = x + 1", (2, 2, 1)),
        (r"x < 2 /\ x' = <<1>>[x + 1]", (2, 2, 1)),
        ("UNCHANGED x", (2, 1, 0)),
    ];
    for formula in formulas {
        for (next, counts) in nexts {
            for workers in [1, 4] {
                let at = format!("{formula} with Next == {next} on {workers}");
                let r = Model::configured(
                    formula,
                    "x = 0",
                    next,
                    "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
                )
                .with_workers(12, workers)
                .unwrap_or_else(|e| panic!("{at}: {e:?}"));
                assert_eq!(
                    r.verdict,
                    Verdict::PropertyViolated {
                        kind: PropertyKind::SafetyTemporal,
                        property: "Prop".into()
                    },
                    "{at}"
                );
                assert_eq!(
                    (r.stats.generated, r.stats.distinct, r.stats.queue),
                    counts,
                    "{at}"
                );
                assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)], "{at}");
            }
        }
    }
}

/// A `<>[]` or `[]<>` part, the SPECIFICATION's or its fairness included, needs a cycle, so
/// TLC finds the violation only in the finished graph (exit 13), or reports what fails in
/// `Next` before it (exit 75)
#[test]
fn a_false_property_beside_a_cyclic_part_waits_for_the_whole_graph() {
    let cases = [
        ("<>[]FALSE", "INIT Init\nNEXT Next"),
        ("[]<>FALSE", "INIT Init\nNEXT Next"),
        (r"[](x = 0) \/ <>[]FALSE", "INIT Init\nNEXT Next"),
        (r"[](x = 0) \/ []<>FALSE", "INIT Init\nNEXT Next"),
        ("<>FALSE", "INIT Init\nNEXT Next"),
        // `Spec` assumes WF_x(Next)
        ("IF FALSE THEN <>FALSE ELSE FALSE", "SPECIFICATION Spec"),
    ];
    for (formula, config) in cases {
        let config = format!("{config}\nCHECK_DEADLOCK FALSE");
        let r = Model::configured(formula, "x = 0", r"x < 2 /\ x' = x + 1", &config)
            .run(13)
            .unwrap_or_else(|e| panic!("{formula}: {e:?}"));
        assert!(
            matches!(&r.verdict, Verdict::LivenessViolated { properties, .. } if properties == "Prop"),
            "{formula}: {:?}",
            r.verdict
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (3, 3), "{formula}");
    }

    let r = Model::configured(
        "<>FALSE",
        "x = 0",
        r"x < 2 /\ x' = <<1>>[x + 1]",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
    )
    .run(75)
    .unwrap();
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 2));
}

/// TLC negates all the PROPERTYs at once, so one that folds to FALSE decides the check on the
/// first state whichever comes first in the cfg, and the others' atoms are never evaluated
#[test]
fn a_property_that_folds_to_false_decides_the_check_for_the_others() {
    for config in ["PROPERTY Reached", "PROPERTY BadLater"] {
        let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}");
        let r = Model::configured(
            "IF FALSE THEN <>FALSE ELSE FALSE",
            "x = 0",
            r"x < 2 /\ x' = x + 1",
            &config,
        )
        .run(12)
        .unwrap_or_else(|e| panic!("{config}: {e:?}"));
        assert_eq!(
            r.verdict,
            Verdict::PropertyViolated {
                kind: PropertyKind::SafetyTemporal,
                property: "Prop".into()
            },
            "{config}"
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (2, 2, 1),
            "{config}"
        );
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)], "{config}");
    }
}

/// TLC looks for an action it takes nowhere only in what is left once its whole liveness
/// formula is folded, so a PROPERTY that folds to FALSE hides one in another PROPERTY
/// whichever comes first in the cfg, and the check goes on
#[test]
fn an_action_form_beside_a_property_that_folds_to_false_is_no_error() {
    let step = "<><<x' = x + 1>>_x";
    let folded = "IF FALSE THEN <>FALSE ELSE FALSE";
    let cases = [
        // the cfg lists its PROPERTYs before Prop
        (folded, "PROPERTY Step", "Prop"),
        (step, "PROPERTY Folded", "Folded"),
        (folded, "PROPERTY Step Sure", "Prop"),
        (step, "PROPERTY Reached Folded", "Folded"),
        (
            r"<><<x' = x + 1>>_x /\ (IF FALSE THEN <>FALSE ELSE FALSE)",
            "",
            "Prop",
        ),
    ];
    // generated, distinct and queued states as TLC counts them where it stops
    let nexts = [
        ("x' = x + 1", (2, 2, 1)),
        (r"x < 2 /\ x' = <<1>>[x + 1]", (2, 2, 1)),
        ("UNCHANGED x", (2, 1, 0)),
    ];
    for (formula, properties, violated) in cases {
        let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{properties}");
        for (next, counts) in nexts {
            let at = format!("{formula} with {properties} and Next == {next}");
            let r = Model::configured(formula, "x = 0", next, &config)
                .run(12)
                .unwrap_or_else(|e| panic!("{at}: {e:?}"));
            assert_eq!(
                r.verdict,
                Verdict::PropertyViolated {
                    kind: PropertyKind::SafetyTemporal,
                    property: violated.into()
                },
                "{at}"
            );
            assert_eq!(
                (r.stats.generated, r.stats.distinct, r.stats.queue),
                counts,
                "{at}"
            );
            assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)], "{at}");
        }
    }

    // `Spec` assumes WF_x(Next), which needs a cycle
    let r = Model::configured(
        folded,
        "x = 0",
        r"x < 2 /\ x' = x + 1",
        "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Step",
    )
    .run(13)
    .unwrap();
    assert!(
        matches!(&r.verdict, Verdict::LivenessViolated { properties, .. } if properties == "Prop"),
        "{:?}",
        r.verdict
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (3, 3));
}

/// An action TLC takes nowhere stays an error (exit 255, before any state) where folding keeps
/// it: a PROPERTY that folds to TRUE drops only itself, and one that folds to FALSE leaves the
/// SPECIFICATION's conjuncts
#[test]
fn an_action_form_that_folding_keeps_is_an_error() {
    let step = "<><<x' = x + 1>>_x";
    let folded = "IF FALSE THEN <>FALSE ELSE FALSE";
    let sure = "IF TRUE THEN TRUE ELSE <>FALSE";
    let init_next = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
    let step_spec = "SPECIFICATION StepSpec\nCHECK_DEADLOCK FALSE";
    let cases = [
        (step, format!("{init_next}\n"), "Prop"),
        (step, format!("{init_next}\nPROPERTY Sure"), "Prop"),
        (step, format!("{init_next}\nPROPERTY Reached"), "Prop"),
        (sure, format!("{init_next}\nPROPERTY Step"), "Step"),
        (folded, step_spec.to_string(), "SPECIFICATION"),
        ("<>(x = 2)", step_spec.to_string(), "SPECIFICATION"),
    ];
    for (formula, config, property) in cases {
        let at = format!("{formula} with {config}");
        let r = Model::configured(formula, "x = 0", r"x < 2 /\ x' = x + 1", &config)
            .run(255)
            .unwrap_or_else(|e| panic!("{at}: {e:?}"));
        assert_eq!(
            r.verdict,
            Verdict::TemporalError {
                property: property.into(),
                failure: TableauError::ActionForm
            },
            "{at}"
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (0, 0), "{at}");
        assert!(r.trace.is_none(), "{at}");
    }

    // a SPECIFICATION conjunct that folds to FALSE, or only PROPERTYs that fold to TRUE, leave
    // nothing to check, which TLC calls a tautology (exit 77) and not a wrong form
    for (formula, spec) in [
        (step, "FalseSpec"),
        (folded, "FalseSpec"),
        (sure, "StepSpec"),
    ] {
        let config = format!("SPECIFICATION {spec}\nCHECK_DEADLOCK FALSE");
        let r = Model::configured(formula, "x = 0", r"x < 2 /\ x' = x + 1", &config).run(77);
        assert_eq!(r.unwrap_err(), Stop::Tautology, "{formula} with {spec}");
    }
}

#[test]
fn labels_nested_boxes_and_quantifiers_keep_the_graph_phase() {
    for f in ["[][]P", "L :: []P", r"\E i \in {0,1} : [](x = i)", MIXED] {
        assert_eq!(
            run(f, 12, (3, 2), &[0, 1]),
            Verdict::PropertyViolated {
                kind: PropertyKind::SafetyTemporal,
                property: "Prop".into()
            }
        );
    }
    for f in ["<>[]P", "[]<>P", "<>ENABLED <<Off>>_Bad"] {
        stutters(f, 1);
    }
    passes("<>TRUE");
    passes(r"<>(TRUE \/ Bad = 1)");
}

#[test]
fn wrapping_fairness_checks_the_expanded_and_simplified_action_form() {
    for f in [
        "<>WF_x(A)",
        "<>WF_x(Off)",
        "[]SF_x(A)",
        "[]SF_x(Off)",
        r"[](WF_x(A) /\ P)",
        r"P /\ []P /\ [][Stay]_x /\ []SF_x(A)",
    ] {
        assert_eq!(
            run(f, 255, (0, 0), &[]),
            Verdict::TemporalError {
                property: "Prop".into(),
                failure: TableauError::ActionForm
            }
        );
    }
    for f in [
        "WF_x(A)",
        "SF_x(A)",
        "[]WF_x(A)",
        r"[](WF_x(A) /\ TRUE)",
        "WF_Pair(A)",
        "SF_Rec(A)",
    ] {
        stutters(f, 0);
    }
    for f in [
        "WF_x(Off)",
        "SF_x(Off)",
        "[]WF_x(Off)",
        "WF_Pair(Stay)",
        "SF_Rec(Stay)",
    ] {
        passes(f);
    }
    stutters("L :: []WF_x(x'=2)", 1);
}

#[test]
fn weak_fairness_checks_the_witness_before_the_subscript() {
    for f in [
        "WF_Bad(Off)",
        "[]WF_Bad(Off)",
        "WF_(<<10,20>>[x+3])(FALSE)",
        r"WF_(1 \div (1-x))(Off)",
        r"(TRUE \/ WF_Bad(A)) /\ []WF_Bad(Off)",
        r"\A i \in {0,1} : []WF_Bad(x > i + 2)",
        "~ENABLED <<Off>>_Bad",
        r#"WF_(IF Assert(FALSE, "v") THEN x ELSE x)(Off)"#,
    ] {
        passes(f);
    }
    assert!(matches!(
        run("ENABLED <<A>>_Bad", 75, (1, 1), &[]),
        Verdict::InitPropertyError {
            totals: InitTotals::SoFar,
            ..
        }
    ));
    for f in [
        "WF_Bad(A)",
        "WF_Bad(Stay)",
        r"WF_(1 \div (1-x))(A)",
        r#"WF_Bad(A) /\ WF_x(Assert(FALSE, "later"))"#,
    ] {
        graph_error(f, "WF: ENABLED <<A>>_v", FaultClass::Module);
    }
    graph_error(
        "WF_(<<10,20>>[x+3])(TRUE)",
        "WF: ENABLED <<A>>_v",
        FaultClass::Core,
    );
    for f in [
        r#"WF_Bad(Assert(FALSE, "act"))"#,
        r#"WF_x(Assert(FALSE, "first")) /\ WF_Bad(A)"#,
        r#"WF_(IF Assert(FALSE, "v") THEN x ELSE x)(A)"#,
    ] {
        graph_error(f, "WF: ENABLED <<A>>_v", FaultClass::Assert);
    }
}

#[test]
fn strong_fairness_and_angle_steps_compare_subscripts_independently() {
    for f in [
        "SF_Bad(Off)",
        "SF_Bad(A)",
        r"SF_(1 \div (1-x))(Off)",
        r#"SF_Bad(Assert(FALSE, "act"))"#,
        r#"SF_Bad(Off) /\ WF_x(Assert(FALSE, "later"))"#,
    ] {
        graph_error(f, "SF: <<A>>_v", FaultClass::Module);
    }
    graph_error(
        r#"SF_(IF Assert(FALSE, "v") THEN x ELSE x)(Off)"#,
        "SF: <<A>>_v",
        FaultClass::Assert,
    );
    graph_error("[]<><<Off>>_Bad", "<<A>>_v", FaultClass::Module);
    graph_error("<>[][A]_Bad", "[A]_v", FaultClass::Module);
    passes("<>[][TRUE]_Bad");
    passes("[][TRUE]_Bad");
    stutters(r"[]<><<x' = x /\ Bad = 0>>_x", 1);
}

#[test]
fn tableau_checks_constant_operands_before_folding_boolean_expressions() {
    for f in [
        r"<>(1 \div 0 = 0)",
        r"<>(TRUE \/ 1 \div 0 = 0)",
        r"<>(FALSE /\ 1 \div 0 = 0)",
        r"<>(FALSE => 1 \div 0 = 0)",
        r"<>~(TRUE \/ 1 \div 0 = 0)",
        r"<>(x = 0 \/ 1 \div 0 = 0)",
        r"<>((x = 0) \/ (L :: (x = 1 \/ (1 \div 0 = 0))))",
        r"<>(IF x = 0 THEN TRUE ELSE 1 \div 0 = 0)",
    ] {
        assert_eq!(
            run(f, 255, (0, 0), &[]),
            Verdict::TemporalError {
                property: "Prop".into(),
                failure: TableauError::DivisionByZero
            },
            "{f}"
        );
    }
    assert!(matches!(
        run(r#"<>(TRUE \/ Assert(FALSE,"bad"))"#, 255, (0, 0), &[]),
        Verdict::TemporalError {
            failure: TableauError::Eval(_),
            ..
        }
    ));
    passes(r"<>(IF TRUE THEN TRUE ELSE 1 \div 0 = 0)");
    passes(r"<>(\A i \in {1} : TRUE \/ 1 \div 0 = 0)");
    passes(r"WF_(1 \div 0)(FALSE)");
    graph_error(
        r"<>(LET F(a) == a \/ 1 \div 0 = 0 IN F(x = 0))",
        "state predicate 0",
        FaultClass::Module,
    );
}

#[test]
fn particle_order_controls_which_errors_init_and_expansion_reach() {
    passes(r"<>(x = 0) \/ <>(Bad = 1)");
    for f in ["<>(Bad = 1)", r"<>(Bad = 1) \/ <>(x = 0)"] {
        assert!(matches!(
            run(f, 255, (1, 1), &[]),
            Verdict::InitTemporalError {
                totals: InitTotals::SoFar,
                reported: None,
                ..
            }
        ));
    }
    graph_error(
        r"(x = 0) \/ <>(Bad = 1)",
        "state predicate 1",
        FaultClass::Module,
    );
    graph_error(
        r"(x = 0) \/ <>(ENABLED <<A>>_Bad)",
        "ENABLED <<A>>_v",
        FaultClass::Module,
    );
    graph_error(
        r"<>(1 \div (1-x) = 1)",
        "state predicate 0",
        FaultClass::Module,
    );
}

const BFS: &str = "INIT Init\nNEXT Next";
const VIEW: &str = "INIT Init\nNEXT Next\nVIEW V";

#[test]
fn four_workers_follow_the_temporal_schedule_on_wide_levels() {
    let cycle = |formula, cfg| Model::configured(formula, r"x \in 0..31", "x' = (x + 1) % 32", cfg);
    let prop = "[]((x = 1) => <>(x = 0))";
    let fair = cycle(prop, "SPECIFICATION Spec")
        .with_workers(0, 4)
        .unwrap();
    assert_eq!(fair.verdict, Verdict::Passed);
    assert_eq!((fair.stats.generated, fair.stats.distinct), (64, 32));
    assert!(fair.trace.is_none());

    // without fairness TLC can stutter forever before returning to zero
    let unfair = cycle(prop, BFS).with_workers(13, 4).unwrap();
    assert_eq!((unfair.stats.generated, unfair.stats.distinct), (64, 32));
    let Verdict::LivenessViolated { lasso, .. } = unfair.verdict else {
        panic!("expected an infinite stutter");
    };
    assert_eq!(
        xs(&lasso.json["stem"]),
        (1..31).map(Value::from).collect::<Vec<_>>()
    );
    assert_eq!(xs(&lasso.json["cycle"]), [json!(31)]);
    assert_eq!(lasso.json["back_to"]["action"], "Stuttering");

    for (formula, exit, raised) in [
        (r"(x = 0) \/ <>(Bad = 1)", 255, FaultClass::Module),
        (r#"WF_x(Assert(FALSE,"bad"))"#, 14, FaultClass::Assert),
    ] {
        let r = cycle(formula, BFS).with_workers(exit, 4).unwrap();
        assert!(
            matches!(r.verdict, Verdict::LivenessError { error, .. } if error.class() == raised)
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (33, 32, 31)
        );
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
    }
}

#[test]
fn view_and_safety_particles_short_circuit_on_initial_and_reached_states() {
    let r = Model::configured(r"<>(x = 0) \/ <>(Bad = 1)", "x = 0", "x' = 1", VIEW)
        .run(0)
        .unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (3, 2));
    assert!(r.trace.is_none());
    passes(r"[][](x >= 0) /\ (<>(x = 0) \/ <>(Bad = 1))");
    let printed = Model::configured(
        r"[][](x >= 0) /\ (<>(x = 0) \/ <>(Bad = 1))",
        "x = 0",
        r"PrintT(x) /\ x' = 1",
        BFS,
    )
    .run(0)
    .unwrap();
    assert_eq!(printed.verdict, Verdict::Passed);
    assert_eq!((printed.stats.generated, printed.stats.distinct), (3, 2));
    assert_eq!(printed.prints.values(), [vec!["0"], vec!["1"]]);
    graph_error(
        r"[][](x >= 0) /\ ((x = 0) \/ <>(Bad = 1))",
        "state predicate 2",
        FaultClass::Module,
    );
    // TLC runs the solution after the safety hit, whose `Bad` raises: it reports the `\div`
    // error before the violation, whose exit, counts and trace it keeps
    let both = Model::configured(r"~<>(x = 0) /\ []<>(Bad = 0)", "x = 0", "x' = x", BFS)
        .run(12)
        .unwrap();
    assert_eq!(
        both.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property: "Prop".into()
        }
    );
    assert_eq!((both.stats.generated, both.stats.distinct), (2, 1));
    assert_eq!(xs(&both.trace.unwrap().json["trace"]), [json!(0)]);
    // with nothing after it to evaluate, the violation stands: TLC exits 12 on the trace x = 0
    let first = Model::configured(r"~<>(x = 0) /\ []<>(x = 1)", "x = 0", "x' = x", BFS)
        .run(12)
        .unwrap();
    assert!(matches!(
        first.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            ..
        }
    ));
    assert_eq!((first.stats.generated, first.stats.distinct), (2, 1));
    assert_eq!(xs(&first.trace.unwrap().json["trace"]), [json!(0)]);
}

#[test]
fn fault_recovery_keeps_a_previously_seen_successor_under_a_view() {
    let r = Model::configured(
        r"(x >= 0) \/ <>(1 \div (x-1) = 1)",
        r"x \in 0..1",
        "x' = 1",
        VIEW,
    )
    .run(255)
    .unwrap();
    assert_eq!(
        r.verdict,
        Verdict::LivenessError {
            atom: "Prop: state predicate 1".into(),
            error: TlcError::Arithmetic(
                ArithmeticFault::DivisionByZero,
                r"The second argument of \div is 0.".into()
            ),
            stacked: true
        }
    );
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (3, 2, 1)
    );
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
}

#[test]
fn fault_recovery_uses_the_generated_level_even_for_a_self_loop() {
    passes(r#"<>(x = 0 /\ (TLCGet("level") = 1 \/ Bad = 1))"#);
    for (target, distinct) in [(0, 1), (1, 2)] {
        let prop = format!(r#"<>(x = {target} /\ Assert(TLCGet("level") # 2, "level"))"#);
        let r = Model::configured(&prop, "x = 0", &format!("x' = {target}"), BFS)
            .run(14)
            .unwrap();
        assert_eq!(
            r.verdict,
            Verdict::LivenessError {
                atom: "Prop: state predicate 0".into(),
                error: TlcError::Assert(
                    "The first argument of Assert evaluated to FALSE; the second argument \
                          was:\n\"level\""
                        .into()
                ),
                stacked: true
            }
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (2, distinct));
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
    }
}

#[test]
fn a_failing_write_cannot_be_replayed_in_isolation() {
    let prop = r#"<>[][IF x' # x THEN (TLCSet(0,1) /\ Assert(FALSE,"stop")) ELSE (TLCGet(0) = 0 \/ Bad = 1)]_x"#;
    assert!(matches!(
        Model::configured(prop, r"x = 0 /\ TLCSet(0,0)", "x' = 1", BFS).run(1),
        Err(Stop::Unsupported(_))
    ));
}

#[test]
fn init_replay_runs_each_temporal_effect_once_per_distinct_state() {
    for (init, count) in [("x = 0", 1), (r"x \in 0..1", 2)] {
        let r = Model::configured(
            r"<>(PrintT(x) /\ TLCSet(1,x) /\ (Bad = 1))",
            init,
            "x' = 1",
            BFS,
        )
        .run(255)
        .unwrap();
        assert!(matches!(r.verdict, Verdict::InitTemporalError { .. }));
        assert_eq!((r.stats.generated, r.stats.distinct), (count, count));
        assert_eq!(
            r.prints.values(),
            (0..count).map(|x| vec![x.to_string()]).collect::<Vec<_>>()
        );
        assert_eq!(r.regs.get(&1), Some(&(count - 1).to_string()));
        assert!(r.trace.is_none());
    }
}

#[test]
fn init_runtime_error_reports_the_state_that_failed() {
    for (prop, init, x) in [
        (r"(<<x>>[2] = 1) \/ <>TRUE", "x = 0", 0),
        (
            r"<>(PrintT(x) /\ TLCSet(1,x) /\ (<<x>>[x+1] = 1))",
            r"x \in 0..1",
            1,
        ),
    ] {
        let r = Model::configured(prop, init, "x' = 1", BFS)
            .run(255)
            .unwrap();
        assert!(matches!(r.verdict, Verdict::InitTemporalError { .. }));
        assert_eq!((r.stats.generated, r.stats.distinct), (x + 1, x + 1));
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(x)]);
    }
}

#[test]
fn register_writes_cannot_turn_a_probe_fault_into_a_verdict() {
    let init = r"x = 0 /\ TLCSet(1,0)";
    for (next, prop) in [
        // TLC with fp 3 passes (3 generated, 2 distinct), fp 0 divides by zero (2/2)
        (
            "x' = 1",
            r"<>[][IF x' = x THEN TLCSet(1,1) ELSE (TLCGet(1) = 1 \/ 1 \div 0 = 0)]_x",
        ),
        (
            "x' = 1",
            r"<>[][IF x' # x THEN TLCSet(1,1) ELSE (TLCGet(1) = 1 \/ 1 \div 0 = 0)]_x",
        ),
        // the same ordering risk applies to a tableau node on two targets
        (
            r"x' = 1 /\ TLCSet(1,0)",
            r"<>(LET Probe(i) == IF i = 0 THEN (TLCSet(1,1) /\ FALSE) ELSE (TLCGet(1) = 1 \/ 1 \div (i-1) = 0) IN Probe(x))",
        ),
        // restarting each check at the initial register value can change the error class
        (
            "x' = 1",
            r#"<>[][TLCSet(1,1) /\ x'=x]_x /\ []<>(LET Probe(i) == IF TLCGet(1)=1 THEN Assert(i # 0,"bad") ELSE 1 \div i=0 IN Probe(x))"#,
        ),
        (
            "x' = 1",
            r#"<>[][TLCSet(1,1) /\ x'=x]_x /\ <>(LET Probe(i) == IF TLCGet(1)=1 THEN Assert(i # 0,"bad") ELSE TRUE IN Probe(x))"#,
        ),
    ] {
        assert!(
            matches!(
                Model::configured(prop, init, next, BFS).run(1),
                Err(Stop::Unsupported(_))
            ),
            "{prop}"
        );
    }
}

#[test]
fn state_predicates_cannot_merge_different_representations_of_one_set() {
    for prop in [r#"[][](ToString(x) = "{2}")"#, r#"<>(ToString(x) = "{2}")"#] {
        let model = Model::configured(prop, "x = {2}", "x' = 2..2", BFS);
        assert!(matches!(model.run(1), Err(Stop::Unsupported(_))), "{prop}");
    }
}

#[test]
fn successor_order_trials_leave_no_effects_on_the_run() {
    let init = r"x = 0 /\ TLCSet(1,0)";
    for (next, prop) in [
        (
            "x' = 1",
            r#"<>[][IF x' = x THEN PrintT("stutter") ELSE (1 \div 0 = 0)]_x"#,
        ),
        (
            "x' = 1",
            r#"<>[][IF x' = x THEN (PrintT("PRINT_A") /\ Assert(FALSE,"A")) ELSE (PrintT("PRINT_B") /\ Assert(FALSE,"B"))]_x"#,
        ),
        (
            "x' = 1",
            r"<>[][IF x' = x THEN (TLCSet(1,1) /\ (1 \div 0 = 0)) ELSE 1 \div 0 = 0]_x",
        ),
        (
            "x' = 1",
            r"<>[][IF x' # x THEN (TLCSet(1,1) /\ (1 \div 0 = 0)) ELSE 1 \div 0 = 0]_x",
        ),
        (r"x' \in 1..2", r"<>[][PrintT(x') /\ x' >= x]_x"),
    ] {
        assert!(
            matches!(
                Model::configured(prop, init, next, BFS).run(1),
                Err(Stop::Unsupported(_))
            ),
            "{prop}"
        );
    }
    // a generated self-loop hides the stutter, so this row has just one evaluation
    let single = Model::configured(
        r"<>[][x' = x /\ PrintT(TLCGet(1)) /\ TLCSet(1,TLCGet(1)+1) /\ (1 \div 0 = 0)]_x",
        init,
        "x' = x",
        BFS,
    )
    .run(255)
    .unwrap();
    assert!(matches!(
        single.verdict,
        Verdict::LivenessError {
            error: TlcError::Arithmetic(ArithmeticFault::DivisionByZero, _),
            ..
        }
    ));
    assert_eq!((single.stats.generated, single.stats.distinct), (2, 1));
    assert_eq!(single.prints.values(), [vec!["0"]]);
    assert_eq!(single.regs[&1], "1");
    assert_eq!(xs(&single.trace.unwrap().json["trace"]), [json!(0)]);
    let prop = r"<>[][PrintT(x) /\ TLCSet(1,TLCGet(1)+1) /\ x' >= x]_x";
    let r = Model::configured(prop, init, "x' = 1", BFS).run(0).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (3, 2, 0)
    );
    assert_eq!(r.prints.values(), [vec!["0"], vec!["0"], vec!["1"]]);
    assert_eq!(r.regs[&1], "3");
}

#[test]
fn initial_method_failure_retains_the_state() {
    let r = Model::new(r#"<>(Cardinality({x, "a"}) = 1)"#)
        .run(255)
        .unwrap();
    assert!(matches!(
        r.verdict,
        Verdict::InitTemporalError {
            totals: InitTotals::SoFar,
            ..
        }
    ));
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (1, 1, 1)
    );
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
}

#[test]
fn identity_view_preserves_the_first_safety_trace_and_checks_representation() {
    let alias = Model::configured(
        "~<>(x = 1)",
        "x = 0",
        "x' = 1",
        "INIT Init\nNEXT Next\nVIEW Collapsed",
    );
    assert!(matches!(alias.run(1), Err(Stop::Unsupported(_))));
    for (next, prop, generated, trace) in [
        (
            r"IF x = 0 THEN x' = 1 ELSE x' = 1 \div 0",
            "~<>(x = 0)",
            2,
            vec![json!(0)],
        ),
        ("x' = 1", "~<>(x = 1)", 3, vec![json!(0), json!(1)]),
    ] {
        let r = Model::configured(prop, "x = 0", next, VIEW)
            .run(12)
            .unwrap();
        assert_eq!(
            r.verdict,
            Verdict::PropertyViolated {
                kind: PropertyKind::SafetyTemporal,
                property: "Prop".into()
            }
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (generated, 2, 3 - generated)
        );
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), trace);
    }
    let model = Model::configured(r#"[][](ToString(x) = "{2}")"#, "x = {2}", "x' = 2..2", VIEW);
    let r = model.run(12).unwrap();
    assert_eq!(
        r.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property: "Prop".into()
        }
    );
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 1));
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!([2])]);
    // the solution after the safety hit raises: TLC reports the `\div` error before the
    // violation, whose exit, counts and trace it keeps
    let raising = Model::configured(r"~<>(x = 0) /\ []<>(1 \div x = 0)", "x = 0", "x' = 1", VIEW)
        .run(12)
        .unwrap();
    assert_eq!(
        raising.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property: "Prop".into()
        }
    );
    assert_eq!((raising.stats.generated, raising.stats.distinct), (2, 2));
    assert_eq!(xs(&raising.trace.unwrap().json["trace"]), [json!(0)]);
}

#[test]
fn a_raising_solution_after_a_safety_hit_decides_next_replay() {
    let next = r#"x' = 1 \/ (PrintT("NEXT_ERR") /\ x' = 1 \div 0)"#;
    // the raising solution first: TLC's liveness step stops there and skips the replay
    let r = Model::configured(r"([]<>(1 \div x = 0)) /\ (~<>(x = 0))", "x = 0", next, BFS)
        .run(255)
        .unwrap();
    assert!(matches!(r.verdict, Verdict::NextError { .. }), "{r:?}");
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (2, 2, 1)
    );
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
    assert_eq!(r.prints.values(), [vec![r#""NEXT_ERR""#]]);
    // the safety hit first: TLC runs the raising solution too and reports its error and the
    // violation beside the Next error
    let both = Model::configured(r"(~<>(x = 0)) /\ ([]<>(1 \div x = 0))", "x = 0", next, BFS);
    assert!(matches!(both.run(1), Err(Stop::Unsupported(_))));
}

/// `Worker.run` calls `doNextCheckLiveness` after every stop, not only after an error that
/// keeps a call stack, so a temporal print follows the trace of a false invariant, a deadlock
/// or a violated `[][A]_v`. Each TLC answer is from `tools/tla2tools.jar`, one worker, `-fp 0`
#[test]
fn the_liveness_step_runs_after_every_stop() {
    const INV: &str = "INIT Init\nNEXT Next\nINVARIANT P";
    // the verdict, what the search printed and what the liveness step after the stop printed,
    // which TLC prints after the trace and its finalizers
    let printed = |prop, init, next, config, exit, counts: (u64, u64), trace: &[i64]| {
        let r = Model::configured(prop, init, next, config)
            .run(exit)
            .unwrap_or_else(|e| panic!("{prop}: {e:?}"));
        assert_eq!((r.stats.generated, r.stats.distinct), counts, "{prop}");
        let want: Vec<Value> = trace.iter().map(|v| json!(v)).collect();
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), want, "{prop}");
        (
            r.verdict,
            searched(&r.prints),
            phase(&r.prints, PrintPhase::Liveness),
        )
    };
    let none: Vec<Vec<String>> = Vec::new();
    // the state atom on the stopped state, after the trace: TLC prints 0 once
    let (verdict, prints, live) = printed(
        r"<>[](PrintT(x))",
        "x = 0",
        "x' = 1",
        INV,
        12,
        (2, 2),
        &[0, 1],
    );
    assert_eq!(
        verdict,
        Verdict::Violated {
            invariant: "P".into()
        }
    );
    assert_eq!((prints, live), (none.clone(), vec![vec!["0".to_string()]]));
    // a deadlock on the initial state runs the step atom on its stutter: TLC prints <<1, 1>>
    let (verdict, prints, live) = printed(
        r"<>[][PrintT(<<x, x'>>)]_x",
        "x = 1",
        r"x = 0 /\ x' = 1",
        BFS,
        11,
        (1, 1),
        &[1],
    );
    assert_eq!(verdict, Verdict::Deadlock);
    assert_eq!(
        (prints, live),
        (none.clone(), vec![vec!["<<1, 1>>".to_string()]])
    );
    // a deadlock after a step: TLC prints 0 expanding x = 0, then 1 after the trace
    let (verdict, prints, live) = printed(
        r"<>[](PrintT(x))",
        "x = 0",
        r"x = 0 /\ x' = 1",
        BFS,
        11,
        (2, 2),
        &[0, 1],
    );
    assert_eq!(verdict, Verdict::Deadlock);
    assert_eq!(
        (prints, live),
        (vec![vec!["0".to_string()]], vec![vec!["1".to_string()]])
    );
    // a violated [][A]_v conjunct of the same PROPERTY: TLC prints 0 after the trace
    let (verdict, prints, live) = printed(
        r"[][x' = x]_x /\ <>[](PrintT(x))",
        "x = 0",
        "x' = 1",
        BFS,
        13,
        (2, 2),
        &[0, 1],
    );
    assert!(
        matches!(
            verdict,
            Verdict::PropertyViolated {
                kind: PropertyKind::Action,
                ..
            }
        ),
        "{verdict:?}"
    );
    assert_eq!((prints, live), (none.clone(), vec![vec!["0".to_string()]]));
    // A not a Boolean once evaluated returns no call stack, so TLC prints nothing more
    let (verdict, prints, live) = printed(
        r"[]<><<x' + 1>>_x",
        "x = 0",
        "x' = 1",
        INV,
        12,
        (2, 2),
        &[0, 1],
    );
    assert_eq!(
        verdict,
        Verdict::Violated {
            invariant: "P".into()
        }
    );
    assert_eq!((prints, live), (none.clone(), none.clone()));
    // the diagnostic call stack after the trace does not change the invariant failure
    let (verdict, prints, live) = printed(
        r"<>[][x' \div (1 - x') = 0]_x",
        "x = 0",
        "x' = 1",
        INV,
        12,
        (2, 2),
        &[0, 1],
    );
    assert_eq!(
        verdict,
        Verdict::Violated {
            invariant: "P".into()
        }
    );
    assert!(prints.is_empty() && live.is_empty());
    let prop = r"<>[][PrintT(<<x, x'>>)]_x";
    assert!(matches!(
        Model::configured(prop, "x = 0", "x' = 1", INV).run(1),
        Err(Stop::Unsupported(_))
    ));
}

/// The liveness step after an error in Next prints after the trace: TLC prints "STEP",
/// <<"LIVE", 0>>, "STEP", "ERR" as it searches, "STEP" twice as it recovers the trace, then, after
/// the trace, <<"LIVE", 1>>. Last it prints "STEP" and "ERR" again as it expands x = 1 to rebuild
/// the call stack
#[test]
fn the_liveness_step_prints_after_the_trace() {
    let r = Model::configured(
        r#"<>[](PrintT(<<"LIVE", x>>))"#,
        "x = 0",
        r#"PrintT("STEP") /\ IF x = 1 THEN PrintT("ERR") /\ x' = 1 \div 0 ELSE x' = 1"#,
        BFS,
    )
    .run(255)
    .unwrap();
    assert!(matches!(r.verdict, Verdict::NextError { .. }), "{r:?}");
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (2, 2, 0)
    );
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0), json!(1)]);
    let lines = |ps: &[&str]| ps.iter().map(|p| vec![p.to_string()]).collect::<Vec<_>>();
    assert_eq!(
        searched(&r.prints),
        lines(&[r#""STEP""#, r#"<<"LIVE", 0>>"#, r#""STEP""#, r#""ERR""#])
    );
    assert_eq!(
        phase(&r.prints, PrintPhase::Recovery),
        lines(&[r#""STEP""#, r#""STEP""#])
    );
    assert_eq!(
        phase(&r.prints, PrintPhase::Replay),
        lines(&[r#""STEP""#, r#""ERR""#])
    );
    assert_eq!(
        phase(&r.prints, PrintPhase::Liveness),
        lines(&[r#"<<"LIVE", 1>>"#])
    );
}

/// TLC's liveness step ends at the first solution whose safety part is violated, so an atom of a
/// later solution never raises there (exit 12 on the trace x = 0, with 1 state left on the
/// queue). Naming the property evaluates it whole, so TLC prints <<"LIVE", 0>> before the error,
/// which the check refuses. After a false invariant the violation is a second error, which
/// changes neither the exit nor the trace
#[test]
fn a_safety_hit_ends_the_liveness_step() {
    for prop in [
        r"(~<>(x = 0)) /\ (<>[](x = 1))",
        r"(~<>(x = 0)) /\ (<>[](1 \div (x - x) = 0))",
    ] {
        let r = Model::configured(prop, "x = 0", "x' = 1", BFS)
            .run(12)
            .unwrap();
        assert_eq!(
            r.verdict,
            Verdict::PropertyViolated {
                kind: PropertyKind::SafetyTemporal,
                property: "Prop".into()
            }
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.queue),
            (2, 2, 1)
        );
        assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0)]);
    }
    let printing = r#"(~<>(x = 0)) /\ (<>[](PrintT(<<"LIVE", x>>)))"#;
    assert!(matches!(
        Model::configured(printing, "x = 0", "x' = 1", BFS).run(1),
        Err(Stop::Unsupported(_))
    ));
    let invariant = "INIT Init\nNEXT Next\nINVARIANT P";
    let r = Model::configured(r"~<>(x = 0)", "x = 0", "x' = 1", invariant)
        .run(12)
        .unwrap();
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "P".into()
        }
    );
    assert_eq!(r.messages.also_violated.as_deref(), Some("Prop"));
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (2, 2, 0)
    );
    assert_eq!(xs(&r.trace.unwrap().json["trace"]), [json!(0), json!(1)]);
}

/// TLC 2026.11.28 prints <<"N", 0>>, <<"N", 1>>, <<"N", 2>> as it searches, <<"N", 0>> and
/// <<"N", 1>> recovering the trace to x = 2, and exits 255. It prints <<"N", 2>> again only
/// while it expands x = 2 to rebuild the liveness error's call stack, which is diagnostic, so
/// the search's prints appear once. Where Next reads a register, that expansion may fail where
/// the search did not and TLC exits 14, so the check refuses it
#[test]
fn a_liveness_error_prints_next_once() {
    let next =
        r#"(x < 2 /\ x' = x + 1 /\ PrintT(<<"N", x>>)) \/ (x = 2 /\ x' = 2 /\ PrintT(<<"N", x>>))"#;
    let r = Model::configured(r"[]<>(1 \div (x - 2) = 0 \/ TRUE)", "x = 0", next, BFS)
        .run(255)
        .unwrap();
    assert!(
        matches!(r.verdict, Verdict::LivenessError { ref error, .. } if error.class() == FaultClass::Module),
        "{r:?}"
    );
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.queue),
        (4, 3, 0)
    );
    assert_eq!(
        xs(&r.trace.unwrap().json["trace"]),
        [json!(0), json!(1), json!(2)]
    );
    let lines = |ps: &[&str]| ps.iter().map(|p| vec![p.to_string()]).collect::<Vec<_>>();
    assert_eq!(
        searched(&r.prints),
        lines(&[r#"<<"N", 0>>"#, r#"<<"N", 1>>"#, r#"<<"N", 2>>"#])
    );
    assert_eq!(
        phase(&r.prints, PrintPhase::Recovery),
        lines(&[r#"<<"N", 0>>"#, r#"<<"N", 1>>"#])
    );
    assert!(phase(&r.prints, PrintPhase::Liveness).is_empty());
    let prop = r"[]<>(1 \div (x - 2) = 0 \/ TRUE)";
    let reading = r#"(x < 2 /\ x' = x + 1) \/ (x = 2 /\ x' = 2 /\ TLCSet(1, TLCGet(1) + 1) /\ Assert(TLCGet(1) < 2, "boom"))"#;
    let model = Model::configured(prop, r"x = 0 /\ TLCSet(1, 0)", reading, BFS);
    assert!(matches!(model.run(1), Err(Stop::Unsupported(_))));
    // writing a register cannot make the expansion raise, so TLC's exit stays 255
    let writing = r#"(x < 2 /\ x' = x + 1) \/ (x = 2 /\ x' = 2 /\ TLCSet(1, 1))"#;
    let model = Model::configured(prop, r"x = 0 /\ TLCSet(1, 0)", writing, BFS);
    assert!(matches!(model.run(255), Ok(r) if matches!(r.verdict, Verdict::LivenessError { .. })));
}

#[path = "support/effects.rs"]
mod effects;

impl Model {
    fn replace(&self, old: &str, new: &str) {
        let source = fs::read_to_string(&self.0).unwrap();
        assert!(source.contains(old));
        fs::write(&self.0, source.replace(old, new)).unwrap();
    }

    fn stopped(&self) {
        let result = self.run(1);
        assert!(matches!(result, Err(Stop::Unsupported(_))), "{result:?}");
        if let Some(bin) = std::env::var_os("WARPSPEC_TEST_BIN") {
            for backend in ["interp", "auto"] {
                let output = Command::new(&bin)
                    .arg("check")
                    .arg(&self.0)
                    .args([
                        "--cpu",
                        "--cpu-backend",
                        backend,
                        "--threads",
                        "1",
                        "--json",
                    ])
                    .output()
                    .unwrap();
                let r: Value = serde_json::from_slice(&output.stdout).unwrap();
                assert_eq!(output.status.code(), Some(1), "{backend}: {r}");
                assert_eq!(r["result"], "stopped");
                assert_eq!(r["exit_code"], 1);
                assert_eq!(r["error"]["reason"], "unsupported");
                for field in ["stats", "trace", "lasso_trace", "violation", "simulation"] {
                    assert!(r[field].is_null(), "{r}");
                }
                assert_eq!(r["prints"], json!([]));
            }
        }
    }
}

#[test]
fn revisited_action_bits_must_agree_with_the_original_edge() {
    let prop = r#"[](x=1 => <>(x=2)) \/ []<><<x'=1 /\ TLCGet("level")=1>>_x"#;
    let next = r"(x=0 /\ x'=1) \/ (x=1 /\ x'=0)";
    let spec = "SPECIFICATION Spec";
    Model::configured(prop, "x=0", next, spec).stopped();
    let reg = Model::configured(
        &prop.replace(r#"TLCGet("level")=1"#, "TLCGet(1)=0"),
        r"x=0 /\ TLCSet(1,0)",
        r"(x=0 /\ x'=1) \/ (x=1 /\ TLCSet(1,1) /\ x'=0)",
        spec,
    );
    reg.stopped();
    // isolate the changed step bit from the register effects of evaluating WF on Next
    reg.replace("WF_x(Next)", "WF_x(A)");
    reg.stopped();
}

#[test]
fn only_colliding_revisit_candidates_stop_a_view() {
    for effect in [r"1 \div 0=0", "PrintT(y)"] {
        let next = format!(
            r"(x=0 /\ y=0 /\ x'=1 /\ y'=0) \/ (x=1 /\ y=0 /\ x'=2 /\ y'=0) \/ (x=2 /\ y=0 /\ x'=1 /\ y' \in {{0,1}}) \/ (x=1 /\ y=1 /\ {effect} /\ x'=2 /\ y'=0)"
        );
        let model = Model::configured("[](x=2 => [](x#9))", r"x=0 /\ y=0", &next, VIEW);
        model.replace("VARIABLE x", "VARIABLES x,y");
        model.stopped();
        model.replace("{0,1}", "{0}");
        let r = model.run(0).unwrap();
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!((r.stats.generated, r.stats.distinct), (4, 3));
        assert!(r.prints.is_empty());
    }
}

#[test]
fn replay_and_property_naming_can_observe_new_counts() {
    let prop = r"<>(1 \div (1-x)=0)";
    Model::configured(
        prop,
        "x=0",
        r#"Assert(TLCGet("distinct")<2,"distinct_changed") /\ x'=1"#,
        BFS,
    )
    .stopped();
    let model = Model::configured(
        r#"<>[]((x=0 => Assert(TLCGet("distinct")<=2,"p2_changed")) /\ x>=0)"#,
        "x=0",
        "x'=(x+1)%3",
        "INIT Init\nNEXT Next\nPROPERTY First",
    );
    model.replace("Prop ==", "First == ~<>(x=1)\nProp ==");
    model.stopped();
    let stable = Model::configured(prop, "x=0", "IF x>=0 THEN x'=1 ELSE x'=TLCGet(1)", BFS);
    let r = stable.run(255).unwrap();
    assert!(matches!(
        r.verdict,
        Verdict::LivenessError {
            error: TlcError::Arithmetic(ArithmeticFault::DivisionByZero, _),
            ..
        }
    ));
    assert_eq!((r.stats.generated, r.stats.distinct), (2, 2));
}

#[test]
fn nested_revisits_keep_their_depth_first_print_order() {
    let prop = "[](x=2 => [](x#9))";
    let model = Model::configured(
        prop,
        "x=0",
        r#"x'=(x+1)%3 /\ (x=2 \/ PrintT(<<"n",x,TLCGet("level")>>))"#,
        BFS,
    );
    let r = model.run(0).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (4, 3));
    assert_eq!(
        r.prints.values(),
        [(0, 1), (1, 2), (0, 4), (1, 5)].map(|(x, l)| vec![format!(r#"<<"n", {x}, {l}>>"#)])
    );
    model.replace("x=2 \\/ PrintT", "x#2 \\/ PrintT");
    model.stopped();
}

#[test]
fn unordered_revisits_cannot_publish_csv_writes() {
    let model = Model::configured(
        "[](x=3 => [](x#9))",
        "x=0",
        r#"(x=0 /\ x' \in {1,2,3}) \/ (x \in {1,2} /\ x'=x /\ CSVWrite("%s", <<x>>, "out.csv")) \/ (x=3 /\ x' \in {1,2})"#,
        BFS,
    );
    model.replace("FiniteSets", "FiniteSets, CSV");
    let file = model.0.with_file_name("out.csv");
    model.replace("out.csv", file.to_str().unwrap());
    let live = || {
        warpspec_interp::check_with(
            &model.0,
            &model.0.with_extension("cfg"),
            RunConfig {
                grant: effects::startup(),
                limits: Limits::default(),
                options: Options::default(),
            },
        )
    };
    let stopped = live();
    assert!(matches!(stopped, Err(Stop::Unsupported(_))), "{stopped:?}");
    model.stopped();
    assert!(!file.exists());
    model.replace("[](x=3 => [](x#9))", "[]<>(x#9)");
    let r = live().unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        r.pending_writes
            .entries()
            .map(|(_, data, _)| data)
            .collect::<Vec<_>>(),
        [b"1\n", b"2\n"]
    );
}
