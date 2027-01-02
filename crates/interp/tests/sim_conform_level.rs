use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use serde_json::json;
use warpspec_abi::search_counts::WalkRoots;
use warpspec_interp::{
    CheckError, ConformOptions, ConformStop, InitStep, InvariantErrorAt, Limits, Options,
    PropertyKind, Report, RunConfig, SimOptions, SimReport, Stop, Verdict, check, conform,
    simulate,
};

struct Model(PathBuf);

impl Model {
    fn new(body: &str, config: &str) -> Self {
        Self::with_modules("Integers, TLC", body, config)
    }

    fn with_modules(modules: &str, body: &str, config: &str) -> Self {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "warpspec-sim-level-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let model = Self(dir.join("M.tla"));
        fs::write(
            &model.0,
            format!("---- MODULE M ----\nEXTENDS {modules}\n{body}\n====\n"),
        )
        .unwrap();
        fs::write(
            model.0.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n"),
        )
        .unwrap();
        model
    }

    fn walk(&self) -> SimReport {
        self.walk_traces(5)
    }

    fn walk_traces(&self, traces: u64) -> SimReport {
        simulate(
            &self.0,
            &self.0.with_extension("cfg"),
            &SimOptions {
                seed: 1,
                startup_seed: 1,
                traces,
                depth: 5,
                workers: 1,
                replay: None,
                file: None,
                per_worker: None,
                refuse_draws: false,
            },
            RunConfig::recorded(Options::default(), Limits::default()),
        )
        .unwrap()
    }

    fn check(&self) -> Report {
        check(
            &self.0,
            &self.0.with_extension("cfg"),
            &Options::default(),
            Limits::default(),
        )
        .unwrap()
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

#[test]
fn only_a_completed_init_batch_counts() {
    let run = |init: &str| {
        Model::new(
            &format!("VARIABLE x\nInit == {init}\nNext == UNCHANGED x"),
            "",
        )
        .walk()
    };
    let raised = run(r#"(x = 0) \/ (x = 1) \/ (x = 2 /\ Assert(FALSE, "late init"))"#);
    assert!(matches!(
        raised.verdict,
        Verdict::InitError {
            at: InitStep::Predicate,
            message: CheckError::Raised(_)
        }
    ));
    assert_eq!(
        (raised.stats.states_generated, raised.stats.traces_completed),
        (0, 0)
    );
    assert!(raised.trace.is_none());
    let incomplete = run(r"x = 0 \/ TRUE \/ x = 1");
    assert!(matches!(
        incomplete.verdict,
        Verdict::InitError {
            at: InitStep::Incomplete,
            ..
        }
    ));
    assert_eq!(
        (
            incomplete.stats.states_generated,
            incomplete.stats.traces_completed
        ),
        (3, 0)
    );
}

#[test]
fn simulation_finishes_initial_invariants_before_properties() {
    let model = Model::new(
        r"VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Keep == x # 0
I == x # 2
P == 1 \div x = 0",
        "CONSTRAINT Keep\nINVARIANT I\nPROPERTY P",
    );
    let report = model.walk();
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "I".into()
        }
    );
    assert_eq!(
        report.trace.unwrap().json["trace"][0]["vars"],
        json!({"x": 2})
    );
    assert_eq!(report.stats.states_generated, 3);
}

#[test]
fn simulation_checks_properties_only_on_retained_states() {
    for predicate in [
        r#"IF x = 0 THEN Assert(FALSE, "pruned") ELSE TRUE"#,
        "x # 0",
    ] {
        let model = Model::new(
            &format!(
                r"VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Keep == x # 0
P == {predicate}"
            ),
            "CONSTRAINT Keep\nPROPERTY P",
        );
        let report = model.walk();
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(
            report.stats.initial,
            Some(WalkRoots {
                generated: 2,
                kept: 1
            })
        );
        assert_eq!(
            (report.stats.states_generated, report.stats.traces_completed),
            (27, 5)
        );
    }
}

#[test]
fn initial_property_effects_stay_out_of_simulated_behaviors() {
    let run = |predicate: &str| {
        let report = Model::new(
            &format!(
                r"VARIABLE x
Init == x = 0 /\ TLCSet(1, 0) /\ PrintT(x)
Next == UNCHANGED x
Inv == TLCGet(1) = 0
P == IF x = 0 THEN TLCSet(1, 1) /\ PrintT(42) /\ {predicate} ELSE FALSE"
            ),
            "INVARIANT Inv\nPROPERTY P",
        )
        .walk();
        assert_eq!(report.prints.values(), [["0"]]);
        report
    };
    let passed = run("TLCGet(1) = 1");
    assert_eq!(passed.verdict, Verdict::Passed);
    assert_eq!(
        (passed.stats.states_generated, passed.stats.traces_completed),
        (26, 5)
    );
    let violated = run("x # 0");
    assert_eq!(
        violated.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            property: "P".into()
        }
    );
    let error = run(r"1 \div x = 1");
    assert!(matches!(error.verdict, Verdict::InitPropertyError { .. }));
    for report in [violated, error] {
        assert_eq!(
            (report.stats.states_generated, report.stats.traces_completed),
            (1, 0)
        );
        assert_eq!(
            report.trace.unwrap().json["trace"][0]["vars"],
            json!({"x": 0})
        );
    }
}

#[test]
fn initial_properties_do_not_register_model_values_for_cbor() {
    let model = Model::with_modules(
        "Integers, TLC, Sequences, TLCExt, CBOR",
        r#"VARIABLE x
Init == x = 0
Next == x' = 1
P == (TLCModelValue("ghost") = TLCModelValue("ghost")) /\ x = 0
Inv == x = 0 \/ FromCBOR(<<216,39,101,103,104,111,115,116>>) # "ghost""#,
        "INVARIANT Inv\nPROPERTY P",
    );
    assert_successor_error(
        model.walk_traces(1),
        r#"FromCBOR: the model value ghost is not defined in the model at byte 0. Declare it in the .cfg or create it with TLCExt!TLCModelValue("ghost")."#,
    );
}

fn assert_successor_error(report: SimReport, expected: &str) {
    let Verdict::InvariantError {
        invariant,
        message: CheckError::Raised(error),
        at: InvariantErrorAt::Successor(_),
    } = report.verdict
    else {
        panic!("expected an invariant error, got {:?}", report.verdict)
    };
    assert_eq!(invariant, "Inv");
    assert_eq!(error.message(), expected);
    assert_eq!(
        (report.stats.states_generated, report.stats.traces_completed),
        (2, 0)
    );
    let trace = report.trace.unwrap().json;
    assert_eq!(trace["trace"][0]["vars"]["x"], 0);
    assert_eq!(trace["trace"][1]["vars"]["x"], 1);
}

#[test]
fn initial_properties_leave_record_field_order_to_the_walk() {
    for body in [
        r#"VARIABLE x
Init == x = 0
Next == x' = 1
P == ("z" \o ToString(x + 1) # "") /\ x = 0
R == [k \in {"a" \o ToString(x), "z" \o ToString(x)} |-> 1]"#,
        r#"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ UNCHANGED y
Z == "z" \o ToString(y + 1)
P == Z # "" /\ x = 0
R == [k \in {"a" \o ToString(x), Z} |-> 1]"#,
    ] {
        let report = Model::with_modules(
            "Integers, TLC, Sequences",
            &format!(
                r#"{body}
Inv == x = 0 \/ ToString(R) = "[a1 |-> 1, z1 |-> 1]""#
            ),
            "INVARIANT Inv\nPROPERTY P",
        )
        .walk();
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(
            (report.stats.states_generated, report.stats.traces_completed),
            (26, 5)
        );
    }
}

#[test]
fn a_recursive_initial_property_does_not_change_except_errors() {
    for domain in ["1..0", "0..1"] {
        let model = Model::new(
            &format!(
                r#"VARIABLES x, f
Init == x = 0 /\ f = [a \in {domain} |-> a]
Next == x' = 1 /\ UNCHANGED f
P == LET r[n \in 0..x] == IF n = 0 THEN 1 ELSE r[n - 1] IN r = r
Inv == x = 0 \/ ([f EXCEPT !["a"] = 5]) = f"#
            ),
            "INVARIANT Inv\nPROPERTY P",
        );
        assert_successor_error(
            model.walk_traces(1),
            r#"Attempted to apply function with integer domain to the non-integer argument "a""#,
        );
    }
}

#[test]
fn sim_props_reports_the_retained_violation_tlc_misses() {
    let model = Model::new(
        r"VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
P == x # 0",
        "PROPERTY P",
    );
    let report = model.walk();
    assert_eq!(
        report.verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            property: "P".into()
        }
    );
    assert_eq!(
        report.trace.unwrap().json["trace"][0]["vars"],
        json!({"x": 0})
    );
    assert_eq!(
        (report.stats.states_generated, report.stats.traces_completed),
        (2, 0)
    );
}

#[test]
fn symmetry_does_not_hide_an_initial_violation_before_liveness() {
    let model = Model::new(
        r"CONSTANTS a, b
VARIABLE p
Init == p = a \/ p = b
Next == UNCHANGED p
Inv == p = a
Perms == Permutations({a, b})
Prop == (p \in {a, b}) /\ []<>(p \in {a, b})",
        "CONSTANTS a = a b = b\nSYMMETRY Perms\nINVARIANT Inv\nPROPERTY Prop",
    );
    let report = model.walk();
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(
        report.trace.unwrap().json["trace"][0]["vars"],
        json!({"p": "b"})
    );
    assert_eq!(report.stats.states_generated, 2);
}

#[test]
fn conform_checks_pruned_invariants_even_outside_the_log() {
    let model = Model::new(
        r"VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Keep == x # 0
Inv == IF x = 0 THEN 1 \div x = 0 ELSE TRUE",
        "CONSTRAINT Keep\nINVARIANT Inv",
    );
    let observe = |log: &str, invariants| {
        conform(
            &model.0,
            &model.0.with_extension("cfg"),
            &ConformOptions {
                log_text: log.into(),
                hidden: 0,
                stutter: false,
                invariants,
                max_frontier: 8,
                nearest: 1,
                behavior: true,
            },
            RunConfig::recorded(Options::default(), Limits::default()),
        )
    };
    for log in ["{\"x\":1}\n", "{}\n"] {
        assert!(matches!(
            observe(log, true),
            Err(ConformStop::Stop(Stop::Unsupported(_)))
        ));
        let report = observe(log, false).unwrap();
        assert_eq!(report["verdict"], "conforms");
        assert_eq!(report["matched"], 1);
        assert_eq!(report["behavior"][0]["vars"], json!({"x":1}));
    }
}

fn property(formula: &str) -> Report {
    Model::new(
        &format!(
            "VARIABLE x
Init == x = 0
Next == x' = 1
Apply(Op(_), v) == Op(v)
Forward(Op(_), v) == Apply(Op, v)
Event(Op(_)) == <>Apply(Op, 1)
At(v) == x = v
Prop == {formula}"
        ),
        "PROPERTY Prop",
    )
    .check()
}

#[test]
fn higher_order_operands_keep_their_lexical_level() {
    for formula in [
        "LET P(v) == x = v IN <>Apply(P, 1)",
        "LET P(v) == <>(x = v) IN <>Apply(P, 1)",
        "LET P(v) == x = v IN LET F(Op(_), v) == Apply(Op, v) IN <>F(P, 1)",
        "LET P(v) == x = v IN <>Forward(P, 1)",
        "<>Forward(At, 1)",
        "<>Forward(LAMBDA v: x = v, 1)",
        "Event(At)",
        "Event(LAMBDA v: x = v)",
        "LET P(v) == x = v IN Event(P)",
        "LET F(v) == LET P(w) == x = w IN Apply(P, v) IN <>Apply(F, 1)",
        "LET RECURSIVE P(_) P(v) == IF v = 0 THEN x = 1 ELSE P(v-1) IN <>Apply(P, 1)",
    ] {
        let report = property(formula);
        assert_eq!(
            (report.stats.generated, report.stats.distinct),
            (3, 2),
            "{formula}: {:?}",
            report.verdict
        );
        let Verdict::LivenessViolated { property, lasso } = report.verdict else {
            panic!("{formula}: {:?}", report.verdict);
        };
        assert_eq!(property, "Prop");
        assert_eq!(lasso.json["stem"], json!([]));
        assert_eq!(lasso.json["cycle"].as_array().unwrap().len(), 1);
        assert_eq!(lasso.json["cycle"][0]["vars"], json!({"x":0}));
        assert_eq!(lasso.json["back_to"]["action"], "Stuttering");
    }
    let pass = property("LET P(v) == x = v IN <>Apply(P, 0)");
    assert_eq!(pass.verdict, Verdict::Passed);
    assert_eq!((pass.stats.generated, pass.stats.distinct), (3, 2));
}

#[test]
fn always_uses_tlcs_bound_for_unapplied_operators() {
    let report = property("LET P(v) == <>(x = v) IN []Apply(P, 1)");
    assert!(
        matches!(report.verdict, Verdict::InvariantError { invariant, at: InvariantErrorAt::Initial(_), .. } if invariant == "Prop")
    );
    assert_eq!((report.stats.generated, report.stats.distinct), (1, 1));
    for formula in [
        "LET P(v) == x = v IN []Apply(P, 1)",
        "LET P(v) == x = v IN []TLCEval(Apply(P, 1))",
        "[]TLCEval(LET P(v) == x = v IN Apply(P, 1))",
    ] {
        let report = property(formula);
        assert_eq!(
            report.verdict,
            Verdict::Violated {
                invariant: "Prop".into()
            },
            "{formula}"
        );
        assert_eq!(
            report.trace.unwrap().json["trace"][0]["vars"],
            json!({"x":0})
        );
    }
}
