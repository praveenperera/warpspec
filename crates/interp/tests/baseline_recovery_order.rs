//! Counterexample recovery and string order observed with the pinned TLC jar.

use std::path::PathBuf;

use serde_json::json;
use warpspec_abi::trace_recovery::{RecoveryFailureKind, TraceRecoveryOutcome};
use warpspec_interp::{
    CapturedInputs, Limits, Options, Recorded, Report, RunConfig, Verdict, check_with,
};

struct SpecDir(PathBuf);

impl Drop for SpecDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn check(name: &str, body: &str, cfg: &str, inputs: CapturedInputs) -> Report {
    let dir = SpecDir(std::env::temp_dir().join(format!(
        "warpspec_recovery_order_{}_{name}",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).unwrap();
    let spec = dir.0.join(format!("{name}.tla"));
    let config = dir.0.join(format!("{name}.cfg"));
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
    )
    .unwrap();
    check_with(
        &spec,
        &config,
        RunConfig {
            grant: Recorded::with_inputs(inputs),
            limits: Limits::default(),
            options: Options::default(),
        },
    )
    .unwrap_or_else(|stop| panic!("{name}: {stop:?}"))
}

#[test]
fn recovery_keeps_the_observed_failure_when_the_held_comparison_raises() {
    for (name, y, keep, cfg, distinct, last_y) in [
        (
            "PrunedViolation",
            r"((SUBSET {0}) \cap ({0} \X {0}))",
            "x = 0",
            "CONSTRAINT Keep\nINVARIANT Inv",
            1,
            None,
        ),
        (
            "ConstraintReadsCap",
            r"((SUBSET {0}) \cap ({0} \X {0}))",
            r"y = {} /\ x = 0",
            "CONSTRAINT Keep",
            1,
            None,
        ),
        (
            "ViewLazyViolation",
            r"((SUBSET {0}) \cap ({0} \X {0}))",
            "TRUE",
            "VIEW Vis\nINVARIANT Inv",
            2,
            None,
        ),
        (
            "ViewNonenumerableViolation",
            r"(Int \cap Nat) \cap ({1} \X {1})",
            "TRUE",
            "VIEW Vis\nINVARIANT Inv",
            2,
            None,
        ),
        (
            "ViewPrintableViolation",
            "{1}",
            "TRUE",
            "VIEW Vis\nINVARIANT Inv",
            2,
            Some("{1}"),
        ),
        (
            "ViewInfiniteValue",
            "Nat",
            "TRUE",
            "VIEW Vis\nINVARIANT Inv",
            2,
            Some("Nat"),
        ),
    ] {
        let body = format!(
            r"EXTENDS Integers, TLC, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = {{}}
Next == x = 0 /\ x' = 1 /\ y' = {y}
Keep == {keep}
Inv == x = 0
Vis == x"
        );
        let report = check(name, &body, cfg, CapturedInputs::default());
        let stats = report.stats;
        assert_eq!(
            (stats.distinct, stats.generated, stats.depth, stats.queue),
            (distinct, 2, distinct, 0),
            "{name}"
        );
        match report.verdict {
            Verdict::NextError { cause, .. } if name == "ConstraintReadsCap" => {
                assert!(cause.constraint(), "{name}");
            }
            Verdict::Violated { invariant }
                if invariant == "Inv" && name != "ConstraintReadsCap" => {}
            verdict => panic!("{name}: {verdict:?}"),
        }
        let trace = report.trace.expect("the failure trace");
        let rows = trace.json["trace"].as_array().unwrap();
        assert_eq!(rows[0]["tla"], json!({"x": "0", "y": "{}"}), "{name}");
        let outcome = trace
            .recovery
            .expect("BFS recovery evidence")
            .decided
            .outcome();
        if let Some(last_y) = last_y {
            assert_eq!(outcome, TraceRecoveryOutcome::Succeeded);
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[1]["tla"], json!({"x": "1", "y": last_y}));
        } else {
            assert!(
                matches!(outcome, TraceRecoveryOutcome::FailedLikeTlc(failure) if failure.kind() == RecoveryFailureKind::NullSuccessor),
                "{name}: {outcome:?}"
            );
            assert_eq!(rows.len(), 1, "{name}: {rows:?}");
        }
    }
}

#[cfg(unix)]
#[test]
fn environment_names_take_their_ranks_after_a_collision_resize() {
    // These ten names share one bin at capacity 16 and 32 and split at 64.
    let environment = [
        "BUCKET_131",
        "BUCKET_153",
        "BUCKET_175",
        "BUCKET_197",
        "BUCKET_230",
        "BUCKET_120",
        "BUCKET_142",
        "BUCKET_164",
        "BUCKET_186",
        "BUCKET_241",
        "z_key",
        "a_key",
    ]
    .map(|key| (key.into(), "1".into()))
    .to_vec();
    let report = check(
        "CollisionResize",
        r#"EXTENDS Naturals, TLC, IOUtils, Sequences, SequencesExt
VARIABLE x
Env == IOEnv
A1 == "z" \o "_key"
A2 == "a" \o "_key"
ASSUME PrintT(SetToSeq({A1, A2}))
Init == x = 0
Next == UNCHANGED x"#,
        "",
        CapturedInputs::with_environment(environment),
    );
    assert_eq!(
        report.prints.values(),
        vec![vec![r#"<<"a_key", "z_key">>"#.to_owned()]]
    );
    assert_eq!(
        (
            report.stats.distinct,
            report.stats.generated,
            report.stats.depth
        ),
        (1, 2, 1)
    );
    assert!(report.trace.is_none());
}
