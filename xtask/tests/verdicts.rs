//! Manifest parsing, TLC oracles and the verdicts sweep-check gives

use std::fs;

<<<<<<< HEAD
use xtask::bench::host::py_round;
||||||| 3e86a7b80
=======
use serde_json::json;

>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use xtask::util::{Catalog, Counts, ManifestModel, load_manifest, py_splitlines, slug, tail_lines};
use xtask::verify::checked::{Answer, Checked};
use xtask::verify::conformance::Engine;
use xtask::verify::expected::Expected;
use xtask::verify::sweep::{Scope, SweepAnswer, expected, judge};
use xtask::verify::{Oracle, Outcome, Source, tlc_log_outcome};

fn counts(d: u64, g: u64, depth: u64) -> Counts {
    Counts {
        distinct: d,
        generated: g,
        depth,
    }
}

#[test]
fn manifest_models_parse_into_typed_entries() {
    let dir = tempfile::tempdir().unwrap();
    let man = dir.path().join("manifest.json");
    fs::write(
        &man,
        r#"{"modules": [{"path": "specifications/x/X.tla", "models": [
            {"path": "specifications/x/A.cfg", "mode": "exhaustive search", "result": "success", "distinctStates": 5, "totalStates": 9, "stateDepth": 3},
            {"path": "specifications/x/B.cfg", "mode": {"simulate": {"traceCount": 100}}, "result": "safety failure"},
            {"path": "specifications/x/C.cfg", "mode": "exhaustive search", "distinctStates": 7}
        ]}]}"#,
    )
    .unwrap();
    let models = load_manifest(dir.path(), &man).unwrap();
    let names: Vec<&str> = models.iter().map(|m| m.cfg_path.as_str()).collect();
    assert_eq!(
        names,
        [
            "specifications/x/A.cfg",
            "specifications/x/B.cfg",
            "specifications/x/C.cfg"
        ]
    );
    let ManifestModel {
        spec,
        cfg,
        exhaustive,
        result,
        counts: c,
        distinct_text,
        ..
    } = &models[0];
    assert_eq!(spec, &dir.path().join("specifications/x/X.tla"));
    assert_eq!(cfg, &dir.path().join("specifications/x/A.cfg"));
    assert!(*exhaustive);
    assert_eq!(result.as_deref(), Some("success"));
    assert_eq!(*c, Some(counts(5, 9, 3)));
    assert_eq!(distinct_text.as_deref(), Some("5"));
    assert!(!models[1].exhaustive);
    assert_eq!(models[1].counts, None);
    // a partial record of counts is no counts, but its distinct count still prints
    assert_eq!(models[2].counts, None);
    assert_eq!(models[2].distinct_text.as_deref(), Some("7"));
}

#[test]
fn a_count_that_is_not_an_integer_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let man = dir.path().join("manifest.json");
    fs::write(&man, r#"{"modules": [{"path": "S.tla", "models": [{"path": "S.cfg", "distinctStates": "many", "totalStates": 1, "stateDepth": 1}]}]}"#).unwrap();
    let err = load_manifest(dir.path(), &man).unwrap_err();
    assert!(format!("{err}").contains("distinctStates"), "{err}");
}

#[test]
fn the_repo_catalog_holds_corpus_and_fixtures() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    if !root.join("corpus/examples/specifications").is_dir() {
        eprintln!("skipped: corpus/examples is not checked out");
        return;
    }

    let cat = Catalog::load(root).unwrap();
    assert!(
        cat.fixtures
            .contains(&"specs/regress/IntOverflow.cfg".to_string())
    );
    let m = cat
        .get("specifications/Bakery-Boulangerie/MCBakery.cfg")
        .unwrap();
    assert_eq!(m.counts, Some(counts(655200, 3403584, 1)));
    assert!(
        m.spec
            .ends_with("corpus/examples/specifications/Bakery-Boulangerie/MCBakery.tla")
    );
    let fixture = cat.get("specs/regress/IntOverflow.cfg").unwrap();
    assert_eq!(fixture.result.as_deref(), Some("evaluation error"));
    assert!(fixture.cfg.starts_with(root.join("specs/regress")));
}

#[test]
fn outcomes_parse_from_manifest_results_and_expected_columns() {
    assert_eq!(
        Outcome::from_result("success", Some(counts(1, 2, 3))),
        Outcome::Success(Some(counts(1, 2, 3)))
    );
    assert_eq!(
        Outcome::from_result("safety failure: TypeOK", None),
        Outcome::SafetyFailure(Some("TypeOK".into()))
    );
    assert_eq!(
        Outcome::from_result("evaluation error", None),
        Outcome::EvaluationError(None)
    );
    assert_eq!(
        Outcome::from_result("evaluation error: Inv", None),
        Outcome::EvaluationError(Some("Inv".into()))
    );
    assert_eq!(
        Outcome::from_result("deadlock failure", None),
        Outcome::Deadlock
    );
    assert_eq!(
        Outcome::from_result("unknown", None),
        Outcome::Other("unknown".into())
    );
}

/// The run whose report is `report`, from a process that exited `exit`
fn checked(exit: i32, mut report: serde_json::Value) -> Checked {
    report["exit_code"] = exit.into();
    Checked::parse(exit, &report.to_string()).unwrap()
}

fn passed(d: u64, g: u64, depth: u64) -> Checked {
    checked(
        0,
        json!({"result": "ok", "stats": {"distinct": d, "generated": g, "depth": depth}}),
    )
}

/// A violation found in a search that counted `c`
fn violated(exit: i32, kind: Option<&str>, name: &str, c: Counts) -> Checked {
    checked(
        exit,
        json!({
            "result": "violation",
            "violation": {"kind": kind, "property": name},
            "stats": {"distinct": c.distinct, "generated": c.generated, "depth": c.depth},
        }),
    )
}

fn invariant(name: &str) -> Checked {
    violated(12, None, name, counts(1, 1, 1))
}

fn evaluation(exit: i32, kind: &str, invariant: Option<&str>) -> Checked {
    checked(
        exit,
        json!({"result": "error", "error": {"kind": kind, "invariant": invariant}}),
    )
}

#[test]
fn evaluation_errors_need_the_named_invariant() {
    let unnamed = Outcome::EvaluationError(None);
    assert!(!unnamed.is_exact());
    for run in [
        evaluation(76, "evaluation", Some("Inv")),
        evaluation(75, "next_evaluation", None),
        evaluation(255, "liveness_evaluation", None),
    ] {
        assert!(unnamed.given_by(&run.answer), "{run:?}");
    }
    assert!(!unnamed.given_by(&passed(1, 1, 1).answer));
    assert!(!unnamed.given_by(&invariant("Inv").answer));
    let named = Outcome::EvaluationError(Some("Inv".into()));
    assert!(named.is_exact());
    assert!(named.given_by(&evaluation(76, "evaluation", Some("Inv")).answer));
    assert!(!named.given_by(&evaluation(76, "evaluation", Some("Other")).answer));
    assert!(!named.given_by(&evaluation(75, "next_evaluation", None).answer));
}

#[test]
fn safety_failures_need_the_named_invariant_and_nothing_else() {
    let named = Outcome::SafetyFailure(Some("AC1".into()));
    assert!(named.is_exact());
    assert!(named.given_by(&invariant("AC1").answer));
    assert!(!named.given_by(&invariant("AC2").answer));
    let unnamed = Outcome::SafetyFailure(None);
    assert!(!unnamed.is_exact());
    assert!(unnamed.given_by(&invariant("X").answer));
    // a full table is no verdict
    let full = checked(
        1,
        json!({"result": "stopped", "error": {"kind": "capacity", "message": "table full"}}),
    );
    assert!(!unnamed.given_by(&full.answer));
    let deadlock = checked(11, json!({"result": "deadlock"}));
    assert!(Outcome::Deadlock.given_by(&deadlock.answer));
    assert!(!unnamed.given_by(&deadlock.answer));
}

#[test]
fn sweep_check_judges_each_answer_against_tlcs() {
    let verdict = |tlc: Outcome, got: Checked, scope: Scope| {
        // ordinary TLC parity, which a model without a soundResult expects
        let want = Expected::MatchTlc(SweepAnswer {
            outcome: tlc.clone(),
            counts: None,
        });
        judge(&want, &tlc, got, scope).to_string()
    };
    let c = counts(5, 9, 3);
    let success = |c| Outcome::Success(Some(c));
    assert_eq!(verdict(success(c), passed(5, 9, 3), Scope::Full), "PASS");
    assert_eq!(
        verdict(success(counts(5, 9, 4)), passed(5, 9, 3), Scope::Full),
        "FAIL"
    );
    assert_eq!(
        verdict(Outcome::Success(None), passed(5, 9, 3), Scope::SafetyOnly),
        "PASS (outcome only) (safety only)"
    );
    let live = Outcome::LivenessFailure(Some("Live".into()));
    assert_eq!(
        verdict(live.clone(), passed(5, 9, 3), Scope::SafetyOnly),
        "SAFETY ONLY (TLC: liveness failure: Live)"
    );
    assert_eq!(
        verdict(live.clone(), invariant("Inv"), Scope::SafetyOnly),
        "FAIL"
    );
    let temporal = violated(13, Some("temporal"), "Live", c);
    assert_eq!(verdict(live.clone(), temporal, Scope::Full), "PASS");
    let other = violated(13, Some("temporal"), "Other", c);
    assert_eq!(verdict(live.clone(), other, Scope::Full), "FAIL");
    let action = violated(13, Some("action"), "Live", c);
    assert_eq!(verdict(live, action, Scope::Full), "FAIL");
    assert_eq!(
        verdict(
            Outcome::ActionPropertyFailure(Some("NoStep".into())),
            violated(13, Some("action"), "NoStep", c),
            Scope::Full
        ),
        "PASS"
    );
    assert_eq!(
        verdict(
            Outcome::InitialPropertyFailure,
            violated(13, Some("initial"), "Start", c),
            Scope::Full
        ),
        "PASS (outcome only)"
    );
    assert_eq!(
        verdict(
            Outcome::EvaluationError(None),
            evaluation(75, "next_evaluation", None),
            Scope::Full
        ),
        "PASS (outcome only)"
    );
    assert_eq!(
        verdict(
            Outcome::SafetyFailure(Some("AC1".into())),
            invariant("AC1"),
            Scope::Full
        ),
        "PASS"
    );
}

#[test]
fn an_oracle_describes_its_verdict_and_log() {
    let manifest = |outcome: Outcome| Oracle {
        outcome,
        source: Source::Manifest,
    };
    let log = |outcome: Outcome| Oracle {
        outcome,
        source: Source::Log("x-w1.log".into()),
    };
    for (oracle, text) in [
        (manifest(Outcome::Success(None)), "success ?/?/?"),
        (manifest(Outcome::Other(String::new())), "?"),
        (
            log(Outcome::Success(Some(counts(1, 2, 3)))),
            "success 1/2/3 [x-w1.log]",
        ),
        (
            log(Outcome::SafetyFailure(Some("AC1".into()))),
            "safety failure: AC1 [x-w1.log]",
        ),
    ] {
        assert_eq!(oracle.described(), text);
    }
}

#[test]
fn tlc_logs_give_the_verdict_or_none() {
    let done = "Progress(10) at ...: 1,000 states generated, 10 distinct states found, 0 states left on queue.\n\
                Model checking completed. No error has been found.\n\
                1000 states generated, 10 distinct states found, 0 states left on queue.\n\
                The depth of the complete state graph search is 7.\n";
    assert_eq!(
        tlc_log_outcome(done),
        Some(Outcome::Success(Some(counts(10, 1000, 7))))
    );
    assert_eq!(
        tlc_log_outcome("Error: Invariant TypeOK is violated.\n"),
        Some(Outcome::SafetyFailure(Some("TypeOK".into())))
    );
    assert_eq!(
        tlc_log_outcome("Error: Evaluating invariant Inv failed.\n"),
        Some(Outcome::EvaluationError(Some("Inv".into())))
    );
    assert_eq!(
        tlc_log_outcome("Error: Deadlock reached.\n"),
        Some(Outcome::Deadlock)
    );
    assert_eq!(
        tlc_log_outcome("Error: Temporal property Live was violated.\n"),
        Some(Outcome::LivenessFailure(Some("Live".into())))
    );
    assert_eq!(
        tlc_log_outcome("Error: Temporal properties were violated.\n"),
        Some(Outcome::LivenessFailure(None))
    );
    for named in ["Live and Fair", "Live, Fair, and Done"] {
        assert_eq!(
            tlc_log_outcome(&format!(
                "Error: Temporal properties {named} were violated.\n"
            )),
            Some(Outcome::LivenessFailure(Some("Live".into())))
        );
    }
    assert_eq!(
        tlc_log_outcome("Error: Action property NoStep is violated.\n"),
        Some(Outcome::ActionPropertyFailure(Some("NoStep".into())))
    );
    assert_eq!(
        tlc_log_outcome("Error: Property P is violated by the initial state:\n"),
        Some(Outcome::InitialPropertyFailure)
    );
    // a run that timed out has progress lines and no verdict
    assert_eq!(
        tlc_log_outcome(
            "Progress(10): 1,000 states generated, 10 distinct states found, 5 states left on queue.\n"
        ),
        None
    );
}

#[test]
fn reports_parse_into_answers_or_are_refused() {
    let pass = json!({"result": "ok", "exit_code": 0, "cpu_backend": "jit",
        "stats": {"distinct": 3, "generated": 8, "depth": 2}});
    let run = Checked::parse(0, &pass.to_string()).unwrap();
    assert_eq!(run.answer, Answer::Success(counts(3, 8, 2)));
    assert_eq!(run.answer.to_string(), "success 3/8/2");
    // an answer another engine gave is no evidence about the one asked for
    run.answered_by(Engine::Jit).unwrap();
    let err = run.answered_by(Engine::Rustc).unwrap_err().to_string();
    assert_eq!(err, "rustc was asked for, jit answered");

    // the totals TLC closes with are tier 0's at the failure that stopped the search
    let stopped_early = json!({"result": "violation", "exit_code": 12,
        "violation": {"property": "Inv"},
        "stats": {"distinct": 9, "generated": 9, "depth": 9},
        "stopped_bfs": {"distinct": 4, "generated": 5, "depth": 2}});
    let run = Checked::parse(12, &stopped_early.to_string()).unwrap();
    assert_eq!(run.answer, Answer::Invariant("Inv".into()));
    assert_eq!(run.counts, Some(counts(4, 5, 2)));

    for (exit, report, why) in [
        (0, json!("not a report"), "malformed"),
        (1, pass.clone(), "names exit code 0, the process exited 1"),
        (
            0,
            json!({"result": "ok", "exit_code": 0}),
            "a pass without its counts",
        ),
        (
            0,
            json!({"result": "deadlock", "exit_code": 0}),
            "with exit 0",
        ),
        (
            12,
            json!({"result": "violation", "exit_code": 12}),
            "a violation without its property",
        ),
        (
            1,
            json!({"result": "stopped", "exit_code": 1,
                "error": {"kind": "runner", "reason": "fault", "message": "bad envelope"}}),
            "runner fault: bad envelope",
        ),
        (
            1,
            json!({"result": "stopped", "exit_code": 1, "error": {"kind": "mystery"}}),
            "unknown stop mystery",
        ),
        (
            0,
            json!({"result": "paused", "exit_code": 0}),
            "no verdict of an exhaustive check",
        ),
    ] {
        let err = Checked::parse(exit, &report.to_string()).unwrap_err();
        assert!(err.to_string().contains(why), "{err}");
    }
}

#[test]
fn python_formatting_helpers_match_the_old_scripts() {
    assert_eq!(
        slug("specifications/Bakery-Boulangerie/MCBakery.cfg"),
        "bakery_boulangerie_mcbakery"
    );
    assert_eq!(
        slug("specs/regress/IntOverflow.cfg"),
        "specs_regress_intoverflow"
    );
    assert_eq!(py_round(2.0, 4), "2.0");
    assert_eq!(py_round(0.123_456, 4), "0.1235");
    assert_eq!(py_round(1234.5, 3), "1234.5");
    assert_eq!(py_splitlines("a\r\nb\rc\n\nd\n"), ["a", "b", "c", "", "d"]);
    assert_eq!(tail_lines("a\nb\nc\n", 2), "b\nc\n");
    assert_eq!(tail_lines("", 3), "");
}

/// A run that reports a documented TLC bug's `soundResult`, with TLC's counts in its summary,
/// is marked SOUND, which does not count as agreeing with TLC; one that reports TLC's
/// known-wrong verdict always fails, as does any other verdict or other counts
#[test]
fn sweep_check_marks_sound_results_and_fails_tlcs_known_wrong_ones() {
    let dir = tempfile::tempdir().unwrap();
    let man = dir.path().join("manifest.json");
    fs::write(
        &man,
        r#"{"modules": [{"path": "specs/regress/S.tla", "models": [
            {"path": "specs/regress/SymEdges.cfg", "result": "success", "soundResult": "liveness failure: Prop", "distinctStates": 2, "totalStates": 5, "stateDepth": 2},
            {"path": "specs/regress/SymFairExit.cfg", "result": "liveness failure: Prop", "soundResult": "success", "distinctStates": 4, "totalStates": 8, "stateDepth": 3},
            {"path": "specs/regress/SymMutexSFStarve.cfg", "result": "success", "soundResult": "fine"},
            {"path": "specs/regress/SymFairExit.cfg", "result": "liveness failure: Prop", "soundResult": "success", "distinctStates": 4, "totalStates": 8},
            {"path": "specs/regress/Undocumented.cfg", "result": "success", "soundResult": "liveness failure: Prop", "distinctStates": 2, "totalStates": 5, "stateDepth": 2}
        ]}]}"#,
    )
    .unwrap();
    let models = load_manifest(dir.path(), &man).unwrap();
    let verdict = |m: &ManifestModel, got: &Checked| {
        let oracle = Oracle {
            outcome: Outcome::from_result(m.result.as_deref().unwrap(), m.counts),
            source: Source::Manifest,
        };
        let want = expected(&oracle, m).map_err(|e| e.to_string())?;
        Ok::<_, String>(judge(&want, &oracle.outcome, got.clone(), Scope::Full).to_string())
    };
    let live = |c| violated(13, Some("temporal"), "Prop", c);
    assert_eq!(
        verdict(&models[0], &live(counts(2, 5, 2))).unwrap(),
        "SOUND (TLC: success 2/5/2)"
    );
    // the counts of the search are TLC's whatever the verdict
    assert_eq!(
        verdict(&models[0], &live(counts(400, 500, 600))).unwrap(),
        "FAIL"
    );
    // TLC's own verdict is known to be wrong, so it never passes
    assert_eq!(
        verdict(&models[0], &passed(2, 5, 2)).unwrap(),
        "FAIL (TLC's known-wrong answer, symmetry_liveness)"
    );
    assert_eq!(
        verdict(&models[1], &passed(4, 8, 3)).unwrap(),
        "SOUND (TLC: liveness failure: Prop)"
    );
    assert_eq!(
        verdict(&models[1], &live(counts(4, 8, 3))).unwrap(),
        "FAIL (TLC's known-wrong answer, symmetry_liveness)"
    );
    assert_eq!(verdict(&models[1], &passed(4, 9, 3)).unwrap(), "FAIL");
    assert!(
        verdict(&models[2], &live(counts(1, 1, 1)))
            .unwrap_err()
            .contains("soundResult \"fine\" is not a verdict")
    );
    // a sound answer agrees with TLC on its counts, so a soundResult without all three is an error
    assert_eq!(models[3].counts, None);
    assert!(
        verdict(&models[3], &passed(4, 8, 3))
            .unwrap_err()
            .contains("SymFairExit.cfg: a soundResult needs the manifest's distinctStates")
    );
    // a soundResult must name a TLC bug docs/tlc-compatibility.md documents
    assert!(
        verdict(&models[4], &live(counts(2, 5, 2)))
            .unwrap_err()
            .contains("no TLC soundness bug")
    );
}
