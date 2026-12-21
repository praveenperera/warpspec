//! Manifest parsing, TLC oracles and the verdicts sweep-check and gpu-run give

use std::fs;

use xtask::util::{
    Catalog, Counts, ManifestModel, load_manifest, py_round, py_splitlines, slug, tail_lines,
};
use xtask::verify::bundle::{ExpectedRow, gpu_expectation, strip_source};
use xtask::verify::expected::Expected;
use xtask::verify::sweep::{CheckRow, SweepAnswer, expected, expected_unrun, judge};
use xtask::verify::{Agreement, Got, Oracle, Outcome, Source, parse_run, tlc_log_outcome};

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
    assert_eq!(
        Outcome::from_expected("success 4/5/6"),
        Outcome::Success(Some(counts(4, 5, 6)))
    );
    assert_eq!(
        Outcome::from_expected("success ?/?/?"),
        Outcome::Success(None)
    );
    assert_eq!(
        Outcome::from_expected("safety failure: AC1"),
        Outcome::SafetyFailure(Some("AC1".into()))
    );
}

#[test]
fn evaluation_errors_match_overflows_and_named_invariants() {
    let unnamed = Outcome::EvaluationError(None);
    assert_eq!(
        unnamed.compare(&Got::Error("encoding overflow".into())),
        Agreement::OutcomeOnly
    );
    assert_eq!(
        unnamed.compare(&Got::Error("error evaluating invariant Inv".into())),
        Agreement::OutcomeOnly
    );
    assert_eq!(
        unnamed.compare(&Got::Error("encoding overflow in invariant Inv".into())),
        Agreement::Disagrees
    );
    assert_eq!(
        unnamed.compare(&Got::Success(counts(1, 1, 1))),
        Agreement::Disagrees
    );
    let named = Outcome::EvaluationError(Some("Inv".into()));
    assert_eq!(
        named.compare(&Got::Error("error evaluating invariant Inv".into())),
        Agreement::Exact
    );
    assert_eq!(
        named.compare(&Got::Error("error evaluating invariant Other".into())),
        Agreement::Disagrees
    );
}

#[test]
fn safety_failures_need_the_named_invariant_and_nothing_else() {
    let named = Outcome::SafetyFailure(Some("AC1".into()));
    assert_eq!(
        named.compare(&Got::Error("invariant violated: AC1".into())),
        Agreement::Exact
    );
    assert_eq!(
        named.compare(&Got::Error("invariant violated: AC2".into())),
        Agreement::Disagrees
    );
    let unnamed = Outcome::SafetyFailure(None);
    assert_eq!(
        unnamed.compare(&Got::Error("invariant violated: X".into())),
        Agreement::OutcomeOnly
    );
    // a capacity error beside the violation is no verdict
    assert_eq!(
        unnamed.compare(&Got::Error("invariant violated: X, table full".into())),
        Agreement::Disagrees
    );
    assert_eq!(
        Outcome::Deadlock.compare(&Got::Error("deadlock".into())),
        Agreement::OutcomeOnly
    );
}

#[test]
fn sweep_check_judges_rows_as_the_python_script_did() {
    let manifest = |o: Outcome| Oracle {
        outcome: o,
        source: Source::Manifest,
    };
    let log = |o: Outcome| Oracle {
        outcome: o,
        source: Source::Log("x-w1.log".into()),
    };
    // ordinary TLC parity, which a model without a soundResult expects
    let judge = |oracle: &Oracle, got: &Got, safety_only: bool| {
        let want = Expected::MatchTlc(SweepAnswer {
            outcome: oracle.outcome.clone(),
            counts: None,
        });
        judge(&want, oracle, got, None, safety_only)
    };
    let ok = Got::Success(counts(5, 9, 3));
    assert_eq!(
        judge(
            &manifest(Outcome::Success(Some(counts(5, 9, 3)))),
            &ok,
            false
        ),
        ("success 5/9/3".into(), "PASS".into())
    );
    assert_eq!(
        judge(&log(Outcome::Success(Some(counts(5, 9, 4)))), &ok, false),
        ("success 5/9/4 [x-w1.log]".into(), "FAIL".into())
    );
    assert_eq!(
        judge(&manifest(Outcome::Success(None)), &ok, true),
        (
            "success ?/?/?".into(),
            "PASS (outcome only) (safety only)".into()
        )
    );
    assert_eq!(
        judge(&manifest(Outcome::LivenessFailure(None)), &ok, true),
        (
            "liveness failure".into(),
            "SAFETY ONLY (TLC: liveness failure)".into()
        )
    );
    assert_eq!(
        judge(
            &log(Outcome::LivenessFailure(Some("Live".into()))),
            &Got::Error("liveness violated: Live".into()),
            false
        ),
        ("liveness failure: Live [x-w1.log]".into(), "PASS".into())
    );
    assert_eq!(
        judge(
            &log(Outcome::ActionPropertyFailure(Some("NoStep".into()))),
            &Got::Error("action property violated: NoStep".into()),
            false
        ),
        (
            "action property failure: NoStep [x-w1.log]".into(),
            "PASS".into()
        )
    );
    assert_eq!(
        judge(
            &manifest(Outcome::EvaluationError(None)),
            &Got::Error("encoding overflow".into()),
            false
        ),
        ("evaluation error".into(), "PASS (outcome only)".into())
    );
    assert_eq!(
        judge(
            &log(Outcome::SafetyFailure(Some("AC1".into()))),
            &Got::Error("invariant violated: AC1".into()),
            false
        ),
        ("safety failure: AC1 [x-w1.log]".into(), "PASS".into())
    );
    assert_eq!(
        expected_unrun(&manifest(Outcome::Other(String::new()))),
        "?"
    );
    assert_eq!(
        expected_unrun(&log(Outcome::Success(Some(counts(1, 2, 3))))),
        "success 1/2/3 [x-w1.log]"
    );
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
fn host_runs_parse_into_counts_or_errors() {
    let fault = r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"fault","message":"checker error: deadlock"}}"#;
    assert!(parse_run(false, fault, fault, 120).is_err());
    assert!(parse_run(false, "", "fault: checker error: deadlock", 120).is_err());
    assert!(parse_run(false, "", "runner:fault: checker error: deadlock", 120).is_err());
    let (got, _) = parse_run(
        true,
        r#"{"distinct": 3, "generated_all": 8, "depth": 2, "seconds": 0.5}"#,
        "",
        120,
    )
    .unwrap();
    assert_eq!(got, Got::Success(counts(3, 8, 2)));
    let (got, _) = parse_run(
        false,
        "",
        "\x1b[31mError:\x1b[0m checker error: invariant violated: Inv\n",
        120,
    )
    .unwrap();
    assert_eq!(got, Got::Error("invariant violated: Inv".into()));
    let (got, _) = parse_run(false, "", "thread main panicked\nat line 4\n", 10).unwrap();
    assert_eq!(got.to_string(), "crash:  at line 4");
    assert!(parse_run(true, "not json", "", 120).is_err());
}

#[test]
fn gpu_expectations_drop_the_source_and_fill_unknown_counts() {
    assert_eq!(strip_source("success 1/2/3 [a-w1.log]"), "success 1/2/3");
    assert_eq!(strip_source("safety failure: X"), "safety failure: X");
    let row = |exp: &str, got: &str| CheckRow {
        cfg: "c".into(),
        model: "m".into(),
        expected: exp.into(),
        got: got.into(),
        verdict: "PASS".into(),
    };
    assert_eq!(
        gpu_expectation(&row("success ?/?/? [k.log]", "success 4/5/6")),
        "success 4/5/6"
    );
    assert_eq!(
        gpu_expectation(&row("evaluation error", "encoding overflow")),
        "evaluation error"
    );
    let line = ExpectedRow {
        model: "s_x".into(),
        cfg: "specifications/x/X.cfg".into(),
        expected: "success 4/5/6".into(),
        shard: 2,
    }
    .line();
    assert_eq!(line, "s_x\tspecifications/x/X.cfg\tsuccess 4/5/6\t2");
    let fields: Vec<String> = line.split('\t').map(String::from).collect();
    assert_eq!(ExpectedRow::parse(&fields).unwrap().shard, 2);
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
    let verdict = |m: &ManifestModel, got: &Got, summary: Option<Counts>| {
        let oracle = Oracle {
            outcome: Outcome::from_result(m.result.as_deref().unwrap(), m.counts),
            source: Source::Manifest,
        };
        let want = expected(&oracle, m).map_err(|e| e.to_string())?;
        Ok::<_, String>(judge(&want, &oracle, got, summary, false).1)
    };
    let violated = Got::Error("liveness violated: Prop".into());
    assert_eq!(
        verdict(&models[0], &violated, Some(counts(2, 5, 2))).unwrap(),
        "SOUND (TLC: success 2/5/2)"
    );
    // the counts of the search are TLC's whatever the verdict
    assert_eq!(
        verdict(&models[0], &violated, Some(counts(400, 500, 600))).unwrap(),
        "FAIL"
    );
    assert_eq!(verdict(&models[0], &violated, None).unwrap(), "FAIL");
    // TLC's own verdict is known to be wrong, so it never passes
    let ok = Got::Success(counts(2, 5, 2));
    assert_eq!(
        verdict(&models[0], &ok, Some(counts(2, 5, 2))).unwrap(),
        "FAIL (TLC's known-wrong answer, symmetry_liveness)"
    );
    let fair = Got::Success(counts(4, 8, 3));
    assert_eq!(
        verdict(&models[1], &fair, Some(counts(4, 8, 3))).unwrap(),
        "SOUND (TLC: liveness failure: Prop)"
    );
    assert_eq!(
        verdict(&models[1], &violated, Some(counts(4, 8, 3))).unwrap(),
        "FAIL (TLC's known-wrong answer, symmetry_liveness)"
    );
    let off = Got::Success(counts(4, 9, 3));
    assert_eq!(
        verdict(&models[1], &off, Some(counts(4, 9, 3))).unwrap(),
        "FAIL"
    );
    assert!(
        verdict(&models[2], &violated, None)
            .unwrap_err()
            .contains("soundResult \"fine\" is not a verdict")
    );
    // a sound answer agrees with TLC on its counts, so a soundResult without all three is an error
    assert_eq!(models[3].counts, None);
    assert!(
        verdict(&models[3], &fair, Some(counts(4, 8, 3)))
            .unwrap_err()
            .contains("SymFairExit.cfg: a soundResult needs the manifest's distinctStates")
    );
    // a soundResult must name a TLC bug docs/tlc-compatibility.md documents
    assert!(
        verdict(&models[4], &violated, Some(counts(2, 5, 2)))
            .unwrap_err()
            .contains("no TLC soundness bug")
    );
}
