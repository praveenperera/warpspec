use super::*;
use crate::bench::cli::Exited;
use serde_json::{Value, json};

fn process(report: &Value) -> Capture {
    Capture::Exited(Exited {
        code: serde_json::from_value(report["exit_code"].clone()).unwrap(),
        stdout: report.to_string(),
        wall: Duration::from_millis(12),
        peak_rss: Bytes(4096),
    })
}

fn check(words: u32) -> Value {
    json!({
        "schema_version":1,"version":"0.5.0","result":"ok","exit_code":0,
        "threads":1,"cpu_backend":"jit",
        "compile":{"outcome":"compiled","reason":null,"state":{"words":words,"actions":3}},
        "stats":{"generated":3,"distinct":2,"depth":2},
        "simulation":null,"violation":null,"trace":null,"error":null,
        "timings":{"run_s":0.001,"total_s":0.01}
    })
}

fn build() -> Value {
    let mut r = check(1);
    r["result"] = json!("built");
    r["stats"] = Value::Null;
    r
}

fn automatic() -> Value {
    let mut r = check(1);
    r["cpu_backend"] = json!("interp");
    r["compile"] = Value::Null;
    r["speculative"] = json!("tier0");
    r
}

fn parse(build: Value, run: Value, auto: Value) -> Receipts {
    Receipts::parse(&process(&build), &process(&run), &process(&auto)).unwrap()
}

fn compiled(words: u32) -> Receipts {
    parse(build(), check(words), automatic())
}

fn rejected(candidate: &Receipts, expected: Change) {
    let change = compare_completion(Some(&compiled(1)), Some(candidate));
    assert_eq!(change, expected);
    assert!(!empty().accepts("model", change, Some(candidate)));
}

fn empty() -> Ledger {
    Ledger::parse(include_str!(
        "../../../specs/completion/accepted-losses.toml"
    ))
    .unwrap()
}

fn refusal(build_only: bool) -> Value {
    let mut r = build();
    r["result"] = json!("stopped");
    r["cpu_backend"] = Value::Null;
    r["threads"] = Value::Null;
    r["compile"] = Value::Null;
    r["exit_code"] = json!(1);
    let prefix = if build_only {
        "--build-only built nothing: "
    } else {
        ""
    };
    r["error"] = json!({"kind":"generation","reason":"unsupported",
        "message":format!("{prefix}startup kept a lazy function or filter, which lives in one machine")});
    r
}

fn trap() -> Receipts {
    let mut r = build();
    r["result"] = json!("stopped");
    r["exit_code"] = json!(1);
    r["compile"] = json!({"outcome":"trapped","reason":"mixed_kinds","stage":"next","state":null});
    r["error"] = json!({"kind":"runner","reason":"unsupported","message":"opaque"});
    r["compiled_bfs"] = json!({"distinct":1,"generated":1,"depth":1});
    parse(build(), r, automatic())
}

#[test]
fn typed_refusals_use_the_reported_reason_and_require_a_matching_stop() {
    let mut r = refusal(false);
    r["compile"] = json!({"outcome":"declined","reason":"startup_admission","state":null});
    r["error"]["message"] = json!("opaque");
    let candidate = parse(r.clone(), r.clone(), automatic());
    assert_eq!(
        candidate.completion(),
        &Completion::Fallback(Cause::Declined(DeclineKind::StartupAdmission))
    );
    rejected(&candidate, Change::Lost);
    let mut unclassified = r.clone();
    unclassified["compile"] = json!({"outcome":"not_attempted","reason":null,"state":null});
    rejected(&parse(unclassified, r.clone(), automatic()), Change::Lost);
    r["compile"] = json!({"outcome":"limit","reason":null,"state":null});
    let error =
        Receipts::parse(&process(&build()), &process(&r), &process(&automatic())).unwrap_err();
    assert_eq!(
        format!("{error:#}"),
        "forced search: compile outcome disagrees with forced stop"
    );
    r["error"] = json!({"kind":"capacity","message":"opaque"});
    let limited = parse(build(), r, automatic());
    assert_eq!(limited.completion(), &Completion::Fallback(Cause::Limit));
    rejected(&limited, Change::Lost);
}

/// `--build-only` reports a limit as a refusal, and only a search reports it as capacity
#[test]
fn a_resource_limit_is_one_cause_in_both_forced_reports() {
    let limit = json!({"outcome":"limit","reason":"resource_limit","state":null});
    let mut built = refusal(true);
    built["compile"] = limit.clone();
    let mut run = refusal(false);
    run["compile"] = limit;
    let mut auto = automatic();
    auto["cpu_backend"] = json!("interp");
    auto["compile"] = Value::Null;
    auto["tier0"] = json!({"outcome":"fallback","fallback_kind":"declined"});
    let both = |run: &Value| Receipts::parse(&process(&built), &process(run), &process(&auto));
    assert!(both(&run).is_err());
    run["error"] = json!({"kind":"capacity","message":"9841 members are too large"});
    let receipts = both(&run).unwrap();
    assert_eq!(receipts.completion(), &Completion::Fallback(Cause::Limit));
    assert!(receipts.is_conclusive());
}

#[test]
fn a_gap_is_a_timeout_or_a_refusal_and_never_a_fault() {
    let mut fault = refusal(false);
    fault["error"] = json!({"kind":"runner","reason":"fault","message":"x"});
    for (capture, gap) in [
        (Capture::TimedOut, Some(Gap::Timeout)),
        (process(&refusal(false)), Some(Gap::Refusal)),
        (process(&fault), None),
        (process(&automatic()), None),
        (
            Capture::Faulted {
                detail: "signal".into(),
            },
            None,
        ),
    ] {
        assert_eq!(Gap::of(&capture), gap, "{capture:?}");
    }
}

#[test]
fn a_runner_stop_with_only_a_class_is_a_loss_and_not_missing_evidence() {
    for (class, error) in [
        (
            "encoding",
            json!({"kind":"encoding_overflow","message":"opaque"}),
        ),
        (
            "unsupported",
            json!({"kind":"runner","reason":"unsupported","message":"opaque"}),
        ),
        (
            "unsettled",
            json!({"kind":"runner","reason":"unsettled","message":"opaque"}),
        ),
    ] {
        let mut r = build();
        r["result"] = json!("stopped");
        r["exit_code"] = json!(1);
        r["compile"] = json!({"outcome":class,"reason":null,"state":{"words":1,"actions":1}});
        r["error"] = error;
        let stopped = parse(build(), r.clone(), automatic());
        rejected(&stopped, Change::Lost);
        let ledger = format!(
            "[[loss]]\ncase = \"x\"\nowner = \"o\"\nevidence = \"e\"\nexpires = \"0.6.0\"\n\
             cause = {{ stopped = \"{class}\" }}"
        );
        let ledger = Ledger::parse(&ledger).unwrap();
        assert!(ledger.accepts("x", Change::Lost, Some(&stopped)), "{class}");
        r["error"] = json!({"kind":"capacity","message":"opaque"});
        assert!(
            Receipts::parse(&process(&build()), &process(&r), &process(&automatic())).is_err(),
            "{class}"
        );
    }
}

#[test]
fn a_model_every_process_refuses_matches_only_another_refusal() {
    let refused = |kind: &str| {
        let mut r = refusal(false);
        r["compile"] = json!({"outcome":"not_attempted","reason":null,"state":null});
        r["error"] = json!({"kind":kind,"reason":"unsupported","message":"opaque"});
        r
    };
    let whole = || {
        parse(
            refused("runner"),
            refused("generation"),
            refused("generation"),
        )
    };
    let model = whole();
    assert_eq!(model.completion(), &Completion::Refused);
    assert!(model.automatic().is_none());
    assert_eq!(
        compare_completion(Some(&whole()), Some(&model)),
        Change::Same
    );
    rejected(&model, Change::Lost);
    let gained = |expected: &Expected| {
        compare_expected(
            Reference::Measured(Some(&model)),
            expected,
            Some(&compiled(1)),
        )
    };
    assert_eq!(gained(&success()), Change::Gained);
    assert_eq!(gained(&Expected::Safety), Change::AnswerChanged);
    // no answer is no evidence for the oracle, while a limit requires a compiled state
    assert_eq!(
        compare_expected(Reference::Unrecorded, &success(), Some(&model)),
        Change::Undecided
    );
    assert_eq!(
        compare_limit(Words::MIN, &success(), Some(&model)),
        Change::Lost
    );
    for (build, run, auto) in [
        (build(), check(1), refused("generation")),
        (refused("runner"), refusal(false), refused("generation")),
        (refused("runner"), refused("generation"), automatic()),
    ] {
        assert!(Receipts::parse(&process(&build), &process(&run), &process(&auto)).is_err());
    }
}

#[test]
fn forced_decline_is_lost_even_if_the_automatic_answer_matches() {
    let r = parse(refusal(true), refusal(false), automatic());
    assert_eq!(
        r.completion(),
        &Completion::Fallback(Cause::Declined(DeclineKind::LazyStartup))
    );
    rejected(&r, Change::Lost);
    assert_eq!(
        compare_completion(Some(&r), Some(&compiled(1))),
        Change::Gained
    );
}

#[test]
fn first_state_trap_after_a_successful_build_is_lost() {
    let r = trap();
    assert_eq!(
        r.completion(),
        &Completion::Fallback(Cause::Trapped(TrapReason::MixedKinds))
    );
    rejected(&r, Change::Lost);
}

#[test]
fn a_build_alone_cannot_answer_a_search() {
    let error = Receipts::parse(
        &process(&build()),
        &process(&build()),
        &process(&automatic()),
    )
    .unwrap_err();
    assert!(format!("{error:#}").contains("build-only report cannot answer"));
}

#[test]
fn one_more_word_is_wider_even_if_the_build_had_one_word() {
    let r = compiled(2);
    let change = Change::Wider {
        from: Words::MIN,
        to: Words::new(2).unwrap(),
    };
    rejected(&r, change);
    let ledger = exception("{ wider = { from = 1, to = 2 } }", "0.6.0");
    assert!(ledger.accepts("model", change, Some(&r)));
    let other = compiled(3);
    assert!(!ledger.accepts(
        "model",
        compare_completion(Some(&compiled(1)), Some(&other)),
        Some(&other)
    ));
}

#[test]
fn missing_case_is_undecided() {
    let r = compiled(1);
    for (a, b) in [(None, Some(&r)), (Some(&r), None), (None, None)] {
        let change = compare_completion(a, b);
        assert_eq!(change, Change::Undecided);
        assert!(!empty().accepts("model", change, b));
    }
}

#[test]
fn a_timeout_cannot_pass_on_either_side() {
    let late = || {
        Receipts::parse(
            &process(&build()),
            &Capture::TimedOut,
            &process(&automatic()),
        )
        .unwrap()
    };
    let r = late();
    assert_eq!(r.completion(), &Completion::TimedOut);
    rejected(&r, Change::Undecided);
    for (a, b) in [(late(), late()), (late(), compiled(1))] {
        let change = compare_completion(Some(&a), Some(&b));
        assert_eq!(change, Change::Undecided);
        assert!(!empty().accepts("model", change, Some(&b)));
    }
    let error =
        Receipts::parse(&process(&build()), &process(&check(1)), &Capture::TimedOut).unwrap_err();
    assert_eq!(format!("{error:#}"), "automatic search: timed out");
}

#[test]
fn truncated_json_is_missing_evidence() {
    let mut run = process(&check(1));
    let Capture::Exited(exited) = &mut run else {
        panic!("a finished process")
    };
    exited.stdout.pop();
    let r = Receipts::parse(&process(&build()), &run, &process(&automatic()));
    assert!(
        r.as_ref()
            .unwrap_err()
            .downcast_ref::<serde_json::Error>()
            .unwrap()
            .is_eof()
    );
    assert_eq!(
        compare_completion(Some(&compiled(1)), r.ok().as_ref()),
        Change::Undecided
    );
}

fn exception(cause: &str, expires: &str) -> Ledger {
    Ledger::parse(&format!(
        r#"[[loss]]
case = "model"
owner = "compiler"
evidence = "reproduction"
expires = "{expires}"
cause = {cause}
"#
    ))
    .unwrap()
}

#[test]
fn wrong_reason_case_or_expired_exception_cannot_cover_a_trap() {
    let candidate = trap();
    let correct = r#"{ trapped = "mixed_kinds" }"#;
    let ledger = exception(correct, "0.6.0");
    let passes = |l: &Ledger, name| l.accepts(name, Change::Lost, Some(&candidate));
    assert!(passes(&ledger, "model"));
    assert!(!passes(&ledger, "another"));
    assert!(!passes(&exception(correct, "0.5.0"), "model"));
    assert!(!passes(
        &exception(r#"{ trapped = "set_order" }"#, "0.6.0"),
        "model"
    ));
    assert!(!passes(
        &exception(r#"{ declined = "lazy_startup" }"#, "0.6.0"),
        "model"
    ));
    assert!(!ledger.accepts("model", Change::AnswerChanged, Some(&candidate)));
}

#[test]
fn automatic_engine_is_independent_and_answer_changes_take_precedence() {
    let a = compiled(1);
    let b = parse(build(), check(1), check(1));
    let (old, new) = (a.automatic().unwrap(), b.automatic().unwrap());
    assert_eq!(old.peak_rss, Bytes(4096));
    assert_eq!(old.wall, Duration::from_millis(12));
    assert_ne!(old.route, new.route);
    assert_eq!(compare_completion(Some(&a), Some(&b)), Change::Same);
    let mut wrong = automatic();
    wrong["stats"]["generated"] = json!(4);
    rejected(&parse(build(), check(2), wrong), Change::AnswerChanged);
}

#[test]
fn legacy_layout_requires_the_complete_format_and_known_version() {
    let mut report = check(1);
    report["compile"] = Value::Null;
    report["model"] =
        json!("2 words, 5 slots, 1 initial states, deadlock check true, 0 liveness checks");
    let r = parse(build(), report.clone(), automatic());
    assert_eq!(
        r.completion(),
        &Completion::Compiled {
            words: Words::new(2).unwrap(),
            actions: None
        }
    );
    report["model"] = json!("1 words, truncated");
    assert!(
        Receipts::parse(
            &process(&build()),
            &process(&report),
            &process(&automatic())
        )
        .is_err()
    );
}

#[test]
fn every_reduction_is_in_the_panel_with_its_config() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../specs/completion");
    let cases: BTreeMap<String, Case> =
        toml::from_str(include_str!("../../../specs/completion/cases.toml")).unwrap();
    let names: Vec<_> = cases.keys().map(String::as_str).collect();
    assert_eq!(
        names,
        [
            "BlockingQueueFair",
            "BlockingQueueSplit",
            "Eager",
            "Key2",
            "Key3",
            "Live2",
            "MCBakery",
            "ScaleConst"
        ]
    );
    for (name, case) in cases {
        assert!(
            dir.join("fixtures").join(format!("{name}.tla")).is_file(),
            "{name}"
        );
        assert!(
            dir.join("fixtures")
                .join(case.config.as_deref().unwrap_or("Check.cfg"))
                .is_file(),
            "{name}"
        );
    }
}

#[test]
fn unknown_decline_and_contradictory_build_fail_closed() {
    let r = parse(build(), refusal(false), automatic());
    rejected(&r, Change::Undecided);
    let mut unknown = refusal(true);
    unknown["error"]["message"] = json!("--build-only built nothing: unrecognized");
    let error = Receipts::parse(
        &process(&unknown),
        &process(&refusal(false)),
        &process(&automatic()),
    )
    .unwrap_err();
    assert_eq!(format!("{error:#}"), "forced build: unknown legacy decline");
}

fn settled() -> Receipts {
    let mut r = check(1);
    r["cpu_backend"] = Value::Null;
    r["threads"] = Value::Null;
    r["compile"] = Value::Null;
    parse(r.clone(), r.clone(), r)
}

#[test]
fn startup_answers_match_each_other_and_lose_to_a_compiled_model() {
    let r = settled();
    assert_eq!(r.completion(), &Completion::Settled);
    assert_eq!(r.automatic().unwrap().route, Route::Startup);
    assert_eq!(compare_completion(Some(&r), Some(&r)), Change::Same);
    rejected(&r, Change::Lost);
}

fn success() -> Expected {
    Expected::Success(SearchTotals {
        distinct: 2,
        generated: 3,
        depth: 2,
    })
}

/// A model the baseline compiles into one word, which `candidate` runs as the panel's row
fn row(candidate: Option<&Receipts>) -> (Change, bool) {
    grade(&empty(), "model", &success(), Some(&compiled(1)), candidate)
}

#[test]
fn known_bad_candidates_fail_their_panel_row() {
    assert_eq!(row(Some(&compiled(1))), (Change::Same, true));
    // the automatic answer is right in both, which is how a silent fallback passes a check
    // that reads only the answer
    let fallback = parse(refusal(true), refusal(false), automatic());
    assert_eq!(row(Some(&fallback)), (Change::Lost, false));
    assert_eq!(row(Some(&trap())), (Change::Lost, false));
    let late = Receipts::parse(
        &process(&build()),
        &Capture::TimedOut,
        &process(&automatic()),
    );
    assert_eq!(row(late.ok().as_ref()), (Change::Undecided, false));
    assert_eq!(row(None), (Change::Undecided, false));
    let mut wrong = automatic();
    wrong["stats"]["distinct"] = json!(1);
    let wrong = parse(build(), check(1), wrong);
    assert_eq!(row(Some(&wrong)), (Change::AnswerChanged, false));
}

#[test]
fn a_wrong_answer_both_binaries_give_fails() {
    let mut r = check(1);
    r["stats"]["distinct"] = json!(1);
    let same = || parse(build(), r.clone(), r.clone());
    let (a, b) = (same(), same());
    assert_eq!(compare_completion(Some(&a), Some(&b)), Change::Same);
    assert_eq!(
        compare_expected(Reference::Measured(Some(&a)), &success(), Some(&b)),
        Change::AnswerChanged
    );
}

#[test]
fn an_answer_with_nothing_to_check_it_is_undecided() {
    let r = compiled(1);
    let alone = |expected: &Expected| compare_expected(Reference::Unrecorded, expected, Some(&r));
    assert_eq!(alone(&success()), Change::Same);
    assert_eq!(alone(&Expected::Safety), Change::AnswerChanged);
    assert_eq!(alone(&Expected::Timeout), Change::Undecided);
    assert_eq!(
        compare_expected(
            Reference::Measured(Some(&compiled(1))),
            &Expected::Timeout,
            Some(&r)
        ),
        Change::Same
    );
}

#[test]
fn only_a_variable_success_may_change_its_counts() {
    let mut r = check(1);
    r["stats"]["generated"] = json!(9);
    let b = parse(build(), r.clone(), r);
    let a = compiled(1);
    let against = |expected| compare_expected(Reference::Measured(Some(&a)), expected, Some(&b));
    assert_eq!(against(&Expected::VariableSuccess), Change::Same);
    assert_eq!(against(&Expected::Timeout), Change::AnswerChanged);
}

#[test]
fn a_reviewed_limit_needs_a_compiled_state_within_it() {
    let one = Words::MIN;
    let limit = |r: &Receipts| compare_limit(one, &success(), Some(r));
    assert_eq!(limit(&compiled(1)), Change::Same);
    let to = Words::new(2).unwrap();
    assert_eq!(limit(&compiled(2)), Change::Wider { from: one, to });
    assert_eq!(limit(&trap()), Change::Lost);
    assert_eq!(limit(&settled()), Change::Lost);
    assert_eq!(compare_limit(one, &success(), None), Change::Undecided);
}

fn search(report: &Value) -> SearchReceipt {
    SearchReceipt::parse(&process(report)).unwrap()
}

#[test]
fn a_diagnostic_search_needs_the_named_engine_and_the_answer() {
    let on = |engine, r: &SearchReceipt| {
        compare_search(engine, Reference::Unrecorded, &success(), Some(r))
    };
    let jit = search(&check(1));
    assert_eq!(on(Required::Jit, &jit), Change::Same);
    assert_eq!(on(Required::Interp, &jit), Change::Lost);
    let raced = search(&automatic());
    assert_eq!(on(Required::Jit, &raced), Change::Lost);
    assert_eq!(on(Required::Interp, &raced), Change::Lost);
    let mut wrong = check(1);
    wrong["stats"]["depth"] = json!(1);
    assert_eq!(on(Required::Jit, &search(&wrong)), Change::AnswerChanged);
    let missing: Option<&SearchReceipt> = None;
    assert_eq!(
        compare_search(
            Required::Jit,
            Reference::Measured(missing),
            &success(),
            Some(&jit)
        ),
        Change::Undecided
    );
}

#[test]
fn a_race_winner_is_no_dispatch_loss_but_a_takeover_is() {
    let jit = search(&check(1)).route;
    let mut report = check(1);
    report["cpu_backend"] = json!("interp");
    report["tier0"] = json!({"outcome":"fallback","fallback_kind":"declined"});
    let takeover = search(&report).route;
    assert_eq!(
        compare_dispatch(jit, search(&automatic()).route),
        Change::Same
    );
    assert_eq!(compare_dispatch(jit, takeover), Change::Lost);
    assert_eq!(compare_dispatch(jit, Route::Startup), Change::Lost);
    assert_eq!(compare_dispatch(takeover, jit), Change::Gained);
    assert_eq!(compare_dispatch(takeover, takeover), Change::Same);
}

#[test]
fn the_cold_default_keeps_the_race_the_diagnostic_run_turns_off() {
    let probe = Probe {
        bin: Path::new("/bin/warpspec"),
        spec: Path::new("/m/It's.tla"),
        cfg: Path::new("/m/M.cfg"),
        limit: Duration::from_secs(1),
        flags: &["--continue"],
        folder: None,
    };
    let tier0 = |mode| {
        probe
            .command(mode)
            .get_envs()
            .find(|(name, _)| *name == "WARPSPEC_TIER0")
            .and_then(|(_, value)| value.map(|v| v.to_owned()))
    };
    assert_eq!(tier0(Mode::Auto), None);
    assert_eq!(tier0(Mode::Diagnostic), Some("off".into()));
    assert_eq!(
        probe.repro(Mode::Diagnostic),
        "WARPSPEC_TIER0=off WARPSPEC_NO_GPU=1 '/bin/warpspec' 'check' '/m/It'\\''s.tla' \
         '/m/M.cfg' '--json' '--cpu' '--cpu-backend' 'auto' '--threads' '1' '--continue' \
         '--no-cache'"
    );
    assert!(
        probe
            .repro(Mode::Build)
            .ends_with("'--build-only' '--cache-dir' \"$(mktemp -d)\"")
    );
}
