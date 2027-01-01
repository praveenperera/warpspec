use super::*;
use crate::bench::cli::Exited;
use serde_json::{Value, json};

fn process(report: &Value) -> Exited {
    Exited {
        code: serde_json::from_value(report["exit_code"].clone()).unwrap(),
        stdout: report.to_string(),
        wall: Duration::from_millis(12),
        peak_rss: Bytes(4096),
    }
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
        error.to_string(),
        "compile outcome disagrees with forced stop"
    );
    r["error"] = json!({"kind":"capacity","message":"opaque"});
    let limited = parse(build(), r, automatic());
    assert_eq!(limited.completion(), &Completion::Fallback(Cause::Limit));
    rejected(&limited, Change::Lost);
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
    assert!(
        error
            .to_string()
            .contains("build-only report cannot answer")
    );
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
fn both_timed_out_cannot_pass() {
    let mut r = compiled(1);
    r.run.completion = Completion::TimedOut;
    let change = compare_completion(Some(&r), Some(&r));
    assert_eq!(change, Change::Undecided);
    assert!(!empty().accepts("model", change, Some(&r)));
}

#[test]
fn truncated_json_is_missing_evidence() {
    let mut run = process(&check(1));
    run.stdout.pop();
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
    assert_eq!(a.auto.peak_rss, Bytes(4096));
    assert_eq!(a.auto.wall, Duration::from_millis(12));
    assert_ne!(a.auto.engine, b.auto.engine);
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
    assert_eq!(error.to_string(), "unknown legacy decline");
}
