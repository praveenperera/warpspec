//! `cargo xtask bench cli` and `bench jit-coverage`: the report parser against reports the two
//! versions printed, the comparison and gate rules, and whole runs with fake binaries whose
//! reports carry the clocks under test

use std::collections::BTreeMap;
use std::fs;
use std::num::{NonZeroU32, NonZeroU64};
use std::ops::ControlFlow;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use tempfile::TempDir;
use warpspec_abi::wire::{StopDisposition, StopTag};
use xtask::bench::cli::{
    BaselineArgs, BusyPhase, Bytes, CaseSet, CheckReport, CliBenchArgs, CliRun, Comparison,
    Coverage, CpuEngine, EngineClass, EngineOutcome, EngineTotals, Exited, FallbackKind,
    GateFailure, HostIdleDecision, InterpRole, Limits, Metric, Observed, Pair, ProcessSample,
    Ratios, RunGroup, RunLoadTracker, SearchTotals, Spread, Stop, Suite, Totals, TraceDigest,
    Verdict, Violation, Waited, WalkTotals, check_host_idle, coverage, finish_after_run, judge,
    measure, run_with_idle_gate, settle,
};
use xtask::bench::host::{IdleGate, LoadAvg, RepoRoot};

fn repo() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
}

/// A report `warpspec check --json` printed, with its trace cut to two states
fn fixture(name: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/bench/{name}"));
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

fn exited(report: &Value) -> Exited {
    Exited {
        code: i32::try_from(report["exit_code"].as_i64().unwrap()).unwrap(),
        stdout: format!("{report}\n"),
        wall: Duration::from_millis(900),
        peak_rss: Bytes(7 << 20),
    }
}

fn ran(report: &Value) -> CliRun {
    match CheckReport::parse(&exited(report)).unwrap() {
        CheckReport::Ran(run) => *run,
        other => panic!("not a run: {other:?}"),
    }
}

#[test]
fn both_versions_passing_reports_parse_to_one_answer() {
    let old = ran(&fixture("v0.4.0-pass.json"));
    let new = ran(&fixture("master-pass.json"));
    assert_eq!(
        (old.version.as_str(), old.engine),
        ("0.4.0", CpuEngine::Jit)
    );
    assert_eq!(
        (new.version.as_str(), new.engine),
        ("0.5.0", CpuEngine::Jit)
    );
    assert_eq!(old.answer, new.answer);
    assert_eq!(old.answer.result, Verdict::Ok);
    assert_eq!(
        old.answer.totals,
        Some(Totals::Search(SearchTotals {
            distinct: 226_981,
            generated: 896_762,
            depth: 181,
        }))
    );
    assert_eq!(old.threads.get(), 2);
    assert_eq!(old.wall, Duration::from_millis(900));
    assert_eq!(old.peak_rss, Bytes(7 << 20));
}

#[test]
fn a_stopped_searchs_totals_and_trace_match_across_versions() {
    let raw = fixture("v0.4.0-violation.json");
    // v0.4.0 leaves stats null here, so its totals come from compiled_bfs
    assert!(raw["stats"].is_null());
    let (old, new) = (ran(&raw), ran(&fixture("master-violation.json")));
    assert_eq!(old.answer, new.answer);
    assert_eq!(
        old.answer.violation,
        Some(Violation {
            property: "NotReached".into(),
            kind: None,
        })
    );
    assert_eq!(
        old.answer.totals,
        Some(Totals::Search(SearchTotals {
            distinct: 192_016,
            generated: 192_016,
            depth: 3001,
        }))
    );
    assert_eq!(old.answer.trace, Some(failure_trace(1)));

    // one changed value in the trace is a different answer
    let mut wrong = raw;
    wrong["trace"][1]["tla"]["lane"] = json!("17");
    assert_ne!(ran(&wrong).answer, new.answer);
}

#[test]
fn walks_parse_without_the_count_the_versions_define_apart() {
    let (old, new) = (fixture("v0.4.0-walks.json"), fixture("master-walks.json"));
    assert_ne!(
        old["simulation"]["states_generated"],
        new["simulation"]["states_generated"]
    );
    let old = ran(&old);
    assert_eq!(old.answer, ran(&new).answer);
    assert_eq!(
        old.answer.totals,
        Some(Totals::Walks(WalkTotals {
            traces_completed: 200,
            max_depth_reached: 100,
        }))
    );
}

#[test]
fn the_compile_clock_is_the_time_outside_the_run() {
    let mut report = fixture("master-pass.json");
    // search_s also covers compilation on this version, so it must not be read as the search
    report["timings"] =
        json!({"generate_s": 0, "build_s": 0, "run_s": 0.25, "search_s": 1.9, "total_s": 2.0});
    let run = ran(&report);
    assert_eq!(run.search, Duration::from_millis(250));
    assert_eq!(run.compile, Duration::from_millis(1750));

    report["timings"]["total_s"] = json!(0.1);
    assert!(CheckReport::parse(&exited(&report)).is_err());
}

#[test]
fn a_missing_field_is_an_error_and_never_a_zero() {
    let report = fixture("master-pass.json");
    let drops: [&[&str]; 11] = [
        &["version"],
        &["result"],
        &["exit_code"],
        &["cpu_backend"],
        &["threads"],
        &["stats"],
        &["stats", "distinct"],
        &["stats", "generated"],
        &["stats", "depth"],
        &["timings", "run_s"],
        &["timings", "total_s"],
    ];
    for path in drops {
        let mut process = exited(&report);
        let mut cut = report.clone();
        let (field, parents) = path.split_last().unwrap();
        let mut at = &mut cut;
        for parent in parents {
            at = &mut at[parent];
        }

        assert!(at.as_object_mut().unwrap().remove(*field).is_some());
        process.stdout = cut.to_string();
        assert!(CheckReport::parse(&process).is_err(), "{path:?}");
    }

    let mut process = exited(&report);
    process.code = 12;
    assert!(
        CheckReport::parse(&process).is_err(),
        "the exit codes disagree"
    );
}

#[test]
fn other_engines_and_stops_are_not_jit_runs() {
    assert_eq!(
        ran(&fixture("v0.4.0-interp.json")).engine,
        CpuEngine::Interp(InterpRole::Chosen)
    );
    assert_eq!(
        ran(&fixture("master-interp.json")).engine,
        CpuEngine::Interp(InterpRole::Chosen)
    );
    // an adopted interpreter probe answered, whatever backend the report names
    let mut probe = fixture("master-pass.json");
    probe["speculative"] = json!("tier0");
    assert_eq!(
        ran(&probe).engine,
        CpuEngine::Interp(InterpRole::RaceWinner)
    );

    let mut settled = fixture("master-pass.json");
    settled["cpu_backend"] = Value::Null;
    assert!(matches!(
        CheckReport::parse(&exited(&settled)).unwrap(),
        CheckReport::Settled(_)
    ));
    match CheckReport::parse(&exited(&fixture("master-stopped.json"))).unwrap() {
        CheckReport::Stopped(stop) => {
            assert_eq!(stop.tag, StopTag::Reason(StopDisposition::Unsupported));
            assert!(!stop.message.is_empty());
        }
        other => panic!("not a stop: {other:?}"),
    }
}

#[test]
fn takeovers_are_classed_by_the_typed_field_alone() {
    let schema: Value = serde_json::from_str(
        &fs::read_to_string(repo().join("docs/schema/check-v1.json")).unwrap(),
    )
    .unwrap();
    let kinds = [
        ("declined", FallbackKind::Declined),
        ("unsupported", FallbackKind::Unsupported),
        ("unsettled", FallbackKind::Unsettled),
        ("encoding", FallbackKind::Encoding),
        ("limit", FallbackKind::Limit),
    ];
    assert_eq!(
        schema["properties"]["tier0"]["properties"]["fallback_kind"]["enum"],
        json!(kinds.map(|(wire, _)| wire))
    );
    let mut report = fixture("master-interp.json");
    for (wire, kind) in kinds {
        report["tier0"] = json!({
            "outcome":"fallback","reason":"limit encoding","fallback_kind":wire,"seconds":0.1
        });
        let engine = CpuEngine::Interp(InterpRole::Fallback(Some(kind)));
        assert_eq!(ran(&report).engine, engine);
        // the check took the probe's answer in place of a declined compiled search
        report["speculative"] = json!("tier0");
        assert_eq!(ran(&report).engine, engine);
        report.as_object_mut().unwrap().remove("speculative");
    }

    // a report from before the field has the outcome and no class
    report["tier0"] = json!({"outcome":"fallback","reason":"encoding","seconds":0.1});
    assert_eq!(
        ran(&report).engine,
        CpuEngine::Interp(InterpRole::Fallback(None))
    );
    report["cpu_backend"] = json!("jit");
    assert!(CheckReport::parse(&exited(&report)).is_err());
    report["cpu_backend"] = json!("interp");
    report["tier0"]["fallback_kind"] = json!("guessed");
    assert!(CheckReport::parse(&exited(&report)).is_err());
}

#[test]
fn engine_totals_count_every_model_once() {
    let interp = |role| EngineOutcome::Ran(CpuEngine::Interp(role));
    let encoding = InterpRole::Fallback(Some(FallbackKind::Encoding));
    let refusal = |tag| EngineOutcome::Stopped(Stop { tag, ..stop_data() });
    let totals: EngineTotals = [
        EngineOutcome::Ran(CpuEngine::Jit),
        EngineOutcome::Ran(CpuEngine::Rustc),
        interp(InterpRole::Chosen),
        interp(InterpRole::RaceWinner),
        interp(encoding),
        interp(encoding),
        interp(InterpRole::Fallback(None)),
        EngineOutcome::Settled,
        refusal(StopTag::Declined),
        refusal(StopTag::Reason(StopDisposition::Unsettled)),
        refusal(StopTag::Reason(StopDisposition::Fault)),
        EngineOutcome::TimedOut,
        EngineOutcome::Faulted("crash".into()),
    ]
    .into_iter()
    .collect();
    assert_eq!(totals.models(), 13);
    assert_eq!(totals.of(EngineClass::Compiled), 2);
    assert_eq!(
        totals.of(EngineClass::Fallback(Some(FallbackKind::Limit))),
        0
    );
    assert_eq!(
        totals.to_string(),
        "13 models: 2 compiled, 1 interp, 1 race_winner, 1 fallback:unreported, \
         2 fallback:encoding, 1 settled, 2 refused, 1 stopped, 1 timed_out, 1 faulted"
    );
}

/// The one behavior of DeepFailure that ends at `last`, from the spec's own rule: `lane` moves
/// on by one each step and reaches 7 at step 3000
fn failure_trace(last: u32) -> TraceDigest {
    let states: Vec<(&str, BTreeMap<String, String>)> = (0..=last)
        .map(|step| {
            let action = if step == 0 {
                "Initial predicate"
            } else {
                "Next"
            };
            let lane = (7 + 64 * 47 - 3000 + step) % 64;
            let vars = [("lane", lane), ("step", step)];
            (
                action,
                vars.map(|(k, v)| (k.to_owned(), v.to_string())).into(),
            )
        })
        .collect();
    TraceDigest::of(states.iter().map(|(action, vars)| (*action, vars)))
}

fn cases() -> CaseSet {
    CaseSet::load(repo(), &repo().join("specs/bench/cases.toml")).unwrap()
}

#[test]
fn the_checked_in_cases_load_and_hold_the_deep_trace() {
    let set = cases();
    let names: Vec<&str> = set.cases.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "grid",
            "paxos-commit",
            "ewd998",
            "lamport-mutex",
            "view",
            "symmetry",
            "compact",
            "spill",
            "liveness",
            "simulation",
            "deep-failure",
            "wide-row",
            "tiny-levels",
        ]
    );
    let deep = set.cases.iter().find(|c| c.name.as_str() == "deep-failure");
    assert_eq!(deep.unwrap().expect.trace, Some(failure_trace(3000)));
}

const ONE_CASE: &str = r#"
[[case]]
name = "grid"
spec = "Grid.tla"
cfg = "Grid.cfg"
quick = true
[case.expect]
result = "ok"
exit_code = 0
totals = { distinct = 226981, generated = 896762, depth = 181 }
"#;

#[test]
fn bad_case_files_are_refused() {
    let dir = TempDir::new().unwrap();
    let file = dir.path().join("cases.toml");
    let load = |text: &str| {
        fs::write(&file, text).unwrap();
        CaseSet::load(dir.path(), &file).map_err(|e| format!("{e:#}"))
    };
    let missing = load(ONE_CASE).unwrap_err();
    assert!(missing.contains("Grid.tla, which is missing"), "{missing}");
    fs::write(dir.path().join("Grid.tla"), "").unwrap();
    fs::write(dir.path().join("Grid.cfg"), "").unwrap();
    assert_eq!(load(ONE_CASE).unwrap().cases.len(), 1);

    let twice = load(&format!("{ONE_CASE}{ONE_CASE}")).unwrap_err();
    assert!(twice.contains("two cases are named grid"), "{twice}");
    assert!(load(&ONE_CASE.replace("depth = 181", "deep = 181")).is_err());
    for cfg in [
        "corpus/examples/specifications/MC.cfg",
        "specs/regress/../../corpus/examples/MC.cfg",
        "specs/bench/Grid.cfg",
        "specs/regress/*.cfg",
    ] {
        let error = load(&format!(
            "{ONE_CASE}[[jit_exception]]\ncfg = \"{cfg}\"\nreason = \"unsupported\""
        ))
        .unwrap_err();
        assert!(
            error.contains("require a fixture under specs/regress/"),
            "{error}"
        );
    }
    fs::create_dir_all(dir.path().join("specs/regress")).unwrap();
    fs::write(dir.path().join("specs/regress/Grid.cfg"), "").unwrap();
    fs::create_dir_all(dir.path().join("corpus/examples")).unwrap();
    fs::write(dir.path().join("corpus/examples/Grid.tla"), "").unwrap();
    let mixed = ONE_CASE
        .replace("Grid.cfg", "specs/regress/Grid.cfg")
        .replace("Grid.tla", "corpus/examples/Grid.tla");
    let error = load(&format!(
        "{mixed}[[jit_exception]]\ncfg = \"specs/regress/Grid.cfg\"\nreason = \"unsupported\""
    ))
    .unwrap_err();
    assert!(error.contains("external regression fixture"), "{error}");
    let silent =
        format!("{ONE_CASE}[[jit_exception]]\ncfg = \"specs/regress/Grid.cfg\"\nreason = \" \"\n");
    let silent = load(&silent).unwrap_err();
    assert!(silent.contains("needs a reason"), "{silent}");
}

fn jit(report: &Value) -> Observed {
    Observed::Jit(Box::new(ran(report)))
}

fn interp(report: &Value) -> Observed {
    Observed::OtherEngine {
        engine: CpuEngine::Interp(InterpRole::Chosen),
        answer: Box::new(ran(report).answer),
    }
}

fn stop_data() -> Stop {
    Stop {
        tag: StopTag::Reason(StopDisposition::Unsupported),
        message: "unsupported".into(),
    }
}

fn stop() -> EngineOutcome {
    EngineOutcome::Stopped(stop_data())
}

#[test]
fn a_round_is_timed_only_when_both_give_the_expected_answer_on_the_jit() {
    let (old, new) = (fixture("v0.4.0-pass.json"), fixture("master-pass.json"));
    let expect = ran(&old).answer;
    let round = |candidate| Pair {
        baseline: jit(&old),
        candidate,
    };
    assert!(matches!(
        settle(&expect, round(jit(&new))).unwrap(),
        ControlFlow::Continue(_)
    ));

    let mut off = new.clone();
    off["stats"]["generated"] = json!(896_763);
    match settle(&expect, round(jit(&off))).unwrap() {
        ControlFlow::Break(Comparison::AnswerDiffers {
            baseline,
            candidate,
        }) => {
            assert_eq!(baseline, expect);
            assert_eq!(candidate, ran(&off).answer);
        }
        other => panic!("{other:?}"),
    }

    // two binaries that agree are still wrong when the case expects something else
    let mut wrong = expect.clone();
    wrong.totals = Some(Totals::Search(SearchTotals {
        distinct: 1,
        generated: 896_762,
        depth: 181,
    }));
    assert!(matches!(
        settle(&wrong, round(jit(&new))).unwrap(),
        ControlFlow::Break(Comparison::AnswerDiffers { .. })
    ));

    let interp_outcome = EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen));
    match settle(&expect, round(interp(&new))).unwrap() {
        ControlFlow::Break(Comparison::EngineLost { was, now }) => {
            assert_eq!((was, now), (CpuEngine::Jit, interp_outcome));
        }
        other => panic!("{other:?}"),
    }

    let no_baseline = Pair {
        baseline: Observed::Stopped(stop_data()),
        candidate: jit(&new),
    };
    assert!(settle(&expect, no_baseline).is_err());
}

const LIMITS: Limits = Limits {
    max_search_ratio: 1.10,
    max_rss_ratio: 1.10,
    max_compile_ratio: 1.25,
};

fn ms(samples: &[u64]) -> Spread<Duration> {
    Spread::of(samples.iter().copied().map(Duration::from_millis).collect()).unwrap()
}

fn same<T: Copy>(both: T) -> Pair<T> {
    Pair {
        baseline: both,
        candidate: both,
    }
}

fn warm(threads: u32, baseline: &[u64], candidate: &[u64]) -> RunGroup {
    let search = Pair {
        baseline: ms(baseline),
        candidate: ms(candidate),
    };
    RunGroup {
        threads: NonZeroU32::new(threads).unwrap(),
        search,
        wall: search,
        peak_rss: same(Spread::of(vec![Bytes(100)]).unwrap()),
    }
}

fn failures(ratios: Ratios) -> Vec<GateFailure> {
    judge(&cases().cases[0], &Comparison::Measured(ratios), &LIMITS)
}

fn over(failures: &[GateFailure]) -> Vec<(Metric, Option<u32>)> {
    failures
        .iter()
        .filter_map(|f| match f {
            GateFailure::OverLimit {
                metric, threads, ..
            } => Some((*metric, threads.map(NonZeroU32::get))),
            _ => None,
        })
        .collect()
}

#[test]
fn spreads_take_the_median_and_range() {
    let odd = ms(&[30, 10, 20]);
    assert_eq!(odd, ms(&[10, 20, 30]));
    assert_eq!(odd.median, Duration::from_millis(20));
    assert_eq!(ms(&[10, 20, 40, 50]).median, Duration::from_millis(30));
    assert_eq!(Spread::<Duration>::of(Vec::new()), None);
}

#[test]
fn a_time_over_its_limit_fails_only_outside_the_spread() {
    let one = |baseline: &[u64], candidate: &[u64]| {
        over(&failures(Ratios {
            cold: Box::new(warm(4, &[100], &[100])),
            compile: same(ms(&[100])),
            warm: vec![warm(1, baseline, candidate)],
        }))
    };
    let both = [(Metric::Search, Some(1)), (Metric::Wall, Some(1))];
    assert_eq!(one(&[98, 100, 102], &[118, 120, 122]), both);
    // the medians are 1.20x apart, but each lies in the other's range
    assert_eq!(one(&[90, 100, 125], &[95, 120, 130]), []);
    // outside the spread, but inside the limit
    assert_eq!(one(&[99, 100, 101], &[107, 108, 109]), []);
    // twice as long, but only 2 ms
    assert_eq!(one(&[2, 2, 2], &[4, 4, 4]), []);
}

#[test]
fn memory_and_cold_compile_have_their_own_limits() {
    let mut runs = warm(8, &[100], &[100]);
    let ratios = |runs: &RunGroup, compile: u64| Ratios {
        cold: Box::new(warm(4, &[100], &[100])),
        compile: Pair {
            baseline: ms(&[100]),
            candidate: ms(&[compile]),
        },
        warm: vec![runs.clone()],
    };
    assert_eq!(over(&failures(ratios(&runs, 125))), []);
    assert_eq!(
        over(&failures(ratios(&runs, 126))),
        [(Metric::ColdCompile, None)]
    );
    runs.peak_rss.candidate = Spread::of(vec![Bytes(110)]).unwrap();
    assert_eq!(over(&failures(ratios(&runs, 100))), []);
    runs.peak_rss.candidate = Spread::of(vec![Bytes(111)]).unwrap();
    assert_eq!(
        over(&failures(ratios(&runs, 100))),
        [(Metric::PeakRss, Some(8))]
    );
}

#[test]
fn more_threads_may_not_slow_a_search_over_50_ms() {
    let scaling = |one: &[u64], eight: &[u64]| {
        let ratios = Ratios {
            cold: Box::new(warm(4, &[100], &[100])),
            compile: same(ms(&[100])),
            // the baseline is as slow, so only the scaling rule can fail
            warm: vec![warm(1, one, one), warm(8, eight, eight)],
        };
        failures(ratios)
    };
    match scaling(&[370], &[1300]).as_slice() {
        [
            GateFailure::Scaling {
                few,
                many,
                few_s,
                many_s,
            },
        ] => {
            assert_eq!((few.get(), many.get()), (1, 8));
            assert_eq!((*few_s, *many_s), (0.37, 1.3));
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(scaling(&[130], &[40]), []);
    // slower, but the search is too short to matter
    assert_eq!(scaling(&[10], &[49]), []);
    // short alone, long with more threads
    assert_eq!(scaling(&[40], &[400]).len(), 1);
}

#[test]
fn relative_scaling_needs_a_meaningful_baseline_and_tolerates_ten_percent() {
    let scaling = |one, four, new_one, new_four| {
        let result = failures(Ratios {
            cold: Box::new(warm(4, &[100], &[100])),
            compile: same(ms(&[100])),
            warm: vec![warm(1, &[one], &[new_one]), warm(4, &[four], &[new_four])],
        });
        result
            .into_iter()
            .find(|f| matches!(f, GateFailure::RelativeScaling { .. }))
    };
    assert_eq!(scaling(1000, 400, 800, 500), None);
    assert_eq!(scaling(2999, 2000, 2400, 2100), None);
    assert_eq!(scaling(3000, 2000, 2970, 2200), None);
    assert_eq!(scaling(3000, 2000, 2600, 2000), None);
    assert_eq!(scaling(1271, 660, 831, 527), None);
    assert_eq!(scaling(3000, 2000, 2600, 2005), None);
    assert_eq!(
        scaling(3000, 2000, 2860, 2200),
        Some(GateFailure::RelativeScaling {
            baseline: 1.5,
            candidate: 1.3
        })
    );
}

#[test]
fn an_exception_covers_a_refusal_but_no_crash_timeout_or_wrong_answer() {
    let case = cases().cases.remove(0);
    let lost = |now: EngineOutcome| Comparison::EngineLost {
        was: CpuEngine::Jit,
        now,
    };
    let interp = EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen));
    assert_eq!(judge(&case, &lost(interp.clone()), &LIMITS).len(), 1);
    assert_eq!(judge(&case, &lost(stop()), &LIMITS).len(), 1);

    let dir = TempDir::new().unwrap();
    let file = dir.path().join("cases.toml");
    fs::write(&file, format!("{}[[jit_exception]]\ncfg = \"specs/regress/AcCdot.cfg\"\nreason = \"needs the interpreter\"",ONE_CASE.replace("Grid.","specs/regress/AcCdot."))).unwrap();
    let case = CaseSet::load(repo(), &file).unwrap().cases.remove(0);
    let stopped = |tag| lost(EngineOutcome::Stopped(Stop { tag, ..stop_data() }));
    for tag in [
        StopTag::Declined,
        StopTag::Reason(StopDisposition::Unsettled),
    ] {
        assert_eq!(judge(&case, &stopped(tag), &LIMITS), []);
    }
    for tag in [
        StopTag::Reason(StopDisposition::Fault),
        StopTag::Kind(warpspec_abi::StopKind::Capacity),
        StopTag::Kind(warpspec_abi::StopKind::Runner),
    ] {
        assert!(matches!(
            judge(&case, &stopped(tag), &LIMITS).as_slice(),
            [GateFailure::EngineLost { .. }]
        ));
    }
    assert_eq!(judge(&case, &lost(interp), &LIMITS), []);
    assert_eq!(judge(&case, &lost(stop()), &LIMITS), []);
    assert_eq!(
        judge(&case, &lost(EngineOutcome::TimedOut), &LIMITS).len(),
        1
    );
    let fault = EngineOutcome::Faulted("killed".into());
    assert_eq!(judge(&case, &lost(fault), &LIMITS).len(), 1);
    let wrong = Comparison::AnswerDiffers {
        baseline: case.expect.clone(),
        candidate: ran(&fixture("master-pass.json")).answer,
    };
    assert!(matches!(
        judge(&case, &wrong, &LIMITS).as_slice(),
        [GateFailure::WrongAnswer { .. }]
    ));
}

#[test]
fn coverage_checks_engines_answers_and_newly_answered_models() {
    let pass = fixture("master-pass.json");
    let on = || jit(&pass);
    let interp_pass = || interp(&pass);
    let stopped = || Observed::Stopped(stop_data());
    let of = |baseline, candidate, why| {
        coverage(
            &Pair {
                baseline,
                candidate,
            },
            why,
        )
    };

    // same answer on JIT -> Kept
    assert_eq!(of(on(), on(), None), Coverage::Kept);
    // same answer moving from interpreter to JIT -> Gained
    assert_eq!(of(interp_pass(), on(), None), Coverage::Gained);
    // two refusals provide no evidence of agreement
    assert_eq!(of(stopped(), stopped(), None), Coverage::BothStopped);
    assert_eq!(of(interp_pass(), interp_pass(), None), Coverage::OffJit);
    // baseline JIT -> candidate stopped or interpreter with matching answer -> Lost / Excused
    assert_eq!(of(on(), stopped(), None), Coverage::Lost(stop()));
    assert_eq!(
        of(on(), stopped(), Some("known")),
        Coverage::Excused("known".into())
    );
    assert_eq!(
        of(on(), interp_pass(), Some("known")),
        Coverage::Excused("known".into())
    );
    // baseline timed out -> Unknown
    assert_eq!(
        of(Observed::TimedOut, stopped(), Some("known")),
        Coverage::Unknown(EngineOutcome::TimedOut)
    );

    // baseline stopped -> candidate answered (JIT or Interp) -> NewlyAnswered
    let expected_summary = ran(&pass).answer.summary();
    assert_eq!(
        of(stopped(), on(), None),
        Coverage::NewlyAnswered {
            was: stop_data(),
            engine: EngineOutcome::Ran(CpuEngine::Jit),
            answer: Box::new(expected_summary.clone()),
        }
    );
    assert_eq!(
        of(stopped(), interp_pass(), None),
        Coverage::NewlyAnswered {
            was: stop_data(),
            engine: EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen)),
            answer: Box::new(expected_summary.clone()),
        }
    );

    // both JIT with different generated count -> AnswerMismatch
    let mut wrong_count = pass.clone();
    wrong_count["stats"]["generated"] = json!(896_763);
    assert_eq!(
        of(on(), jit(&wrong_count), None),
        Coverage::AnswerMismatch {
            baseline_engine: EngineOutcome::Ran(CpuEngine::Jit),
            baseline: Box::new(expected_summary.clone()),
            candidate_engine: EngineOutcome::Ran(CpuEngine::Jit),
            candidate: Box::new(ran(&wrong_count).answer.summary()),
        }
    );

    // different verdict / exit code -> AnswerMismatch even when an exception covers leaving JIT
    let viol = fixture("master-violation.json");
    assert_eq!(
        of(on(), interp(&viol), Some("known")),
        Coverage::AnswerMismatch {
            baseline_engine: EngineOutcome::Ran(CpuEngine::Jit),
            baseline: Box::new(expected_summary.clone()),
            candidate_engine: EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen)),
            candidate: Box::new(ran(&viol).answer.summary()),
        }
    );

    // the property and counts alone cannot establish witness parity
    let mut other_trace = viol.clone();
    other_trace["trace"][1]["tla"]["lane"] = json!("99");
    assert_eq!(
        of(jit(&viol), jit(&other_trace), None),
        Coverage::AnswerMismatch {
            baseline_engine: EngineOutcome::Ran(CpuEngine::Jit),
            baseline: Box::new(ran(&viol).answer),
            candidate_engine: EngineOutcome::Ran(CpuEngine::Jit),
            candidate: Box::new(ran(&other_trace).answer),
        }
    );

    // baseline answered off-JIT (OtherEngine or Settled) -> candidate non-answer -> AnswerLost
    // (never excused by a jit_exception)
    assert_eq!(
        of(interp_pass(), stopped(), Some("known")),
        Coverage::AnswerLost {
            baseline_engine: EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen)),
            baseline: Box::new(expected_summary.clone()),
            now: stop(),
        }
    );
    assert_eq!(
        of(interp_pass(), Observed::TimedOut, Some("known")),
        Coverage::AnswerLost {
            baseline_engine: EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen)),
            baseline: Box::new(expected_summary.clone()),
            now: EngineOutcome::TimedOut,
        }
    );
    let settled_pass = Observed::Settled(Box::new(ran(&pass).answer));
    assert_eq!(
        of(
            settled_pass,
            Observed::Faulted("crash".into()),
            Some("known")
        ),
        Coverage::AnswerLost {
            baseline_engine: EngineOutcome::Settled,
            baseline: Box::new(expected_summary),
            now: EngineOutcome::Faulted("crash".into()),
        }
    );

    // baseline stopped -> candidate timed out or faulted -> Faulted (never excused)
    assert_eq!(
        of(stopped(), Observed::TimedOut, Some("known")),
        Coverage::Faulted {
            was: stop_data(),
            now: EngineOutcome::TimedOut,
        }
    );
    assert_eq!(
        of(
            stopped(),
            Observed::Faulted("sigsegv".into()),
            Some("known")
        ),
        Coverage::Faulted {
            was: stop_data(),
            now: EngineOutcome::Faulted("sigsegv".into()),
        }
    );
}

#[test]
fn run_load_tracker_keeps_worst_stage_margin_and_reports_failures_with_busy_host() {
    let pre = IdleGate::LOAD_UNDER_2;
    let mut tracker = RunLoadTracker::new();
    // 1-thread stage spikes past 2 + 1 = 3.0 (margin +1.5)
    let spike_1thr = pre
        .allowing_threads(NonZeroU32::new(1).unwrap())
        .evaluate("4.50 2.00 1.00 5/200 1\n".parse().unwrap());
    // later 8-thread stage is under 2 + 8 = 10.0 (margin -4.0)
    let calm_8thr = pre
        .allowing_threads(NonZeroU32::new(8).unwrap())
        .evaluate("6.00 2.50 1.50 8/200 1\n".parse().unwrap());
    tracker.observe(spike_1thr.clone());
    tracker.observe(calm_8thr);
    let worst = tracker.worst().unwrap();
    assert_eq!(worst, &spike_1thr);
    assert!(!worst.idle);
    assert_eq!(worst.max_load, 3.0);

    let before = pre.evaluate("0.80 0.70 0.60 1/200 1\n".parse().unwrap());
    let decision = check_host_idle(BusyPhase::AfterRun, worst, true, false);
    let both_err = finish_after_run(2, true, &before, worst, decision.clone())
        .unwrap_err()
        .to_string();
    assert!(
        both_err.contains("2 case failure(s)") && both_err.contains("host became busy"),
        "{both_err}"
    );
    let busy_only_err = finish_after_run(0, true, &before, worst, decision)
        .unwrap_err()
        .to_string();
    assert!(
        !busy_only_err.contains("case failure") && busy_only_err.contains("host became busy"),
        "{busy_only_err}"
    );
}

#[test]
fn pre_run_busy_refusal_overwrites_stale_report_json() {
    let bench = Bench::release("");
    let runs = [(1, 0.13), (8, 0.04)];
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let new = bench.binary("new", &fixture("master-pass.json"), &runs);
    let sha: xtask::bench::cli::Digest = format!("{:x}", Sha256::digest(fs::read(&old).unwrap()))
        .parse()
        .unwrap();
    let report_path = bench.dir.path().join("target/bench-cli/report.json");
    fs::create_dir_all(report_path.parent().unwrap()).unwrap();
    fs::write(&report_path, r#"{"gate_passed": true, "stale": true}"#).unwrap();

    let root = RepoRoot::resolve(Some(bench.dir.path().to_path_buf())).unwrap();
    let args = CliBenchArgs {
        baseline: BaselineArgs {
            baseline: old,
            baseline_tag: "v0.4.0".parse().unwrap(),
            baseline_sha256: Some(sha),
        },
        candidate: Some(new),
        cases: Vec::new(),
        suite: Suite::Release,
        quick: false,
        cases_file: None,
        threads: vec![NonZeroU32::new(1).unwrap(), NonZeroU32::new(8).unwrap()],
        rounds: NonZeroU32::new(1).unwrap(),
        cold_rounds: NonZeroU32::new(1).unwrap(),
        confirm_rounds: None,
        timeout: NonZeroU64::new(30).unwrap(),
        idle_wait: 0,
        limits: None,
        json_out: Some(report_path),
        gate: false,
        allow_busy: false,
    };

    // max_load 0.0 guarantees any real host load (>= 0.0) triggers pre-run busy refusal
    let err = run_with_idle_gate(&root, args, IdleGate { max_load: 0.0 })
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("refusing a comparison on a busy host before starting"),
        "{err}"
    );
    assert!(!bench.dir.path().join("old.calls").exists());

    let report = bench.report();
    assert_eq!(report["idle"], false);
    assert_eq!(report["idle_before"], false);
    assert!(report["idle_after"].is_null());
    assert!(report["load_before"].is_string());
    assert!(report["load_after"].is_null());
    assert_eq!(report["max_load_before"], 0.0);
    assert!(report["max_load_after"].is_null());
    assert_eq!(report["busy_host_refused"], true);
    assert_eq!(report["gate_passed"], false);
    assert_eq!(report["cases"], json!([]));
    assert!(report.get("stale").is_none());
}

#[test]
fn busy_host_refuses_gate_and_warns_without_gate() {
    let pre = IdleGate::LOAD_UNDER_2;
    let post = pre.allowing_threads(NonZeroU32::new(8).unwrap());
    let idle_load: LoadAvg = "1.20 1.00 0.80 1/200 1\n".parse().unwrap();
    let busy_before_load: LoadAvg = "4.50 3.20 2.10 5/200 1\n".parse().unwrap();
    let ok_after_load: LoadAvg = "6.50 3.20 2.10 8/200 1\n".parse().unwrap();
    let spiked_after_load: LoadAvg = "12.50 6.00 4.00 14/200 1\n".parse().unwrap();

    let before_idle = pre.evaluate(idle_load);
    let before_busy = pre.evaluate(busy_before_load);
    let after_ok = post.evaluate(ok_after_load);
    let after_spiked = post.evaluate(spiked_after_load);

    assert_eq!(
        check_host_idle(BusyPhase::BeforeRun, &before_idle, true, false),
        HostIdleDecision::Idle
    );
    assert_eq!(
        check_host_idle(BusyPhase::BeforeRun, &before_busy, true, false),
        HostIdleDecision::RefuseGate {
            phase: BusyPhase::BeforeRun,
            load_one: 4.50,
            max_load: 2.0,
        }
    );
    assert_eq!(
        check_host_idle(BusyPhase::BeforeRun, &before_busy, false, false),
        HostIdleDecision::BusyAllowed {
            phase: BusyPhase::BeforeRun,
            load_one: 4.50,
            max_load: 2.0,
        }
    );
    assert_eq!(
        check_host_idle(BusyPhase::BeforeRun, &before_busy, true, true),
        HostIdleDecision::BusyAllowed {
            phase: BusyPhase::BeforeRun,
            load_one: 4.50,
            max_load: 2.0,
        }
    );

    assert_eq!(
        check_host_idle(BusyPhase::AfterRun, &after_ok, true, false),
        HostIdleDecision::Idle
    );
    assert_eq!(
        check_host_idle(BusyPhase::AfterRun, &after_spiked, true, false),
        HostIdleDecision::RefuseGate {
            phase: BusyPhase::AfterRun,
            load_one: 12.50,
            max_load: 10.0,
        }
    );
    assert_eq!(
        check_host_idle(BusyPhase::AfterRun, &after_spiked, false, false),
        HostIdleDecision::BusyAllowed {
            phase: BusyPhase::AfterRun,
            load_one: 12.50,
            max_load: 10.0,
        }
    );
}

#[test]
fn measure_peak_rss_ignores_parent_allocation() {
    if let Ok(raw) = std::env::var("XTASK_MEASURE_CHILD_ALLOC_MIB") {
        let mib: usize = raw.parse().unwrap();
        let mut buf = vec![0u8; mib << 20];
        for byte in buf.iter_mut().step_by(4096) {
            *byte = 1;
        }
        std::hint::black_box(&buf);
        return;
    }

    // Touch 96 MiB in the parent process and keep it live across both child measurements
    let mut parent_buf = vec![0u8; 96 << 20];
    for byte in parent_buf.iter_mut().step_by(4096) {
        *byte = 0x5a;
    }
    std::hint::black_box(&parent_buf);

    let tiny = match measure(&mut Command::new("true"), Duration::from_secs(10)).unwrap() {
        Waited::Exited(exited) => exited,
        Waited::TimedOut => panic!("`true` timed out"),
    };
    assert_eq!(tiny.code, 0);
    assert!(
        tiny.peak_rss > Bytes(0) && tiny.peak_rss < Bytes(16 << 20),
        "tiny child peak RSS {} bytes was contaminated by parent 96 MiB allocation",
        tiny.peak_rss.0
    );

    let exe = std::env::current_exe().unwrap();
    let mut alloc_cmd = Command::new(&exe);
    alloc_cmd.env("XTASK_MEASURE_CHILD_ALLOC_MIB", "32").args([
        "--exact",
        "measure_peak_rss_ignores_parent_allocation",
        "--test-threads=1",
    ]);
    let child = match measure(&mut alloc_cmd, Duration::from_secs(30)).unwrap() {
        Waited::Exited(exited) => exited,
        Waited::TimedOut => panic!("32 MiB child timed out"),
    };
    assert_eq!(child.code, 0);
    assert!(
        child.peak_rss >= Bytes(32 << 20) && child.peak_rss < Bytes(80 << 20),
        "32 MiB child peak RSS {} bytes outside expected [32 MiB, 80 MiB) range",
        child.peak_rss.0
    );
    eprintln!(
        "measured peak RSS with 96 MiB live in parent: true={} KiB, 32MiB-child={} KiB",
        tiny.peak_rss.0 / 1024,
        child.peak_rss.0 / 1024
    );

    std::hint::black_box(&parent_buf);
}

/// A scratch checkout with one case and two fake warpspec binaries
struct Bench {
    dir: TempDir,
}

/// Prints the report saved for the thread count it is called with
const FAKE: &str = r#"#!/bin/sh
echo "$*" >> "$0.calls"
printf '%s:%s:%s\n' "${WARPSPEC_NO_GPU-unset}" "${CUDA_VISIBLE_DEVICES-unset}" "${WARPSPEC_TIER0_MAX_MS-unset}" >> "$0.env"
for arg; do
    [ "$last" = --threads ] && threads=$arg
    [ "$last" = --cache-dir ] && cache=$arg
    last=$arg
done
call=$(( $(wc -l < "$0.calls") ))
report="$0.$threads.json"
if mkdir "$cache" 2>/dev/null; then report="$0.cold.$threads.json"; fi
if [ -f "$0.call-$call.json" ]; then report="$0.call-$call.json"; fi
if [ -f "$0.delay-$call" ]; then sleep 1.1; fi
cat "$report"
exit "$(cat "$0.exit")"
"#;

impl Bench {
    fn new() -> Self {
        let dir = TempDir::new().unwrap();
        for file in ["Grid.tla", "Grid.cfg"] {
            fs::write(dir.path().join(file), "").unwrap();
        }

        fs::create_dir_all(dir.path().join("specs/bench")).unwrap();
        fs::write(dir.path().join("specs/bench/cases.toml"), ONE_CASE).unwrap();
        Self { dir }
    }

    fn release(settings: &str) -> Self {
        let bench = Self::new();
        let mut case =
            ONE_CASE.replace("quick = true", &format!("suite = \"release\"\n{settings}"));
        if settings.contains("jit_exception") {
            fs::create_dir_all(bench.dir.path().join("specs/regress")).unwrap();
            for file in ["Grid.cfg", "Grid.tla"] {
                fs::write(bench.dir.path().join("specs/regress").join(file), "").unwrap();
            }
            case = case.replace("Grid.", "specs/regress/Grid.");
        }
        fs::write(bench.dir.path().join("specs/bench/cases.toml"), case).unwrap();
        bench
    }

    /// A binary answering with `report` and the given search time at each thread count
    fn binary(&self, name: &str, report: &Value, runs: &[(u32, f64)]) -> PathBuf {
        let bin = self.dir.path().join(name);
        fs::write(&bin, FAKE).unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(
            self.dir.path().join(format!("{name}.exit")),
            report["exit_code"].to_string(),
        )
        .unwrap();
        for (threads, run_s) in runs {
            let mut report = report.clone();
            report["threads"] = json!(threads);
            report["timings"]["run_s"] = json!(run_s);
            report["timings"]["total_s"] = json!(run_s + 0.1);
            fs::write(
                bin.with_extension(format!("cold.{threads}.json")),
                report.to_string(),
            )
            .unwrap();
            if report["cpu_backend"] == "jit" {
                if report["version"] == "0.4.0" {
                    report.as_object_mut().unwrap().remove("cache");
                } else {
                    report["cache"] = json!({"hit":true});
                }
            }
            let file = self.dir.path().join(format!("{name}.{threads}.json"));
            fs::write(file, report.to_string()).unwrap();
        }

        bin
    }

    fn run(&self, baseline: &Path, candidate: &Path, extra: &[&str]) -> Output {
        let sha = format!("{:x}", Sha256::digest(fs::read(baseline).unwrap()));
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .env_remove("XTASK_REPO_ROOT")
            .env("WARPSPEC_NO_GPU", "1")
            .env("CUDA_VISIBLE_DEVICES", "")
            .env("WARPSPEC_TIER0_MAX_MS", "999")
            .arg("--root")
            .arg(self.dir.path())
            .args(["bench", "cli"])
            .args(
                (!extra.contains(&"--confirm-rounds"))
                    .then_some(["--rounds", "2", "--cold-rounds", "1"])
                    .into_iter()
                    .flatten(),
            )
            // both fakes are the same script, so only the clocks in their reports may count;
            // allow-busy keeps these unit tests independent of host background load
            .args(["--idle-wait", "0", "--allow-busy"])
            .arg("--baseline")
            .arg(baseline)
            .args(["--baseline-sha256", &sha])
            .arg("--candidate")
            .arg(candidate)
            .args(extra)
            .output()
            .unwrap()
    }

    fn report(&self) -> Value {
        let file = self.dir.path().join("target/bench-cli/report.json");
        serde_json::from_str(&fs::read_to_string(file).unwrap()).unwrap()
    }
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

const RELEASE: &[&str] = &["--suite", "release"];
const RELEASE_RUNS: &[(u32, f64)] = &[(1, 0.13), (4, 0.04)];

fn parallel_report() -> Value {
    let mut report = fixture("master-pass.json");
    report["parallel_batches"] = json!(17);
    report
}

#[test]
fn release_rejects_quick_and_default_limit_overrides() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    for (flags, message) in [
        (vec!["--quick"], "--quick cannot select the release suite"),
        (vec!["--max-search-ratio", "2"], "fixed limits"),
        (vec!["--max-compile-ratio", "2"], "fixed limits"),
        (vec!["--max-rss-ratio", "1.10"], "fixed limits"),
    ] {
        let out = bench.run(&old, &old, &[RELEASE, &flags].concat());
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(text(&out).contains(message), "{}", text(&out));
    }
    assert!(!old.with_extension("calls").exists());
}

#[test]
fn release_judges_cold_wall_and_excludes_priming() {
    for (threads, most, delayed) in [("1,4", 4, 1), ("4,8", 8, 2)] {
        let bench = Bench::release("");
        let runs = [(1, 0.13), (4, 0.04), (8, 0.03)];
        let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
        let new = bench.binary("new", &parallel_report(), &runs);
        let mut compile = parallel_report();
        compile["threads"] = json!(4);
        compile["timings"] =
            json!({"run_s": 0.15, "total_s": 1.1, "generate_s": 0.95, "build_s": 0});
        fs::write(
            new.with_extension(format!("call-{delayed}.json")),
            compile.to_string(),
        )
        .unwrap();
        fs::write(new.with_extension(format!("delay-{delayed}")), "").unwrap();
        let out = bench.run(&old, &new, &["--suite", "release", "--threads", threads]);
        assert_eq!(out.status.success(), delayed == 2, "{}", text(&out));
        let report = bench.report();
        assert_eq!(report["suite"], "release");
        assert_eq!(report["gate_passed"], delayed == 2);
        assert_eq!(
            report["limits"],
            json!({
                "max_wall_ratio": 1.25, "min_wall_delta_ns": 100_000_000,
                "max_rss_ratio": 1.5, "min_rss_delta_bytes": 20_000_000,
                "min_effective_cores": 2, "min_effective_cores_ratio": 0.90,
                "min_baseline_speedup": (most == 4).then_some(1.5),
                "min_relative_speedup": (most == 4).then_some(0.9)
            })
        );
        let case = &report["cases"][0];
        let samples = case["samples"].as_array().unwrap();
        let least = if most == 4 { 1 } else { 4 };
        let order: Vec<_> = samples
            .iter()
            .map(|s| json!([s["cache"], s["requested_threads"], s["round"]]))
            .collect();
        assert_eq!(
            order,
            [
                json!(["cold", most, 1]),
                json!(["priming", least, 1]),
                json!(["warm", least, 1]),
                json!(["warm", least, 2]),
                json!(["warm", most, 1]),
                json!(["warm", most, 2]),
            ]
        );
        let sample = &samples[delayed - 1];
        assert!(sample["baseline"]["parallel_batches"].is_null());
        let slow = &sample["candidate"];
        assert_eq!(slow["engine"], "jit");
        assert_eq!(slow["threads"], 4);
        assert_eq!(slow["parallel_batches"], 17);
        assert!(slow["wall_s"].as_f64().unwrap() > 1.0);
        assert!(slow["cpu_s"].as_f64().unwrap() < 2.0 * slow["wall_s"].as_f64().unwrap());
        assert!(slow["peak_rss_bytes"].as_u64().unwrap() > 0);
        let four = if most == 4 { 1 } else { 0 };
        let warm = &case["outcome"]["measured"]["warm"][four];
        assert_eq!(warm["threads"], 4);
        assert_eq!(
            warm["search_s"]["candidate"],
            json!({"min": 0.04, "max": 0.04, "median": 0.04})
        );
        if delayed == 1 {
            assert_eq!(case["failures"][0]["over_limit"]["metric"], "cold_wall");
            assert!(
                case["outcome"]["measured"]["cold"]["peak_rss_bytes"]["candidate"]["median"]
                    .as_f64()
                    .unwrap()
                    > 0.0
            );
        } else {
            assert_eq!(case["failures"], json!([]));
        }
    }
}

#[test]
fn release_compares_effective_cores_with_the_paired_baseline() {
    let sample = |cpu_ms, wall_ms, parallel_batches| ProcessSample {
        engine: CpuEngine::Interp(InterpRole::Chosen),
        cache_hit: None,
        inputs_hit: None,
        search: Duration::ZERO,
        compile: Duration::ZERO,
        threads: NonZeroU32::new(4).unwrap(),
        parallel_batches,
        cpu: Duration::from_millis(cpu_ms),
        wall: Duration::from_millis(wall_ms),
        peak_rss_bytes: 1024,
    };
    let check = |baseline_ms, candidate_ms| {
        Pair {
            baseline: sample(baseline_ms, 10_000, None),
            candidate: sample(candidate_ms, 2_000, Some(42)),
        }
        .warm_cpu_failure(1)
    };

    let serial = |old_cpu| {
        Pair {
            baseline: sample(old_cpu, 2_000, None),
            candidate: sample(2_000, 2_000, Some(0)),
        }
        .warm_cpu_failure(1)
    };
    assert_eq!(serial(2_000), None);
    assert!(matches!(
        serial(3_000),
        Some(GateFailure::UnderusedCpu {
            parallel_batches: 0,
            ..
        })
    ));
    assert_eq!(check(17_000, 3_400), None);
    assert_eq!(check(17_000, 3_060), None);
    assert_eq!(check(35_000, 4_000), None);
    for (baseline_ms, candidate_ms) in [(17_000, 3_059), (17_000, 2_000), (35_000, 2_100)] {
        assert_eq!(
            check(baseline_ms, candidate_ms),
            Some(GateFailure::UnderusedCpu {
                round: 1,
                baseline_effective_cores: baseline_ms as f64 / 10_000.0,
                cpu_s: candidate_ms as f64 / 1_000.0,
                wall_s: 2.0,
                parallel_batches: 42,
            })
        );
    }
}

#[test]
fn compiled_warm_runs_require_a_hit_and_keep_cpu_safety_settings() {
    for cache in [json!({"hit":false}), Value::Null] {
        let bench = Bench::release("");
        let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
        let new = bench.binary("new", &parallel_report(), RELEASE_RUNS);
        let mut miss = parallel_report();
        miss["threads"] = json!(1);
        miss["cache"] = cache;
        fs::write(new.with_extension("call-3.json"), miss.to_string()).unwrap();
        let out = bench.run(&old, &new, RELEASE);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert_eq!(
            bench.report()["cases"][0]["failures"],
            json!([{"warm_cache_miss":{"threads":1,"round":1,"side":"candidate"}}])
        );
        for bin in [old, new] {
            assert_eq!(
                fs::read_to_string(bin.with_extension("env")).unwrap(),
                "1::unset\n".repeat(3)
            );
        }
    }
}

#[test]
fn warm_cache_miss_stops_before_checking_parallel_batches() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let new = bench.binary("new", &fixture("master-pass.json"), RELEASE_RUNS);
    let mut miss = fixture("master-pass.json");
    miss["threads"] = json!(4);
    miss["cache"] = json!({"hit":false});
    fs::write(new.with_extension("call-2.json"), miss.to_string()).unwrap();
    let out = bench.run(&old, &new, &["--suite", "release", "--threads", "4"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(
        bench.report()["cases"][0]["failures"],
        json!([{"warm_cache_miss":{"threads":4,"round":1,"side":"candidate"}}])
    );
}

#[test]
fn paired_gate_compares_each_worker_count_and_excludes_priming() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let new = bench.binary("new", &parallel_report(), &[(1, 0.26), (4, 0.04)]);
    let out = bench.run(&old, &new, &["--suite", "release", "--confirm-rounds", "5"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let report = bench.report();
    assert_eq!(report["limits"]["max_paired_ratio"], 1.10);
    assert_eq!(report["limits"]["min_effective_cores"], 2);
    let case = &report["cases"][0];
    assert_eq!(case["samples"].as_array().unwrap().len(), 16);
    assert!(
        case["failures"].as_array().unwrap().contains(&json!({
            "over_limit": {"metric":"search", "threads":1, "ratio":2.0, "limit":1.10}
        })),
        "{case}"
    );
}

#[test]
fn forced_interpreter_rejects_a_compiled_answer() {
    let bench = Bench::new();
    fs::write(
        bench.dir.path().join("specs/bench/cases.toml"),
        ONE_CASE.replace("quick = true", "suite = \"interp\"\nbackend = \"interp\""),
    )
    .unwrap();
    let mut report = fixture("v0.4.0-pass.json");
    report["cpu_backend"] = json!("interp");
    let old = bench.binary("old", &report, RELEASE_RUNS);
    let new = bench.binary("new", &parallel_report(), RELEASE_RUNS);
    let out = bench.run(&old, &new, &["--suite", "interp"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(
        bench.report()["cases"][0]["failures"],
        json!([{"engine_lost":{"was":"interp","now":{"ran":"jit"}}}])
    );
    for bin in [old, new] {
        assert!(
            fs::read_to_string(bin.with_extension("calls"))
                .unwrap()
                .contains("--cpu-backend interp --threads 4")
        );
    }
}

#[test]
fn release_without_four_workers_reports_no_cpu_limits() {
    let bench = Bench::release("");
    let runs = [(1, 0.13), (8, 0.04)];
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let new = bench.binary("new", &fixture("master-pass.json"), &runs);
    let out = bench.run(&old, &new, &["--suite", "release", "--threads", "1,8"]);
    assert!(out.status.success(), "{}", text(&out));
    let report = bench.report();
    assert_eq!(report["threads"], json!([1, 8]));
    assert_eq!(report["gate_passed"], true);
    assert_eq!(report["limits"]["max_wall_ratio"], 1.25);
    assert_eq!(
        report["limits"].get("min_effective_cores"),
        Some(&Value::Null)
    );
    assert_eq!(
        report["limits"].get("min_effective_cores_ratio"),
        Some(&Value::Null)
    );
}

#[test]
fn release_enforces_wall_and_cpu_without_an_explicit_gate() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let new = bench.binary("new", &parallel_report(), RELEASE_RUNS);
    fs::write(new.with_extension("delay-6"), "").unwrap();
    let out = bench.run(&old, &new, RELEASE);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("warm round 2 with 4 threads used"));
    let report = bench.report();
    assert_eq!(report["gate_passed"], false);
    assert_eq!(report["threads"], json!([1, 4]));
    let case = &report["cases"][0];
    let failures = case["failures"].as_array().unwrap();
    assert_eq!(failures.len(), 2);
    assert_eq!(failures[0]["over_limit"]["metric"], "wall");
    assert_eq!(failures[0]["over_limit"]["threads"], 4);
    let pair = &case["samples"][5];
    let sample = &pair["candidate"];
    let baseline_cores =
        pair["baseline"]["cpu_s"].as_f64().unwrap() / pair["baseline"]["wall_s"].as_f64().unwrap();
    let measured = failures[1]["underused_cpu"]["baseline_effective_cores"]
        .as_f64()
        .unwrap();
    assert!((measured - baseline_cores).abs() < 1e-9);
    assert_eq!(
        failures[1]["underused_cpu"],
        json!({
            "round": 2, "parallel_batches": 17, "cpu_s": sample["cpu_s"], "wall_s": sample["wall_s"],
            "baseline_effective_cores": measured
        })
    );
}

#[test]
fn release_requires_candidate_batch_counts_only_on_warm_four_worker_runs() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let new = bench.binary("new", &fixture("master-pass.json"), RELEASE_RUNS);
    let out = bench.run(&old, &new, RELEASE);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(
        bench.report()["cases"][0]["failures"],
        json!([
            {"missing_parallel_batches": {"round": 1}},
            {"missing_parallel_batches": {"round": 2}}
        ])
    );
}

#[test]
fn release_stops_at_a_wrong_priming_answer() {
    let bench = Bench::release("");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let new = bench.binary("new", &parallel_report(), RELEASE_RUNS);
    let mut wrong = parallel_report();
    wrong["threads"] = json!(1);
    wrong["stats"]["depth"] = json!(180);
    fs::write(new.with_extension("call-2.json"), wrong.to_string()).unwrap();
    let out = bench.run(&old, &new, RELEASE);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let report = bench.report();
    let case = &report["cases"][0];
    assert_eq!(case["samples"][1]["cache"], "priming");
    assert_eq!(
        case["failures"][0]["wrong_answer"]["candidate"]["totals"]["depth"],
        180
    );
    for bin in [old, new] {
        assert_eq!(
            fs::read_to_string(bin.with_extension("calls"))
                .unwrap()
                .lines()
                .count(),
            2
        );
    }
}

#[test]
fn release_auto_compares_interpreted_answers_and_detects_jit_loss() {
    for (baseline, candidate, exception, passes) in [
        ("interp", "interp", false, true),
        ("interp", "interp", true, true),
        ("interp", "jit", true, true),
        ("jit", "interp", false, false),
        ("jit", "interp", true, true),
    ] {
        let bench = Bench::release(if exception {
            "backend = \"auto\"\n[[jit_exception]]\ncfg = \"Grid.cfg\"\nreason = \"needs the interpreter\""
        } else {
            "backend = \"auto\""
        });
        let binary = |name, mut report: Value, engine: &str| {
            report["cpu_backend"] = json!(engine);
            let bin = bench.binary(name, &report, RELEASE_RUNS);
            if engine == "interp" {
                for prefix in ["", "cold."] {
                    fs::copy(
                        bin.with_extension(format!("{prefix}1.json")),
                        bin.with_extension(format!("{prefix}4.json")),
                    )
                    .unwrap();
                }
            }
            bin
        };
        let old = binary("old", fixture("v0.4.0-pass.json"), baseline);
        let new = binary("new", parallel_report(), candidate);
        let out = bench.run(&old, &new, RELEASE);
        let shown = text(&out);
        assert_eq!(out.status.success(), passes, "{shown}");
        assert_eq!(
            shown.contains("remove its exception"),
            exception && candidate == "jit",
            "{shown}"
        );
        let report = bench.report();
        assert_eq!(report["gate_passed"], passes);
        let case = &report["cases"][0];
        let sample = &case["samples"][0];
        assert_eq!(sample["baseline"]["engine"], baseline);
        assert_eq!(sample["candidate"]["engine"], candidate);
        assert_eq!(
            sample["candidate"]["threads"],
            if candidate == "interp" { 1 } else { 4 }
        );
        if baseline == "jit" {
            assert_eq!(
                case["outcome"]["engine_lost"],
                json!({"was": "jit", "now": {"ran": "interp"}})
            );
        } else {
            assert_eq!(case["outcome"]["measured"]["warm"][1]["threads"], 4);
        }
        for bin in [old, new] {
            let calls = fs::read_to_string(bin.with_extension("calls")).unwrap();
            assert!(
                calls
                    .lines()
                    .all(|line| line.contains("--cpu-backend auto ")),
                "{calls}"
            );
        }
    }
}

#[test]
fn release_rejects_an_interpreter_that_reports_two_of_four_workers() {
    let bench = Bench::release("backend = \"auto\"");
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), RELEASE_RUNS);
    let mut interp = parallel_report();
    interp["cpu_backend"] = json!("interp");
    let new = bench.binary("new", &interp, RELEASE_RUNS);
    fs::write(new.with_extension("cold.4.json"), interp.to_string()).unwrap();
    let out = bench.run(&old, &new, RELEASE);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("it reports 2 threads, not the 4 asked for"));
}

#[test]
fn the_gate_passes_an_equal_candidate_and_fails_one_that_threads_slow_down() {
    let bench = Bench::new();
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &[(1, 0.13), (8, 0.04)]);
    let new = fixture("master-pass.json");
    let good = bench.binary("good", &new, &[(1, 0.13), (8, 0.04)]);
    // a busy test machine can stretch one fake's process time, so allow for it
    let out = bench.run(
        &old,
        &good,
        &[
            "--gate",
            "--max-search-ratio",
            "20",
            "--max-rss-ratio",
            "100",
        ],
    );
    assert!(out.status.success(), "{}", text(&out));
    let report = bench.report();
    assert_eq!(report["gate_passed"], true);
    assert!(report["idle_before"].is_boolean());
    assert!(report["idle_after"].is_boolean());
    assert!(report["load_before"].is_string());
    assert!(report["load_after"].is_string());
    assert_eq!(report["max_load_before"], 2.0);
    assert!(
        report["max_load_after"] == json!(3.0) || report["max_load_after"] == json!(10.0),
        "unexpected max_load_after: {}",
        report["max_load_after"]
    );
    assert_eq!(report["busy_host_refused"], false);

    // The smaller worker count also needs a priming run.
    let calls = fs::read_to_string(bench.dir.path().join("good.calls")).unwrap();
    assert_eq!(calls.lines().count(), 2 + 2 * 2);
    for call in calls.lines() {
        assert!(call.starts_with("check "), "{call}");
        assert!(call.contains("--json --cpu --cpu-backend jit --threads "));
        assert!(call.contains("--cache-dir "));
    }

    let slow = bench.binary("slow", &new, &[(1, 0.37), (8, 1.3)]);
    let out = bench.run(&old, &slow, &["--gate"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let shown = text(&out);
    assert!(shown.contains("8 threads are slower than 1"), "{shown}");
    assert!(shown.contains("search time with 8 thread(s)"), "{shown}");
    let report = bench.report();
    assert_eq!(report["gate_passed"], false);
    let measured = &report["cases"][0]["outcome"]["measured"]["warm"][1];
    assert_eq!(measured["threads"], 8);
    assert_eq!(measured["search_s"]["baseline"]["median"], 0.04);
    assert_eq!(measured["search_s"]["candidate"]["median"], 1.3);

    // without --gate the same failures are only listed
    let out = bench.run(&old, &slow, &[]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("would fail"), "{}", text(&out));
}

#[test]
fn the_gate_fails_a_wrong_expected_count() {
    let bench = Bench::new();
    let runs = [(1, 0.13), (8, 0.04)];
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let new = bench.binary("new", &fixture("master-pass.json"), &runs);
    fs::write(
        bench.dir.path().join("specs/bench/cases.toml"),
        ONE_CASE.replace("226981", "226982"),
    )
    .unwrap();
    let out = bench.run(&old, &new, &["--gate"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("wrong answer: expected Ok (exit 0), 226982/896762/181"));
}

#[test]
fn the_gate_fails_an_interpreter_run() {
    let bench = Bench::new();
    let runs = [(1, 0.13), (8, 0.04)];
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let mut interp = fixture("master-pass.json");
    interp["cpu_backend"] = json!("interp");
    let new = bench.binary("new", &interp, &runs);
    let out = bench.run(&old, &new, &["--gate"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("the baseline ran on jit, but the candidate gave interp"));
    // nothing else of the case runs once its engine is lost
    let calls = fs::read_to_string(bench.dir.path().join("new.calls")).unwrap();
    assert_eq!(calls.lines().count(), 1);
}

#[test]
fn an_unpinned_or_mislabeled_baseline_is_refused() {
    let bench = Bench::new();
    let runs = [(1, 0.13), (8, 0.04)];
    let new = bench.binary("new", &fixture("master-pass.json"), &runs);
    let zeros = "0".repeat(64);
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let out = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .env_remove("XTASK_REPO_ROOT")
        .arg("--root")
        .arg(bench.dir.path())
        .args(["bench", "cli", "--baseline-sha256", &zeros, "--baseline"])
        .arg(&old)
        .arg("--candidate")
        .arg(&new)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(text(&out).contains("is not the pinned v0.4.0 binary"));
    assert!(!bench.dir.path().join("old.calls").exists());

    // the pinned bytes must also say they are that release
    let out = bench.run(&new, &new, &[]);
    assert!(!out.status.success());
    assert!(
        text(&out).contains("the baseline reports version 0.5.0, not v0.4.0"),
        "{}",
        text(&out)
    );
}

#[test]
fn a_check_past_its_limit_is_killed_and_fails() {
    let bench = Bench::new();
    let runs = [(1, 0.13), (8, 0.04)];
    let old = bench.binary("old", &fixture("v0.4.0-pass.json"), &runs);
    let hung = bench.dir.path().join("hung");
    fs::write(&hung, "#!/bin/sh\nsleep 600\n").unwrap();
    fs::set_permissions(&hung, fs::Permissions::from_mode(0o755)).unwrap();
    let start = std::time::Instant::now();
    let out = bench.run(&old, &hung, &["--gate", "--timeout", "1"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("the candidate gave a timeout"));
    assert!(start.elapsed() < Duration::from_secs(300));
}

#[test]
fn jit_coverage_cli_checks_answers_and_flags_newly_answered() {
    let bench = Bench::new();
    let models = [
        "Kept",
        "Diff",
        "Newly",
        "Lost",
        "Allowed",
        "AnswerLost",
        "Faulted",
    ];
    let mut modules = Vec::new();
    for name in models {
        let tla = format!("specs/regress/{name}.tla");
        let cfg = format!("specs/regress/{name}.cfg");
        fs::create_dir_all(bench.dir.path().join("specs/regress")).unwrap();
        fs::write(bench.dir.path().join(&tla), "").unwrap();
        fs::write(bench.dir.path().join(&cfg), "").unwrap();
        modules.push(json!({
            "path": tla,
            "models": [{"path": cfg, "result": "success"}]
        }));
    }
    fs::write(
        bench.dir.path().join("specs/bench/cases.toml"),
        format!(
            "{ONE_CASE}\
[[jit_exception]]\ncfg = \"specs/regress/Allowed.cfg\"\nreason = \"documented\"\n\
[[jit_exception]]\ncfg = \"specs/regress/AnswerLost.cfg\"\nreason = \"documented\"\n\
[[jit_exception]]\ncfg = \"specs/regress/Faulted.cfg\"\nreason = \"documented\"\n"
        ),
    )
    .unwrap();
    let manifest = bench.dir.path().join("manifest.json");
    fs::write(&manifest, json!({"modules": modules}).to_string()).unwrap();

    // Fake binary dispatching JSON report by cfg basename (`check SPEC CFG ...`)
    let script = r#"#!/bin/sh
cfg="$3"
name=$(basename "$cfg" .cfg)
cat "$0.$name.json"
exit "$(cat "$0.$name.exit")"
"#;
    let write_bin = |bin_name: &str, reports: &[(&str, Value)]| -> PathBuf {
        let bin = bench.dir.path().join(bin_name);
        fs::write(&bin, script).unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        for (model, report) in reports {
            let mut report = report.clone();
            if report["threads"].is_number() {
                report["threads"] = json!(1);
            }
            fs::write(
                bench.dir.path().join(format!("{bin_name}.{model}.json")),
                report.to_string(),
            )
            .unwrap();
            fs::write(
                bench.dir.path().join(format!("{bin_name}.{model}.exit")),
                report["exit_code"].to_string(),
            )
            .unwrap();
        }
        bin
    };

    let pass = fixture("master-pass.json");
    let interp_report = fixture("master-interp.json");
    let stopped = fixture("master-stopped.json");
    // the trace alone must change the decision, not only its displayed digest
    let violation = fixture("master-violation.json");
    let mut changed = violation.clone();
    changed["trace"][1]["tla"]["lane"] = json!("99");
    let baseline = write_bin(
        "base-cov",
        &[
            ("Kept", pass.clone()),
            ("Diff", violation),
            ("Newly", stopped.clone()),
            ("Lost", pass.clone()),
            ("Allowed", pass.clone()),
            ("AnswerLost", interp_report),
            ("Faulted", stopped.clone()),
        ],
    );
    let candidate = write_bin(
        "cand-cov",
        &[
            ("Kept", pass.clone()),
            ("Diff", changed),
            ("Newly", pass.clone()),
            ("Lost", stopped.clone()),
            ("Allowed", stopped.clone()),
            ("AnswerLost", stopped),
        ],
    );
    // Write malformed JSON for Faulted so candidate records Observed::Faulted
    fs::write(bench.dir.path().join("cand-cov.Faulted.json"), "not json\n").unwrap();
    fs::write(bench.dir.path().join("cand-cov.Faulted.exit"), "1").unwrap();

    let sha = format!("{:x}", Sha256::digest(fs::read(&baseline).unwrap()));

    let run_cov = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .env_remove("XTASK_REPO_ROOT")
            .arg("--root")
            .arg(bench.dir.path())
            .args(["bench", "jit-coverage", "--jobs", "2"])
            .arg("--baseline")
            .arg(&baseline)
            .args(["--baseline-sha256", &sha])
            .arg("--candidate")
            .arg(&candidate)
            .arg("--manifest")
            .arg(&manifest)
            .args(extra)
            .output()
            .unwrap()
    };

    // Full manifest fails --gate because of DIFF, ANSWER_LOST, FAULTED and LOST
    let out = run_cov(&["--gate"]);
    let shown = text(&out);
    assert_eq!(out.status.code(), Some(1), "{shown}");
    assert!(shown.contains("DIFF specs/regress/Diff.cfg:"), "{shown}");
    assert!(
        shown.contains("ANSWER_LOST specs/regress/AnswerLost.cfg:"),
        "{shown}"
    );
    assert!(
        shown.contains("FAULTED specs/regress/Faulted.cfg:"),
        "{shown}"
    );
    assert!(
        shown.contains("NEWLY_ANSWERED specs/regress/Newly.cfg:"),
        "{shown}"
    );
    assert!(shown.contains("LOST specs/regress/Lost.cfg:"), "{shown}");
    assert!(
        shown.contains("ALLOWED specs/regress/Allowed.cfg (documented):"),
        "{shown}"
    );
    assert!(
        shown.contains("7 models: 1 kept the JIT, 0 gained it, 1 newly answered, 0 agreed off JIT, 0 both stopped, 1 allowed off it, 1 mismatched, 1 answer lost, 1 faulted, 1 lost, 0 unknown"),
        "{shown}"
    );
    assert!(
        shown.contains(
            "ENGINE_TOTALS baseline: 7 models: 4 compiled, 1 interp, 2 refused\n\
             ENGINE_TOTALS candidate: 7 models: 3 compiled, 3 refused, 1 faulted\n"
        ),
        "{shown}"
    );
    assert!(
        shown.contains("the gate failed with 4 failure(s)"),
        "{shown}"
    );

    // Newly answered alone passes --gate by default, and fails with --fail-on-newly-answered
    let ok = run_cov(&["--filter", "Newly", "--gate"]);
    let ok_shown = text(&ok);
    assert!(ok.status.success(), "{ok_shown}");
    assert!(
        ok_shown.contains("NEWLY_ANSWERED specs/regress/Newly.cfg:"),
        "{ok_shown}"
    );
    assert!(ok_shown.contains("gate: passed"), "{ok_shown}");

    let strict = run_cov(&["--filter", "Newly", "--gate", "--fail-on-newly-answered"]);
    let strict_shown = text(&strict);
    assert_eq!(strict.status.code(), Some(1), "{strict_shown}");
    assert!(
        strict_shown.contains("the gate failed with 1 failure(s)"),
        "{strict_shown}"
    );
}
