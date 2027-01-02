use super::plan::{NeedsCompiled, test_support::may_interpret};
use super::policy::{AfterDecline, FallbackDecision, Policy};
use super::*;
use crate::request::settings::Setting;
use std::fs;
use warpspec_abi::wire::claim::{
    BfsExit, ExpansionFault, ExpansionStop, InitExit, InitFault, InitialCheck, Occurrence,
    Predicate, SearchExit, SuccessorCheck,
};
use warpspec_gen::pipeline::{DeclineReason, DeclineRule, lower::LowerError};

#[path = "../../tests/support/backends.rs"]
mod backends;

fn why(run: Run) -> String {
    match run {
        Run::Declined(why) | Run::Failed(why) => why,
    }
}

#[test]
fn invariant_overflow_keeps_the_second_arm_of_one_action() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Split.tla");
    let config = spec.with_extension("cfg");
    fs::write(
        &spec,
        r#"
---- MODULE Split ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
ASSUME PrintT("start")
Init == x = 0
Step == x = 0 /\ (x' = 1 \/ x' = 2)
Next == Step
Inv == x # 2 \/ Cardinality({x + 40, 1}) = 1
====
"#,
    )
    .unwrap();
    fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    interp::startup(
        &spec,
        &config,
        RunConfig::recorded(Default::default(), Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected search")
            };
            let input = ready
                .snapshot()
                .unwrap()
                .compiler_input(CPU_REQUEST)
                .unwrap();
            let package = pipeline::compile(&input, Default::default()).unwrap();
            assert_eq!(package.lir().unwrap().meta.tlc_action_ids, [0, 0]);
            let request = ready.packed_request(&ready.bind_input(&input).unwrap(), &package)?;
            let output = &mut report::Output::default();
            let prepared =
                Prepared::of(&package, &request, None, None, TraceWalks::OnDemand, output)
                    .unwrap_or_else(|e| panic!("{}", why(e)));
            let exit = prepared
                .search(&Default::default())
                .unwrap_or_else(|e| panic!("{}", why(e)));
            // the temporary set now fits, so use the real violation history to test
            // overflow recovery independently of the generated storage layout
            let mut outcome = exit.claim().outcome().clone();
            let SearchExit::Bfs(BfsExit::ExpansionStop(ExpansionStop {
                failure: ExpansionFault::Check(SuccessorCheck::Invariant { predicate, .. }),
                ..
            })) = &mut outcome
            else {
                panic!("expected an invariant failure: {outcome:?}");
            };
            assert_eq!(*predicate, Predicate::Violated {});
            *predicate = Predicate::EncodingOverflow {
                reason: Some(warpspec_abi::TrapReason::Capacity),
            };
            let claim = &ExitClaim::new(request.clone(), outcome).unwrap();
            let InvariantOverflow {
                which,
                reason,
                path,
            } = invariant_overflow(claim, &package)?.unwrap_or_else(|| panic!("{claim:?}"));
            assert_eq!(which.name.as_str(), "Inv");
            assert_eq!(reason, Some(warpspec_abi::TrapReason::Capacity));
            assert_eq!(path.steps.len(), 1);
            assert_eq!(path.states, [vec![0], vec![2]]);
            assert!(matches!(path.end, report::OverflowEnd::Last));
            assert_eq!(
                *path.steps[0],
                Occurrence {
                    action: 0,
                    emission: 1,
                    slot: 1,
                    cursor: vec![0],
                    copy: 0
                }
            );
            for (slot, action, cursor) in [(7, 0, vec![0]), (1, 1, vec![0]), (1, 0, vec![])] {
                let mut outcome = claim.outcome().clone();
                let SearchExit::Bfs(BfsExit::ExpansionStop(e)) = &mut outcome else {
                    panic!("missing failure")
                };
                let occurrence = &mut e.path.last.emissions[1].occurrence;
                occurrence.slot = slot;
                occurrence.action = action;
                occurrence.cursor = cursor;
                let damaged = ExitClaim::new(request.clone(), outcome).unwrap();
                assert!(invariant_overflow(&damaged, &package).is_err());
            }
            assert_eq!(ready.startup_prints().values(), [vec!["\"start\""]]);
            Ok(())
        },
    )
    .unwrap();
}

/// A model that says nothing of where a run of it can stop
const UNLISTED: Places<'_> = Places {
    traps: &[],
    sites: &[],
};

#[test]
fn an_overflow_on_an_initial_state_is_not_read_as_a_violation() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Start.tla");
    let config = spec.with_extension("cfg");
    fs::write(
        &spec,
        "---- MODULE Start ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 2\n\
         Next == x' = x\nInv == x # 2\n====\n",
    )
    .unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    interp::startup(
        &spec,
        &config,
        RunConfig::recorded(Default::default(), Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected search")
            };
            let input = ready
                .snapshot()
                .unwrap()
                .compiler_input(CPU_REQUEST)
                .unwrap();
            let package = pipeline::compile(&input, Default::default()).unwrap();
            let request = ready.packed_request(&ready.bind_input(&input).unwrap(), &package)?;
            let output = &mut report::Output::default();
            let exit = Prepared::of(&package, &request, None, None, TraceWalks::OnDemand, output)
                .unwrap_or_else(|e| panic!("{}", why(e)))
                .search(&Default::default())
                .unwrap_or_else(|e| panic!("{}", why(e)));
            assert!(invariant_overflow(exit.claim(), &package)?.is_none());
            let mut outcome = exit.claim().outcome().clone();
            let SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                failure: InitFault::Check(InitialCheck::Invariant { predicate, .. }),
                ..
            })) = &mut outcome
            else {
                panic!("expected an initial invariant failure: {outcome:?}");
            };
            assert_eq!(*predicate, Predicate::Violated {});
            *predicate = Predicate::EncodingOverflow { reason: None };
            let claim = &ExitClaim::new(request, outcome).unwrap();
            let InvariantOverflow {
                which,
                reason,
                path,
            } = invariant_overflow(claim, &package)?.unwrap_or_else(|| panic!("{claim:?}"));
            assert_eq!((which.name.as_str(), reason), ("Inv", None));
            assert_eq!((path.states.len(), path.steps.len()), (1, 0));
            assert!(matches!(path.end, report::OverflowEnd::Last));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn internal_failures_cannot_enter_the_retry_policy() {
    assert!(matches!(
        lower_decline(LowerError::Internal("invalid layout".into())),
        Err(Stop::Fault(m)) if m.contains("invalid layout")
    ));
<<<<<<< HEAD
    for engine in [Engine::Jit, Engine::Rustc] {
        let internal = ClaimStop::Internal {
            message: "missing walk".to_owned().try_into().unwrap(),
        };
        assert!(
            matches!(claim_decline(engine, &internal, &Storage::default(), &mut report::Output::default()), Err(Stop::Fault(m)) if m == "missing walk")
        );
        let unsupported = ClaimStop::Refusal {
            trap: None,
            stage: None,
            reason: "no temporal support".to_owned().try_into().unwrap(),
        };
        assert!(matches!(
            claim_decline(
                engine,
                &unsupported,
                &Storage::default(),
                &mut report::Output::default()
            ),
            Ok(Fallback {
                kind: FallbackKind::Unsupported,
                ..
            })
        ));
        let unsettled = ClaimStop::Unsettled {
            trap: None,
            stage: None,
            reason: "the value core declined an operation: probe"
                .to_owned()
                .try_into()
                .unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &unsettled, &Storage::default(), &mut report::Output::default()),
            Ok(Fallback { kind: FallbackKind::Unsettled, why: ref m }) if m == "the value core declined an operation: probe"
        ));
        assert!(matches!(
            claim_decline(engine, &unsettled, &Storage::default(), &mut report::Output::default()).unwrap().into_forced(),
            Err(Stop::MaybeEval(ref m)) if m == "the value core declined an operation: probe"
        ));
        let encoding = ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(1).unwrap(),
            reason: None,
        };
        assert!(matches!(
            claim_decline(engine, &encoding, &Storage::default(), &mut report::Output::default()),
            Ok(Fallback { why: ref message, kind: FallbackKind::Encoding(None) }) if message == &format!("a value left the {} runner's encoding", engine.name())
        ));
        assert!(matches!(
            claim_decline(
                engine,
                &encoding,
                &Storage::default(),
                &mut report::Output::default()
            )
            .unwrap()
            .into_forced(),
            Ok(report::Completion::RunnerEncoding { reason: None, .. })
        ));
        let typed_encoding = ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(1).unwrap(),
            reason: Some(warpspec_abi::TrapReason::Capacity),
        };
        assert!(matches!(
            claim_decline(engine, &typed_encoding, &Storage::default(), &mut report::Output::default()),
            Ok(Fallback { why: ref message, kind: FallbackKind::Trapped(warpspec_abi::TrapReason::Capacity, None) })
                if message.contains(warpspec_abi::TrapReason::Capacity.description())
        ));
        assert!(matches!(
            claim_decline(
                engine,
                &typed_encoding,
                &Storage::default(),
                &mut report::Output::default()
            )
            .unwrap()
            .into_forced(),
            Ok(report::Completion::RunnerEncoding {
                reason: Some(warpspec_abi::TrapReason::Capacity),
                ..
            })
        ));
        let capacity = ClaimStop::Capacity {
            limit: warpspec_abi::CapacityKind::TableFull,
        };
        assert!(matches!(
            claim_decline(
                engine,
                &capacity,
                &Storage::default(),
                &mut report::Output::default()
            ),
            Err(Stop::Limit(_))
        ));
    }
    assert!(matches!(Run::from(JitError::Probe), Run::Failed(_)));
||||||| 3e86a7b80
    for engine in [Engine::Jit, Engine::Rustc] {
        let internal = ClaimStop::Internal {
            message: "missing walk".to_owned().try_into().unwrap(),
        };
        assert!(
            matches!(claim_decline(engine, &internal, &mut report::Output::default()), Err(Stop::Fault(m)) if m == "missing walk")
        );
        let unsupported = ClaimStop::Refusal {
            trap: None,
            stage: None,
            reason: "no temporal support".to_owned().try_into().unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &unsupported, &mut report::Output::default()),
            Ok(Fallback {
                kind: FallbackKind::Unsupported,
                ..
            })
        ));
        let unsettled = ClaimStop::Unsettled {
            trap: None,
            stage: None,
            reason: "the value core declined an operation: probe"
                .to_owned()
                .try_into()
                .unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &unsettled, &mut report::Output::default()),
            Ok(Fallback { kind: FallbackKind::Unsettled, why: ref m }) if m == "the value core declined an operation: probe"
        ));
        assert!(matches!(
            claim_decline(engine, &unsettled, &mut report::Output::default()).unwrap().into_forced(),
            Err(Stop::MaybeEval(ref m)) if m == "the value core declined an operation: probe"
        ));
        let encoding = ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(1).unwrap(),
            reason: None,
        };
        assert!(matches!(
            claim_decline(engine, &encoding, &mut report::Output::default()),
            Ok(Fallback { why: ref message, kind: FallbackKind::Encoding(None) }) if message == &format!("a value left the {} runner's encoding", engine.name())
        ));
        assert!(matches!(
            claim_decline(engine, &encoding, &mut report::Output::default())
                .unwrap()
                .into_forced(),
            Ok(report::Completion::RunnerEncoding { reason: None, .. })
        ));
        let typed_encoding = ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(1).unwrap(),
            reason: Some(warpspec_abi::TrapReason::Capacity),
        };
        assert!(matches!(
            claim_decline(engine, &typed_encoding, &mut report::Output::default()),
            Ok(Fallback { why: ref message, kind: FallbackKind::Trapped(warpspec_abi::TrapReason::Capacity, None) })
                if message.contains(warpspec_abi::TrapReason::Capacity.description())
        ));
        assert!(matches!(
            claim_decline(engine, &typed_encoding, &mut report::Output::default())
                .unwrap()
                .into_forced(),
            Ok(report::Completion::RunnerEncoding {
                reason: Some(warpspec_abi::TrapReason::Capacity),
                ..
            })
        ));
        let capacity = ClaimStop::Capacity {
            limit: warpspec_abi::CapacityKind::TableFull,
        };
        assert!(matches!(
            claim_decline(engine, &capacity, &mut report::Output::default()),
            Err(Stop::Limit(_))
        ));
    }
    assert!(matches!(Run::from(JitError::Probe), Run::Failed(_)));
=======
    let internal = ClaimStop::Internal {
        message: "missing walk".to_owned().try_into().unwrap(),
    };
    assert!(
        matches!(claim_decline(&internal, UNLISTED, &mut report::Output::default()), Err(Stop::Fault(m)) if m == "missing walk")
    );
    let unsupported = ClaimStop::Refusal {
        trap: None,
        stage: None,
        reason: "no temporal support".to_owned().try_into().unwrap(),
    };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    assert!(matches!(
        claim_decline(&unsupported, UNLISTED, &mut report::Output::default()),
        Ok(Fallback {
            kind: FallbackKind::Unsupported,
            ..
        })
    ));
    let unsettled = ClaimStop::Unsettled {
        trap: None,
        stage: None,
        reason: "the value core declined an operation: probe"
            .to_owned()
            .try_into()
            .unwrap(),
    };
    assert!(matches!(
        claim_decline(&unsettled, UNLISTED, &mut report::Output::default()),
        Ok(Fallback { kind: FallbackKind::Unsettled, why: ref m, .. }) if m == "the value core declined an operation: probe"
    ));
    assert!(matches!(
        claim_decline(&unsettled, UNLISTED, &mut report::Output::default()).unwrap().into_forced(),
        Err(Stop::MaybeEval(ref m)) if m == "the value core declined an operation: probe"
    ));
    let encoding = ClaimStop::Encoding {
        stage: None,
        site: NonZeroU64::new(warpspec_abi::NO_SITE).unwrap(),
        reason: None,
    };
    assert!(matches!(
        claim_decline(&encoding, UNLISTED, &mut report::Output::default()),
        Ok(Fallback { why: ref message, kind: FallbackKind::Encoding(None), .. }) if message == &format!("a value left the {} runner's encoding", crate::engine::RUNNER)
    ));
    assert!(matches!(
        claim_decline(&encoding, UNLISTED, &mut report::Output::default())
            .unwrap()
            .into_forced(),
        Ok(report::Completion::RunnerEncoding {
            cause: report::EncodingCause::Unnamed,
            ..
        })
    ));
    // the number of a check the model does not have is a broken claim, which no retry hides
    let unknown = ClaimStop::Encoding {
        stage: None,
        site: NonZeroU64::new(1).unwrap(),
        reason: None,
    };
    assert!(matches!(
        claim_decline(&unknown, UNLISTED, &mut report::Output::default()),
        Err(Stop::Fault(_))
    ));
    let typed_encoding = ClaimStop::Encoding {
        stage: None,
        site: NonZeroU64::new(1).unwrap(),
        reason: Some(warpspec_abi::TrapReason::Capacity),
    };
    assert!(matches!(
        claim_decline(&typed_encoding, UNLISTED, &mut report::Output::default()),
        Ok(Fallback { why: ref message, kind: FallbackKind::Trapped(warpspec_abi::TrapReason::Capacity, None), .. })
            if message.contains(warpspec_abi::TrapReason::Capacity.description())
    ));
    assert!(matches!(
        claim_decline(&typed_encoding, UNLISTED, &mut report::Output::default())
            .unwrap()
            .into_forced(),
        Ok(report::Completion::RunnerEncoding {
            cause: report::EncodingCause::Trap(warpspec_abi::TrapReason::Capacity),
            ..
        })
    ));
    let capacity = ClaimStop::Capacity {
        limit: warpspec_abi::CapacityKind::TableFull,
    };
    assert!(matches!(
        claim_decline(&capacity, UNLISTED, &mut report::Output::default()),
        Err(Stop::TableFull(_))
    ));
}

#[test]
fn gpu_compile_deadline_fallback_to_interp_records_decline_and_deadline() {
    use clap::Parser;

    const CHILD: &str = "WARPSPEC_TEST_GPU_DEADLINE_FALLBACK";
    if std::env::var_os(CHILD).is_some() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("PrintNext.tla");
        let config = spec.with_extension("cfg");
        fs::write(
            &spec,
            r#"
---- MODULE PrintNext ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ PrintT("step") /\ x' = x + 1
====
"#,
        )
        .unwrap();
        fs::write(&config, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
        let cli = crate::request::Cli::try_parse_from([
            "warpspec",
            "check",
            spec.to_str().unwrap(),
            "--json",
        ])
        .unwrap();
        let crate::request::Cmd::Check(args) = cli.cmd else {
            panic!("expected check command")
        };
        let req = args.try_into_request().unwrap();
        let plan = preflight(&req).ok().expect("valid preflight plan");
        let effects = CheckEffects::new().unwrap();
        let race = tier0::Race::begin(&req, plan.probes, &effects);
        let mut output = report::Output::new(&req);
        let mut startup_prints = Vec::new();
        let run = interp::startup(
            &req.spec,
            &req.cfg,
            RunConfig {
                grant: effects.grant(),
                limits: tier0::search_limits(),
                options: req.options,
            },
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!("expected search")
                };
                startup_prints = ready.startup_prints().into_values();
                let plan = plan.load(&ready).expect("options every engine has");
                let mut race = race.beside(ready.source_deps(), plan.interpreter().ok());
                let engines = Engines {
                    cache: None,
                    effects: &effects,
                    tier0: &mut race,
                    cpu_key: CacheKey::Uncomputed,
                };
                deadline_from_gpu(
                    ready,
                    eligibility::Platform::Metal,
                    &plan,
                    CompileOptions::default(),
                    engines,
                    &mut output,
                )
            },
        );
        let code = output.show(run, startup_prints, &effects);
        assert_eq!(code, ExitCode::SUCCESS);
        return;
    }

    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "dispatch::tests::gpu_compile_deadline_fallback_to_interp_records_decline_and_deadline",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .env_remove(Setting::Tier0.name())
        .env_remove(Setting::Tier0Race.name())
        .env_remove(Setting::Tier0MaxMs.name())
        .env_remove(Setting::Tier0MaxStates.name())
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "child failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let start = text.find('{').expect("a JSON report");
    let report: serde_json::Value = serde_json::Deserializer::from_str(&text[start..])
        .into_iter::<serde_json::Value>()
        .next()
        .unwrap()
        .unwrap();
    assert_eq!(report["result"], "ok", "{report}");
    assert_eq!(report["backend"], "cpu", "{report}");
    assert_eq!(report["cpu_backend"], "interp", "{report}");
    assert_eq!(report["gpu_ineligible"]["backend"], "metal", "{report}");
    assert_eq!(
        report["gpu_ineligible"]["outcome"], "cpu_fallback",
        "{report}"
    );
    assert_eq!(
        report["gpu_ineligible"]["blockers"][0]["reason"], COMPILE_DEADLINE_REASON,
        "{report}"
    );
    assert_eq!(
        report["gpu_ineligible"]["blockers"][0]["hint"], "run with --cpu",
        "{report}"
    );
    assert_eq!(report["tier0"]["outcome"], "fallback", "{report}");
    assert_eq!(report["tier0"]["compile_deadline"], "fallback", "{report}");
    assert_eq!(report["tier0"]["fallback_kind"], "limit", "{report}");
    assert_eq!(
        report["prints"],
        serde_json::json!(["\"step\""]),
        "{report}"
    );
}

#[test]
fn warm_jit_cache_skips_pipeline_compile_and_recovers_from_corrupt_metadata() {
    use clap::Parser;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let spec = root.join("Ring.tla");
    let config = spec.with_extension("cfg");
    let cache_dir = root.join("cache");
    fs::write(
        &spec,
        "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\n====\n",
    )
    .unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\n").unwrap();

    let run_once = |extra: &[&str]| {
        let cli = crate::request::Cli::try_parse_from(
            [
                "warpspec",
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                "jit",
                "--cache-dir",
                cache_dir.to_str().unwrap(),
            ]
            .into_iter()
            .chain(extra.iter().copied()),
        )
        .unwrap();
        let crate::request::Cmd::Check(args) = cli.cmd else {
            panic!("expected check");
        };
        let req = args.try_into_request().unwrap();
        let plan = preflight(&req).ok().expect("valid preflight plan");
        let store = crate::cache::test_support::store_for_check(&req).unwrap();
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::without_probe(&effects);
        let mut output = report::Output::new(&req);
        let (calls, result) = interp::startup(
            &req.spec,
            &req.cfg,
            RunConfig {
                grant: effects.grant(),
                limits: tier0::search_limits(),
                options: req.options,
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected search");
                };
                let plan = plan.load(&ready).expect("options every engine has");
                let engines = Engines {
                    cache: store.as_ref(),
                    effects: &effects,
                    tier0: &mut race,
                    cpu_key: CacheKey::Uncomputed,
                };
                let (calls, done) = test_support::count_compiles(|| {
                    execute(ready, Cpu::Jit, &plan, req.compile, engines, &mut output)
                });
                Ok((calls, done?))
            },
        )
        .unwrap();
        let report::Completion::Answer(answer, _) = result else {
            panic!("expected answer");
        };
        (calls, answer)
    };

    // cold run compiles once and populates both .wscode and .wsmeta
    let (cold_calls, cold_answer) = run_once(&[]);
    assert_eq!(cold_calls, 1, "cold JIT run must invoke pipeline::compile");
    assert_eq!(cold_answer.verdict(), &interp::Verdict::Passed);

    // second warm run skips pipeline::compile completely
    let (warm_calls, warm_answer) = run_once(&[]);
    assert_eq!(
        warm_calls, 0,
        "warm JIT run must skip pipeline::compile when .wscode and .wsmeta are valid"
    );
    assert_eq!(warm_answer.verdict(), &interp::Verdict::Passed);

    // corrupting the metadata falls back to recompiling and rewrites valid metadata
    let meta_file = fs::read_dir(cache_dir.join("v1/meta"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let good = fs::read(&meta_file).unwrap();
    fs::write(&meta_file, &good[..good.len() / 2]).unwrap();
    let (recover_calls, recover_answer) = run_once(&[]);
    assert_eq!(
        recover_calls, 1,
        "corrupt metadata must fall back to pipeline::compile"
    );
    assert_eq!(recover_answer.verdict(), &interp::Verdict::Passed);

    // subsequent run hits the freshly rewritten metadata and skips compile again
    let (after_recover_calls, _) = run_once(&[]);
    assert_eq!(after_recover_calls, 0);

    // a file at that name without warpspec's header is somebody else's: it is never used and
    // never replaced, and every run answers by compiling
    fs::write(&meta_file, b"mine").unwrap();
    for _ in 0..2 {
        let (foreign_calls, foreign_answer) = run_once(&[]);
        assert_eq!(foreign_calls, 1);
        assert_eq!(foreign_answer.verdict(), &interp::Verdict::Passed);
        assert_eq!(fs::read(&meta_file).unwrap(), b"mine");
    }
    fs::remove_file(&meta_file).unwrap();

    // --no-cache and --cache-max 0 still compile normally
    let (no_cache_calls, _) = run_once(&["--no-cache"]);
    assert_eq!(no_cache_calls, 1);
    let (zero_budget_calls, _) = run_once(&["--cache-max", "0"]);
    assert_eq!(zero_budget_calls, 1);
}

#[test]
fn warm_jit_passing_arena_and_liveness_models_never_invoke_lazy_compile() {
    use clap::Parser;

    let dir = tempfile::tempdir().unwrap();
    let cache_dir = dir.path().join("cache");

    let run_spec = |name: &str, tla: &str, cfg: &str, cpu: Cpu, extra: &[&str]| {
        let spec = dir.path().join(format!("{name}.tla"));
        let config = dir.path().join(format!("{name}.cfg"));
        fs::write(&spec, tla).unwrap();
        fs::write(&config, cfg).unwrap();

        let cli = crate::request::Cli::try_parse_from(
            [
                "warpspec",
                "check",
                spec.to_str().unwrap(),
                config.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                match cpu {
                    Cpu::Jit => crate::engine::NAME,
                    Cpu::Auto => "auto",
                    Cpu::Interp => "interp",
                },
                "--cache-dir",
                cache_dir.to_str().unwrap(),
            ]
            .into_iter()
            .chain(extra.iter().copied()),
        )
        .unwrap();
        let crate::request::Cmd::Check(args) = cli.cmd else {
            panic!("expected check");
        };
        let req = args.try_into_request().unwrap();
        let plan = preflight(&req).ok().expect("valid preflight plan");
        let store = crate::cache::test_support::store_for_check(&req).unwrap();
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::without_probe(&effects);
        let mut output = report::Output::new(&req);
        let (calls, result) = interp::startup(
            &req.spec,
            &req.cfg,
            RunConfig {
                grant: effects.grant(),
                limits: tier0::search_limits(),
                options: req.options,
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected search");
                };
                let plan = plan.load(&ready).expect("options every engine has");
                let engines = Engines {
                    cache: store.as_ref(),
                    effects: &effects,
                    tier0: &mut race,
                    cpu_key: CacheKey::Uncomputed,
                };
                let (calls, done) = test_support::count_compiles(|| {
                    execute(ready, cpu, &plan, req.compile, engines, &mut output)
                });
                Ok((calls, done?))
            },
        )
        .unwrap();
        let report::Completion::Answer(answer, _) = result else {
            panic!("expected answer");
        };
        (calls, answer)
    };

    // passing interned-arena model: cold run compiles TracedImage lazily on row 0 and persists
    // it into .wscode, so the warm run loads the precompiled trace walks with 0 compiles
    let arena_tla = "\
---- MODULE ArenaPass ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
Inv == x.tag \\in {\"num\", \"seq\", \"set\"}
====
";
    let arena_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (cold_calls, cold_ans) = run_spec("ArenaPass", arena_tla, arena_cfg, Cpu::Jit, &[]);
    assert_eq!(cold_calls, 1);
    assert_eq!(cold_ans.verdict(), &interp::Verdict::Passed);
    let (warm_calls, warm_ans) = run_spec("ArenaPass", arena_tla, arena_cfg, Cpu::Jit, &[]);
    assert_eq!(
        warm_calls, 0,
        "arena model persists lazy traced image on first run so warm check makes 0 compiles"
    );
    assert_eq!(warm_ans.verdict(), &interp::Verdict::Passed);

    // row-0 arena violation before a later unanswerable arena disjunct must report the invariant
    // violation rather than stopping as unsettled, and persist traced so warm repeats skip compile
    let arena_viol_tla = "\
---- MODULE ArenaRowZeroViol ----
EXTENDS Naturals
VARIABLES s, n
Init == s = {{\"a\"}, {\"b\"}} /\\ n = 0
Next == \\/ (n' = 5 /\\ s' = s)
        \\/ ({1, 2} \\in s /\\ n' = 1 /\\ s' = s)
        \\/ (s' = \"other\" /\\ n' = 0)
Inv == n < 5
====
";
    let arena_viol_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (cold_viol_calls, cold_viol_ans) = run_spec(
        "ArenaRowZeroViol",
        arena_viol_tla,
        arena_viol_cfg,
        Cpu::Jit,
        &[],
    );
    assert_eq!(cold_viol_calls, 1);
    assert_eq!(
        cold_viol_ans.verdict(),
        &interp::Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let (warm_viol_calls, warm_viol_ans) = run_spec(
        "ArenaRowZeroViol",
        arena_viol_tla,
        arena_viol_cfg,
        Cpu::Jit,
        &[],
    );
    assert_eq!(warm_viol_calls, 0);
    assert_eq!(warm_viol_ans.verdict(), cold_viol_ans.verdict());

    // a model that prints starts cold each time and prints every line once from the cached image
    let prints_tla = "\
---- MODULE Prints ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\\ PrintT(x) /\\ x' = x + 1
====
";
    let prints_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for _ in 0..2 {
        let (calls, answer) = run_spec("Prints", prints_tla, prints_cfg, Cpu::Jit, &[]);
        assert_eq!(calls, 1);
        assert_eq!(answer.verdict(), &interp::Verdict::Passed);
        assert_eq!(answer.prints().values(), [["0"], ["1"], ["2"]]);
    }

    // passing liveness model: warm hit must make 0 pipeline::compile calls (including row 0)
    let live_tla = "\
---- MODULE LivePass ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
ReachesTwo == <>(x = 2)
====
";
    let live_cfg = "SPECIFICATION Spec\nPROPERTY ReachesTwo\n";
    let (cold_calls, cold_ans) = run_spec("LivePass", live_tla, live_cfg, Cpu::Jit, &[]);
    assert_eq!(cold_calls, 1);
    assert_eq!(cold_ans.verdict(), &interp::Verdict::Passed);
    let (warm_calls, warm_ans) = run_spec("LivePass", live_tla, live_cfg, Cpu::Jit, &[]);
    assert_eq!(
        warm_calls, 0,
        "passing warm liveness model must not invoke lazy pipeline::compile on row 0"
    );
    assert_eq!(warm_ans.verdict(), &interp::Verdict::Passed);

    // failing model: cold run persists lazy trace walks so warm repeats reconstruct the trace
    // without invoking lazy_module
    let fail_tla = "\
---- MODULE FailWarm ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 3
====
";
    let fail_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (cold_calls, cold_ans) = run_spec("FailWarm", fail_tla, fail_cfg, Cpu::Jit, &[]);
    assert_eq!(cold_calls, 1);
    assert!(matches!(
        cold_ans.verdict(),
        interp::Verdict::Violated { .. }
    ));
    let (warm_calls, warm_ans) = run_spec("FailWarm", fail_tla, fail_cfg, Cpu::Jit, &[]);
    assert_eq!(
        warm_calls, 0,
        "violated warm model reuses persisted trace walks with 0 lazy_module compiles"
    );
    assert_eq!(warm_ans.verdict(), cold_ans.verdict());

    // pruned violation persists lazy trace walks too, so warm repeats reconstruct the pruned
    // trace with 0 lazy_module compiles
    let pruned_tla = "\
---- MODULE PrunedWarm ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Keep == x < 3
Inv == x < 3
====
";
    let pruned_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n";
    let (cold_pruned_calls, cold_pruned_ans) =
        run_spec("PrunedWarm", pruned_tla, pruned_cfg, Cpu::Jit, &[]);
    assert_eq!(cold_pruned_calls, 1);
    assert!(matches!(
        cold_pruned_ans.verdict(),
        interp::Verdict::Violated { .. }
    ));
    let (warm_pruned_calls, warm_pruned_ans) =
        run_spec("PrunedWarm", pruned_tla, pruned_cfg, Cpu::Jit, &[]);
    assert_eq!(
        warm_pruned_calls, 0,
        "pruned violation reuses persisted trace walks with 0 lazy_module compiles"
    );
    assert_eq!(warm_pruned_ans.verdict(), cold_pruned_ans.verdict());
}

#[test]
fn warm_jit_entry_from_raised_max_temps_falls_back_under_tighter_automatic_budget() {
    use clap::Parser;
    use warpspec_gen::pipeline::{CompileOptions, types::GenerationLimit};

    let dir = tempfile::tempdir().unwrap();
    let cache_dir = dir.path().join("cache");
    let spec = dir.path().join("Raised.tla");
    let config = spec.with_extension("cfg");
    fs::write(
        &spec,
        "---- MODULE Raised ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\nInv == x < 4\n====\n",
    )
    .unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    let run_with = |cpu: Cpu, compile_override: Option<CompileOptions>| {
        let cli = crate::request::Cli::try_parse_from([
            "warpspec",
            "check",
            spec.to_str().unwrap(),
            config.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            match cpu {
                Cpu::Jit => crate::engine::NAME,
                Cpu::Auto => "auto",
                Cpu::Interp => "interp",
            },
            "--max-temps",
            "0",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
        ])
        .unwrap();
        let crate::request::Cmd::Check(args) = cli.cmd else {
            panic!("expected check");
        };
        let mut req = args.try_into_request().unwrap();
        if let Some(opts) = compile_override {
            req.compile = opts;
        }
        let plan = preflight(&req).ok().expect("valid preflight plan");
        let store = crate::cache::test_support::store_for_check(&req).unwrap();
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::without_probe(&effects);
        let mut output = report::Output::new(&req);
        interp::startup(
            &req.spec,
            &req.cfg,
            RunConfig {
                grant: effects.grant(),
                limits: tier0::search_limits(),
                options: req.options,
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected search");
                };
                let plan = plan.load(&ready).expect("options every engine has");
                let engines = Engines {
                    cache: store.as_ref(),
                    effects: &effects,
                    tier0: &mut race,
                    cpu_key: CacheKey::Uncomputed,
                };
                execute(ready, cpu, &plan, req.compile, engines, &mut output)
            },
        )
        .unwrap()
    };

    // warm the cache with --max-temps 0 (unbounded)
    let cold = run_with(Cpu::Jit, None);
    let report::Completion::Answer(cold_ans, _) = cold else {
        panic!("expected answer on unbounded JIT run");
    };
    assert!(matches!(
        cold_ans.verdict(),
        interp::Verdict::Violated { .. }
    ));

    // a subsequent auto run with a tighter Automatic cap must refuse the warm hit and fall
    // back to the interpreter instead of hitting Stop::Fault during lazy_module
    let tighter = CompileOptions {
        max_temps: Some(GenerationLimit::Automatic(
            std::num::NonZeroU64::new(1).unwrap(),
        )),
        ..CompileOptions::default()
    };
    let auto_res = run_with(Cpu::Auto, Some(tighter));
    let report::Completion::Answer(auto_ans, _) = auto_res else {
        panic!("expected interpreter fallback answer under tighter Automatic cap");
    };
    assert_eq!(auto_ans.verdict(), cold_ans.verdict());
}

#[test]
fn every_trap_stage_survives_the_runner_wire() {
    use warpspec_abi::{TrapClass, TrapReason};
    let site = NonZeroU64::new(warpspec_abi::NO_SITE).unwrap();
    for reason in TrapReason::ALL {
        for stage in [
            None,
            Some(TrapStage::Next),
            Some(TrapStage::Invariant),
            Some(TrapStage::Property),
            Some(TrapStage::Constraint),
            Some(TrapStage::ActionConstraint),
        ] {
            let claim = ClaimStop::from_trap_at(site, Some(reason), stage);
            let encoded = serde_json::to_vec(&claim).unwrap();
            let decoded = serde_json::from_slice(&encoded).unwrap();
<<<<<<< HEAD
            for engine in [Engine::Jit, Engine::Rustc] {
                let fallback = claim_decline(
                    engine,
                    &decoded,
                    &Storage::default(),
                    &mut report::Output::default(),
                )
                .unwrap();
                assert_eq!(fallback.kind, FallbackKind::Trapped(reason, stage));
                let forced = fallback.into_forced();
                match reason.class() {
                    TrapClass::Encoding => assert!(
                        matches!(forced, Ok(report::Completion::RunnerEncoding { reason: Some(r), .. }) if r == reason)
                    ),
                    TrapClass::Unsupported => assert!(matches!(forced, Err(Stop::Unsupported(_)))),
                    TrapClass::Unsettled => assert!(matches!(forced, Err(Stop::MaybeEval(_)))),
                }
||||||| 3e86a7b80
            for engine in [Engine::Jit, Engine::Rustc] {
                let fallback =
                    claim_decline(engine, &decoded, &mut report::Output::default()).unwrap();
                assert_eq!(fallback.kind, FallbackKind::Trapped(reason, stage));
                let forced = fallback.into_forced();
                match reason.class() {
                    TrapClass::Encoding => assert!(
                        matches!(forced, Ok(report::Completion::RunnerEncoding { reason: Some(r), .. }) if r == reason)
                    ),
                    TrapClass::Unsupported => assert!(matches!(forced, Err(Stop::Unsupported(_)))),
                    TrapClass::Unsettled => assert!(matches!(forced, Err(Stop::MaybeEval(_)))),
                }
=======
            let fallback =
                claim_decline(&decoded, UNLISTED, &mut report::Output::default()).unwrap();
            assert_eq!(fallback.kind, FallbackKind::Trapped(reason, stage));
            let forced = fallback.into_forced();
            match reason.class() {
                TrapClass::Encoding => assert!(
                    matches!(forced, Ok(report::Completion::RunnerEncoding { cause: report::EncodingCause::Trap(r), .. }) if r == reason)
                ),
                TrapClass::Unsupported => assert!(matches!(forced, Err(Stop::Unsupported(_)))),
                TrapClass::Unsettled => assert!(matches!(forced, Err(Stop::MaybeEval(_)))),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            }
        }
    }
}

#[test]
fn forced_and_automatic_attempts_keep_every_typed_trap() {
    use warpspec_abi::{TrapClass, TrapReason};
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Small.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(
        &spec,
        "---- MODULE Small ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    for reason in TrapReason::ALL {
        let stop = ClaimStop::from_trap_at(
            NonZeroU64::new(warpspec_abi::NO_SITE).unwrap(),
            Some(reason),
            Some(TrapStage::Next),
        );
        for policy in [Policy::Require, Policy::PreferJit(may_interpret())] {
            let effects = CheckEffects::new().unwrap();
            let mut race = tier0::Race::without_probe(&effects);
            let mut output = report::Output::default();
            let result = interp::startup(
                &spec,
                &cfg,
                RunConfig {
                    grant: effects.grant(),
                    limits: tier0::search_limits(),
                    options: Default::default(),
                },
                |outcome| {
                    let StartupOutcome::Ready(ready) = outcome else {
                        panic!("expected ready run")
                    };
                    let input = ready
                        .snapshot()
                        .unwrap()
                        .compiler_input(CPU_REQUEST)
                        .unwrap();
                    let package = pipeline::compile(&input, Default::default()).unwrap();
                    output.generated(&package, std::time::Duration::ZERO);
<<<<<<< HEAD
                    let fallback =
                        claim_decline(Engine::Jit, &stop, &Storage::default(), &mut output)?;
||||||| 3e86a7b80
                    let fallback = claim_decline(Engine::Jit, &stop, &mut output)?;
=======
                    let fallback = claim_decline(&stop, UNLISTED, &mut output)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                    policy.decline(ready, fallback, &mut race, &mut output)
                },
            );
            let compile = output.compile_summary();
            assert_eq!(compile["outcome"], "trapped");
            assert_eq!(compile["stage"], "next");
            assert_eq!(compile["reason"], reason.as_wire());
            assert_eq!(compile["state"]["words"], 1);
            assert_eq!(compile["state"]["actions"], 1);
            match policy {
                Policy::CompiledOnly(_) => unreachable!("no option bars the interpreter here"),
                Policy::PreferJit(_) => assert!(
                    matches!(result, Ok(report::Completion::Answer(a, _)) if matches!(a.verdict(), interp::Verdict::Passed))
                ),
                Policy::Require => match reason.class() {
                    TrapClass::Encoding => assert!(
                        matches!(result, Ok(report::Completion::RunnerEncoding { cause: report::EncodingCause::Trap(r), .. }) if r == reason)
                    ),
                    TrapClass::Unsupported => assert!(matches!(result, Err(Stop::Unsupported(_)))),
                    TrapClass::Unsettled => assert!(matches!(result, Err(Stop::MaybeEval(_)))),
                },
            }
        }
    }
}

#[test]
fn policy_decline_handles_all_retry_variants_exhaustively_when_compiled_required() {
    use clap::Parser;

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M.tla");
    let config = spec.with_extension("cfg");
    fs::write(
        &spec,
        "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();

    let cli = crate::request::Cli::try_parse_from([
        "warpspec",
        "check",
        spec.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        "auto",
        "--compact",
        "64",
    ])
    .unwrap();
    let crate::request::Cmd::Check(args) = cli.cmd else {
        panic!("expected check");
    };
    let req = args.try_into_request().unwrap();
    let plan = preflight(&req).ok().expect("valid compact plan");
    assert!(!plan.probes);

    let run_decline = |reason: Fallback| {
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::without_probe(&effects);
        let mut output = report::Output::new(&req);
        interp::startup(
            &spec,
            &config,
            RunConfig {
                grant: effects.grant(),
                limits: tier0::search_limits(),
                options: Default::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected search");
                };
                let plan = plan.load(&ready).expect("options the JIT has");
                assert_eq!(plan.interpreter(), Err(NeedsCompiled::Storage));
                let policy = Policy::of(Cpu::Auto, plan.interpreter(), false).unwrap();
                policy.decline(ready, reason, &mut race, &mut output)
            },
        )
    };

    match run_decline(Fallback::runner("no lowering".into())) {
        Ok(report::Completion::Declined(report::Declined {
            why,
            interpreter: Some(report::Unanswered::Barred(barred)),
        })) => {
            assert_eq!(why, "no lowering");
            assert!(barred.contains("require a compiled CPU search"), "{barred}");
        }
        Ok(_) => panic!("expected Declined completion"),
        Err(e) => panic!("unexpected stop: {e:?}"),
    }

    match run_decline(Fallback::new(
        FallbackKind::Unsupported,
        "runner refused".into(),
    )) {
        Err(Stop::Unsupported(msg)) => assert_eq!(msg, "runner refused"),
        Err(other) => panic!("expected Stop::Unsupported, got {other:?}"),
        Ok(_) => panic!("expected Stop::Unsupported, got completion"),
    }

    match run_decline(Fallback::new(
        FallbackKind::Unsettled,
        "value core unsettled".into(),
    )) {
        Err(Stop::MaybeEval(msg)) => assert_eq!(msg, "value core unsettled"),
        Err(other) => panic!("expected Stop::MaybeEval, got {other:?}"),
        Ok(_) => panic!("expected Stop::MaybeEval, got completion"),
    }

    match run_decline(Fallback::new(
        FallbackKind::Trapped(warpspec_abi::TrapReason::Capacity, None),
        "a value left the JIT runner's encoding".into(),
    )) {
        Ok(report::Completion::RunnerEncoding { message, cause }) => {
            assert_eq!(message, "a value left the JIT runner's encoding");
            assert_eq!(
                cause,
                report::EncodingCause::Trap(warpspec_abi::TrapReason::Capacity)
            );
        }
        Ok(_) => panic!("expected RunnerEncoding completion"),
        Err(other) => panic!("expected RunnerEncoding, got {other:?}"),
    }

    match run_decline(Fallback::new(
        FallbackKind::Limit,
        "a value left the JIT runner's encoding".into(),
    )) {
        Err(Stop::Limit(msg)) => assert_eq!(msg, "a value left the JIT runner's encoding"),
        Err(other) => panic!("expected Stop::Limit, got {other:?}"),
        Ok(_) => panic!("expected Stop::Limit, got completion"),
    }
}

/// What a stopped decision reports, by the kind of stop and its message
fn stopped(decision: FallbackDecision) -> Option<(&'static str, String)> {
    let stop = match decision {
        FallbackDecision::Interpret(_, fallback) => {
            assert_eq!(fallback.why, "why");
            return None;
        }
        FallbackDecision::Stop(stop) => stop,
    };
    Some(match stop {
        Ok(report::Completion::Declined(report::Declined { why, interpreter })) => {
            assert_eq!(why, "why");
            match interpreter {
                None => ("declined", why),
                Some(report::Unanswered::Barred(barred)) => ("barred", barred),
                Some(report::Unanswered::Refused(_)) => panic!("the interpreter never ran"),
            }
        }
        Ok(report::Completion::RunnerEncoding { message, .. }) => ("encoding", message),
        Err(Stop::Unsupported(why)) => ("unsupported", why),
        Err(Stop::MaybeEval(why)) => ("unsettled", why),
        Err(Stop::Limit(why)) => ("limit", why),
        Ok(_) => panic!("an answer without an engine"),
        Err(other) => panic!("unexpected stop {other:?}"),
    })
}

#[test]
fn a_policy_decides_every_fallback_the_same_way_each_time() {
    use warpspec_abi::TrapReason;
    let barred = NeedsCompiled::Checkpoint;
    for (kind, forced) in [
        (FallbackKind::Routed(Route::TlcRuntime), "declined"),
        (FallbackKind::Declined(report::Decline::Runner), "declined"),
        (FallbackKind::Unsupported, "unsupported"),
        (FallbackKind::Unsettled, "unsettled"),
        (FallbackKind::Encoding(None), "encoding"),
        (
            FallbackKind::Trapped(TrapReason::Capacity, None),
            "encoding",
        ),
        (FallbackKind::Budget, "limit"),
        (FallbackKind::Limit, "limit"),
    ] {
        let decide = |cpu, interpreter| {
            let policy = Policy::of(cpu, interpreter, false).unwrap();
            stopped(policy.decide(Fallback::new(kind, "why".into())))
        };
        let required = Some((forced, "why".to_owned()));
        assert_eq!(decide(Cpu::Auto, Ok(may_interpret())), None, "{kind:?}");
        // a required engine stops alike whatever the options leave the interpreter
        for interpreter in [Ok(may_interpret()), Err(barred)] {
            assert_eq!(decide(Cpu::Jit, interpreter), required, "{kind:?}");
        }
        let automatic = match forced {
            "declined" => Some(("barred", barred.why().to_owned())),
            _ => required,
        };
        assert_eq!(decide(Cpu::Auto, Err(barred)), automatic, "{kind:?}");
    }
    for interpreter in [Ok(may_interpret()), Err(barred)] {
        assert_eq!(Policy::of(Cpu::Interp, interpreter, false), None);
    }
}

#[test]
fn only_a_requested_limit_stops_a_policy_with_an_interpreter() {
    use warpspec_gen::pipeline::types::{Budget, GenerationLimit};
    let n = |n| NonZeroU64::new(n).unwrap();
    let budget = |limit| DeclineReason::Budget {
        what: Budget::Temporaries,
        size: 6,
        limit,
    };
    for policy in [
        Policy::PreferJit(may_interpret()),
        Policy::CompiledOnly(NeedsCompiled::Storage),
        Policy::Require,
    ] {
        assert!(matches!(
            policy.limited(&budget(GenerationLimit::Requested(n(5)))),
            Some(Err(Stop::Limit(_)))
        ));
        assert!(
            policy
                .limited(&budget(GenerationLimit::Automatic(n(5))))
                .is_none()
        );
        assert!(policy.limited(&DeclineReason::IntegerWidth).is_none());
    }
}

/// A decline's outcome depends on who may search and, for the reasons that leave the initial
/// states' verdict open, on whether the interpreter can still give that verdict
#[test]
fn a_decline_falls_back_checks_the_initial_states_or_stops() {
    let unbounded = |entries| DeclineReason::UnboundedSet {
        expr: None,
        entries,
        limit: 15,
    };
    let effect = || DeclineReason::UnsupportedEffect {
        op: None,
        why: "print".into(),
    };
    let feature = || DeclineRule::UnprovenOperation.with_detail("feature");
    let barred = NeedsCompiled::Storage;
    for (reason, reads_registers, initial_only) in [
        (DeclineReason::InitialEvaluation, false, true),
        (effect(), true, true),
        (effect(), false, false),
        (feature(), true, true),
        (feature(), false, false),
        (unbounded(Some(16)), false, true),
        (unbounded(None), true, false),
        (DeclineReason::IntegerWidth, true, false),
    ] {
        let why = reason.to_string();
        let case = format!("{why}, reads registers: {reads_registers}");
        let after = |policy: Policy| policy.after_decline(&reason, reads_registers);

        let searches = matches!(reason, DeclineReason::InitialEvaluation);
        match after(Policy::PreferJit(may_interpret())) {
            AfterDecline::FallBack(_, None) => assert!(searches, "{case}"),
            AfterDecline::FallBack(_, Some(fallback)) => {
                assert!(!searches, "{case}");
                assert_eq!(fallback.why, why);
                assert_eq!(fallback.kind, FallbackKind::from(&reason), "{case}");
            }
            AfterDecline::CheckInitialOnly { .. } | AfterDecline::Stop(_) => {
                panic!("the interpreter may search: {case}")
            }
        }

        for policy in [Policy::Require, Policy::CompiledOnly(barred)] {
            match after(policy) {
                AfterDecline::CheckInitialOnly { .. } => assert!(initial_only, "{case}"),
                AfterDecline::Stop(Ok(report::Completion::Declined(declined))) => {
                    assert!(!initial_only, "{case}");
                    assert_eq!(declined.why, why);
                }
                AfterDecline::Stop(_) => panic!("a decline stops as one: {case}"),
                AfterDecline::FallBack(..) => panic!("the interpreter may not search: {case}"),
            }
        }
    }
}

/// The plan `args` give a check
fn plan_of(args: &[&str]) -> Plan {
    use clap::Parser;
    let cli =
        crate::request::Cli::try_parse_from(["warpspec", "check", "M.tla"].iter().chain(args))
            .unwrap();
    let crate::request::Cmd::Check(args) = cli.cmd else {
        panic!("expected check");
    };
    preflight(&args.try_into_request().unwrap())
        .ok()
        .expect("valid preflight plan")
}

#[test]
fn only_a_plain_breadth_first_check_admits_a_probe() {
    for args in [
        &[][..],
        &["--cpu"],
        &["--slots", "64"],
        &["--diff-trace"],
        &["--max-temps", "0"],
    ] {
        assert!(plan_of(args).probes, "{args:?}");
    }
    for args in [
        &["--dump-trace-json", "t.json"][..],
        &["--dump-trace-tla", "Trace.tla"],
        &["--dump-dot", "g.dot"],
        &["--dump-states", "s.txt"],
        &["--coverage"],
        &["--continue"],
        &["--dfid", "4"],
        &["--simulate"],
        &["--compact", "64"],
        &["--max-temps", "9"],
        &["--max-code-mb", "1"],
    ] {
        assert!(!plan_of(args).probes, "{args:?}");
    }
}
