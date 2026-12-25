use super::*;
use std::fs;
use warpspec_abi::wire::claim::Occurrence;

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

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
            let input = ready.snapshot().unwrap().compiler_input(CPU).unwrap();
            let package = pipeline::compile(&input, Default::default()).unwrap();
            assert_eq!(package.lir().unwrap().meta.tlc_action_ids, [0, 0]);
            for engine in [Engine::Jit, Engine::Rustc] {
                let request = ready.packed_request(&ready.bind_input(&input).unwrap(), &package)?;
                let exit = match engine {
                    Engine::Jit => JitRun::new(&package, &request)
                        .unwrap()
                        .search_with(&Default::default())
                        .unwrap(),
                    Engine::Rustc => rustc::prepare(&package, &request)
                        .unwrap()
                        .build(dir.path())
                        .unwrap()
                        .run_with(dir.path(), &Default::default())
                        .unwrap(),
                };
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
                *predicate = Predicate::EncodingOverflow {};
                let claim = &ExitClaim::new(request.clone(), outcome).unwrap();
                let (which, path) =
                    invariant_overflow(claim, &package)?.unwrap_or_else(|| panic!("{claim:?}"));
                assert_eq!(which.name.as_str(), "Inv");
                assert_eq!(path.steps.len(), 1);
                assert_eq!(path.states, [vec![0], vec![2]]);
                assert!(path.pruned.is_none());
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
            }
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
    for engine in [Engine::Jit, Engine::Rustc] {
        let internal = ClaimStop::Internal {
            message: "missing walk".to_owned().try_into().unwrap(),
        };
        assert!(
            matches!(claim_decline(engine, &internal), Err(Stop::Fault(m)) if m == "missing walk")
        );
        let unsupported = ClaimStop::Refusal {
            reason: "no temporal support".to_owned().try_into().unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &unsupported),
            Ok(Retry::Unsupported(_))
        ));
        let unsettled = ClaimStop::Unsettled {
            reason: "the value core declined an operation: probe"
                .to_owned()
                .try_into()
                .unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &unsettled),
            Ok(Retry::Unsettled(ref m)) if m == "the value core declined an operation: probe"
        ));
        assert!(matches!(
            claim_decline(engine, &unsettled).unwrap().into_forced(),
            Err(Stop::MaybeEval(ref m)) if m == "the value core declined an operation: probe"
        ));
        let encoding = ClaimStop::Encoding {
            site: NonZeroU64::new(1).unwrap(),
        };
        assert!(matches!(
            claim_decline(engine, &encoding),
            Ok(Retry::Limit(_))
        ));
        assert!(matches!(
            claim_decline(engine, &encoding).unwrap().into_forced(),
            Err(Stop::Limit(_))
        ));
        let capacity = ClaimStop::Capacity {
            limit: warpspec_abi::CapacityKind::TableFull,
        };
        assert!(matches!(
            claim_decline(engine, &capacity),
            Err(Stop::Limit(_))
        ));
    }
    assert!(matches!(Run::from(JitError::Probe), Run::Failed(_)));
    assert!(matches!(
        Run::from(rustc::Refused::Request("model name")),
        Run::Failed(_)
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
        let initial_digest =
            crate::cache::key::Sources::read_rereadable(&req.spec, &req.cfg, &req.options)
                .ok()
                .map(|sources| sources.digest());
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::begin(&req, true, initial_digest, &effects);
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
                let engines = Engines {
                    cache: None,
                    tier0: &mut race,
                    compile_deadline: None,
                    cpu_key: CacheKey::Uncomputed,
                };
                deadline_from_gpu(
                    ready,
                    eligibility::Platform::Metal,
                    &Plan::default(),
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
        .env_remove(tier0::ENV)
        .env_remove(tier0::ENV_RACE)
        .env_remove(tier0::ENV_MAX_MS)
        .env_remove(tier0::ENV_MAX_STATES)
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
        let store =
            crate::cache::test_support::store_for_check(&req, crate::cache::SourceDigest::ReadNow)
                .unwrap();
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::begin(&req, false, None, &effects);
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
                let engines = Engines {
                    cache: store.as_ref(),
                    tier0: &mut race,
                    compile_deadline: None,
                    cpu_key: CacheKey::Uncomputed,
                };
                let before = COMPILE_CALLS.with(std::cell::Cell::get);
                let done = execute(ready, Cpu::Jit, &plan, req.compile, engines, &mut output)?;
                let calls = COMPILE_CALLS.with(std::cell::Cell::get) - before;
                Ok((calls, done))
            },
        )
        .unwrap();
        let report::Completion::Answer(answer) = result else {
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
    fs::write(&meta_file, b"corrupt metadata").unwrap();
    let (recover_calls, recover_answer) = run_once(&[]);
    assert_eq!(
        recover_calls, 1,
        "corrupt metadata must fall back to pipeline::compile"
    );
    assert_eq!(recover_answer.verdict(), &interp::Verdict::Passed);

    // subsequent run hits the freshly rewritten metadata and skips compile again
    let (after_recover_calls, _) = run_once(&[]);
    assert_eq!(after_recover_calls, 0);

    // --no-cache and --cache-max 0 still compile normally
    let (no_cache_calls, _) = run_once(&["--no-cache"]);
    assert_eq!(no_cache_calls, 1);
    let (zero_budget_calls, _) = run_once(&["--cache-max", "0"]);
    assert_eq!(zero_budget_calls, 1);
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
    assert!(plan.needs_compiled().is_some());

    let run_decline = |reason: Retry| {
        let effects = CheckEffects::new().unwrap();
        let mut race = tier0::Race::begin(&req, false, None, &effects);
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
                Policy::PreferJit.decline(ready, &plan, reason, &mut race, &mut output)
            },
        )
    };

    // Retry::Declined preserves Declined with Barred interpreter reason
    match run_decline(Retry::Declined("no lowering".into())) {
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

    // Retry::Unsupported stops with Stop::Unsupported directly
    match run_decline(Retry::Unsupported("runner refused".into())) {
        Err(Stop::Unsupported(msg)) => assert_eq!(msg, "runner refused"),
        Err(other) => panic!("expected Stop::Unsupported, got {other:?}"),
        Ok(_) => panic!("expected Stop::Unsupported, got completion"),
    }

    // Retry::Unsettled stops with Stop::MaybeEval directly
    match run_decline(Retry::Unsettled("value core unsettled".into())) {
        Err(Stop::MaybeEval(msg)) => assert_eq!(msg, "value core unsettled"),
        Err(other) => panic!("expected Stop::MaybeEval, got {other:?}"),
        Ok(_) => panic!("expected Stop::MaybeEval, got completion"),
    }

    // Retry::Limit stops with Stop::Limit directly (never rewritten to Stop::Unsupported!)
    match run_decline(Retry::Limit(
        "a value left the JIT runner's encoding".into(),
    )) {
        Err(Stop::Limit(msg)) => assert_eq!(msg, "a value left the JIT runner's encoding"),
        Err(other) => panic!("expected Stop::Limit, got {other:?}"),
        Ok(_) => panic!("expected Stop::Limit, got completion"),
    }
}
