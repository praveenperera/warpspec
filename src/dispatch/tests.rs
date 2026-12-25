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
