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
                let SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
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
                    let SearchExit::Bfs(BfsExit::ExpansionFailure(e)) = &mut outcome else {
                        panic!("missing failure")
                    };
                    let occurrence = &mut e.history.rows[0].emissions[1].occurrence;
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
