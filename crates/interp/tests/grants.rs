//! What a run's grant lets it do outside its evaluation, the stack it gets only once the
//! memory gate admits it, and the proofs that let a search hand its finalizers nothing for a
//! lookup they never make

#[path = "support/effects.rs"]
mod effects;
#[path = "support/tlc_out.rs"]
mod tlc_out;

use std::path::{Path, PathBuf};

use warpspec_interp::{
    DumpFormat, DumpOption, Limits, NoEffects, Options, Recorded, Registers, Requirement,
    RunConfig, RunGrant, SeenStates, StartupOutcome, Stop, Verdict, check_with, startup,
};

/// A directory of its own for one spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Dir {
    /// The module `M` with `body` after its one variable `x`, under `cfg`
    fn spec(test: &str, body: &str, cfg: &str) -> Self {
        let dir = Self::new(test, cfg);
        dir.module("TLC, TLCExt, Naturals", body);
        dir
    }

    fn new(test: &str, cfg: &str) -> Self {
        let dir = Dir(std::env::temp_dir().join(format!(
            "warpspec_interp_grants_{}_{test}",
            std::process::id()
        )));
        let _ = std::fs::remove_dir_all(&dir.0);
        std::fs::create_dir_all(&dir.0).expect("a spec directory");
        std::fs::write(dir.0.join("M.cfg"), cfg).expect("write the cfg");
        dir
    }

    fn module(&self, extends: &str, body: &str) {
        std::fs::write(
            self.tla(),
            format!("---- MODULE M ----\nEXTENDS {extends}\nVARIABLE x\n{body}\n====\n"),
        )
        .unwrap();
    }

    fn tla(&self) -> PathBuf {
        self.0.join("M.tla")
    }

    fn cfg(&self) -> PathBuf {
        self.0.join("M.cfg")
    }

    fn dump(&self) -> PathBuf {
        self.0.join("states.dump")
    }
}

/// A check of `dir`'s spec under `grant`, dumping its states into the directory
fn dumped<C: RunGrant + Send>(dir: &Dir, grant: C) -> Result<warpspec_interp::Report, Stop> {
    let options = Options {
        dump: Some(DumpOption {
            path: dir.dump(),
            shown: "states.dump".into(),
            format: DumpFormat::States,
            width: warpspec_abi::fp::FpWidth::Narrow,
        }),
        ..Options::default()
    };
    check_with(
        &dir.tla(),
        &dir.cfg(),
        RunConfig {
            grant,
            limits: Limits::default(),
            options,
        },
    )
}

/// Whether `r` stopped the check, naming `why`
fn refused<T: std::fmt::Debug>(r: Result<T, Stop>, why: &str) -> bool {
    matches!(&r, Err(Stop::Unsupported(m)) if m.contains(why))
}

#[test]
fn a_dump_needs_the_owners_permit_even_when_it_holds_no_state() {
    const NEXT: &str = "Init == x = 0\nNext == x' = (x + 1) % 2";
    let searched = Dir::spec("dump_search", NEXT, "INIT Init\nNEXT Next\n");
    let granted = dumped(&searched, effects::startup()).expect("a dumped check");
    assert_eq!(granted.verdict, Verdict::Passed);
    assert!(searched.dump().exists(), "the granted dump");
    std::fs::remove_file(searched.dump()).expect("remove the dump");

    let r = dumped(&searched, effects::startup_denying_output());
    assert!(refused(r, "the owner denies"));
    assert!(!searched.dump().exists(), "a denied dump is never created");
    assert!(refused(dumped(&searched, NoEffects), "may have no effects"));
    assert!(refused(
        dumped(&searched, Recorded::default()),
        "creates no host file"
    ));
    assert!(!searched.dump().exists());

    // a check a false ASSUME settles before any state writes an empty dump, which needs the
    // same permit
    let settled = Dir::spec(
        "dump_empty",
        &format!("ASSUME FALSE\n{NEXT}"),
        "INIT Init\nNEXT Next\n",
    );
    let granted = dumped(&settled, effects::startup()).expect("a settled check");
    assert!(matches!(granted.verdict, Verdict::Assumption { .. }));
    assert_eq!(std::fs::read(settled.dump()).expect("the empty dump"), b"");
    std::fs::remove_file(settled.dump()).expect("remove the dump");
    let r = dumped(&settled, effects::startup_denying_output());
    assert!(refused(r, "the owner denies"));
    assert!(refused(dumped(&settled, NoEffects), "may have no effects"));
    assert!(
        !settled.dump().exists(),
        "a denied empty dump is never created"
    );
}

#[test]
fn ending_the_search_with_tlcset_exit_is_an_effect_of_the_run() {
    // TLC (the `exit` fixture): 2 states generated, 2 distinct, 1 left on the queue
    let dir = Dir::spec(
        "exit",
        "Init == x = 0\nNext == x' = x + 1 /\\ TLCSet(\"exit\", TRUE)\nInv == x < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let run = |grant| {
        check_with(
            &dir.tla(),
            &dir.cfg(),
            RunConfig {
                grant,
                limits: Limits::default(),
                options: Options::default(),
            },
        )
    };
    let recorded = run(Recorded::default()).expect("a recorded run keeps the exit");
    assert_eq!(recorded.verdict, Verdict::Passed);
    let s = &recorded.stats;
    assert_eq!((s.generated, s.distinct, s.queue), (2, 2, 1));
    let none = check_with(
        &dir.tla(),
        &dir.cfg(),
        RunConfig {
            grant: NoEffects,
            limits: Limits::default(),
            options: Options::default(),
        },
    );
    assert!(refused(
        none,
        "a TLCSet in an evaluation that may have no effects"
    ));
}

#[cfg(target_os = "linux")]
#[test]
fn a_stack_the_limits_leave_no_room_for_stops_before_startup() {
    use std::sync::atomic::{AtomicBool, Ordering};
    use warpspec_interp::MemoryLimit;

    let dir = Dir::spec(
        "stack",
        "ASSUME PrintT(\"startup\")\nInit == x = 0\nNext == x' = x",
        "INIT Init\nNEXT Next\n",
    );
    // the process already holds more address space than this
    let tight = || Limits {
        memory: MemoryLimit {
            address_space: Some(1 << 20),
            resident_growth: None,
        },
        ..Limits::default()
    };
    let ran = AtomicBool::new(false);
    let r = startup(
        &dir.tla(),
        &dir.cfg(),
        RunConfig {
            grant: Recorded::default(),
            limits: tight(),
            options: Options::default(),
        },
        |_| {
            ran.store(true, Ordering::SeqCst);
            Ok(())
        },
    );
    assert!(
        matches!(&r, Err(Stop::Memory(m)) if m.contains("stack")),
        "{r:?}"
    );
    assert!(!ran.load(Ordering::SeqCst), "startup never ran");
    let checked = check_with(
        &dir.tla(),
        &dir.cfg(),
        RunConfig {
            grant: Recorded::default(),
            limits: tight(),
            options: Options::default(),
        },
    );
    assert!(
        matches!(&checked, Err(Stop::Memory(m)) if m.contains("stack")),
        "{checked:?}"
    );
}

/// What a fixture's typed run proves and hands its finalizers: whether the registers and the
/// seen states are proven unused before the search, and how many registers the search hands on
fn lookups(tla: &Path, cfg: &Path) -> (bool, bool, Option<usize>, bool) {
    startup(
        tla,
        cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(run) => {
                let registers = run.prove_unused::<Registers>().is_some();
                let seen = run.prove_unused::<SeenStates>().is_some();
                let (_, exit) = run.search()?;
                let handed = match exit.registers() {
                    Requirement::Supplied(r) => Some(r.len()),
                    Requirement::Unused(_) => None,
                };
                let seen_handed = matches!(exit.seen_states(), Requirement::Supplied(_));
                Ok((registers, seen, handed, seen_handed))
            }
            StartupOutcome::Settled(s) => panic!("startup settled: {:?}", s.verdict),
        },
    )
    .expect("a typed run")
}

#[test]
fn a_register_read_anywhere_the_finalizers_reach_blocks_the_unused_proof() {
    // `default`: the ALIAS reads register 3 through TLCGetOrDefault, which Next set to 17
    let fixture = tlc_out::fixture("default");
    let (registers, seen, handed, seen_handed) =
        lookups(&fixture.join("R.tla"), &fixture.join("R.cfg"));
    assert!(!registers, "TLCGetOrDefault reads the registers");
    assert!(seen, "nothing reads the seen states");
    assert_eq!(handed, Some(1), "the search hands on register 3");
    assert!(!seen_handed);

    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n";
    for (test, body, unused) in [
        // a pure ALIAS over a pure Next reads no register
        (
            "pure",
            "Init == x = 0\nNext == x' = x + 1\nInv == x < 1\nA == [v |-> x]",
            true,
        ),
        // through an operator passed by reference
        (
            "reference",
            "Init == x = 0\nNext == x' = x + 1\nInv == x < 1\nGet(k) == TLCGet(k)\n\
             Apply(F(_), k) == F(k)\nA == [v |-> Apply(Get, \"level\")]",
            false,
        ),
        // through a wrapper TLCExt defines
        (
            "wrapper",
            "Init == x = 0\nNext == x' = x + 1\nInv == x < 1\n\
             A == [v |-> TLCGetAndSet(1, LAMBDA a, b: a + b, 1, 0)]",
            false,
        ),
        // the trace recovery before the ALIAS evaluates Next again
        (
            "recovery",
            "Init == x = 0\nNext == x' = x + 1 /\\ TLCSet(1, x)\nInv == x < 1\nA == [v |-> x]",
            false,
        ),
    ] {
        let dir = Dir::spec(test, body, cfg);
        let (registers, _, handed, _) = lookups(&dir.tla(), &dir.cfg());
        assert_eq!(registers, unused, "{test}");
        assert_eq!(handed.is_none(), unused, "{test}");
    }
}

fn config<C: RunGrant>(grant: C) -> RunConfig<C> {
    RunConfig {
        grant,
        limits: Limits::default(),
        options: Options::default(),
    }
}

#[test]
fn a_private_record_never_reaches_the_live_file() {
    let dir = Dir::new("write", "INIT Init NEXT Next");
    let path = dir.0.join("grant.json");
    dir.module(
        "Json",
        &format!(
            r#"ASSUME JsonSerialize("{}", <<7>>)
Init == x = 0
Next == x' = x"#,
            path.display()
        ),
    );
    std::fs::write(&path, "[]").unwrap();
    for refused in [
        check_with(&dir.tla(), &dir.cfg(), config(NoEffects)),
        check_with(&dir.tla(), &dir.cfg(), config(Recorded::default())),
    ] {
        assert!(matches!(refused, Err(Stop::Unsupported(_))), "{refused:?}");
        assert_eq!(std::fs::read(&path).unwrap(), b"[]");
    }
    let report = check_with(&dir.tla(), &dir.cfg(), config(effects::startup())).unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
    assert_eq!(std::fs::read(&path).unwrap(), b"[7]");
}

#[test]
fn captured_environment_replaces_the_host_and_a_probe_cannot_skip_it() {
    use warpspec_abi::effect_gate::{Observation, SpeculativeRun};
    use warpspec_abi::{AfterSearch, DeniedEffect, EffectGate, ReuseBlockedReason};
    use warpspec_interp::{CapturedInputs, ProbeFailure, probe};

    let dir = Dir::new("environment", "INIT Init NEXT Next");
    dir.module(
        "TLC, IOUtils",
        r#"ASSUME PrintT(IOEnv.WS_TEST)
Init == x = IOEnv.WS_TEST
Next == x' = x"#,
    );
    let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    assert_eq!(
        probe(
            gate.probe_ledger(SpeculativeRun::Tier0),
            &dir.tla(),
            &dir.cfg(),
            config(NoEffects)
        )
        .unwrap_err(),
        ProbeFailure::Reuse(ReuseBlockedReason::Denied(DeniedEffect::Observation(
            Observation::World
        )))
    );
    let inputs = CapturedInputs::with_environment(vec![("WS_TEST".into(), "captured".into())]);
    let grant = Recorded::with_inputs(inputs.clone());
    let report = startup(&dir.tla(), &dir.cfg(), config(grant), |run| {
        let StartupOutcome::Ready(ready) = run else {
            panic!("expected search")
        };
        assert_eq!(ready.snapshot().unwrap().inputs(), &inputs);
        let (run, exit) = ready.search()?;
        Ok(run.finish(exit)?.report)
    })
    .unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
    assert_eq!(report.prints.values(), [vec![r#""captured""#]]);
    assert!(!report.changed_world);
}

#[test]
fn startup_draws_replay_by_position_and_input_without_repeating_effects() {
    use warpspec_interp::{DrawCall, DrawInput, ReplayError};
    use warpspec_tlc_value::{Budget, Lazy, Value};

    let dir = Dir::spec(
        "draws",
        r#"ASSUME PrintT(RandomElement(1..3)) /\ PrintT(RandomElement(1..3)) /\ TLCSet(1, 7)
Init == x = TLCGet(1)
Next == x' = x /\ PrintT(x)"#,
        "INIT Init NEXT Next",
    );
    fn run<C: RunGrant + Send>(dir: &Dir, grant: C) -> warpspec_interp::Report {
        let mut config = config(grant);
        config.options.seed = Some(1234);
        startup(&dir.tla(), &dir.cfg(), config, |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search")
            };
            let snapshot = ready.snapshot().unwrap().clone();
            assert_eq!(snapshot.draw_position().get(), 2);
            let (run, exit) = ready.search()?;
            let report = run.finish(exit)?.report;
            assert_eq!(snapshot.draw_position().get(), 2);
            assert_eq!(
                snapshot.output().prints,
                report
                    .prints
                    .in_phase(warpspec_interp::PrintPhase::Assumptions)
            );
            Ok(report)
        })
        .unwrap()
    }
    let recorded = run(&dir, Recorded::default());
    let live = run(&dir, effects::startup());
    assert_eq!(live.prints, recorded.prints);
    assert_eq!(recorded.verdict, Verdict::Passed);
    assert_eq!((recorded.stats.generated, recorded.stats.distinct), (2, 1));
    let startup = recorded
        .prints
        .in_phase(warpspec_interp::PrintPhase::Assumptions);
    let searched = warpspec_interp::PrintPhase::Search;
    assert_eq!(recorded.prints.in_phase(searched), [vec!["7"]]);
    let call = |n| {
        let value = Value::Lazy(Lazy::Interval(1, n).into());
        DrawCall::RandomElement(DrawInput::new(&value, Budget::TLC32_TEST).unwrap())
    };
    let inputs = recorded.replay_inputs.unwrap();
    assert_eq!(
        inputs.clone().replay_draws([call(3), call(3)]).unwrap(),
        [startup[0][0].clone(), startup[1][0].clone()]
    );
    assert_eq!(
        inputs.clone().replay_draws([call(3), call(4)]),
        Err(ReplayError::Mismatch(1))
    );
    assert_eq!(
        inputs.clone().replay_draws([call(3)]),
        Err(ReplayError::Mismatch(1))
    );
    assert_eq!(
        inputs.replay_draws([call(3), call(3), call(3)]),
        Err(ReplayError::Mismatch(2))
    );
}

#[test]
fn a_snapshot_cannot_upgrade_an_effect_free_machine() {
    use warpspec_interp::{
        CompileDecline, CompileRequest, CompileTarget, EffectGrant, ProbePlatform,
    };

    let dir = Dir::spec(
        "no_upgrade",
        "Init == x = 0\nNext == x' = x",
        "INIT Init NEXT Next",
    );
    startup(&dir.tla(), &dir.cfg(), config(NoEffects), |outcome| {
        let StartupOutcome::Ready(ready) = outcome else {
            panic!("expected search")
        };
        let snapshot = ready.snapshot().unwrap();
        let runtime = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));
        assert_eq!(
            snapshot.compiler_input(runtime).err(),
            Some(CompileDecline::RuntimeEffectsDenied)
        );
        let probe = CompileRequest::probe(ProbePlatform::Cpu);
        assert_eq!(snapshot.compiler_input(probe).unwrap().request, probe);
        Ok(())
    })
    .unwrap();
}

#[test]
fn a_startup_clock_definition_records_one_replayable_sample() {
    use warpspec_interp::{DrawCall, ReplayError};

    let dir = Dir::spec(
        "clock",
        r#"Started == JavaTime
ASSUME PrintT(Started) /\ Started >= 0
Init == x = Started
Next == x' = Started /\ PrintT(x)"#,
        "INIT Init NEXT Next",
    );
    let report = startup(
        &dir.tla(),
        &dir.cfg(),
        config(effects::startup()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search")
            };
            assert_eq!(ready.snapshot().unwrap().draw_position().get(), 1);
            let (run, exit) = ready.search()?;
            Ok(run.finish(exit)?.report)
        },
    )
    .unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
    let inputs = report.replay_inputs.unwrap();
    let sample = inputs.clone().replay_draws([DrawCall::JavaTime]).unwrap();
    assert_eq!(sample.len(), 1);
    assert!(sample[0].parse::<u32>().unwrap() <= i32::MAX as u32);
    assert_eq!(report.prints.values(), [sample.clone(), sample]);
    assert_eq!(inputs.replay_draws([]), Err(ReplayError::Mismatch(0)));
}
