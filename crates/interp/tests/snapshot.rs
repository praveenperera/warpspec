//! Startup runs once on the run's own machine, which the run continues, and freezes into a
//! snapshot other threads and a compiler read; each run's effects are what its grant allows

use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, CompileDecline, CompileRequest, CompileTarget, EffectGrant, FinalReport,
    Limits, NoEffects, Options, Postconditions, ProbePlatform, Recorded, RunConfig, RunGrant,
    StartupOutcome, StartupReport, StartupSnapshot, Stop, Verdict, startup,
};

const SPEC: &str = r#"---- MODULE Snap ----
EXTENDS Naturals, TLC
VARIABLE x, y
K == CHOOSE n \in 1..3 : n = 2
Mark == PrintT("startup") /\ TLCSet(1, 7)
ASSUME Mark
Init == x = 0 /\ y = "a"
Inc == x < 2 /\ x' = x + K /\ UNCHANGED y
Flip == y' = (IF y = "a" THEN "b" ELSE "a") /\ UNCHANGED x
Next == Inc \/ Flip
Post == TLCGet(1) = 7
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";

const PLAIN_CFG: &str = "INIT Init\nNEXT Next\n";

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What a run reports: settled at startup, or searched and finalized, with whether its
/// snapshot froze and what it froze
enum Ran {
    Settled(StartupReport),
    Finished {
        snapshot: Result<(Vec<String>, Vec<Vec<String>>), CompileDecline>,
        compiler: Result<usize, CompileDecline>,
        report: Box<FinalReport>,
    },
}

/// Runs the module `text`, named `name`, under `cfg` with `grant`, in a directory of the
/// test's own
fn run<C: RunGrant + Send>(
    test: &str,
    name: &str,
    text: &str,
    cfg: &str,
    grant: C,
) -> Result<Ran, Stop> {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_{test}",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let (spec, conf) = (
        dir.0.join(format!("{name}.tla")),
        dir.0.join(format!("{name}.cfg")),
    );
    std::fs::write(&spec, text).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    startup(
        &spec,
        &conf,
        RunConfig {
            grant,
            limits: Limits::default(),
            options: Options::default(),
        },
        |outcome| match outcome {
            StartupOutcome::Settled(report) => Ok(Ran::Settled(report)),
            StartupOutcome::Ready(ready) => {
                let snapshot = ready
                    .snapshot()
                    .map(|s| (s.variables().to_vec(), s.output().prints.clone()))
                    .map_err(Clone::clone);
                let compiler = ready.snapshot().map_err(Clone::clone).and_then(|s| {
                    s.compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
                        .map(|c| c.names.len())
                });
                let (searched, exit) = ready.search()?;
                let report = Box::new(searched.finish(exit)?);
                Ok(Ran::Finished {
                    snapshot,
                    compiler,
                    report,
                })
            }
        },
    )
}

#[test]
fn startup_runs_once_and_the_run_continues_on_its_machine() {
    let Ran::Finished {
        snapshot,
        compiler,
        report,
    } = run("once", "Snap", SPEC, CFG, Recorded::default()).expect("a run")
    else {
        panic!("startup settled the check");
    };
    let (vars, startup_prints) = snapshot.expect("a snapshot");
    assert_eq!(vars, ["x", "y"]);
    // TLC prints as it computes Mark at startup and again as it checks the ASSUME
    // (TLC 2026.11.28), and nothing of startup runs again
    let line = vec!["\"startup\"".to_string()];
    assert_eq!(startup_prints, [line.clone(), line.clone()]);
    assert!(compiler.expect("a compiler input") > 0);
    assert_eq!(report.report.verdict, Verdict::Passed);
    assert_eq!(report.report.prints, [line.clone(), line]);
    assert_eq!(report.report.startup_prints, 2);
    // the register startup set is the search's and the POSTCONDITION's
    assert!(matches!(
        &report.finalized.postconditions,
        Postconditions::Ran { outcomes: o, .. } if o.len() == 1
            && o[0].name == "Post"
            && o[0].held == warpspec_interp::PostconditionHeld::True
    ));
}

#[test]
fn an_effect_free_run_refuses_a_print_a_recorded_one_keeps_it() {
    let refused = run("effects-free", "Snap", SPEC, CFG, NoEffects);
    assert!(
        matches!(&refused, Err(Stop::Unsupported(why)) if why.contains("a print in an evaluation that may have no effects")),
        "{:?}",
        refused.as_ref().err()
    );
    let kept = run("effects-kept", "Snap", SPEC, CFG, Recorded::default()).expect("a run");
    assert!(matches!(kept, Ran::Finished { .. }));
}

#[test]
fn snapshots_cross_threads() {
    fn shared<T: Send + Sync>() {}
    shared::<StartupSnapshot>();
}

/// TLC prints what an ASSUME prints before it finds the ASSUME false, and a startup that
/// settles keeps those lines
#[test]
fn a_settled_startup_keeps_what_it_printed() {
    let text = "---- MODULE Early ----\nEXTENDS TLC\nVARIABLE x\n\
                ASSUME PrintT(\"before\") /\\ FALSE\nInit == x = 0\nNext == x' = x\n====\n";
    match run("settled", "Early", text, PLAIN_CFG, Recorded::default()) {
        Ok(Ran::Settled(StartupReport {
            verdict: Verdict::Assumption { .. },
            prints,
            ..
        })) => assert_eq!(prints, [vec!["\"before\"".to_string()]]),
        Ok(Ran::Settled(s)) => panic!("settled otherwise: {:?}", s.verdict),
        Ok(Ran::Finished { .. }) => panic!("a false ASSUME let the search start"),
        Err(e) => panic!("startup stopped: {e:?}"),
    }
}

/// Neither a run granted no effects nor one that records them reads a file: a recorded one
/// reads only the inputs its caller supplied, an environment here
#[test]
fn a_run_without_the_host_refuses_to_read_a_file() {
    let data = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_data",
        std::process::id()
    )));
    std::fs::create_dir_all(&data.0).expect("a data directory");
    let file = data.0.join("one.json");
    std::fs::write(&file, "[1]").expect("write the data");
    let text = format!(
        "---- MODULE Reads ----\nEXTENDS Naturals, Sequences, Json\nVARIABLE x\n\
         Init == x = Len(JsonDeserialize(\"{}\"))\nNext == x' = x\n====\n",
        file.display()
    );
    let inputs = CapturedInputs::with_environment(vec![("K".into(), "v".into())]);
    let outcomes = [
        run("file-free", "Reads", &text, PLAIN_CFG, NoEffects),
        run(
            "file-recorded",
            "Reads",
            &text,
            PLAIN_CFG,
            Recorded::with_inputs(inputs),
        ),
    ];
    for outcome in outcomes {
        match outcome {
            Err(Stop::Unsupported(why)) => {
                assert!(why.contains("Json!JsonDeserialize"), "{why}");
                assert!(why.contains("may not read the host"), "{why}");
            }
            Err(e) => panic!("stopped otherwise: {e:?}"),
            Ok(_) => panic!("a run without the host read a file"),
        }
    }
}

/// TLCCache keeps what startup cached in the machine that cached it, so its snapshot is
/// declined, while the run continues on that machine with the cache it filled
#[test]
fn a_startup_that_fills_tlc_cache_declines_its_snapshot_and_still_runs() {
    let text = "---- MODULE Cached ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\n\
                F(k) == TLCCache(k + 1, k)\nASSUME F(1) = 2\nInit == x = 0\n\
                Next == x' = x\n====\n";
    match run("cache", "Cached", text, PLAIN_CFG, Recorded::default()) {
        Ok(Ran::Finished {
            snapshot,
            compiler,
            report,
        }) => {
            assert_eq!(snapshot.err(), Some(CompileDecline::CacheFilled));
            assert_eq!(compiler.err(), Some(CompileDecline::CacheFilled));
            assert_eq!(report.report.verdict, Verdict::Passed);
            assert_eq!(report.report.stats.distinct, 1);
        }
        Ok(Ran::Settled(s)) => panic!("settled: {:?}", s.verdict),
        Err(e) => panic!("stopped: {e:?}"),
    }
}

#[test]
fn a_stopped_startup_queue_never_reaches_a_compiled_runner() {
    let text = r#"---- MODULE ExitAssume ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet("exit", TRUE)
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 2
===="#;
    let Ok(Ran::Finished {
        compiler, report, ..
    }) = run(
        "exit",
        "ExitAssume",
        text,
        "INIT Init NEXT Next INVARIANT Inv",
        Recorded::default(),
    )
    else {
        panic!("expected the interpreter to finish Init")
    };
    assert_eq!(compiler, Err(CompileDecline::QueueStopped));
    assert_eq!(report.report.verdict, Verdict::Passed);
    let stats = report.report.stats;
    assert_eq!(
        (stats.generated, stats.distinct, stats.depth, stats.queue),
        (1, 1, 1, 1)
    );
}

/// A startup that drew at random froze, but a compiler cannot draw the same values again
#[test]
fn a_startup_draw_declines_the_compiler_input() {
    let text = "---- MODULE Drawn ----\nEXTENDS Naturals, TLC, Randomization\nVARIABLE x\n\
                C == RandomElement(1..3)\nASSUME C \\in 1..3\nInit == x = 0\n\
                Next == x' = x\n====\n";
    match run("draw", "Drawn", text, PLAIN_CFG, Recorded::default()) {
        Ok(Ran::Finished {
            snapshot, compiler, ..
        }) => {
            assert!(snapshot.is_ok());
            assert_eq!(compiler.err(), Some(CompileDecline::StartupDraws));
        }
        Ok(Ran::Settled(s)) => panic!("settled: {:?}", s.verdict),
        Err(e) => panic!("stopped: {e:?}"),
    }
}

/// TLC's `TLCSet("-Dk", v)` sets the Java system property k, which `TLCGet("-Dk")` then reads
/// as a string (TLC 2026.11.28: exit 0 with x = "42"), so a run that holds only the command
/// line's properties refuses the write rather than fail the ASSUME
#[test]
fn a_java_property_write_is_refused() {
    let text = "---- MODULE Prop ----\nEXTENDS TLC\nVARIABLE x\n\
                ASSUME TLCSet(\"-Dws.probe\", 42)\nInit == x = TLCGet(\"-Dws.probe\")\n\
                Next == UNCHANGED x\n====\n";
    match run("property", "Prop", text, PLAIN_CFG, Recorded::default()) {
        Err(Stop::Unsupported(why)) => assert!(why.contains("Java system property"), "{why}"),
        Err(e) => panic!("stopped otherwise: {e:?}"),
        Ok(Ran::Settled(s)) => panic!("settled: {:?}", s.verdict),
        Ok(Ran::Finished { report, .. }) => panic!("finished: {:?}", report.report.verdict),
    }
}

/// StartupSnapshot::compiler_input projects configured constants, operator memos, and
/// registers across Value::to_canon into a canonical Tree without exposing warpspec-tlc-value
#[test]
fn compiler_input_exposes_canonical_startup_constants_and_registers() {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_canon_startup",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let spec = dir.0.join("CanonStart.tla");
    let cfg = dir.0.join("CanonStart.cfg");
    std::fs::write(
        &spec,
        "---- MODULE CanonStart ----\nEXTENDS Naturals, TLC\nCONSTANT N\nVARIABLE x\n\
         Double == N * 2\nASSUME Double = 6 /\\ TLCSet(1, <<\"a\", N>>)\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "CONSTANT N = 3\nINIT Init\nNEXT Next\n").unwrap();
    let res = startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().expect("snapshot").clone();
            let input = snap
                .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
                .expect("compiler input");
            assert!(input.startup.had_effects);
            assert_eq!(input.startup.cfg.len(), 1);
            let n = input.startup.cfg[0].as_ref().expect("canonical N");
            assert_eq!(n.to_string(), "3");
            assert_eq!(input.startup.registers.len(), 1);
            assert_eq!(
                input.startup.registers[0].0,
                warpspec_interp::StartupRegister::Index(1)
            );
            let reg_val = input.startup.registers[0]
                .1
                .as_ref()
                .expect("canonical reg");
            assert_eq!(reg_val.to_string(), "<<\"a\", 3>>");
            let entries: Vec<_> = input.startup.registers.into_iter().collect();
            assert_eq!(entries, &*input.startup.registers);
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        },
    )
    .expect("run succeeded");
    assert_eq!(res.report.verdict, Verdict::Passed);
}

/// The finalizer reads the supplied totals without recounting a compiled search
#[test]
fn compiled_passed_exit_finishes_postcondition_through_ready_run() {
    use warpspec_abi::{
        search_counts::WorkerStop,
        wire::claim::{BfsExit, ExitClaim, SearchExit},
    };
    use warpspec_interp::{CompiledRegisters, CompiledSeenStates, StartupRegister};
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_compiled_exit",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).unwrap();
    let spec = dir.0.join("CompPost.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE CompPost ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 42)
Init == x = 0
Next == x' = (x+1) % 10000
Post == TLCGet(1) = 42 /\ TLCGet("distinct") = 10000 /\ TLCGet("stats").generated = 10001 /\ TLCGet("diameter") = 10000
===="#,
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init NEXT Next POSTCONDITION Post").unwrap();
    let limited = || {
        RunConfig::recorded(
            Options::default(),
            Limits {
                max_distinct: Some(1),
                ..Limits::default()
            },
        )
    };
    let control = startup(&spec, &cfg, limited(), |out| {
        let StartupOutcome::Ready(run) = out else {
            panic!("expected search")
        };
        run.search().map(|_| ())
    });
    assert!(matches!(control, Err(Stop::Limit(_))));
    for bridge in [false, true] {
        let res = startup(&spec, &cfg, limited(), |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run")
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let bound = ready.bind_input(&input).unwrap();
            assert!(ready.prove_unused::<warpspec_interp::Registers>().is_none());
            let registers = CompiledRegisters::Supplied(vec![(
                StartupRegister::Index(1),
                input.startup.tree.int(42),
            )]);
            let seen_states = CompiledSeenStates::Unused(ready.prove_unused().unwrap());
            let (searched, verified) = if bridge {
                use warpspec_interp::{
                    CompiledCounts, CompiledOutcome, CompiledSearchExit, InitCount, Stats,
                };
                ready.accept_compiled_exit(
                    &bound,
                    CompiledSearchExit {
                        counts: CompiledCounts::AtStop(Stats {
                            init: Some(InitCount {
                                generated: 1,
                                distinct: 1,
                            }),
                            generated: 10001,
                            distinct: 10000,
                            depth: 10000,
                            widest_level: 1,
                            ..Stats::default()
                        }),
                        diameter: Some(10000),
                        outcome: CompiledOutcome::Passed,
                        search_prints: vec![],
                        registers,
                        seen_states,
                        under_symmetry: None,
                    },
                )?
            } else {
                let counts = WorkerStop {
                    initial: 1,
                    generated: 10001,
                    distinct: 10000,
                    diameter: 10000,
                    queue: 0,
                };
                let claim = ExitClaim::new(
                    ready.claim_request(&bound)?,
                    SearchExit::Bfs(BfsExit::Finished {
                        totals: counts,
                        roots: 1,
                    }),
                )
                .unwrap();
                let exit = ready.bind_claim(&bound, claim, registers, seen_states)?;
                ready.accept_claim(exit)?
            };
            searched.finish(verified)
        });
        let res = res.unwrap();
        assert_eq!(res.report.verdict, Verdict::Passed);
        assert_eq!(
            (
                res.report.stats.generated,
                res.report.stats.distinct,
                res.report.stats.depth
            ),
            (10001, 10000, 10000)
        );
        let Postconditions::Ran { outcomes } = res.finalized.postconditions else {
            panic!("expected postcondition")
        };
        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].name, "Post");
        assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
    }
}

/// The compiler input carries the checks startup made active, each set in TLC's order with
/// its source, expression and the values its scope binds, and Next's actions as startup split
/// them, with their labels' arguments
#[test]
fn the_compiler_input_carries_the_active_checks_and_the_split_actions() {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_active_checks",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let spec = dir.0.join("Active.tla");
    let cfg = dir.0.join("Active.cfg");
    std::fs::write(
        &spec,
        "---- MODULE Active ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\n\
         Init == x = 0\nInc(i) == x < N /\\ x' = x + i\nNext == \\E i \\in 1..2 : Inc(i)\n\
         TypeOK == x \\in 0..N + 1\nBounded == \\A k \\in {N + 1} : [](x <= k)\n\
         Starts == x = 0\nGrows == [][x' >= x]_x\nReaches == []<>(x >= 0)\n====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
         PROPERTY Bounded Starts Grows Reaches\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let res = startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().expect("snapshot").clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .expect("compiler input");
            assert_eq!(
                input.request,
                CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime))
            );
            let checks = &input.checks;
            let names = |cs: &[warpspec_sema::startup::ActiveCheck<'_>]| {
                cs.iter()
                    .map(|c| c.source.property.clone())
                    .collect::<Vec<_>>()
            };
            // the INVARIANT, then the `[]P` TLC promotes out of a PROPERTY
            assert_eq!(names(&checks.invariants), ["TypeOK", "Bounded"]);
            assert_eq!(names(&checks.init), ["Starts"]);
            assert_eq!(names(&checks.action), ["Grows"]);
            assert_eq!(names(&checks.temporal), ["Reaches"]);
            // the promoted `[]P` keeps the value its `\A` bound
            let bound: Vec<String> = checks.invariants[1]
                .scope
                .frames
                .iter()
                .flatten()
                .filter_map(|b| match b {
                    warpspec_sema::startup::CapturedBinding::Value(Ok(v)) => Some(v.to_string()),
                    _ => None,
                })
                .collect();
            assert_eq!(bound, ["4"]);
            // the action split, in TLC's order, each with its constant argument
            let actions: Vec<(String, u64, Vec<String>)> = input
                .actions
                .iter()
                .map(|a| {
                    let args = match &a.args {
                        warpspec_sema::startup::ActionArgs::Values(xs) => xs
                            .iter()
                            .map(|v| v.as_ref().expect("canonical").to_string())
                            .collect(),
                        other => panic!("constant arguments: {other:?}"),
                    };
                    (a.name.clone(), a.split, args)
                })
                .collect();
            assert_eq!(
                actions,
                [
                    ("Inc".to_string(), 0, vec!["1".to_string()]),
                    ("Inc".to_string(), 1, vec!["2".to_string()]),
                ]
            );
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        },
    )
    .expect("run succeeded");
    assert_eq!(res.report.verdict, Verdict::Passed);
}

/// Counts a compiled search took anywhere but TLC's stop point never reach the finalizers,
/// which would read them through `TLCGet("stats")` as TLC's totals
#[test]
fn a_compiled_exit_with_counts_not_taken_at_the_stop_is_refused() {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_level_start",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let spec = dir.0.join("LevelStart.tla");
    let cfg = dir.0.join("LevelStart.cfg");
    std::fs::write(
        &spec,
        "---- MODULE LevelStart ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
         Init == x = 0\nNext == x' = x\nPost == TLCGet(\"stats\").generated = 3\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n").unwrap();
    let level = warpspec_interp::Stats {
        distinct: 2,
        generated: 3,
        queue: 0,
        depth: 1,
        init: None,
        widest_level: 1,
        seconds: 0.0,
    };
    for counts in [
        warpspec_interp::CompiledCounts::LevelStart(level),
        warpspec_interp::CompiledCounts::NotCounted,
    ] {
        let refused = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let unused_seen = ready
                    .prove_unused::<warpspec_interp::SeenStates>()
                    .expect("postcondition never reads seen states");
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Runtime,
                    )))
                    .unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let exit = warpspec_interp::CompiledSearchExit {
                    counts: counts.clone(),
                    diameter: Some(1),
                    outcome: warpspec_interp::CompiledOutcome::Passed,
                    search_prints: Vec::new(),
                    registers: warpspec_interp::CompiledRegisters::Supplied(Vec::new()),
                    seen_states: warpspec_interp::CompiledSeenStates::Unused(unused_seen),
                    under_symmetry: None,
                };
                Ok(ready.accept_compiled_exit(&bound, exit).err())
            },
        )
        .expect("startup runs");
        assert!(
            matches!(refused, Some(Stop::Unsupported(_))),
            "{counts:?} was admitted: {refused:?}"
        );
    }
}

/// Give a test a ready run, with no files left to reload for subsequent projections
fn with_ready<T: Send>(
    test: &str,
    body: &str,
    cfg: &str,
    f: impl for<'run> FnOnce(warpspec_interp::ReadyRun<'run, Recorded>) -> Result<T, Stop> + Send,
) -> T {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_{test}",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).unwrap();
    let spec = dir.0.join("Projection.tla");
    let conf = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE Projection ----\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(&conf, cfg).unwrap();
    startup(
        &spec,
        &conf,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected a ready run");
            };
            std::fs::remove_file(&spec).unwrap();
            std::fs::remove_file(&conf).unwrap();
            f(ready)
        },
    )
    .expect("startup and search")
}

fn captured(scope: &warpspec_sema::startup::CapturedScope) -> String {
    use warpspec_sema::startup::CapturedBinding;
    let [frame] = scope.frames.as_slice() else {
        panic!("expected one frame: {scope:?}")
    };
    let [CapturedBinding::Value(Ok(v))] = frame.as_slice() else {
        panic!("expected one captured value: {scope:?}")
    };
    v.to_string()
}

#[test]
fn projections_share_one_startup_but_never_another_runs_identity() {
    let body = r#"EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT("once")
Init == x = 0
Inc(i) == x = 0 /\ x' = i
Next == \E i \in 1..2 : Inc(i)
Bounded == \A k \in {2} : [](x <= k)"#;
    let cfg = "INIT Init NEXT Next PROPERTY Bounded CHECK_DEADLOCK FALSE";
    let other = with_ready("other", body, cfg, |ready| {
        Ok(ready.snapshot().unwrap().clone())
    });
    let report = with_ready("targets", body, cfg, |ready| {
        let snap = ready.snapshot().unwrap();
        let probe = CompileRequest::probe(ProbePlatform::Gpu);
        let verdict = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let a = snap.compiler_input(probe).unwrap();
        let b = snap.compiler_input(verdict).unwrap();
        let foreign = other.compiler_input(probe).unwrap();
        assert_eq!(foreign.output, a.output);
        assert!(ready.bind_input(&foreign).is_none());
        assert_eq!(
            ready
                .bind_input(&a)
                .unwrap()
                .input(ready.identity())
                .request,
            probe
        );
        assert_eq!(
            ready
                .bind_input(&b)
                .unwrap()
                .input(ready.identity())
                .request,
            verdict
        );
        assert!(std::ptr::eq(a.program, b.program));
        assert!(std::ptr::eq(a.plan, b.plan));
        assert!(std::ptr::eq(a.output, ready.startup_output()));
        assert_eq!(a.output.prints, [vec!["\"once\""]]);
        assert_eq!(b.output.notes.len(), 1);
        for input in [&a, &b] {
            assert_eq!(captured(&input.checks.invariants[0].scope), "2");
            assert_eq!(
                input
                    .actions
                    .iter()
                    .map(|a| captured(&a.scope))
                    .collect::<Vec<_>>(),
                ["1", "2"]
            );
            assert_eq!(input.actions[0].expr.id(), a.actions[0].expr.id());
            assert_eq!(input.actions[1].expr.id(), a.actions[1].expr.id());
            assert!(input.temporal.is_none());
        }
        let (searched, exit) = ready.search()?;
        searched.finish(exit)
    });
    assert_eq!(report.report.verdict, Verdict::Passed);
    assert_eq!(report.report.stats.distinct, 3);
    assert_eq!(report.report.stats.generated, 3);
    assert_eq!(report.report.prints, [vec!["\"once\""]]);
}

#[test]
fn evaluated_symmetry_and_tableau_properties_survive_projection() {
    let body = r#"EXTENDS TLC
CONSTANT S
VARIABLE x
Sym == Permutations(S)
Init == x \in S
Next == x' = x
Stays == <>(x \in S)"#;
    let cfg = "CONSTANT S = {a, b} INIT Init NEXT Next SYMMETRY Sym PROPERTY Stays";
    let report = with_ready("symmetry", body, cfg, |ready| {
        let input = ready
            .snapshot()
            .unwrap()
            .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
            .unwrap();
        assert!(input.plan.symmetry.is_some());
        assert_eq!(input.permutations.len(), 1);
        let model = |s| {
            input
                .startup
                .tree
                .model(input.startup.tree.names().get(s).unwrap())
                .unwrap()
        };
        assert_eq!(
            input.permutations[0].moves,
            [(model("a"), model("b")), (model("b"), model("a"))]
        );
        assert_eq!(input.under_symmetry.unwrap().tableau, ["Stays"]);
        let plan = input.temporal.as_ref().unwrap();
        assert_eq!(plan.schedule.tableau_props, ["Stays"]);
        assert_eq!(plan.schedule.checks[0].property, "Stays");
        assert_eq!(plan.schedule.tableau_atoms, [0]);
        let (searched, exit) = ready.search()?;
        searched.finish(exit)
    });
    assert_eq!(report.report.verdict, Verdict::Passed);
    assert_eq!(report.report.under_symmetry.unwrap().tableau, ["Stays"]);
    assert_eq!(report.report.stats.distinct, 1);
    assert_eq!(report.report.stats.generated, 3);
}

#[test]
fn weak_fairness_keeps_the_guard_subscript_and_atom_scopes() {
    use warpspec_sema::startup::{ActionCheck, TemporalFormula, TemporalTest};
    let body = r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT(42)
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Visits == \A k \in {1} : []<>(x = k)"#;
    let report = with_ready(
        "fair",
        body,
        "SPECIFICATION Spec PROPERTY Visits",
        |ready| {
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::probe(ProbePlatform::Cpu))
                .unwrap();
            let gpu = snap
                .compiler_input(CompileRequest::probe(ProbePlatform::Gpu))
                .unwrap();
            let plan = input.temporal.as_ref().unwrap();
            assert!(std::ptr::eq(
                plan.schedule,
                gpu.temporal.as_ref().unwrap().schedule
            ));
            assert_eq!(plan.schedule.fair.len(), 1);
            let fair = &plan.schedule.fair[0];
            assert!(!fair.strong);
            assert_eq!(plan.schedule.used_step, [0]);
            let TemporalTest::Angle {
                act,
                sub,
                enabled: Some(guard),
            } = plan.step[fair.step].test
            else {
                panic!("expected a guarded step");
            };
            assert_eq!(guard, fair.enabled);
            let TemporalTest::Enabled {
                act: enabled_act,
                sub: enabled_sub,
            } = plan.state[guard].test
            else {
                panic!("expected ENABLED");
            };
            assert!(std::ptr::eq(act, enabled_act));
            assert!(std::ptr::eq(sub, enabled_sub));
            let mut children = Vec::new();
            input.plan.fairness[0].each_child(&mut |e| children.push(e.id()));
            assert!(children.contains(&act.id()));
            assert!(children.contains(&sub.id()));
            assert_eq!(
                plan.schedule.solutions[0].action_checks,
                [
                    ActionCheck::Wf {
                        enabled: guard,
                        step: fair.step
                    },
                    ActionCheck::State(1)
                ]
            );
            let [predicate] = plan.schedule.checks[0].source_atoms.as_slice() else {
                panic!("one state predicate")
            };
            let atom = &plan.state[*predicate];
            let TemporalTest::Pred(expr) = atom.test else {
                panic!("expected predicate")
            };
            let property = &input.checks.temporal[0];
            assert_eq!(captured(&atom.scope), "1");
            assert_eq!(atom.scope, property.scope);
            let mut nested = Vec::new();
            property
                .expr
                .each_child(&mut |e| e.each_child(&mut |inner| nested.push(inner.id())));
            assert_eq!(nested, [expr.id()]);
            let replay = plan.replay.as_ref().unwrap();
            assert_eq!(replay.state[1].scope, atom.scope);
            assert!(matches!(
                replay.step[0].test,
                TemporalTest::Angle {
                    enabled: Some(0),
                    ..
                }
            ));
            assert_eq!(
                replay.formulas,
                [TemporalFormula::Always(Box::new(
                    TemporalFormula::Eventually(Box::new(TemporalFormula::State(1, true)))
                ))]
            );
            assert!(ready.startup_prints().is_empty());
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        },
    );
    assert_eq!(report.report.verdict, Verdict::Passed);
    assert_eq!(report.report.stats.distinct, 2);
    assert_eq!(report.report.stats.generated, 3);
    assert_eq!(report.report.prints, [vec!["42"]]);
}

#[test]
fn declined_freeze_and_projection_keep_draws_output_and_captured_checks() {
    for (case, cache) in [
        ("failed_freeze", "ASSUME F(1) = 2"),
        ("failed_projection", ""),
    ] {
        let body = format!(
            r#"EXTENDS Naturals, TLC, TLCExt, Randomization
VARIABLE x
F(i) == TLCCache(i + 1, i)
{cache}
ASSUME PrintT(RandomElement(1..100)) /\ PrintT(RandomSubset(1, 1..100))
Init == x = 0
Inc(i) == x = 0 /\ x' = i
Next == \E i \in 1..2 : Inc(i)
Bounded == \A k \in {{1}} : [](x <= k)"#
        );
        let report = with_ready(
            case,
            &body,
            "INIT Init NEXT Next PROPERTY Bounded CHECK_DEADLOCK FALSE",
            |ready| {
                let output = ready.startup_output().clone();
                assert_eq!(output.prints.len(), 2);
                assert_eq!(output.notes.len(), 1);
                assert_eq!(ready.startup_prints(), output.prints);
                if cache.is_empty() {
                    let snap = ready.snapshot().unwrap();
                    for platform in [ProbePlatform::Cpu, ProbePlatform::Gpu] {
                        assert_eq!(
                            snap.compiler_input(CompileRequest::probe(platform)).err(),
                            Some(CompileDecline::StartupDraws)
                        );
                    }
                    assert_eq!(snap.output(), &output);
                } else {
                    assert_eq!(ready.snapshot().err(), Some(&CompileDecline::CacheFilled));
                }
                assert_eq!(ready.startup_output(), &output);
                let (searched, exit) = ready.search()?;
                let report = searched.finish(exit)?.report;
                assert_eq!(report.prints, output.prints);
                assert_eq!(report.startup_prints, 2);
                assert_eq!(report.notes, output.notes);
                assert_eq!(report.draws, warpspec_interp::Draws::Startup);
                let draws = report
                    .replay_inputs
                    .as_ref()
                    .unwrap()
                    .draws
                    .clone()
                    .resolve()
                    .unwrap();
                assert_eq!(draws.len(), 2);
                for (draw, line) in draws.iter().zip(&output.prints) {
                    assert_eq!(line, std::slice::from_ref(&draw.result));
                }
                Ok(report)
            },
        );
        assert!(matches!(report.verdict, Verdict::Violated { .. }));
        assert_eq!(report.stats.generated, 3);
        assert_eq!(report.stats.distinct, 3);
        let trace = &report.trace.unwrap().json["trace"];
        assert_eq!(trace[0]["vars"]["x"], 0);
        assert_eq!(trace[1]["vars"]["x"], 2);
        assert_eq!(trace[1]["action"], "Inc");
    }
}

#[test]
fn exact_runtime_witness_bypasses_the_limit_but_a_recount_obeys_it() {
    use warpspec_interp::{
        CompiledCounts, CompiledOutcome, CompiledRegisters, CompiledReplayKind, CompiledSearchExit,
        CompiledSeenStates, InitCount, Stats,
    };
    let dir = Dir(std::env::temp_dir().join(format!("runtime-claim-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).unwrap();
    let spec = dir.0.join("Runtime.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&spec,"---- MODULE Runtime ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME PrintT(17)\nInit == x = 0\nNext == x' = x+1\nInv == Assert(x < 2, \"bad\")\n====").unwrap();
    std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv").unwrap();
    for case in ["exact", "wrong", "limited", "level", "recount"] {
        let result = startup(
            &spec,
            &cfg,
            RunConfig::recorded(
                Options::default(),
                Limits {
                    max_distinct: (!matches!(case, "level" | "recount")).then_some(1),
                    ..Limits::default()
                },
            ),
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!("expected search")
                };
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let counts = match case {
                    "level" => CompiledCounts::LevelStart(Stats::default()),
                    "recount" | "limited" => CompiledCounts::NotCounted,
                    _ => CompiledCounts::AtStop(Stats {
                        generated: 3,
                        distinct: 3,
                        depth: 3,
                        widest_level: 1,
                        init: Some(InitCount {
                            generated: 1,
                            distinct: 1,
                        }),
                        ..Stats::default()
                    }),
                };
                let exit = CompiledSearchExit {
                    counts,
                    diameter: Some(3),
                    outcome: CompiledOutcome::RuntimeReplay {
                        kind: CompiledReplayKind::InvariantError {
                            name: if case == "wrong" { "Other" } else { "Inv" }.into(),
                        },
                        path: (0..3).map(|x| vec![input.startup.tree.int(x)]).collect(),
                    },
                    search_prints: vec![],
                    registers: CompiledRegisters::Supplied(vec![]),
                    seen_states: CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    under_symmetry: None,
                };
                let (run, verified) = ready.accept_compiled_exit(&bound, exit)?;
                run.finish(verified)
            },
        );
        match case {
            "limited" => assert!(matches!(result, Err(Stop::Limit(_)))),
            "wrong" => assert!(
                matches!(result,Err(Stop::UnsupportedAfterStartup{startup,..}) if startup==[["17"]])
            ),
            _ => {
                let report = result.unwrap().report;
                assert!(
                    matches!(report.verdict,Verdict::InvariantError{invariant,..} if invariant=="Inv")
                );
                assert_eq!(report.prints, [["17"]]);
                assert_eq!(
                    (
                        report.stats.generated,
                        report.stats.distinct,
                        report.stats.depth
                    ),
                    (3, 3, 3)
                );
                assert_eq!(report.trace.unwrap().json["trace"][2]["vars"]["x"], 2);
            }
        }
    }
}

#[test]
fn dispatcher_pass_requires_consistent_counts_and_complete_seen_states() {
    use warpspec_interp::{
        CompiledCounts, CompiledOutcome, CompiledRegisters, CompiledSearchExit, CompiledSeenStates,
        InitCount, Stats,
    };
    for change in [
        "depth",
        "width",
        "generated",
        "absent",
        "duplicate",
        "cardinality",
        "foreign",
        "queue",
        "diameter",
        "init",
        "valid",
    ] {
        let distinct = 1;
        let generated = if change == "generated" { 1 } else { 2 };
        let depth = if change == "depth" { 2 } else { 1 };
        let result = with_ready(
            "dispatcher_counts",
            "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nPost == TLCGet(\"distinct\") = 1",
            "INIT Init NEXT Next POSTCONDITION Post",
            |ready| {
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Runtime,
                    )))
                    .unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let other = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Runtime,
                    )))
                    .unwrap();
                let row = vec![input.startup.tree.int(0)];
                let seen_states = match change {
                    "absent" => CompiledSeenStates::Replay,
                    "duplicate" => CompiledSeenStates::Supplied(vec![row.clone(), row]),
                    "cardinality" => CompiledSeenStates::Supplied(vec![]),
                    "width" => CompiledSeenStates::Supplied(vec![vec![]]),
                    "foreign" => {
                        CompiledSeenStates::Supplied(vec![vec![other.startup.tree.int(0)]])
                    }
                    _ => CompiledSeenStates::Supplied(vec![row]),
                };
                let exit = CompiledSearchExit {
                    counts: CompiledCounts::AtStop(Stats {
                        generated,
                        distinct,
                        depth,
                        queue: u64::from(change == "queue"),
                        widest_level: 1,
                        seconds: 0.0,
                        init: (change != "init").then_some(InitCount {
                            generated: 1,
                            distinct: 1,
                        }),
                    }),
                    diameter: (change != "diameter").then_some(depth),
                    outcome: CompiledOutcome::Passed,
                    search_prints: vec![],
                    registers: CompiledRegisters::Supplied(vec![]),
                    seen_states,
                    under_symmetry: None,
                };
                Ok(ready
                    .accept_compiled_exit(&bound, exit)
                    .and_then(|(run, verified)| run.finish(verified)))
            },
        );
        if change == "valid" {
            let r = result.unwrap();
            assert_eq!(r.report.verdict, Verdict::Passed);
            assert_eq!((r.report.stats.generated, r.report.stats.distinct), (2, 1));
            let Postconditions::Ran { outcomes } = r.finalized.postconditions else {
                panic!("expected postcondition")
            };
            assert_eq!(outcomes.len(), 1);
            assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
        } else {
            assert!(
                matches!(result, Err(Stop::Unsupported(_))),
                "{change}: {result:?}"
            );
        }
    }
}

fn finish_summary(
    name: &str,
    body: &str,
    totals: warpspec_abi::search_counts::WorkerStop,
    roots: u64,
) -> FinalReport {
    use warpspec_abi::wire::claim::{BfsExit, ExitClaim, SearchExit};
    use warpspec_interp::{CompiledRegisters, CompiledSeenStates};
    let dir =
        Dir(std::env::temp_dir().join(format!("warpspec_interp_{}_{name}", std::process::id())));
    std::fs::create_dir_all(&dir.0).unwrap();
    let spec = dir.0.join(format!("{name}.tla"));
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(&cfg, CFG).unwrap();
    let limits = Limits {
        max_distinct: Some(1),
        ..Limits::default()
    };
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), limits),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected search")
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let claim = ExitClaim::new(
                ready.claim_request(&bound)?,
                SearchExit::Bfs(BfsExit::Finished { totals, roots }),
            )
            .unwrap();
            let exit = ready.bind_claim(
                &bound,
                claim,
                CompiledRegisters::Supplied(vec![]),
                CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
            )?;
            let (searched, verified) = ready.accept_claim(exit)?;
            searched.finish(verified)
        },
    )
    .unwrap()
}

#[test]
fn wire_pass_preserves_distinct_roots_beyond_the_first_level() {
    let result = finish_summary(
        "RootCounts",
        r#"Init == x \in 0..1 \/ x = 1
Next == x' = 2
Post == TLCGet("stats").generated = 6"#,
        warpspec_abi::search_counts::WorkerStop {
            initial: 3,
            generated: 6,
            distinct: 3,
            queue: 0,
            diameter: 2,
        },
        2,
    );
    assert_eq!(result.report.verdict, Verdict::Passed);
    assert_eq!(
        result.report.stats.init,
        Some(warpspec_interp::InitCount {
            generated: 3,
            distinct: 2
        })
    );
    assert_eq!(result.report.stats.depth, 2);
}

#[test]
fn compiled_exit_stats_overflow_narrows_to_minus_one_like_tlc() {
    // one root and one successor per state, including the final self-loop
    let n = i32::MAX as u64;
    let result = finish_summary(
        "StatsNarrow",
        r#"Init == x = 0
Next == x' = IF x < 2147483646 THEN x + 1 ELSE x
Post == /\ TLCGet("stats").generated = -1
        /\ TLCGet("stats").distinct = 2147483647
        /\ LET s == TLCGet("stats") IN s.generated = -1 /\ s.distinct = 2147483647"#,
        warpspec_abi::search_counts::WorkerStop {
            initial: 1,
            generated: n + 1,
            distinct: n,
            queue: 0,
            diameter: n,
        },
        1,
    );
    assert_eq!(result.report.verdict, Verdict::Passed);
    assert_eq!(
        (result.report.stats.generated, result.report.stats.distinct),
        (n + 1, n)
    );
    let Postconditions::Ran { outcomes } = result.finalized.postconditions else {
        panic!("expected postcondition")
    };
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
}
