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
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        },
    )
    .expect("run succeeded");
    assert_eq!(res.report.verdict, Verdict::Passed);
}

/// ReadyRun::accept_compiled_exit feeds a compiled Passed outcome into SearchedRun::finish so
/// POSTCONDITION runs on the single-owner interpreter continuation with supplied registers
#[test]
fn compiled_passed_exit_finishes_postcondition_through_ready_run() {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_compiled_exit",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let spec = dir.0.join("CompPost.tla");
    let cfg = dir.0.join("CompPost.cfg");
    std::fs::write(
        &spec,
        "---- MODULE CompPost ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         Init == x = 0\nNext == x' = x\n\
         Post == TLCGet(1) = 42 /\\ TLCGet(\"distinct\") = 7\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n").unwrap();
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
            let unused_seen = ready
                .prove_unused::<warpspec_interp::SeenStates>()
                .expect("postcondition never reads seen states");
            assert!(
                ready.prove_unused::<warpspec_interp::Registers>().is_none(),
                "postcondition reads register 1"
            );
            let exit = warpspec_interp::CompiledSearchExit {
                counts: warpspec_interp::CompiledCounts::AtStop(warpspec_interp::Stats {
                    distinct: 7,
                    generated: 11,
                    queue: 0,
                    depth: 2,
                    init: None,
                    widest_level: 1,
                    seconds: 0.01,
                }),
                diameter: Some(2),
                outcome: warpspec_interp::CompiledOutcome::Passed,
                search_prints: Vec::new(),
                registers: warpspec_interp::CompiledRegisters::Supplied(vec![(
                    warpspec_interp::StartupRegister::Index(1),
                    input.startup.tree.int(42),
                )]),
                seen_states: warpspec_interp::CompiledSeenStates::Unused(unused_seen),
                under_symmetry: None,
            };
            let (searched, verified) = ready.accept_compiled_exit(exit)?;
            searched.finish(verified)
        },
    )
    .expect("compiled exit finished cleanly");
    assert_eq!(res.report.verdict, Verdict::Passed);
    assert_eq!(res.report.stats.distinct, 7);
    match &res.finalized.postconditions {
        warpspec_interp::Postconditions::Ran { outcomes } => {
            assert_eq!(outcomes.len(), 1);
            assert_eq!(outcomes[0].name, "Post");
            assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
        }
        other => panic!("expected Ran postconditions, got {other:?}"),
    }
}

/// `TLCGet("stats")` narrows overflowing 64-bit counters to `-1` via TLC's
/// `IntValue.narrowToIntValue`, matching both whole-record and direct field reads
#[test]
fn compiled_exit_stats_overflow_narrows_to_minus_one_like_tlc() {
    let dir = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_stats_narrow",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let spec = dir.0.join("StatsNarrow.tla");
    let cfg = dir.0.join("StatsNarrow.cfg");
    std::fs::write(
        &spec,
        "---- MODULE StatsNarrow ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
         Init == x = 0\nNext == x' = x\n\
         Post ==\n\
           /\\ TLCGet(\"stats\").generated = -1\n\
           /\\ TLCGet(\"stats\").distinct = 2147483647\n\
           /\\ LET s == TLCGet(\"stats\") IN s.generated = -1 /\\ s.distinct = 2147483647\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n").unwrap();
    let res = startup(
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
            let exit = warpspec_interp::CompiledSearchExit {
                counts: warpspec_interp::CompiledCounts::AtStop(warpspec_interp::Stats {
                    distinct: i32::MAX as u64,
                    generated: i32::MAX as u64 + 1,
                    queue: 0,
                    depth: 1,
                    init: Some(warpspec_interp::InitCount {
                        generated: 1,
                        distinct: 1,
                    }),
                    widest_level: 1,
                    seconds: 0.0,
                }),
                diameter: Some(1),
                outcome: warpspec_interp::CompiledOutcome::Passed,
                search_prints: Vec::new(),
                registers: warpspec_interp::CompiledRegisters::Supplied(Vec::new()),
                seen_states: warpspec_interp::CompiledSeenStates::Unused(unused_seen),
                under_symmetry: None,
            };
            let (searched, verified) = ready.accept_compiled_exit(exit)?;
            searched.finish(verified)
        },
    )
    .expect("overflowing stats narrowed cleanly");
    assert_eq!(res.report.verdict, Verdict::Passed);
    match &res.finalized.postconditions {
        warpspec_interp::Postconditions::Ran { outcomes } => {
            assert_eq!(outcomes.len(), 1);
            assert_eq!(outcomes[0].name, "Post");
            assert_eq!(outcomes[0].held, warpspec_interp::PostconditionHeld::True);
        }
        other => panic!("expected Ran postconditions, got {other:?}"),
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
                let exit = warpspec_interp::CompiledSearchExit {
                    counts: counts.clone(),
                    diameter: Some(1),
                    outcome: warpspec_interp::CompiledOutcome::Passed,
                    search_prints: Vec::new(),
                    registers: warpspec_interp::CompiledRegisters::Supplied(Vec::new()),
                    seen_states: warpspec_interp::CompiledSeenStates::Unused(unused_seen),
                    under_symmetry: None,
                };
                Ok(ready.accept_compiled_exit(exit).err())
            },
        )
        .expect("startup runs");
        assert!(
            matches!(refused, Some(Stop::Unsupported(_))),
            "{counts:?} was admitted: {refused:?}"
        );
    }
}
