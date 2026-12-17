//! Startup runs once on the run's own machine, which the run continues, and freezes into a
//! snapshot other threads and a compiler read; each run's effects are what its grant allows

use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, CompileDecline, FinalReport, Limits, NoEffects, Options, Postconditions,
    Recorded, RunConfig, RunGrant, StartupOutcome, StartupReport, StartupSnapshot, Stop, Verdict,
    startup,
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
                let compiler = ready
                    .snapshot()
                    .map_err(Clone::clone)
                    .and_then(|s| s.compiler_input().map(|c| c.names.len()));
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
