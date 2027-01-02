//! One startup read twice: by a second compile, and by the interpreter after and beside a compile
//!
//! In the default mode the interpreter and the compiler read one startup at the same time, and a
//! check the compiler gives up on is compiled again or handed to the interpreter. So a compile may
//! leave nothing behind that a later compile or the interpreter can see

#[path = "support/parity.rs"]
mod parity;

use std::cell::Cell;
use std::ops::ControlFlow;
use std::path::Path;
use std::sync::Arc;

use parity::{CPU, on_checker_stack, repo_root, same_package};
use warpspec_gen::pipeline::control::{CompileControl, ControlledError, Halt, Unbounded};
use warpspec_gen::pipeline::{self, CompileOptions, CompiledPackage};
use warpspec_interp::{
    FinalReport, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, Verdict, startup,
};
use warpspec_sema::startup::CompilerInput;

/// Counts the polls of a compile, and stops it at the poll it is given
#[derive(Default)]
struct StopAt {
    polls: Cell<u32>,
    last: Option<u32>,
}

impl CompileControl for StopAt {
    fn poll(&self) -> ControlFlow<Halt> {
        if self.last == Some(self.polls.get()) {
            return ControlFlow::Break(Halt::Deadline);
        }
        self.polls.set(self.polls.get() + 1);
        ControlFlow::Continue(())
    }
}

/// Compiles `input`, where only a stop leaves no package
#[track_caller]
fn compile(
    name: &str,
    input: &CompilerInput<'_>,
    control: &dyn CompileControl,
) -> Result<CompiledPackage, Halt> {
    match pipeline::compile_under(input, CompileOptions::default(), control) {
        Ok(package) => Ok(package),
        Err(ControlledError::Halted(halt)) => Err(halt),
        Err(ControlledError::Lower(why)) => panic!("{name} must compile: {why:?}"),
    }
}

/// Compiles `snapshot` from two inputs, and once more from an input a stopped compile left
fn compiles_alike(name: &str, snapshot: &StartupSnapshot) {
    let input = || snapshot.compiler_input(CPU).expect("a compiler input");
    let polled = StopAt::default();
    let first = compile(name, &input(), &polled).expect("no stop");
    let again = compile(name, &input(), &Unbounded).expect("no stop");
    same_package(name, &first, &again);
    let stopped = input();
    let half = StopAt {
        last: Some(polled.polls.get() / 2),
        ..StopAt::default()
    };
    assert_eq!(
        compile(name, &stopped, &half).err(),
        Some(Halt::Deadline),
        "{name}"
    );
    let resumed = compile(name, &stopped, &Unbounded).expect("no stop");
    same_package(&format!("{name} after a stopped compile"), &first, &resumed);
}

/// The interpreter's whole report but the time it took, with what `before` does to the startup
/// before the search and `beside` while it runs
fn interpreted(
    spec: &Path,
    cfg: &Path,
    before: fn(&str, &StartupSnapshot),
    beside: fn(&str, &StartupSnapshot),
) -> FinalReport {
    let name = cfg.file_stem().and_then(|s| s.to_str()).expect("a name");
    let options = Options {
        fp: Some(0),
        seed: Some(1),
        workers: 1,
        ..Options::default()
    };
    let config = RunConfig::recorded(options, Limits::default());
    let report = startup(spec, cfg, config, |outcome| {
        let StartupOutcome::Ready(ready) = outcome else {
            panic!("{name}: startup settled the check");
        };
        let snapshot = ready.snapshot().map(Arc::clone).expect("a snapshot");
        before(name, &snapshot);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(scope, || beside(name, &snapshot))
                .expect("a compiler thread");
            let (searched, exit) = ready.search()?;
            searched.finish(exit)
        })
    });
    let mut report = report.unwrap_or_else(|stop| panic!("{name}: {stop:?}"));
    report.report.stats.seconds = 0.0;
    report
}

/// The interpreter's report of a corpus model, the same without a compile as after one and
/// beside one, where every compile of one startup gives one package
fn read_twice(dir: &str, spec: &str, cfg: &str) -> Option<FinalReport> {
    let dir = repo_root().join("corpus/examples/specifications").join(dir);
    if !dir.exists() {
        eprintln!("skipped: corpus/examples is not checked out");
        return None;
    }
    let spec = dir.join(format!("{spec}.tla"));
    let cfg = dir.join(format!("{cfg}.cfg"));
    Some(on_checker_stack(|| {
        let alone = interpreted(&spec, &cfg, |_, _| (), |_, _| ());
        let after = interpreted(&spec, &cfg, compiles_alike, |name, snapshot| {
            let input = snapshot.compiler_input(CPU).expect("a compiler input");
            compile(name, &input, &Unbounded).expect("no stop");
        });
        assert_eq!(alone.report, after.report, "the interpreter's report");
        assert_eq!(alone.finalized, after.finalized, "the finalizers");
        after
    }))
}

/// The generated and distinct states and the depth
fn counts(found: &FinalReport) -> (u64, u64, u64) {
    let stats = &found.report.stats;
    (stats.generated, stats.distinct, stats.depth)
}

#[test]
fn bag_keyed_model_is_read_twice_alike() {
    let Some(found) = read_twice("ewd998", "EWD998PCal", "EWD998PCal") else {
        return;
    };
    assert_eq!(found.report.verdict, Verdict::Passed);
    assert_eq!(counts(&found), (2_808_396, 321_370, 47));
}

#[test]
fn violated_model_is_read_twice_alike() {
    let Some(found) = read_twice(
        "CheckpointCoordination",
        "MCCheckpointCoordination",
        "MCCheckpointCoordinationFailure",
    ) else {
        return;
    };
    let invariant = "SafetyInvariant".into();
    assert_eq!(found.report.verdict, Verdict::Violated { invariant });
    assert_eq!(counts(&found), (1_302_999, 88_152, 12));
    let trace = found.report.trace.expect("a counterexample");
    assert_eq!(trace.json["trace"].as_array().map(Vec::len), Some(12));
}

#[test]
fn liveness_model_is_read_twice_alike() {
    let Some(found) = read_twice("tcp", "MCtcp", "MCtcp") else {
        return;
    };
    assert_eq!(found.report.verdict, Verdict::Passed);
    assert_eq!(counts(&found), (6_322, 1_182, 14));
}
