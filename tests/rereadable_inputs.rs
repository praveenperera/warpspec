//! A spec, a cfg or an imported module that can be read only once, such as a named pipe, is read
//! only by the startup that evaluates it. The cache, the warm fast path and tier 0's probe read
//! apart from that startup, so they leave such an input alone, and what they do read covers
//! every file and every absent path startup depends on
#![cfg(unix)]

#[path = "support/harness.rs"]
mod harness;

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{OpenOptionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use serde_json::Value;

use harness::{counts, json, tier0};

/// Longer than any of these runs takes, and short enough to fail on a run that waits for a
/// second writer
const DEADLINE: Duration = Duration::from_secs(60);

const ROOT: &str = "---- MODULE M0 ----\nEXTENDS Naturals, Dep\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % Limit\nInv == x < 100\n====\n";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

fn dep(limit: u32) -> String {
    format!("---- MODULE Dep ----\nLimit == {limit}\n====\n")
}

struct Model {
    dir: tempfile::TempDir,
}

impl Model {
    /// The model with `limit` distinct states, all of its files regular
    fn new(limit: u32) -> Self {
        let model = Self {
            dir: tempfile::tempdir().unwrap(),
        };
        model.write("M0.tla", ROOT);
        model.write("M0.cfg", CFG);
        model.write("Dep.tla", &dep(limit));
        model
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.path(name), text).unwrap();
    }

    /// Replaces `name` by an empty pipe
    fn pipe(&self, name: &str) -> PathBuf {
        let path = self.path(name);
        let _ = fs::remove_file(&path);
        let made = Command::new("mkfifo").arg(&path).status().unwrap();
        assert!(made.success(), "mkfifo");
        path
    }

    /// Replaces `name` by a pipe that gives `text` to its first reader and nothing to any other
    fn serve_once(&self, name: &str, text: &str) -> JoinHandle<bool> {
        let path = self.pipe(name);
        let text = text.to_owned();
        thread::spawn(move || write_to_first_reader(&path, &text))
    }

    /// `warpspec <command> M0.tla <args>` with tier 0 on and a cache of this model's own
    fn command(&self, args: &[&str]) -> Command {
        let mut cmd = tier0(args);
        cmd.current_dir(self.dir.path())
            .env("WARPSPEC_CACHE_DIR", self.path("cache"))
            .env("WARPSPEC_NO_GPU", "1");
        cmd
    }

    fn check(&self, args: &[&str]) -> Output {
        let base = ["check", "M0.tla", "M0.cfg", "--cpu", "--json"];
        finish(self.command(&[&base, args].concat()), &format!("{args:?}"))
    }

    fn warm_entries(&self) -> usize {
        fs::read_dir(self.path("cache/v1/warm")).map_or(0, Iterator::count)
    }
}

/// Writes `text` to the pipe `path` where a reader holds it open
fn write_to_a_reader(path: &Path, text: &str) -> bool {
    // opening a pipe no reader holds fails at once rather than wait for one
    let opened = OpenOptions::new()
        .write(true)
        .custom_flags(libc::O_NONBLOCK)
        .open(path);
    match opened {
        Ok(mut pipe) => {
            pipe.write_all(text.as_bytes()).unwrap();
            true
        }
        Err(e) if e.raw_os_error() == Some(libc::ENXIO) => false,
        Err(e) => panic!("open {}: {e}", path.display()),
    }
}

/// Whether a reader opened the pipe `path` before the deadline and took `text`
fn write_to_first_reader(path: &Path, text: &str) -> bool {
    let start = Instant::now();
    while start.elapsed() < DEADLINE {
        if write_to_a_reader(path, text) {
            return true;
        }
        thread::sleep(Duration::from_millis(2));
    }
    false
}

/// A writer that fills a pipe again each time a reader holds it open
struct Refilled {
    stop: mpsc::Sender<()>,
    writer: JoinHandle<usize>,
}

impl Refilled {
    fn start(model: &Model, name: &str, text: &str) -> Self {
        let (stop, stopped) = mpsc::channel();
        let (path, text) = (model.pipe(name), text.to_owned());
        let writer = thread::spawn(move || {
            let mut filled = 0;
            let mut pause = Duration::from_millis(2);
            while let Err(RecvTimeoutError::Timeout) = stopped.recv_timeout(pause) {
                let wrote = write_to_a_reader(&path, &text);
                filled += usize::from(wrote);
                // long enough for a reader to reach the end of its copy
                pause = Duration::from_millis(if wrote { 50 } else { 2 });
            }
            filled
        });
        Self { stop, writer }
    }

    /// Ends the writer and gives how many copies it wrote
    fn stop(self) -> usize {
        drop(self.stop);
        self.writer.join().unwrap()
    }
}

/// The output of `cmd`, which fails the test rather than hang where it waits for a pipe that
/// has nothing more to give
fn finish(mut cmd: Command, case: &str) -> Output {
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > DEADLINE {
            child.kill().unwrap();
            panic!(
                "{case}: read an input again: {:?}",
                child.wait_with_output()
            );
        }
        thread::sleep(Duration::from_millis(5));
    }
    child.wait_with_output().unwrap()
}

/// The exit code, verdict and counts of a check
fn answer(output: &Output) -> (Option<i32>, Value, (u64, u64, u64)) {
    let report = json(output);
    (
        output.status.code(),
        report["result"].clone(),
        counts(&report),
    )
}

const ENGINES: &[&[&str]] = &[
    &["--no-cache", "--cpu-backend", "interp"],
    &["--no-cache", "--cpu-backend", "auto"],
    &["--cpu-backend", "auto"],
    &["--cpu-backend", "jit"],
];

#[test]
fn every_engine_reads_a_pipe_once() {
    for (piped, text) in [
        ("Dep.tla", dep(5)),
        ("M0.tla", ROOT.to_owned()),
        ("M0.cfg", CFG.to_owned()),
    ] {
        for engine in ENGINES {
            let regular = answer(&Model::new(5).check(engine));
            assert_eq!(
                regular,
                (Some(0), "ok".into(), (5, 6, 5)),
                "{piped} {engine:?}"
            );
            let model = Model::new(5);
            let served = model.serve_once(piped, &text);
            let output = model.check(engine);
            assert!(served.join().unwrap(), "{piped} {engine:?}: never read");
            assert_eq!(answer(&output), regular, "{piped} {engine:?}");
            assert_eq!(model.warm_entries(), 0, "{piped} {engine:?}");
        }
    }
}

/// A link to a pipe is a pipe, and so is one further along the search path
#[test]
fn a_linked_or_library_pipe_is_read_once() {
    for engine in ENGINES {
        let model = Model::new(5);
        let served = model.serve_once("pipe", &dep(5));
        fs::remove_file(model.path("Dep.tla")).unwrap();
        symlink(model.path("pipe"), model.path("Dep.tla")).unwrap();
        let output = model.check(engine);
        assert!(served.join().unwrap(), "{engine:?}: never read");
        assert_eq!(answer(&output).2, (5, 6, 5), "{engine:?}");

        let model = Model::new(5);
        fs::remove_file(model.path("Dep.tla")).unwrap();
        fs::create_dir(model.path("lib")).unwrap();
        let served = model.serve_once("lib/Dep.tla", &dep(5));
        let output = model.check(&[*engine, &["--lib", "lib"]].concat());
        assert!(served.join().unwrap(), "{engine:?}: never read");
        assert_eq!(answer(&output).2, (5, 6, 5), "{engine:?}");
    }
}

/// `_Possible` and `_TLCTrace` load beside the spec, and the names of both rank strings
#[test]
fn a_pipe_under_possible_and_post_condition_modules_is_read_once() {
    let cfg = format!("{CFG}_POSSIBLE Reached\n");
    let root = ROOT.replace("Inv ==", "Reached == x = 3\nInv ==");
    let model = Model::new(5);
    model.write("M0.tla", &root);
    model.write("M0.cfg", &cfg);
    let served = model.serve_once("Dep.tla", &dep(5));
    let output = model.check(&["--no-cache", "--cpu-backend", "interp"]);
    assert!(served.join().unwrap());
    assert_eq!(answer(&output), (Some(0), "ok".into(), (5, 6, 5)));

    let model = Model::new(5);
    model.write(
        "Post.tla",
        "---- MODULE Post ----\nEXTENDS Dep\nPassed == Limit = 5\n====\n",
    );
    let served = model.serve_once("Dep.tla", &dep(5));
    let args = ["tlc", "-postCondition", "Post!Passed", "M0.tla"];
    let output = finish(model.command(&args), "tlc");
    assert!(served.join().unwrap());
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(
        harness::stdout(&output).contains("6 states generated, 5 distinct states found"),
        "{output:?}"
    );
}

#[test]
fn generation_and_the_gpu_report_read_a_pipe_once() {
    let generate = |model: &Model| {
        let args = ["__gen", "M0.tla", "M0.cfg", "out/M0.rs"];
        let output = finish(model.command(&args), "__gen");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        fs::read_to_string(model.path("out/M0.rs")).unwrap()
    };
    let report = |model: &Model| {
        let args = ["check", "M0.tla", "M0.cfg", "--gpu-report", "--json"];
        let output = finish(model.command(&args), "--gpu-report");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let report = json(&output);
        (report["eligible"].clone(), report["blockers"].clone())
    };
    let regular = Model::new(5);
    let (code, blockers) = (generate(&regular), report(&regular));
    assert!(code.contains("fn "), "{code}");
    for (piped, text) in [
        ("Dep.tla", dep(5)),
        ("M0.tla", ROOT.to_owned()),
        ("M0.cfg", CFG.to_owned()),
    ] {
        let model = Model::new(5);
        let served = model.serve_once(piped, &text);
        assert_eq!(generate(&model), code, "{piped}");
        assert!(served.join().unwrap(), "{piped}");
        let served = model.serve_once(piped, &text);
        assert_eq!(report(&model), blockers, "{piped}");
        assert!(served.join().unwrap(), "{piped}");
    }
}

#[test]
fn a_module_that_became_a_pipe_leaves_the_warm_entry_unused() {
    for backend in ["auto", "jit"] {
        let args = ["--cpu-backend", backend];
        for limit in [5, 3] {
            let model = Model::new(5);
            // fill the entry through the JIT, which alone writes one
            let cold = model.check(&["--cpu-backend", "jit"]);
            assert_eq!(answer(&cold).2, (5, 6, 5));
            assert_eq!(model.warm_entries(), 1);
            let warm = json(&model.check(&args));
            assert_eq!(warm["cache"]["hit"], true, "{warm}");

            let served = model.serve_once("Dep.tla", &dep(limit));
            let output = model.check(&args);
            assert!(served.join().unwrap(), "{backend} {limit}: never read");
            let expected = u64::from(limit);
            assert_eq!(
                answer(&output),
                (Some(0), "ok".into(), (expected, expected + 1, expected)),
                "{backend} {limit}"
            );
            assert_ne!(json(&output)["cache"]["hit"], true, "{backend} {limit}");
        }
    }
}

/// A class or a trace module that TLC would now load in place of what the entry was made from
/// makes the entry unusable, as it stops a check with no cache
#[test]
fn a_new_override_or_shadow_leaves_the_warm_entry_unused() {
    for added in ["Dep.class", "M0.class", "_TLCTrace.tla"] {
        let model = Model::new(5);
        assert_eq!(answer(&model.check(&["--cpu-backend", "jit"])).2, (5, 6, 5));
        assert_eq!(model.warm_entries(), 1);
        model.write(added, "---- MODULE _TLCTrace ----\nExtra == 1\n====\n");
        for args in [
            ["--cpu-backend", "jit"].as_slice(),
            &["--cpu-backend", "auto"],
            &["--cpu-backend", "interp", "--no-cache"],
        ] {
            let output = model.check(args);
            let report = json(&output);
            assert_eq!(output.status.code(), Some(1), "{added} {args:?}: {report}");
            assert_eq!(report["result"], "stopped", "{added} {args:?}: {report}");
        }
    }
}

/// TLC orders strings by when it interned them, so a module read for its definitions but lost
/// when the names are listed would move the string that `CHOOSE` picks
#[test]
fn choose_over_strings_keeps_the_order_of_a_piped_module() {
    let root = "---- MODULE M0 ----\nEXTENDS Dep\nVARIABLE x\nInit == x = CHOOSE s \\in {\"alpha\", Late} : TRUE\nNext == x' = x\nInv == x = \"zeta\"\n====\n";
    let dep = "---- MODULE Dep ----\nLate == \"zeta\"\n====\n";
    for engine in ENGINES {
        let model = Model::new(5);
        model.write("M0.tla", root);
        let served = model.serve_once("Dep.tla", dep);
        let output = model.check(engine);
        assert!(served.join().unwrap(), "{engine:?}: never read");
        assert_eq!(
            answer(&output),
            (Some(0), "ok".into(), (1, 2, 1)),
            "{engine:?}"
        );
    }
}

/// A pipe that a writer refills for every reader gives each its own copy, unless two readers
/// share one: then each gets a piece, and the one that misses the second line of `Ok` finds an
/// invariant that is always TRUE where TLC's is always FALSE (TLC: exit 151)
#[test]
fn a_refilled_pipe_never_loses_part_of_a_module() {
    let root = "---- MODULE M0 ----\nEXTENDS Dep\nVARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == Ok\n====\n";
    let pad = " ".repeat(21);
    let dep = format!("---- MODULE Dep ----\nOk == TRUE\n  /\\ FALSE{pad}\n====\n");
    for engine in ENGINES {
        for run in 0..8 {
            let model = Model::new(5);
            model.write("M0.tla", root);
            let refilled = Refilled::start(&model, "Dep.tla", &dep);
            let output = model.check(engine);
            assert!(refilled.stop() > 0, "{engine:?} run {run}: never read");
            let report = json(&output);
            assert_eq!(
                output.status.code(),
                Some(151),
                "{engine:?} run {run}: {report}"
            );
            assert_eq!(
                report["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{engine:?} run {run}: {report}"
            );
        }
    }
}
