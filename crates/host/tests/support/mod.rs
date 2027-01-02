//! One checked-in model searched in the runner binary as `warpspec check` searches a built one:
//! the request goes in through the environment, the storage flags on the command line, and the
//! claim is decoded against the request it answers

#![allow(dead_code)]

pub mod runner;

#[cfg(target_os = "linux")]
use std::io::Read as _;
#[cfg(target_os = "linux")]
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
#[cfg(target_os = "linux")]
use std::process::{ExitStatus, Output};

use serde_json::Value;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim::{
    Admission, ArtifactId, BfsExit, Check, Encoding, ExecutionId, ExitClaim, ExpansionFault,
    InitFault, InitialCheck, Lasso, Request, Search, SearchExit, StartupId, Stop, StopPath,
    SuccessorCheck,
};
use warpspec_host::generated::{Models, Registry, Spec};
use warpspec_host::{EXIT_MODEL_ENV, EXIT_REQUEST_ENV, WithModel};

/// A checkpoint at this depth or deeper pauses the run, as SIGINT would
pub const PAUSE_AT: &str = "TLAGPU_PAUSE_AT_DEPTH";

/// Distinct states, generated states and depth
pub type Counts = (u64, u64, u64);

struct Facts;

impl WithModel for Facts {
    type Out = (usize, bool, bool);

    fn run<P: Spec>(self) -> Self::Out {
        (P::words(), P::meta().live.checks_temporal(), P::meta().check_deadlock)
    }
}

struct Decode<'a>(&'a [Vec<u64>]);

impl WithModel for Decode<'_> {
    type Out = Vec<Value>;

    fn run<P: Spec>(self) -> Self::Out {
        let vars = |words: &Vec<u64>| {
            let state = P::load(words);
            let var = |(i, name): (usize, &&str)| {
                ((*name).to_owned(), P::decode_var(&state, i).expect("a decoded variable").to_json())
            };
            Value::Object(P::meta().var_names.iter().enumerate().map(var).collect())
        };
        self.0.iter().map(vars).collect()
    }
}

/// One search to run
#[derive(Clone)]
pub struct Job {
    model: String,
    request: Request,
    flags: Vec<String>,
    env: Vec<(String, String)>,
}

impl Job {
    /// A breadth-first search of `model` with its cfg's checks, on one worker and in the
    /// storage a default run picks
    pub fn new(model: &str) -> Self {
        let (words, liveness, deadlock) = Models::with(model, Facts).expect("a checked-in model");
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Packed { artifact: artifact(0xa5) },
            model: model.to_owned().try_into().expect("a model name"),
            words: (words as u64).try_into().expect("a state width"),
            deadlock,
            liveness,
            seen_states: false,
            search: Search::Bfs,
        };
        Self { model: model.to_owned(), request, flags: vec![], env: vec![] }
    }

    pub fn request(mut self, edit: impl FnOnce(&mut Request)) -> Self {
        edit(&mut self.request);
        self
    }

    pub fn no_deadlock(self) -> Self {
        self.request(|r| r.deadlock = false)
    }

    pub fn flags<S: AsRef<str>>(mut self, flags: &[S]) -> Self {
        self.flags.extend(flags.iter().map(|f| f.as_ref().to_owned()));
        self
    }

    pub fn workers(self, n: usize) -> Self {
        self.flags(&["--workers", &n.to_string()])
    }

    pub fn env(mut self, key: &str, value: &str) -> Self {
        self.env.push((key.to_owned(), value.to_owned()));
        self
    }

    pub fn pause_at(self, depth: u64) -> Self {
        self.env(PAUSE_AT, &depth.to_string())
    }

    pub fn command(&self) -> Command {
        let mut cmd = runner::warpspec_host();
        cmd.args(&self.flags)
            .env_remove(PAUSE_AT)
            .env(EXIT_REQUEST_ENV, serde_json::to_string(&self.request).expect("a request"))
            .env(EXIT_MODEL_ENV, self.request.installed_model())
            .envs(self.env.iter().map(|(k, v)| (k, v)))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd
    }

    /// Runs the search, which must give a claim
    pub fn run(&self) -> Ran {
        let out = self.command().output().expect("run warpspec-host");
        self.read(&out)
    }

    /// Runs the search as [`Self::run`] does, and gives the most memory it held, in bytes
    #[cfg(target_os = "linux")]
    #[expect(clippy::zombie_processes, reason = "wait4 reaps the child and gives its memory")]
    pub fn run_and_measure(&self) -> (Ran, u64) {
        let mut child = self.command().spawn().expect("run warpspec-host");
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        // a claim and its errors fit a pipe, so reading one to its end cannot block the other
        child.stdout.take().expect("piped").read_to_end(&mut stdout).expect("its output");
        child.stderr.take().expect("piped").read_to_end(&mut stderr).expect("its errors");
        let pid = libc::pid_t::try_from(child.id()).expect("a process id");
        let mut status = 0;
        // SAFETY: an all-zero `rusage` is valid, and both pointers outlive the call
        let (reaped, usage) = unsafe {
            let mut usage = std::mem::zeroed::<libc::rusage>();
            (libc::wait4(pid, &mut status, 0, &mut usage), usage)
        };
        assert_eq!(reaped, pid, "{}", std::io::Error::last_os_error());
        let ran = self.read(&Output { status: ExitStatus::from_raw(status), stdout, stderr });
        (ran, u64::try_from(usage.ru_maxrss).expect("a size") << 10)
    }

    /// The claim a finished child gave
    pub fn read(&self, out: &std::process::Output) -> Ran {
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{} {:?}: {stderr}", self.model, self.flags);
        let envelope: Value = serde_json::from_slice(&out.stdout).expect("one envelope");
        let text = envelope["claim"].as_str().expect("the claim's text");
        let claim = ExitClaim::decode(text.as_bytes(), &self.request).expect("the claim of this request");
        Ran { model: self.model.clone(), claim, envelope }
    }

    /// Runs a search that must refuse before it gives a claim, and gives what it printed
    pub fn refused(&self) -> String {
        let out = self.command().output().expect("run warpspec-host");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!out.status.success(), "{} {:?} ran", self.model, self.flags);
        assert!(out.stdout.is_empty(), "{} {:?} printed a claim", self.model, self.flags);
        stderr
    }
}

/// An artifact whose every byte is `byte`
pub fn artifact(byte: u8) -> ArtifactId {
    ArtifactId::from_hex(&format!("{byte:02x}").repeat(32)).expect("a digest")
}

/// A finished child's claim beside what its envelope says of the run
#[derive(Debug)]
pub struct Ran {
    model: String,
    pub claim: ExitClaim,
    pub envelope: Value,
}

/// How a breadth-first search ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Pass,
    /// An invariant failed or a state had no successor, as `what` names it, with the states
    /// that lead there
    Safety { what: String, path: Vec<Vec<u64>> },
    /// A PROPERTY failed on a finite behavior
    Property { name: String, path: Vec<Vec<u64>> },
    Lasso(Lasso),
    Paused,
    /// No answer
    Stopped(Stop),
}

fn invariant(which: &Check) -> String {
    format!("invariant {}", which.name.as_str())
}

/// The states to the row that stopped, and the successor that failed when one did
fn stopped_path(path: &StopPath, failed: bool) -> Vec<Vec<u64>> {
    let steps = path.steps.iter().map(|s| s.state.clone());
    let last = path.last.emissions.last().filter(|_| failed).map(|e| e.candidate.state.clone());
    std::iter::once(path.root_state.clone()).chain(steps).chain(last).collect()
}

impl Ran {
    pub fn end(&self) -> End {
        let SearchExit::Bfs(exit) = self.claim.outcome() else {
            let SearchExit::Stopped(stop) = self.claim.outcome() else {
                panic!("{} ran no breadth-first search: {:?}", self.model, self.claim)
            };
            return End::Stopped(stop.reason.clone());
        };
        let unexpected = || -> ! { panic!("{}: {exit:?}", self.model) };
        match exit {
            BfsExit::Finished { .. } => End::Pass,
            BfsExit::Paused(_) => End::Paused,
            BfsExit::InitFailure(init) => {
                let InitFault::Check(check) = &init.failure else { unexpected() };
                let path = vec![init.checked.last().expect("a checked state").state.clone()];
                match check {
                    InitialCheck::Invariant { which, .. } => End::Safety { what: invariant(which), path },
                    InitialCheck::Property { which, .. } => {
                        End::Property { name: which.name.as_str().to_owned(), path }
                    }
                    InitialCheck::Constraint { .. } | InitialCheck::View { .. } | InitialCheck::Atom { .. } => {
                        unexpected()
                    }
                }
            }
            BfsExit::ExpansionStop(stop) => match &stop.failure {
                ExpansionFault::Deadlock => {
                    End::Safety { what: "deadlock".into(), path: stopped_path(&stop.path, false) }
                }
                ExpansionFault::Check(SuccessorCheck::Invariant { which, .. }) => {
                    End::Safety { what: invariant(which), path: stopped_path(&stop.path, true) }
                }
                ExpansionFault::Check(SuccessorCheck::ActionProperty { which, .. }) => End::Property {
                    name: which.name.as_str().to_owned(),
                    path: stopped_path(&stop.path, true),
                },
                ExpansionFault::Check(
                    SuccessorCheck::Constraint { .. }
                    | SuccessorCheck::ActionConstraint { .. }
                    | SuccessorCheck::View { .. }
                    | SuccessorCheck::Unclassified { .. },
                )
                | ExpansionFault::Next { .. }
                | ExpansionFault::SuccessorUnassigned { .. }
                | ExpansionFault::Fingerprint { .. }
                | ExpansionFault::Constraint { .. } => unexpected(),
            },
            BfsExit::SafetyTemporalStop(stop) => End::Property {
                name: stop.property.name.as_str().to_owned(),
                path: stopped_path(&stop.stop, false),
            },
            BfsExit::LassoStop(stop) => End::Lasso(stop.lasso.clone()),
            BfsExit::OrbitsRaised(_)
            | BfsExit::ExpansionFailure(_)
            | BfsExit::TemporalNext(_)
            | BfsExit::TemporalNextStop(_)
            | BfsExit::SafetyTemporal(_)
            | BfsExit::Lasso(_) => unexpected(),
        }
    }

    /// The closing totals of a breadth-first answer
    pub fn counts(&self) -> Counts {
        let ClosingTotals::Bfs(t) = self.claim.unverified_totals() else {
            panic!("{} closed without totals: {:?}", self.model, self.claim.outcome())
        };
        (t.distinct, t.generated, t.diameter)
    }

    /// The counts of a search that must have passed
    pub fn passed(&self) -> Counts {
        assert_eq!(self.end(), End::Pass, "{}", self.model);
        self.counts()
    }

    pub fn index(&self) -> &Value {
        &self.envelope["index"]
    }

    pub fn liveness(&self) -> &Value {
        &self.envelope["liveness"]
    }

    pub fn checkpoint(&self) -> &Value {
        &self.envelope["checkpoint"]
    }

    /// Each state's variables by name
    pub fn vars(&self, states: &[Vec<u64>]) -> Vec<Value> {
        Models::with(&self.model, Decode(states)).expect("a checked-in model")
    }

    /// The failed check of a safety counterexample and its states' variables
    pub fn safety(&self) -> (String, Vec<Value>) {
        let End::Safety { what, path } = self.end() else { panic!("{}: {:?}", self.model, self.end()) };
        (what, self.vars(&path))
    }

    /// Whether the last emission of the stopping row was pruned
    pub fn ends_pruned(&self) -> bool {
        let SearchExit::Bfs(BfsExit::ExpansionStop(stop)) = self.claim.outcome() else { return false };
        stop.path.last.emissions.last().is_some_and(|e| e.candidate.admission == Admission::Pruned)
    }
}

/// An empty directory for one test case under this test binary's own
pub fn fresh(suite: &str, name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(suite).join(name);
    if let Err(e) = std::fs::remove_dir_all(&dir)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        panic!("clearing {}: {e}", dir.display());
    }
    std::fs::create_dir_all(&dir).expect("a test directory");
    dir
}

/// The names a directory holds, sorted
pub fn listing(dir: &Path) -> Vec<String> {
    let name = |e: std::io::Result<std::fs::DirEntry>| e.expect("an entry").file_name().to_string_lossy().into_owned();
    let mut names: Vec<String> = std::fs::read_dir(dir).expect("a directory").map(name).collect();
    names.sort();
    names
}

pub fn path(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}
