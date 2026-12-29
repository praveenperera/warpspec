//! Benchmarks of the `warpspec check` command users run, against a pinned earlier release
//!
//! Each case in `specs/bench/cases.toml` runs with both binaries, in alternating order. A cold
//! run starts from an empty cache and gives the time spent before the search. A warm run reuses
//! that cache and gives the search time. Only matching answers from the requested engines
//! contribute to timing comparisons

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::{self, Read};
use std::num::{NonZeroU32, NonZeroU64};
use std::ops::ControlFlow;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::str::FromStr;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use clap::Args;
use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::json;
use sha2::{Digest as _, Sha256};
use warpspec_abi::wire::{StopDisposition, StopTag};

use crate::bench::host::{self, IdleGate, LoadSample, RepoRoot, Tag};
use crate::util;

mod engine;
mod paired;
pub use engine::{CpuEngine, EngineClass, EngineTotals, FallbackKind, InterpRole};
use engine::{RawEngine, RawTier0};
pub use paired::Confirmation;

/// The release every candidate is held to
const BASELINE_TAG: &str = "v0.4.0";
/// SHA-256 of the `warpspec` binary in v0.4.0's x86_64 Linux archive
const V0_4_0_LINUX_X86_64: &str =
    "333cfed8938c8dcc5347fa20b61a542bc2b7239bffd3cc5dad07e4b8961958ad";
/// The cases, relative to the repository root
const CASES: &str = "specs/bench/cases.toml";
/// Times closer than this are process start-up noise, whatever their ratio
const CLOCK_NOISE: Duration = Duration::from_millis(5);
/// More threads must help a search that takes longer than this
const SCALING_FLOOR: Duration = Duration::from_millis(50);

// ---------------------------------------------------------------------------------------------
// what `warpspec check --json` reports

/// A SHA-256 digest
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Digest([u8; 32]);

impl Digest {
    fn of(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
    }

    /// Hashes a file without reading it into memory, which would raise this process's peak
    fn of_file(path: &Path) -> Result<Self> {
        let mut file =
            fs::File::open(path).wrap_err_with(|| format!("could not open {}", path.display()))?;
        let mut hash = Sha256::new();
        let mut buf = [0u8; 1 << 16];
        loop {
            let n = file
                .read(&mut buf)
                .wrap_err_with(|| format!("could not read {}", path.display()))?;
            if n == 0 {
                return Ok(Self(hash.finalize().into()));
            }

            hash.update(&buf[..n]);
        }
    }
}

impl FromStr for Digest {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let bad = || format!("{s:?} is not a SHA-256: use 64 hex digits");
        if s.len() != 64 || !s.is_ascii() {
            return Err(bad());
        }

        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| bad())?;
        }

        Ok(Self(out))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<'de> Deserialize<'de> for Digest {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        String::deserialize(d)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

impl Serialize for Digest {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

/// How a check ended, among the results that answer the spec
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    Ok,
    Violation,
    Deadlock,
    Error,
}

/// The property a violation names
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct Violation {
    pub property: String,
    /// Set for a PROPERTY or a postcondition, absent for an INVARIANT
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<String>,
}

/// What a search covered
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(untagged)]
pub enum Totals {
    Search(SearchTotals),
    /// Random walks. Their `states_generated` stays out, since v0.4.0 counts every successor
    /// it evaluates and later versions count the states walked
    Walks(WalkTotals),
}

/// An exhaustive search's counts, as TLC prints them
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SearchTotals {
    pub distinct: u64,
    pub generated: u64,
    pub depth: u64,
}

/// A simulation's counts
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WalkTotals {
    pub traces_completed: u64,
    pub max_depth_reached: u64,
}

/// A counterexample's length and a digest of its actions and states
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TraceDigest {
    pub states: u64,
    pub sha256: Digest,
}

impl TraceDigest {
    /// Digests `(action, variable -> TLA+ value)` states in order
    pub fn of<'a>(
        states: impl IntoIterator<Item = (&'a str, &'a BTreeMap<String, String>)>,
    ) -> Self {
        let mut text = String::new();
        let mut count = 0;
        for (action, vars) in states {
            count += 1;
            text.push_str(action);
            text.push('\n');
            for (name, value) in vars {
                text.push_str(&format!("{name} = {value}\n"));
            }

            text.push('\n');
        }

        Self {
            states: count,
            sha256: Digest::of(text.as_bytes()),
        }
    }
}

/// Everything a check answers about its spec, compared in full. A liveness lasso stays out:
/// any fair cycle is a valid witness, and the two versions pick different ones
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Answer {
    pub result: Verdict,
    pub exit_code: i32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub violation: Option<Violation>,
    /// Absent where TLC prints none, as for a violation on an initial state
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub totals: Option<Totals>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trace: Option<TraceDigest>,
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} (exit {})", self.result, self.exit_code)?;
        if let Some(v) = &self.violation {
            write!(f, " of {}", v.property)?;
            if let Some(kind) = &v.kind {
                write!(f, " ({kind})")?;
            }
        }

        match &self.totals {
            Some(Totals::Search(t)) => {
                write!(f, ", {}/{}/{}", t.distinct, t.generated, t.depth)
            }
            Some(Totals::Walks(t)) => write!(
                f,
                ", {} traces to depth {}",
                t.traces_completed, t.max_depth_reached
            ),
            None => f.write_str(", no totals"),
        }?;
        if let Some(t) = &self.trace {
            write!(f, ", {}-state trace {}", t.states, t.sha256)?;
        }

        Ok(())
    }
}

impl Answer {
    /// Keep all comparable evidence, including the ordered safety trace digest
    pub fn summary(&self) -> Self {
        self.clone()
    }
}

/// Resident memory in bytes
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bytes(pub u64);

/// A finished process, measured from outside
#[derive(Clone, Debug)]
pub struct Exited {
    pub code: i32,
    pub stdout: String,
    pub wall: Duration,
    pub peak_rss: Bytes,
}

/// One check that a search engine answered
#[derive(Clone, Debug)]
pub struct CliRun {
    pub version: String,
    pub engine: CpuEngine,
    pub threads: NonZeroU32,
    /// Absent on releases and engines that do not report dispatch statistics
    pub parallel_batches: Option<u64>,
    pub answer: Answer,
    /// Whether the compiled model came from the cache, unknown for a run that kept none
    pub cache_hit: Option<bool>,
    pub inputs_hit: Option<bool>,
    /// Everything before the search started: parsing, generating and compiling the model
    pub compile: Duration,
    /// `run_s`, the compiled run itself. `search_s` is no common clock: since v0.5 it starts
    /// before the model is compiled
    pub search: Duration,
    /// The whole process
    pub wall: Duration,
    pub peak_rss: Bytes,
}

impl CliRun {
    fn warm_cache_missed(&self, side: Side) -> bool {
        if self.engine.is_interp() {
            return false;
        }
        if self.version == "0.4.0" && self.inputs_hit == Some(false) {
            return true;
        }
        match self.cache_hit {
            Some(hit) => !hit,
            None => side != Side::Baseline || self.version != "0.4.0",
        }
    }
}

/// Why a check gave no answer
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(into = "RawError")]
pub struct Stop {
    pub tag: StopTag,
    pub message: String,
}

impl Stop {
    /// Whether warpspec refused the check, rather than failing or meeting a limit
    fn is_refusal(&self) -> bool {
        matches!(
            self.tag,
            StopTag::Declined
                | StopTag::Reason(StopDisposition::Unsupported | StopDisposition::Unsettled)
        )
    }
}

impl From<Stop> for RawError {
    fn from(stop: Stop) -> Self {
        Self {
            kind: stop.tag.kind().as_wire().into(),
            reason: stop.tag.reason().map(|r| r.as_wire().into()),
            message: stop.message,
        }
    }
}

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.tag.kind().as_wire())?;
        if let Some(reason) = self.tag.reason() {
            write!(f, ":{}", reason.as_wire())?;
        }

        write!(f, ": {}", util::first_chars(&self.message, 160))
    }
}

/// One parsed `warpspec check --json` report
#[derive(Clone, Debug)]
pub enum CheckReport {
    Ran(Box<CliRun>),
    /// Startup settled the check, so no engine searched
    Settled(Answer),
    Stopped(Stop),
}

/// A field that may be null but must be there, so a renamed field is an error and not a null
fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Option<T>, D::Error> {
    Option::deserialize(d)
}

#[derive(Deserialize)]
struct RawReport {
    schema_version: u32,
    version: String,
    result: RawResult,
    exit_code: i32,
    #[serde(deserialize_with = "present")]
    cpu_backend: Option<RawEngine>,
    #[serde(deserialize_with = "present")]
    threads: Option<NonZeroU32>,
    parallel_batches: Option<u64>,
    #[serde(deserialize_with = "present")]
    stats: Option<RawTotals>,
    /// Where v0.4.0 puts the totals of a search that a failure stopped
    #[serde(default)]
    stopped_bfs: Option<RawTotals>,
    #[serde(default)]
    compiled_bfs: Option<RawTotals>,
    #[serde(deserialize_with = "present")]
    simulation: Option<RawWalks>,
    #[serde(deserialize_with = "present")]
    violation: Option<Violation>,
    #[serde(deserialize_with = "present")]
    trace: Option<Vec<RawState>>,
    #[serde(deserialize_with = "present")]
    error: Option<RawError>,
    #[serde(default)]
    cache: Option<RawCache>,
    timings: RawTimings,
    /// Set when the interpreter's early probe gave the answer
    #[serde(default)]
    speculative: Option<String>,
    #[serde(default)]
    tier0: Option<RawTier0>,
}

#[derive(Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum RawResult {
    Ok,
    Violation,
    Deadlock,
    Error,
    Stopped,
}

#[derive(Deserialize)]
struct RawTotals {
    distinct: u64,
    generated: u64,
    depth: u64,
}

#[derive(Deserialize)]
struct RawWalks {
    traces_completed: u64,
    max_depth_reached: u64,
}

#[derive(Deserialize)]
struct RawState {
    action: String,
    tla: BTreeMap<String, String>,
}

#[derive(Deserialize, Serialize)]
struct RawError {
    kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    message: String,
}

#[derive(Deserialize)]
struct RawCache {
    hit: bool,
    inputs_hit: Option<bool>,
}

#[derive(Deserialize)]
struct RawTimings {
    run_s: f64,
    total_s: f64,
}

fn seconds(value: f64, field: &str) -> Result<Duration> {
    Duration::try_from_secs_f64(value).map_err(|e| eyre!("timings.{field} is {value}: {e}"))
}

impl CheckReport {
    /// Parses a finished check, from v0.4.0 or later
    pub fn parse(process: &Exited) -> Result<Self> {
        let raw: RawReport = serde_json::from_str(process.stdout.trim()).wrap_err_with(|| {
            format!(
                "not a check report (exit {}): {}",
                process.code,
                util::first_chars(process.stdout.trim(), 300)
            )
        })?;
        ensure!(
            raw.schema_version == 1,
            "report schema {} is not 1",
            raw.schema_version
        );
        ensure!(
            raw.exit_code == process.code,
            "the report says exit {}, but the process exited {}",
            raw.exit_code,
            process.code
        );
        let result = match raw.result {
            RawResult::Ok => Verdict::Ok,
            RawResult::Violation => Verdict::Violation,
            RawResult::Deadlock => Verdict::Deadlock,
            RawResult::Error => Verdict::Error,
            RawResult::Stopped => {
                let e = raw
                    .error
                    .ok_or_else(|| eyre!("a stopped report without an error"))?;
                let tag = StopTag::from_error(&e.kind, e.reason.as_deref())
                    .ok_or_else(|| eyre!("invalid stop kind or reason for {}", e.kind))?;
                ensure!(
                    i32::from(tag.kind().exit_code()) == process.code,
                    "invalid exit for {}",
                    e.kind
                );
                return Ok(Self::Stopped(Stop {
                    tag,
                    message: e.message,
                }));
            }
        };
        let totals = match (raw.simulation, raw.stats) {
            (Some(w), _) => Some(Totals::Walks(WalkTotals {
                traces_completed: w.traces_completed,
                max_depth_reached: w.max_depth_reached,
            })),
            (None, stats) => stats.or(raw.stopped_bfs).or(raw.compiled_bfs).map(|t| {
                Totals::Search(SearchTotals {
                    distinct: t.distinct,
                    generated: t.generated,
                    depth: t.depth,
                })
            }),
        };
        let answer = Answer {
            result,
            exit_code: raw.exit_code,
            violation: raw.violation,
            totals,
            trace: raw
                .trace
                .map(|states| TraceDigest::of(states.iter().map(|s| (s.action.as_str(), &s.tla)))),
        };
        let speculative = raw.speculative.is_some();
        let Some(engine) = CpuEngine::of_report(raw.cpu_backend, speculative, raw.tier0)? else {
            return Ok(Self::Settled(answer));
        };
        let search = seconds(raw.timings.run_s, "run_s")?;
        let compile = seconds(raw.timings.total_s, "total_s")?
            .checked_sub(search)
            .ok_or_else(|| {
                eyre!(
                    "timings.run_s {} is longer than total_s {}",
                    raw.timings.run_s,
                    raw.timings.total_s
                )
            })?;

        Ok(Self::Ran(Box::new(CliRun {
            version: raw.version,
            engine,
            threads: raw
                .threads
                .ok_or_else(|| eyre!("an engine answered, but threads is null"))?,
            answer,
            inputs_hit: raw.cache.as_ref().and_then(|c| c.inputs_hit),
            cache_hit: raw.cache.map(|c| c.hit),
            parallel_batches: raw.parallel_batches,
            compile,
            search,
            wall: process.wall,
            peak_rss: process.peak_rss,
        })))
    }
}

// ---------------------------------------------------------------------------------------------
// the cases

/// How a case keeps its visited states
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
pub enum CaseStorage {
    /// What `check` picks by default
    #[default]
    Auto,
    /// `--compact`
    Compact { buckets: NonZeroU64 },
    /// `--compact` with sorted runs on disk past `ram_bytes`
    Spill {
        buckets: NonZeroU64,
        ram_bytes: NonZeroU64,
    },
}

/// Random walks in place of an exhaustive search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Walks {
    pub traces: NonZeroU64,
    pub depth: NonZeroU32,
    pub seed: u64,
}

#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Deserialize,
    Serialize,
    clap::ValueEnum,
)]
#[serde(rename_all = "lowercase")]
pub enum Suite {
    #[default]
    Default,
    Release,
    Interp,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Backend {
    #[default]
    Jit,
    Auto,
    Interp,
}

impl Backend {
    fn accepts(self, engine: CpuEngine) -> bool {
        match self {
            Self::Jit => engine == CpuEngine::Jit,
            Self::Interp => engine.is_interp(),
            Self::Auto => true,
        }
    }
}

/// One benchmark: a model, how to check it and the answer it must give
#[derive(Clone, Debug)]
pub struct Case {
    backend: Backend,
    pub name: Tag,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub storage: CaseStorage,
    pub walks: Option<Walks>,
    /// Part of the small set pull requests run
    pub quick: bool,
    pub expect: Answer,
    /// Why the candidate may answer it without the JIT
    jit_exception: Option<String>,
}

/// The benchmark cases, and the models that may leave the JIT
#[derive(Clone, Debug)]
pub struct CaseSet {
    pub cases: Vec<Case>,
    /// A reason for each cfg, by its path from the repository root
    jit_exceptions: BTreeMap<RegressionConfig, String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCaseSet {
    #[serde(rename = "case")]
    cases: Vec<RawCase>,
    #[serde(default, rename = "jit_exception")]
    jit_exceptions: Vec<RawException>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCase {
    #[serde(default)]
    suite: Suite,
    #[serde(default)]
    backend: Backend,
    name: String,
    spec: String,
    cfg: String,
    #[serde(default)]
    storage: CaseStorage,
    walks: Option<Walks>,
    #[serde(default)]
    quick: bool,
    expect: Answer,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawException {
    cfg: RegressionConfig,
    reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(try_from = "String")]
struct RegressionConfig(String);

impl std::borrow::Borrow<str> for RegressionConfig {
    fn borrow(&self) -> &str {
        &self.0
    }
}

fn require_fixture(root: &Path, file: &Path) -> Result<()> {
    ensure!(
        file.is_file()
            && file
                .canonicalize()?
                .starts_with(root.canonicalize()?.join("specs/regress")),
        "missing or external regression fixture {}",
        file.display()
    );
    Ok(())
}

impl TryFrom<String> for RegressionConfig {
    type Error = String;

    fn try_from(cfg: String) -> Result<Self, Self::Error> {
        let path = Path::new(&cfg);
        if path.starts_with("specs/regress")
            && path.extension().is_some_and(|ext| ext == "cfg")
            && path
                .components()
                .all(|c| matches!(c, std::path::Component::Normal(_)))
            && !cfg.contains(['*', '?', '[', '\\'])
        {
            Ok(Self(cfg))
        } else {
            Err(format!(
                "JIT exceptions require a fixture under specs/regress/: {cfg}"
            ))
        }
    }
}

impl CaseSet {
    /// Reads the default suite, whose paths are relative to `root`
    pub fn load(root: &Path, file: &Path) -> Result<Self> {
        Self::load_suite(root, file, Suite::Default)
    }

    fn load_suite(root: &Path, file: &Path, suite: Suite) -> Result<Self> {
        let text = fs::read_to_string(file)
            .wrap_err_with(|| format!("could not read {}", file.display()))?;
        Self::parse(root, &text, suite).wrap_err_with(|| format!("bad cases in {}", file.display()))
    }

    fn parse(root: &Path, text: &str, suite: Suite) -> Result<Self> {
        let raw: RawCaseSet = toml::from_str(text)?;
        let mut jit_exceptions = BTreeMap::new();
        for RawException { cfg, reason } in raw.jit_exceptions {
            ensure!(
                !reason.trim().is_empty(),
                "the JIT exception for {} needs a reason",
                cfg.0
            );
            require_fixture(root, &root.join(&cfg.0))?;
            match jit_exceptions.entry(cfg) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(reason);
                }
                std::collections::btree_map::Entry::Occupied(entry) => {
                    bail!("{} has two JIT exceptions", entry.key().0)
                }
            }
        }

        let mut names = BTreeSet::new();
        let mut cases = Vec::new();
        for c in raw.cases {
            let name: Tag = c.name.parse().map_err(|e: String| eyre!(e))?;
            ensure!(
                names.insert((c.suite, c.name)),
                "two cases are named {name}"
            );
            ensure!(
                !c.quick || c.suite == Suite::Default,
                "release case {name} cannot be quick"
            );
            ensure!(
                matches!(
                    (c.suite, c.backend),
                    (Suite::Default | Suite::Release, Backend::Jit)
                        | (Suite::Release, Backend::Auto)
                        | (Suite::Interp, Backend::Interp)
                ),
                "invalid backend for {name} in {:?} suite",
                c.suite
            );
            let spec = root.join(&c.spec);
            let jit_exception = jit_exceptions.get(c.cfg.as_str()).cloned();
            if jit_exception.is_some() {
                require_fixture(root, &spec)?;
            }
            // a PR checkout need not have the examples corpus
            if c.suite != suite {
                continue;
            }
            for file in [&c.spec, &c.cfg] {
                let path = root.join(file);
                ensure!(
                    path.is_file(),
                    "case {name} needs {}, which is missing",
                    path.display()
                );
            }

            cases.push(Case {
                backend: c.backend,
                name,
                spec,
                jit_exception,
                cfg: root.join(&c.cfg),
                storage: c.storage,
                walks: c.walks,
                quick: c.quick,
                expect: c.expect,
            });
        }

        ensure!(!cases.is_empty(), "no cases");
        Ok(Self {
            cases,
            jit_exceptions,
        })
    }

    /// The named cases in file order, or all of them, or the quick ones
    fn select(self, names: &[String], quick: bool) -> Result<Vec<Case>> {
        for name in names {
            ensure!(
                self.cases.iter().any(|c| c.name.as_str() == name),
                "there is no benchmark case {name:?}"
            );
        }

        let chosen: Vec<Case> = self
            .cases
            .into_iter()
            .filter(|c| names.is_empty() || names.iter().any(|n| n == c.name.as_str()))
            .filter(|c| !quick || c.quick)
            .collect();
        ensure!(!chosen.is_empty(), "no benchmark case was selected");
        Ok(chosen)
    }
}

// ---------------------------------------------------------------------------------------------
// the two binaries

/// A release tag, `v` and a version
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseTag(String);

impl ReleaseTag {
    fn version(&self) -> &str {
        &self.0[1..]
    }
}

impl FromStr for ReleaseTag {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.strip_prefix('v') {
            Some(v) if v.starts_with(|c: char| c.is_ascii_digit()) => Ok(Self(s.to_owned())),
            _ => Err(format!("{s:?} is not a release tag such as {BASELINE_TAG}")),
        }
    }
}

impl fmt::Display for ReleaseTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// A release binary whose bytes were checked against the digest it is pinned to
#[derive(Clone, Debug)]
pub struct PinnedRelease {
    tag: ReleaseTag,
    sha256: Digest,
    bin: PathBuf,
}

impl PinnedRelease {
    /// Accepts `bin` only when it hashes to `sha256`
    pub fn verify(bin: PathBuf, tag: ReleaseTag, sha256: Digest) -> Result<Self> {
        let found = Digest::of_file(&bin)?;
        ensure!(
            found == sha256,
            "{} is not the pinned {tag} binary: its SHA-256 is {found}, not {sha256}",
            bin.display()
        );
        Ok(Self { tag, sha256, bin })
    }
}

/// The release to compare with
#[derive(Clone, Debug, Args)]
pub struct BaselineArgs {
    /// The earlier release's `warpspec` binary
    #[arg(long)]
    pub baseline: PathBuf,
    /// The release that binary must report
    #[arg(long, default_value = BASELINE_TAG)]
    pub baseline_tag: ReleaseTag,
    /// The binary's SHA-256 [default: the known one for v0.4.0 on x86_64 Linux]
    #[arg(long)]
    pub baseline_sha256: Option<Digest>,
}

impl BaselineArgs {
    fn pin(self) -> Result<PinnedRelease> {
        let known = cfg!(all(target_os = "linux", target_arch = "x86_64"))
            && self.baseline_tag.to_string() == BASELINE_TAG;
        let sha256 = match self.baseline_sha256 {
            Some(sha256) => sha256,
            None if known => V0_4_0_LINUX_X86_64.parse().map_err(|e: String| eyre!(e))?,
            None => bail!(
                "no known SHA-256 for {} on this platform; pass --baseline-sha256",
                self.baseline_tag
            ),
        };
        PinnedRelease::verify(util::absolute(&self.baseline)?, self.baseline_tag, sha256)
    }
}

/// `explicit`, else the release binary this checkout builds
fn candidate_bin(root: &Path, explicit: Option<PathBuf>) -> Result<PathBuf> {
    let bin = match explicit {
        Some(bin) => bin,
        None => host::env_nonempty("CARGO_TARGET_DIR")
            .map_or_else(|| root.join("target"), PathBuf::from)
            .join("release/warpspec"),
    };
    ensure!(
        host::is_executable(&bin),
        "there is no warpspec binary at {}; build one with cargo build --release --bin warpspec",
        bin.display()
    );
    util::absolute(&bin)
}

/// The two sides of a comparison
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Pair<T> {
    pub baseline: T,
    pub candidate: T,
}

impl<T> Pair<T> {
    fn map<U>(self, mut f: impl FnMut(T) -> U) -> Pair<U> {
        Pair {
            baseline: f(self.baseline),
            candidate: f(self.candidate),
        }
    }

    /// Runs both sides, the candidate first in every second round, so a drift in the machine's
    /// speed falls on both
    fn alternate(round: u32, mut f: impl FnMut(Side) -> Result<T>) -> Result<Self> {
        if round.is_multiple_of(2) {
            let baseline = f(Side::Baseline)?;
            Ok(Self {
                baseline,
                candidate: f(Side::Candidate)?,
            })
        } else {
            let candidate = f(Side::Candidate)?;
            Ok(Self {
                baseline: f(Side::Baseline)?,
                candidate,
            })
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Side {
    Baseline,
    Candidate,
}

// ---------------------------------------------------------------------------------------------
// running one check

/// A process exit with user and system CPU time from the same wait
#[derive(Debug)]
pub struct MeasuredExit {
    exit: Exited,
    /// Total CPU time across all threads
    pub cpu: Duration,
}

impl std::ops::Deref for MeasuredExit {
    type Target = Exited;

    fn deref(&self) -> &Exited {
        &self.exit
    }
}

/// A process that ended by itself, or was killed at its limit
#[derive(Debug)]
pub enum Waited {
    Exited(MeasuredExit),
    TimedOut,
}

/// Reads a pipe to its end on a thread, so a full pipe never blocks the child
fn drain<R: Read + Send + 'static>(
    pipe: Option<R>,
) -> Result<thread::JoinHandle<io::Result<Vec<u8>>>> {
    let mut pipe = pipe.ok_or_else(|| eyre!("a child without its pipe"))?;
    Ok(thread::spawn(move || {
        let mut buf = Vec::new();
        pipe.read_to_end(&mut buf).map(|_| buf)
    }))
}

fn joined(handle: thread::JoinHandle<io::Result<Vec<u8>>>) -> Result<String> {
    let bytes = handle
        .join()
        .map_err(|_| eyre!("a pipe reader panicked"))??;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// Waits for `child` to end and leaves it unreaped, so its pid still names it
#[cfg(not(target_os = "linux"))]
fn await_exit(pid: libc::pid_t) -> io::Result<()> {
    loop {
        // SAFETY: an all-zero siginfo_t is a valid value for waitid to overwrite
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        // SAFETY: `info` outlives the call and the pid is this process's own child
        let rc = unsafe {
            libc::waitid(
                libc::P_PID,
                pid as libc::id_t,
                &mut info,
                libc::WEXITED | libc::WNOWAIT,
            )
        };
        if rc == 0 {
            return Ok(());
        }

        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

/// Parses the `VmHWM` peak resident size from Linux `/proc/<pid>/status`
#[cfg(any(target_os = "linux", test))]
fn parse_vmhwm(status_text: &str) -> Result<Bytes> {
    for line in status_text.lines() {
        let Some(rest) = line.strip_prefix("VmHWM:") else {
            continue;
        };
        let mut parts = rest.split_whitespace();
        let kib: u64 = parts
            .next()
            .ok_or_else(|| eyre!("missing VmHWM value in {line:?}"))?
            .parse()
            .wrap_err_with(|| format!("bad VmHWM value in {line:?}"))?;
        let unit = parts
            .next()
            .ok_or_else(|| eyre!("missing VmHWM unit in {line:?}"))?;
        ensure!(
            unit == "kB" && parts.next().is_none(),
            "unexpected VmHWM format in {line:?}"
        );
        let bytes = kib
            .checked_mul(1024)
            .ok_or_else(|| eyre!("VmHWM overflow in {line:?}"))?;
        return Ok(Bytes(bytes));
    }

    bail!("VmHWM not found in /proc status")
}

#[cfg(target_os = "linux")]
fn read_vmhwm(pid: libc::pid_t) -> Result<Bytes> {
    let path = format!("/proc/{pid}/status");
    let text = fs::read_to_string(&path).wrap_err_with(|| format!("could not read {path}"))?;
    parse_vmhwm(&text).wrap_err_with(|| format!("bad VmHWM in {path}"))
}

#[cfg(target_os = "linux")]
fn waitid_retry(pid: libc::pid_t, flags: libc::c_int) -> io::Result<libc::siginfo_t> {
    loop {
        // SAFETY: an all-zero siginfo_t is a valid value for waitid to overwrite
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        // SAFETY: `info` outlives the call and the pid is this process's own child
        let rc = unsafe { libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, flags) };
        if rc == 0 {
            return Ok(info);
        }

        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

/// Traces `pid` until it exits (leaving it unreaped so its process group stays pinned) and reads
/// its post-exec `VmHWM` at `PTRACE_EVENT_EXIT`, avoiding Linux's parent `ru_maxrss` floor
#[cfg(target_os = "linux")]
fn await_exit_traced(pid: libc::pid_t) -> Result<Option<Bytes>> {
    let mut options_set = false;
    let mut vmhwm = None;
    loop {
        let info = waitid_retry(pid, libc::WEXITED | libc::WSTOPPED | libc::WNOWAIT)
            .wrap_err("could not wait for the check")?;
        if matches!(
            info.si_code,
            libc::CLD_EXITED | libc::CLD_KILLED | libc::CLD_DUMPED
        ) {
            return Ok(vmhwm);
        }

        // consume only the stop event without ever reaping an exit
        let stop = waitid_retry(pid, libc::WSTOPPED | libc::WNOHANG)
            .wrap_err("could not read ptrace stop")?;
        // SAFETY: `stop` was filled by `waitid` on Linux
        let stop_pid = unsafe { stop.si_pid() };
        if stop_pid == 0 {
            continue;
        }

        // SAFETY: `stop` was filled by `waitid` for a stopped child on Linux
        let raw_status = unsafe { stop.si_status() };
        let sig = raw_status & 0xff;
        let event = raw_status >> 8;

        let forward_sig = if !options_set && sig == libc::SIGTRAP {
            let opts = (libc::PTRACE_O_TRACEEXIT | libc::PTRACE_O_TRACEEXEC) as usize;
            // SAFETY: `pid` is stopped under our trace and `opts` is a valid ptrace option mask
            let rc = unsafe {
                libc::ptrace(
                    libc::PTRACE_SETOPTIONS,
                    pid,
                    std::ptr::null_mut::<libc::c_void>(),
                    opts as *mut libc::c_void,
                )
            };
            if rc != 0 {
                let err = io::Error::last_os_error();
                if err.raw_os_error() == Some(libc::ESRCH) {
                    continue;
                }
                return Err(err).wrap_err("could not configure ptrace options");
            }
            options_set = true;
            0
        } else if sig == libc::SIGTRAP && event == libc::PTRACE_EVENT_EXIT {
            if let Ok(bytes) = read_vmhwm(pid) {
                vmhwm = Some(bytes);
            }
            0
        } else if sig == libc::SIGTRAP && event == libc::PTRACE_EVENT_EXEC {
            0
        } else {
            sig
        };

        // SAFETY: `pid` is stopped under our trace and `forward_sig` is a signal number or 0
        let rc = unsafe {
            libc::ptrace(
                libc::PTRACE_CONT,
                pid,
                std::ptr::null_mut::<libc::c_void>(),
                (forward_sig as usize) as *mut libc::c_void,
            )
        };
        if rc != 0 {
            let err = io::Error::last_os_error();
            if err.raw_os_error() == Some(libc::ESRCH) {
                continue;
            }
            return Err(err).wrap_err("could not resume traced check");
        }
    }
}

fn cpu_time(time: libc::timeval) -> io::Result<Duration> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid wait4 CPU time");
    let seconds = u64::try_from(time.tv_sec).map_err(|_| invalid())?;
    let micros = u32::try_from(time.tv_usec).map_err(|_| invalid())?;
    if micros >= 1_000_000 {
        return Err(invalid());
    }
    Ok(Duration::new(seconds, micros * 1000))
}

/// Reaps an ended child for its wait status, peak resident memory and CPU time
fn reap(pid: libc::pid_t) -> io::Result<(libc::c_int, Bytes, Duration)> {
    let mut status = 0;
    // SAFETY: an all-zero rusage is a valid value for wait4 to overwrite
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        // SAFETY: both pointers outlive the call and the pid is this process's own child
        if unsafe { libc::wait4(pid, &mut status, 0, &mut usage) } == pid {
            let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
            let peak = u64::try_from(usage.ru_maxrss).unwrap_or(0) * unit;
            let cpu = cpu_time(usage.ru_utime)? + cpu_time(usage.ru_stime)?;
            return Ok((status, Bytes(peak), cpu));
        }

        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

/// Runs `cmd` in its own process group, killing the group after `limit`, and measures wall time
/// and the child's CPU time and peak resident memory
pub fn measure(cmd: &mut Command, limit: Duration) -> Result<Waited> {
    let start = Instant::now();
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    #[cfg(target_os = "linux")]
    // SAFETY: `ptrace(PTRACE_TRACEME, ...)` is async-signal-safe and stops the child at `execve`
    // so the parent can read `/proc/<pid>/status` `VmHWM` at `PTRACE_EVENT_EXIT` without Linux's
    // parent `ru_maxrss` floor contamination
    unsafe {
        cmd.pre_exec(|| {
            if libc::ptrace(
                libc::PTRACE_TRACEME,
                0,
                std::ptr::null_mut::<libc::c_void>(),
                std::ptr::null_mut::<libc::c_void>(),
            ) != 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child: Child = cmd
        .spawn()
        .wrap_err_with(|| format!("could not start {cmd:?}"))?;
    let pid = libc::pid_t::try_from(child.id())?;
    let stdout = drain(child.stdout.take())?;
    let stderr = drain(child.stderr.take())?;
    let (ended, watch) = mpsc::channel::<()>();
    let watchdog = thread::spawn(move || {
        let late = watch.recv_timeout(limit) == Err(mpsc::RecvTimeoutError::Timeout);
        if late {
            // SAFETY: the child is not reaped until this thread ends, so the group is still its
            unsafe { libc::kill(-pid, libc::SIGKILL) };
        }
        late
    });
    #[cfg(target_os = "linux")]
    let traced_rss = await_exit_traced(pid);
    #[cfg(not(target_os = "linux"))]
    let waited = await_exit(pid);
    let wall = start.elapsed();
    drop(ended);
    let late = watchdog
        .join()
        .map_err(|_| eyre!("the timeout watchdog panicked"))?;
    #[cfg(target_os = "linux")]
    let traced_rss = match traced_rss {
        Ok(rss) => rss,
        Err(err) => {
            // SAFETY: `pid` has not been reaped yet, so its process group is still ours
            unsafe { libc::kill(-pid, libc::SIGKILL) };
            let _ = reap(pid);
            return Err(err);
        }
    };
    #[cfg(not(target_os = "linux"))]
    waited.wrap_err("could not wait for the check")?;
    let (status, rusage_rss, cpu) = reap(pid).wrap_err("could not reap the check")?;
    let (stdout, stderr) = (joined(stdout)?, joined(stderr)?);
    if late {
        return Ok(Waited::TimedOut);
    }

    if libc::WIFSIGNALED(status) {
        bail!(
            "killed by signal {}: {}",
            libc::WTERMSIG(status),
            util::last_chars(&stderr, 300)
        );
    }

    #[cfg(target_os = "linux")]
    let peak_rss = traced_rss.ok_or_else(|| {
        eyre!("could not read VmHWM for child {pid} at exit before measuring peak RSS")
    })?;
    #[cfg(not(target_os = "linux"))]
    let peak_rss = rusage_rss;
    #[cfg(target_os = "linux")]
    let _ = rusage_rss;

    Ok(Waited::Exited(MeasuredExit {
        cpu,
        exit: Exited {
            code: libc::WEXITSTATUS(status),
            stdout,
            wall,
            peak_rss,
        },
    }))
}

/// What answered in place of the JIT
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineOutcome {
    Ran(CpuEngine),
    /// Startup settled it before any engine ran
    Settled,
    Stopped(Stop),
    TimedOut,
    /// A crash or a report that does not parse, which no exception can excuse
    Faulted(String),
}

impl fmt::Display for EngineOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ran(engine) => write!(f, "{engine}"),
            Self::Settled => f.write_str("no engine"),
            Self::Stopped(s) => write!(f, "a stop ({s})"),
            Self::TimedOut => f.write_str("a timeout"),
            Self::Faulted(why) => write!(f, "a fault ({why})"),
        }
    }
}

/// What one `warpspec check` produced, keeping any answer alongside its engine
#[derive(Clone, Debug)]
pub enum Observed {
    /// The JIT ran and answered
    Jit(Box<CliRun>),
    /// Another CPU engine answered
    OtherEngine {
        engine: CpuEngine,
        answer: Box<Answer>,
    },
    /// Startup settled the check before any engine searched
    Settled(Box<Answer>),
    /// The check stopped without producing an answer
    Stopped(Stop),
    /// The check exceeded its wall-clock limit
    TimedOut,
    /// A crash, wrong thread count or malformed report
    Faulted(String),
}

impl Observed {
    /// The engine or stop outcome without the answer payload
    pub fn engine(&self) -> EngineOutcome {
        match self {
            Self::Jit(_) => EngineOutcome::Ran(CpuEngine::Jit),
            Self::OtherEngine { engine, .. } => EngineOutcome::Ran(*engine),
            Self::Settled(_) => EngineOutcome::Settled,
            Self::Stopped(stop) => EngineOutcome::Stopped(stop.clone()),
            Self::TimedOut => EngineOutcome::TimedOut,
            Self::Faulted(why) => EngineOutcome::Faulted(why.clone()),
        }
    }

    /// The answer produced by a non-stopped check, if any
    pub fn answer(&self) -> Option<&Answer> {
        match self {
            Self::Jit(run) => Some(&run.answer),
            Self::OtherEngine { answer, .. } | Self::Settled(answer) => Some(answer),
            Self::Stopped(_) | Self::TimedOut | Self::Faulted(_) => None,
        }
    }
}

struct TimedRun {
    run: Box<CliRun>,
    cpu: Duration,
}

/// One CPU check
#[derive(Clone, Copy)]
struct Check<'a> {
    bin: &'a Path,
    spec: &'a Path,
    cfg: &'a Path,
    threads: NonZeroU32,
    limit: Duration,
}

impl Check<'_> {
    fn command(&self, backend: Backend) -> Command {
        let mut cmd = Command::new(self.bin);
        for (name, _) in std::env::vars_os() {
            if name != "WARPSPEC_NO_GPU" && name.to_string_lossy().starts_with("WARPSPEC_") {
                cmd.env_remove(name);
            }
        }

        cmd.env(
            "WARPSPEC_NO_GPU",
            std::env::var_os("WARPSPEC_NO_GPU").unwrap_or_else(|| "1".into()),
        )
        .env(
            "CUDA_VISIBLE_DEVICES",
            std::env::var_os("CUDA_VISIBLE_DEVICES").unwrap_or_default(),
        )
        .arg("check")
        .args([self.spec, self.cfg])
        .args([
            "--json",
            "--cpu",
            "--cpu-backend",
            match backend {
                Backend::Jit => "jit",
                Backend::Auto => "auto",
                Backend::Interp => "interp",
            },
            "--threads",
        ])
        .arg(self.threads.to_string());
        cmd
    }

    fn execute(&self, cmd: &mut Command) -> Result<TimedRun, Observed> {
        let fault = |e: color_eyre::Report| Observed::Faulted(format!("{e:#}"));
        let Waited::Exited(process) = measure(cmd, self.limit).map_err(fault)? else {
            return Err(Observed::TimedOut);
        };
        match CheckReport::parse(&process).map_err(fault)? {
            // the interpreter can keep a search on one worker to preserve evaluation order
            CheckReport::Ran(run)
                if run.threads != self.threads
                    && !(run.engine.is_interp() && run.threads.get() == 1) =>
            {
                Err(Observed::Faulted(format!(
                    "it reports {} threads, not the {} asked for",
                    run.threads, self.threads
                )))
            }
            CheckReport::Ran(run) => Ok(TimedRun {
                run,
                cpu: process.cpu,
            }),
            CheckReport::Settled(answer) => Err(Observed::Settled(Box::new(answer))),
            CheckReport::Stopped(stop) => Err(Observed::Stopped(stop)),
        }
    }

    fn observe(&self, cmd: &mut Command) -> Observed {
        match self.execute(cmd) {
            Ok(TimedRun { run, .. }) if run.engine != CpuEngine::Jit => Observed::OtherEngine {
                engine: run.engine,
                answer: Box::new(run.answer),
            },
            Ok(timed) => Observed::Jit(timed.run),
            Err(other) => other,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// comparing

/// A quantity whose runs are summed up by their median
pub trait Quantity: Copy + Ord {
    fn midpoint(a: Self, b: Self) -> Self;
    /// Seconds or bytes
    fn value(self) -> f64;
}

impl Quantity for Duration {
    fn midpoint(a: Self, b: Self) -> Self {
        (a + b) / 2
    }

    fn value(self) -> f64 {
        self.as_secs_f64()
    }
}

impl Quantity for Bytes {
    fn midpoint(a: Self, b: Self) -> Self {
        Self(a.0.midpoint(b.0))
    }

    fn value(self) -> f64 {
        self.0 as f64
    }
}

/// The median and range of a measurement's runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spread<T> {
    pub median: T,
    pub min: T,
    pub max: T,
}

impl<T: Quantity> Spread<T> {
    /// Sums up `samples`, or none without a sample
    pub fn of(mut samples: Vec<T>) -> Option<Self> {
        samples.sort_unstable();
        let (min, max) = (*samples.first()?, *samples.last()?);
        let mid = samples.len() / 2;
        let median = if samples.len() % 2 == 1 {
            samples[mid]
        } else {
            T::midpoint(samples[mid - 1], samples[mid])
        };
        Some(Self { median, min, max })
    }
}

impl<T: Quantity> Serialize for Spread<T> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        json!({"median": self.median.value(), "min": self.min.value(), "max": self.max.value()})
            .serialize(s)
    }
}

impl<T: Quantity> Pair<Spread<T>> {
    /// The candidate's median over the baseline's
    pub fn ratio(&self) -> f64 {
        self.candidate.median.value() / self.baseline.median.value()
    }
}

/// Whether `slow` is over `limit` times `fast` by more than noise: neither median lies in the
/// other's range, and they differ by more than [`CLOCK_NOISE`]
fn slower(fast: &Spread<Duration>, slow: &Spread<Duration>, limit: f64) -> bool {
    slow.median.as_secs_f64() > limit * fast.median.as_secs_f64()
        && slow.median > fast.max
        && slow.min > fast.median
        && slow.median.saturating_sub(fast.median) > CLOCK_NOISE
}

/// Both binaries' runs at one thread count
#[derive(Clone, Debug, Serialize)]
pub struct RunGroup {
    pub threads: NonZeroU32,
    #[serde(rename = "search_s")]
    pub search: Pair<Spread<Duration>>,
    #[serde(rename = "wall_s")]
    pub wall: Pair<Spread<Duration>>,
    #[serde(rename = "peak_rss_bytes")]
    pub peak_rss: Pair<Spread<Bytes>>,
}

/// A case's measurements, taken only from runs that gave the expected answer
#[derive(Clone, Debug, Serialize)]
pub struct Ratios {
    pub cold: Box<RunGroup>,
    #[serde(rename = "cold_compile_s")]
    pub compile: Pair<Spread<Duration>>,
    pub warm: Vec<RunGroup>,
}

/// How the candidate did on a case
#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Comparison {
    /// One of the two answers is not the expected one
    AnswerDiffers {
        baseline: Answer,
        candidate: Answer,
    },
    /// The candidate lost the baseline engine or failed to answer
    EngineLost {
        was: CpuEngine,
        now: EngineOutcome,
    },
    WarmCacheMiss {
        round: u32,
        threads: NonZeroU32,
        side: Side,
    },
    Measured(Ratios),
}

/// Holds one round's runs to the expected answer. Only runs that gave it continue to be timed;
/// a baseline that did not run on the JIT leaves nothing to compare and is an error
pub fn settle(
    expect: &Answer,
    round: Pair<Observed>,
) -> Result<ControlFlow<Comparison, Pair<CliRun>>> {
    settle_runs(
        expect,
        Backend::Jit,
        round.map(|obs| match obs {
            Observed::Jit(run) => Ok(run),
            other => Err(other),
        }),
    )
}

fn settle_runs(
    expect: &Answer,
    backend: Backend,
    round: Pair<Result<Box<CliRun>, Observed>>,
) -> Result<ControlFlow<Comparison, Pair<CliRun>>> {
    let baseline = *round
        .baseline
        .map_err(|other| eyre!("the baseline gave {}", other.engine()))?;
    ensure!(
        backend.accepts(baseline.engine),
        "the baseline did not run on the requested {backend:?} engine"
    );
    let candidate = match round.candidate {
        Ok(run) => *run,
        Err(other) => {
            ensure!(
                baseline.answer == *expect,
                "wrong baseline answer: {}",
                baseline.answer
            );
            if let Some(answer) = other.answer().filter(|answer| *answer != expect) {
                return Ok(ControlFlow::Break(Comparison::AnswerDiffers {
                    baseline: baseline.answer,
                    candidate: answer.clone(),
                }));
            }
            return Ok(ControlFlow::Break(Comparison::EngineLost {
                was: baseline.engine,
                now: other.engine(),
            }));
        }
    };
    Ok(
        if baseline.answer != *expect || candidate.answer != *expect {
            ControlFlow::Break(Comparison::AnswerDiffers {
                baseline: baseline.answer,
                candidate: candidate.answer,
            })
        } else if !backend.accepts(candidate.engine)
            || (baseline.engine == CpuEngine::Jit && candidate.engine != CpuEngine::Jit)
        {
            ControlFlow::Break(Comparison::EngineLost {
                was: baseline.engine,
                now: EngineOutcome::Ran(candidate.engine),
            })
        } else {
            ControlFlow::Continue(Pair {
                baseline,
                candidate,
            })
        },
    )
}

/// How far the candidate may fall behind the baseline
#[derive(Clone, Copy, Debug, Args, Serialize)]
pub struct Limits {
    /// Fail when the median search or whole-process time passes this many times the baseline's,
    /// outside the spread of the runs
    #[arg(long, default_value_t = Limits::DEFAULT.max_search_ratio, value_parser = ratio)]
    pub max_search_ratio: f64,
    /// Fail when peak memory passes this many times the baseline's
    #[arg(long, default_value_t = Limits::DEFAULT.max_rss_ratio, value_parser = ratio)]
    pub max_rss_ratio: f64,
    /// Fail when a cold check spends this many times as long before its search, outside the
    /// spread of the runs
    #[arg(long, default_value_t = Limits::DEFAULT.max_compile_ratio, value_parser = ratio)]
    pub max_compile_ratio: f64,
}

impl Limits {
    const DEFAULT: Self = Self {
        max_search_ratio: 1.10,
        max_rss_ratio: 1.10,
        max_compile_ratio: 1.25,
    };
}

fn ratio(text: &str) -> Result<f64, String> {
    text.parse()
        .ok()
        .filter(|r: &f64| r.is_finite() && *r >= 1.0)
        .ok_or_else(|| format!("{text:?} is not a ratio of at least 1"))
}

/// The clock or memory a limit applies to
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Metric {
    Search,
    Wall,
    PeakRss,
    ColdCompile,
    ColdWall,
    ColdPeakRss,
    Cpu,
    ColdCpu,
}

/// One reason the candidate fails the gate
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GateFailure {
    WarmCacheMiss {
        round: u32,
        threads: NonZeroU32,
        side: Side,
    },
    AbsoluteIncrease {
        metric: Metric,
        threads: NonZeroU32,
        delta: u128,
    },
    RelativeScaling {
        baseline: f64,
        candidate: f64,
    },
    MissingParallelBatches {
        round: u32,
    },
    /// A parallel run lost its batches or used too little CPU
    UnderusedCpu {
        round: u32,
        baseline_effective_cores: f64,
        cpu_s: f64,
        wall_s: f64,
        parallel_batches: u64,
    },
    WrongAnswer {
        expected: Box<Answer>,
        baseline: Box<Answer>,
        candidate: Box<Answer>,
    },
    EngineLost {
        was: CpuEngine,
        now: EngineOutcome,
    },
    /// More threads made the candidate's search slower
    Scaling {
        few: NonZeroU32,
        many: NonZeroU32,
        few_s: f64,
        many_s: f64,
    },
    OverLimit {
        metric: Metric,
        /// None for a cold run, whose compile time no thread count changes
        threads: Option<NonZeroU32>,
        ratio: f64,
        limit: f64,
    },
}

impl fmt::Display for GateFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WarmCacheMiss {
                round,
                threads,
                side,
            } => write!(
                f,
                "{side:?} warm round {round} with {threads} threads has no compiled cache hit"
            ),
            Self::AbsoluteIncrease {
                metric,
                threads,
                delta,
            } => write!(
                f,
                "{metric:?} with {threads} threads increased by {delta} {} from a zero baseline",
                metric.unit()
            ),
            Self::RelativeScaling {
                baseline,
                candidate,
            } => write!(
                f,
                "four-worker speedup {candidate:.2} is below 90% of baseline speedup {baseline:.2}"
            ),
            Self::MissingParallelBatches { round } => write!(
                f,
                "warm round {round} with 4 threads did not report parallel_batches"
            ),
            Self::UnderusedCpu {
                round,
                baseline_effective_cores,
                cpu_s,
                wall_s,
                parallel_batches,
            } => write!(
                f,
                "warm round {round} with 4 threads used {:.2} cores against the baseline's {baseline_effective_cores:.2} over {wall_s:.3} s with {parallel_batches} parallel batches",
                cpu_s / wall_s
            ),
            Self::WrongAnswer {
                expected,
                baseline,
                candidate,
            } => write!(
                f,
                "wrong answer: expected {expected}; the baseline gave {baseline}; the candidate gave {candidate}"
            ),
            Self::EngineLost { was, now } => {
                write!(f, "the baseline ran on {was}, but the candidate gave {now}")
            }
            Self::Scaling {
                few,
                many,
                few_s,
                many_s,
            } => write!(
                f,
                "{many} threads are slower than {few}: {many_s:.3} s against {few_s:.3} s"
            ),
            Self::OverLimit {
                metric,
                threads,
                ratio,
                limit,
            } => {
                let what = match metric {
                    Metric::Search => "search time",
                    Metric::Wall => "process time",
                    Metric::PeakRss => "peak memory",
                    Metric::ColdCompile => "cold compile time",
                    Metric::ColdWall => "cold process time",
                    Metric::ColdPeakRss => "cold peak memory",
                    Metric::Cpu => "CPU time",
                    Metric::ColdCpu => "cold CPU time",
                };
                write!(f, "{what}")?;
                if let Some(n) = threads {
                    write!(f, " with {n} thread(s)")?;
                }

                write!(f, " is {ratio:.2}x the baseline, over {limit:.2}x")
            }
        }
    }
}

/// Every way `outcome` breaks the gate for `case`
pub fn judge(case: &Case, outcome: &Comparison, limits: &Limits) -> Vec<GateFailure> {
    judge_comparison(case, outcome, Policy::Default(*limits))
}

#[derive(Clone, Copy)]
enum Policy {
    Default(Limits),
    Release,
}

impl Policy {
    fn report(
        self,
        confirm: Option<Confirmation>,
        threads: &BTreeSet<NonZeroU32>,
    ) -> serde_json::Value {
        let mut limits = match (confirm, self) {
            (Some(c), _) => c.limits(),
            (None, Self::Default(limits)) => json!(limits),
            (None, Self::Release) => json!({
                "max_wall_ratio": WALL_NS.ratio(),
                "min_wall_delta_ns": WALL_NS.delta,
                "max_rss_ratio": RSS_BYTES.ratio(),
                "min_rss_delta_bytes": RSS_BYTES.delta,
            }),
        };
        let four = threads.iter().any(|n| n.get() == CPU_WORKERS);
        if matches!(self, Self::Release) {
            limits["min_effective_cores"] = json!(four.then_some(MIN_CORES));
            limits["min_effective_cores_ratio"] =
                json!(four.then_some(f64::from(MIN_CORE_PERCENT) / 100.0));
        }
        let scaling = four && threads.contains(&NonZeroU32::MIN);
        limits["min_baseline_speedup"] = json!(scaling.then_some(MIN_BASELINE_SPEEDUP));
        limits["min_relative_speedup"] = json!(scaling.then_some(MIN_RELATIVE_SPEEDUP));
        limits
    }
}

fn judge_comparison(case: &Case, outcome: &Comparison, policy: Policy) -> Vec<GateFailure> {
    let ratios = match outcome {
        Comparison::AnswerDiffers {
            baseline,
            candidate,
        } => {
            return vec![GateFailure::WrongAnswer {
                expected: Box::new(case.expect.clone()),
                baseline: Box::new(baseline.clone()),
                candidate: Box::new(candidate.clone()),
            }];
        }
        Comparison::EngineLost { was, now } => {
            return if *was == CpuEngine::Jit && excused(case.jit_exception.as_deref(), now) {
                Vec::new()
            } else {
                vec![GateFailure::EngineLost {
                    was: *was,
                    now: now.clone(),
                }]
            };
        }
        Comparison::WarmCacheMiss {
            round,
            threads,
            side,
        } => {
            return vec![GateFailure::WarmCacheMiss {
                round: *round,
                threads: *threads,
                side: *side,
            }];
        }
        Comparison::Measured(ratios) => ratios,
    };

    let mut failures: Vec<_> = relative_scaling(&ratios.warm).into_iter().collect();
    let Policy::Default(limits) = policy else {
        failures.extend(release_failures(
            &ratios.cold,
            Metric::ColdWall,
            Metric::ColdPeakRss,
        ));
        for runs in &ratios.warm {
            failures.extend(release_failures(runs, Metric::Wall, Metric::PeakRss));
        }
        return failures;
    };
    let mut over = |failed: bool, metric, threads, ratio, limit| {
        if failed {
            failures.push(GateFailure::OverLimit {
                metric,
                threads,
                ratio,
                limit,
            });
        }
    };
    let late = |p: &Pair<Spread<Duration>>, limit| slower(&p.baseline, &p.candidate, limit);
    for runs in &ratios.warm {
        let threads = Some(runs.threads);
        for (metric, times) in [(Metric::Search, &runs.search), (Metric::Wall, &runs.wall)] {
            let limit = limits.max_search_ratio;
            over(late(times, limit), metric, threads, times.ratio(), limit);
        }

        let (rss, limit) = (runs.peak_rss.ratio(), limits.max_rss_ratio);
        over(rss > limit, Metric::PeakRss, threads, rss, limit);
    }

    let limit = limits.max_compile_ratio;
    over(
        late(&ratios.compile, limit),
        Metric::ColdCompile,
        None,
        ratios.compile.ratio(),
        limit,
    );

    failures.extend(search_scaling(&ratios.warm));
    failures
}

fn search_scaling(warm: &[RunGroup]) -> Option<GateFailure> {
    let few = warm.iter().min_by_key(|r| r.threads);
    let many = warm.iter().max_by_key(|r| r.threads);
    if let (Some(few), Some(many)) = (few, many) {
        let (one, all) = (&few.search.candidate, &many.search.candidate);
        if one.median.max(all.median) > SCALING_FLOOR && slower(one, all, 1.0) {
            return Some(GateFailure::Scaling {
                few: few.threads,
                many: many.threads,
                few_s: one.median.as_secs_f64(),
                many_s: all.median.as_secs_f64(),
            });
        }
    }

    None
}

// compare integer units so equality at either threshold is exact
struct ReleaseBound {
    percent: u32,
    delta: u128,
}

impl ReleaseBound {
    fn exceeded(&self, old: u128, new: u128) -> bool {
        new * 100 > old * u128::from(self.percent) && new.saturating_sub(old) >= self.delta
    }

    fn ratio(&self) -> f64 {
        f64::from(self.percent) / 100.0
    }
}

const WALL_NS: ReleaseBound = ReleaseBound {
    percent: 125,
    delta: Duration::from_millis(100).as_nanos(),
};
const RSS_BYTES: ReleaseBound = ReleaseBound {
    percent: 150,
    delta: 20_000_000,
};
const MIN_CORES: u32 = 2;
const MIN_CORE_PERCENT: u32 = 90;
const CPU_WORKERS: u32 = 4;
const MIN_BASELINE_SPEEDUP: f64 = 1.5;
const MIN_RELATIVE_SPEEDUP: f64 = 0.90;

fn relative_scaling(warm: &[RunGroup]) -> Option<GateFailure> {
    let one = &warm.iter().find(|r| r.threads.get() == 1)?.wall;
    let four = &warm.iter().find(|r| r.threads.get() == CPU_WORKERS)?.wall;
    if one.baseline.median <= Duration::from_secs(1)
        || four.baseline.median.is_zero()
        || four.candidate.median.saturating_sub(four.baseline.median) <= CLOCK_NOISE
    {
        return None;
    }
    let baseline = one.baseline.median.div_duration_f64(four.baseline.median);
    let candidate = one.candidate.median.div_duration_f64(four.candidate.median);
    (baseline >= MIN_BASELINE_SPEEDUP && candidate / baseline < MIN_RELATIVE_SPEEDUP).then_some(
        GateFailure::RelativeScaling {
            baseline,
            candidate,
        },
    )
}

fn release_failures(runs: &RunGroup, wall: Metric, rss: Metric) -> Vec<GateFailure> {
    let mut failures = Vec::new();
    let threads = Some(runs.threads);
    let old = runs.wall.baseline.median;
    let new = runs.wall.candidate.median;
    if WALL_NS.exceeded(old.as_nanos(), new.as_nanos()) {
        failures.push(GateFailure::OverLimit {
            metric: wall,
            threads,
            ratio: runs.wall.ratio(),
            limit: WALL_NS.ratio(),
        });
    }
    let Bytes(old) = runs.peak_rss.baseline.median;
    let Bytes(new) = runs.peak_rss.candidate.median;
    if RSS_BYTES.exceeded(old.into(), new.into()) {
        failures.push(GateFailure::OverLimit {
            metric: rss,
            threads,
            ratio: runs.peak_rss.ratio(),
            limit: RSS_BYTES.ratio(),
        });
    }
    failures
}

/// Whether a written exception covers what ran in place of the JIT. It covers another engine
/// or a refusal, never a crash or a timeout
fn excused(exception: Option<&str>, now: &EngineOutcome) -> bool {
    exception.is_some()
        && match now {
            EngineOutcome::Ran(_) | EngineOutcome::Settled => true,
            EngineOutcome::Stopped(stop) => stop.is_refusal(),
            EngineOutcome::TimedOut | EngineOutcome::Faulted(_) => false,
        }
}

// ---------------------------------------------------------------------------------------------
// `cargo xtask bench cli`

/// `cargo xtask bench cli`
#[derive(Debug, Args)]
pub struct CliBenchArgs {
    #[command(flatten)]
    pub baseline: BaselineArgs,
    /// The `warpspec` binary to test [default: this checkout's target/release/warpspec]
    #[arg(long)]
    pub candidate: Option<PathBuf>,
    /// Run only these comma-separated cases
    #[arg(long = "case", value_name = "NAME", value_delimiter = ',')]
    pub cases: Vec<String>,
    /// Release and interp use fixed limits and default to one and four workers
    #[arg(long, value_enum, default_value = "default")]
    pub suite: Suite,
    /// Run only the small set that pull requests run
    #[arg(long)]
    pub quick: bool,
    /// The cases, with paths relative to the repository root [default: specs/bench/cases.toml]
    #[arg(long)]
    pub cases_file: Option<PathBuf>,
    /// Comma-separated thread counts. The gate compares the lowest with the highest
    #[arg(
        long,
        value_delimiter = ',',
        default_value = "1,8",
        default_value_if("suite", "release", "1,4"),
        default_value_if("suite", "interp", "1,4")
    )]
    pub threads: Vec<NonZeroU32>,
    /// Warm runs of each binary at each thread count
    #[arg(long, default_value = "7")]
    pub rounds: NonZeroU32,
    /// Runs of each binary from an empty cache
    #[arg(long, default_value = "3")]
    pub cold_rounds: NonZeroU32,
    /// Compare matched pairs for both cold and warm runs (3 to flag, 5 or 9 to confirm)
    #[arg(long, value_enum, conflicts_with_all = ["rounds", "cold_rounds"])]
    pub confirm_rounds: Option<Confirmation>,
    /// One check's limit in seconds
    #[arg(long, default_value = "120")]
    pub timeout: NonZeroU64,
    /// Wait up to this many seconds for the machine to go idle before the first run
    #[arg(long, default_value_t = 600)]
    pub idle_wait: u64,
    #[command(flatten)]
    pub limits: Option<Limits>,
    /// Where the measurements go [default: target/bench-cli/report.json]
    #[arg(long)]
    pub json_out: Option<PathBuf>,
    /// Enforce the default suite limits. Release and interp always enforce their limits
    #[arg(long)]
    pub gate: bool,
    /// Allow a comparison on a busy host (debugging only)
    #[arg(long)]
    pub allow_busy: bool,
}

/// When host load exceeded the idle threshold
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BusyPhase {
    BeforeRun,
    AfterRun,
}

/// How the benchmark runner should respond to a host load reading
#[derive(Clone, Debug, PartialEq)]
pub enum HostIdleDecision {
    /// Host load is under the threshold
    Idle,
    /// Host is busy, but the run is exploratory or `--allow-busy` was explicitly passed
    BusyAllowed {
        phase: BusyPhase,
        load_one: f64,
        max_load: f64,
    },
    /// Host is busy and `--gate` refuses to produce a timing verdict
    RefuseGate {
        phase: BusyPhase,
        load_one: f64,
        max_load: f64,
    },
}

/// Decides whether `sample` allows starting or gating a benchmark run
pub fn check_host_idle(
    phase: BusyPhase,
    sample: &LoadSample,
    gate: bool,
    allow_busy: bool,
) -> HostIdleDecision {
    if sample.idle {
        HostIdleDecision::Idle
    } else if gate && !allow_busy {
        HostIdleDecision::RefuseGate {
            phase,
            load_one: sample.load.one,
            max_load: sample.max_load,
        }
    } else {
        HostIdleDecision::BusyAllowed {
            phase,
            load_one: sample.load.one,
            max_load: sample.max_load,
        }
    }
}

/// Tracks post-stage host load readings against each stage's `2 + threads` threshold, keeping
/// the reading with the worst margin (`load.one - max_load`) across the run
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RunLoadTracker {
    worst: Option<LoadSample>,
}

impl RunLoadTracker {
    /// Creates an empty load tracker
    pub fn new() -> Self {
        Self { worst: None }
    }

    /// Records a stage reading, keeping whichever has the higher margin `load.one - max_load`
    pub fn observe(&mut self, sample: LoadSample) {
        let replace = match &self.worst {
            None => true,
            Some(cur) => (sample.load.one - sample.max_load) > (cur.load.one - cur.max_load),
        };
        if replace {
            self.worst = Some(sample);
        }
    }

    /// The worst stage reading recorded so far
    pub fn worst(&self) -> Option<&LoadSample> {
        self.worst.as_ref()
    }
}

/// Completes a run after all cases finished, reporting both case failures and busy-host refusals
pub fn finish_after_run(
    failed: usize,
    gate: bool,
    before: &LoadSample,
    after: &LoadSample,
    after_decision: HostIdleDecision,
) -> Result<()> {
    match after_decision {
        HostIdleDecision::Idle => finish(failed, gate),
        HostIdleDecision::BusyAllowed {
            load_one, max_load, ..
        } => {
            println!(
                "warning: host load spiked during the run: 1-minute load {load_one:.2} >= {max_load:.2} (worst post-stage load: {})",
                after.load.three_text()
            );
            finish(failed, gate)
        }
        HostIdleDecision::RefuseGate {
            load_one, max_load, ..
        } => {
            if failed > 0 {
                bail!(
                    "refusing a timing verdict: {failed} case failure(s) occurred and host became busy during the run (1-minute load after: {load_one:.2} >= {max_load:.2}, load before: {}, load after: {})",
                    before.load.three_text(),
                    after.load.three_text()
                );
            }

            bail!(
                "refusing a timing verdict: host became busy during the run (1-minute load after: {load_one:.2} >= {max_load:.2}, load before: {}, load after: {})",
                before.load.three_text(),
                after.load.three_text()
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
enum CacheState {
    Cold,
    Priming,
    Warm,
}

#[derive(Debug, Serialize)]
pub struct ProcessSample {
    pub cache_hit: Option<bool>,
    pub inputs_hit: Option<bool>,
    #[serde(serialize_with = "as_seconds", rename = "search_s")]
    pub search: Duration,
    #[serde(serialize_with = "as_seconds", rename = "compile_s")]
    pub compile: Duration,
    pub engine: CpuEngine,
    pub threads: NonZeroU32,
    pub parallel_batches: Option<u64>,
    #[serde(serialize_with = "as_seconds", rename = "cpu_s")]
    pub cpu: Duration,
    #[serde(serialize_with = "as_seconds", rename = "wall_s")]
    pub wall: Duration,
    pub peak_rss_bytes: u64,
}

fn as_seconds<S: Serializer>(time: &Duration, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_f64(time.as_secs_f64())
}

impl ProcessSample {
    fn new(timed: &TimedRun) -> Self {
        let run = &timed.run;
        Self {
            engine: run.engine,
            threads: run.threads,
            cache_hit: run.cache_hit,
            inputs_hit: run.inputs_hit,
            search: run.search,
            compile: run.compile,
            parallel_batches: run.parallel_batches,
            cpu: timed.cpu,
            wall: run.wall,
            peak_rss_bytes: run.peak_rss.0,
        }
    }
}

impl Pair<ProcessSample> {
    pub fn warm_cpu_failure(&self, round: u32) -> Option<GateFailure> {
        let old = &self.baseline;
        let new = &self.candidate;
        if new.threads.get() != CPU_WORKERS {
            return None;
        }
        let Some(batches) = new.parallel_batches else {
            return Some(GateFailure::MissingParallelBatches { round });
        };
        let lost_parallelism =
            batches == 0 && old.cpu.as_nanos() >= old.wall.as_nanos() * u128::from(MIN_CORES);
        let underused = new.cpu.as_nanos() < new.wall.as_nanos() * u128::from(MIN_CORES)
            && new.cpu.as_nanos() * old.wall.as_nanos() * 100
                < old.cpu.as_nanos() * new.wall.as_nanos() * u128::from(MIN_CORE_PERCENT);
        (new.wall > Duration::from_secs(1) && (lost_parallelism || underused)).then(|| {
            GateFailure::UnderusedCpu {
                round,
                baseline_effective_cores: old.cpu.div_duration_f64(old.wall),
                cpu_s: new.cpu.as_secs_f64(),
                wall_s: new.wall.as_secs_f64(),
                parallel_batches: batches,
            }
        })
    }
}

#[derive(Debug, Serialize)]
struct Sample {
    cache: CacheState,
    round: u32,
    requested_threads: NonZeroU32,
    #[serde(flatten)]
    processes: Pair<ProcessSample>,
}

/// A resolved comparison, ready to run
struct CliBench {
    library: Option<PathBuf>,
    baseline: PinnedRelease,
    candidate: PathBuf,
    /// Each count once, lowest first
    threads: BTreeSet<NonZeroU32>,
    rounds: NonZeroU32,
    cold_rounds: NonZeroU32,
    limit: Duration,
    /// Holds the caches and spill files, on the checkout's disk
    work: PathBuf,
}

/// Compares the candidate with the baseline on each case using [`IdleGate::LOAD_UNDER_2`]
pub fn run(root: &RepoRoot, args: CliBenchArgs) -> Result<()> {
    run_with_idle_gate(root, args, IdleGate::LOAD_UNDER_2)
}

/// Compares the candidate with the baseline on each case against `pre_gate`
pub fn run_with_idle_gate(root: &RepoRoot, args: CliBenchArgs, pre_gate: IdleGate) -> Result<()> {
    let suite = args.suite;
    let confirm = args.confirm_rounds;
    ensure!(
        confirm.is_none() || args.limits.is_none(),
        "--confirm-rounds has fixed limits"
    );
    let policy = match suite {
        Suite::Default => Policy::Default(args.limits.unwrap_or(Limits::DEFAULT)),
        Suite::Release | Suite::Interp => {
            ensure!(
                !args.quick,
                "--quick cannot select the release suite or interpreter suite"
            );
            ensure!(
                args.limits.is_none(),
                "this suite has fixed limits and does not accept --max-*-ratio options"
            );
            Policy::Release
        }
    };
    let gate = args.gate || suite != Suite::Default;
    let file = args.cases_file.unwrap_or_else(|| root.join(CASES));
    let cases = CaseSet::load_suite(root.path(), &file, suite)?.select(&args.cases, args.quick)?;
    let out = root.join("target/bench-cli");
    fs::create_dir_all(&out)?;
    let json_out = match args.json_out {
        Some(path) => util::absolute(&path)?,
        None => out.join("report.json"),
    };
    let scratch = tempfile::tempdir_in(&out)?;
    let bench = CliBench {
        library: (suite != Suite::Default).then(|| root.join("crates/modules")),
        baseline: args.baseline.pin()?,
        candidate: candidate_bin(root.path(), args.candidate)?,
        threads: args.threads.into_iter().collect(),
        rounds: confirm.map_or(args.rounds, Confirmation::rounds),
        cold_rounds: confirm.map_or(args.cold_rounds, Confirmation::rounds),
        limit: Duration::from_secs(args.timeout.get()),
        work: scratch.path().to_path_buf(),
    };

    let candidate_sha256 = Digest::of_file(&bench.candidate)?;
    let poll = Duration::from_secs(10);
    let attempts = u32::try_from(args.idle_wait.div_ceil(poll.as_secs()))?;
    let before = pre_gate.wait_until_idle(attempts, poll)?;
    let write_report = |after: Option<&LoadSample>,
                        busy_host_refused: bool,
                        failed: usize,
                        rows: &[serde_json::Value]|
     -> Result<()> {
        let host_idle = before.idle && after.is_none_or(|a| a.idle);
        let report = json!({
            "schema_version": 1,
            "date": host::chicago_date("%F %I:%M %p CT")?,
            "host": host::hostname()?,
            "baseline": {"tag": bench.baseline.tag.to_string(), "sha256": bench.baseline.sha256},
            "candidate": {"path": bench.candidate, "sha256": candidate_sha256},
            "idle": host_idle,
            "idle_before": before.idle,
            "idle_after": after.map(|a| a.idle),
            "load": before.load.three_text(),
            "load_before": before.load.three_text(),
            "load_after": after.map(|a| a.load.three_text()),
            "max_load_before": before.max_load,
            "max_load_after": after.map(|a| a.max_load),
            "busy_host_refused": busy_host_refused,
            "threads": bench.threads,
            "rounds": bench.rounds,
            "cold_rounds": bench.cold_rounds,
            "suite": suite,
            "confirm_rounds": confirm.map(Confirmation::rounds),
            "limits": policy.report(confirm, &bench.threads),
            "gate_passed": failed == 0 && !busy_host_refused,
            "cases": rows,
        });
        write_json(&json_out, &report)?;
        println!("measurements: {}", json_out.display());
        Ok(())
    };

    match check_host_idle(BusyPhase::BeforeRun, &before, gate, args.allow_busy) {
        HostIdleDecision::Idle => {
            println!(
                "{} against {}, load {}",
                bench.candidate.display(),
                bench.baseline.tag,
                before.load.three_text()
            );
        }
        HostIdleDecision::BusyAllowed {
            load_one, max_load, ..
        } => {
            let reason = if gate {
                "busy host overridden by --allow-busy: do not trust timing verdicts"
            } else {
                "busy machine: do not trust small differences"
            };
            println!(
                "{} against {}, load {} (warning: 1-minute load {load_one:.2} >= {max_load:.2}; {reason})",
                bench.candidate.display(),
                bench.baseline.tag,
                before.load.three_text()
            );
        }
        HostIdleDecision::RefuseGate {
            load_one, max_load, ..
        } => {
            write_report(None, true, 0, &[])?;
            bail!(
                "refusing a comparison on a busy host before starting: 1-minute load {load_one:.2} >= {max_load:.2} (load {}; waited up to {} s); re-run on an idle host or pass --allow-busy for debugging",
                before.load.three_text(),
                args.idle_wait
            );
        }
    }

    let mut rows = Vec::new();
    let mut failed = 0;
    let mut run_load = RunLoadTracker::new();
    for case in &cases {
        let mut samples = Vec::new();
        let outcome = bench
            .compare(case, pre_gate, &mut run_load, &mut samples)
            .wrap_err_with(|| format!("case {}", case.name))?;
        let mut failures = match (confirm, &outcome) {
            (Some(c), Comparison::Measured(ratios)) => {
                let mut failures = c.judge(ratios, &samples)?;
                if suite == Suite::Default {
                    failures.extend(search_scaling(&ratios.warm));
                }
                failures
            }
            _ => judge_comparison(case, &outcome, policy),
        };
        if suite != Suite::Default && matches!(outcome, Comparison::Measured(_)) {
            failures.extend(
                samples
                    .iter()
                    .filter(|s| matches!(s.cache, CacheState::Warm))
                    .filter_map(|s| s.processes.warm_cpu_failure(s.round)),
            );
        }
        print_case(case, &outcome, &samples, &failures);
        failed += failures.len();
        rows.push(json!({"case": case.name.as_str(), "outcome": outcome, "samples": samples, "failures": failures}));
    }

    let after = run_load
        .worst()
        .cloned()
        .ok_or_else(|| eyre!("no post-stage load samples were recorded"))?;
    let after_decision = check_host_idle(BusyPhase::AfterRun, &after, gate, args.allow_busy);
    let busy_host_refused = matches!(after_decision, HostIdleDecision::RefuseGate { .. });
    write_report(Some(&after), busy_host_refused, failed, &rows)?;
    finish_after_run(failed, gate, &before, &after, after_decision)
}

fn write_json(path: &Path, value: &serde_json::Value) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }

    fs::write(path, serde_json::to_string_pretty(value)? + "\n")
        .wrap_err_with(|| format!("could not write {}", path.display()))
}

fn finish(failed: usize, gate: bool) -> Result<()> {
    match (failed, gate) {
        (0, _) => println!("gate: passed"),
        (n, false) => println!("gate: would fail with {n} failure(s) (report only)"),
        (n, true) => bail!("the gate failed with {n} failure(s)"),
    }

    Ok(())
}

impl CliBench {
    fn compare(
        &self,
        case: &Case,
        pre_gate: IdleGate,
        run_load: &mut RunLoadTracker,
        samples: &mut Vec<Sample>,
    ) -> Result<Comparison> {
        let dir = self.work.join(case.name.as_str());
        fs::create_dir_all(&dir)?;
        let most = *self
            .threads
            .last()
            .ok_or_else(|| eyre!("no thread counts"))?;
        let mut cold = Vec::new();
        let mut caches = Pair {
            baseline: PathBuf::new(),
            candidate: PathBuf::new(),
        };
        for round in 0..self.cold_rounds.get() {
            caches = Pair {
                baseline: dir.join(format!("baseline-{round}")),
                candidate: dir.join(format!("candidate-{round}")),
            };
            match self.round(case, round, most, &caches, CacheState::Cold, samples)? {
                ControlFlow::Break(outcome) => {
                    run_load.observe(pre_gate.allowing_threads(most).sample()?);
                    return Ok(outcome);
                }
                ControlFlow::Continue(runs) => {
                    for run in [&runs.baseline, &runs.candidate] {
                        ensure!(
                            run.cache_hit != Some(true),
                            "a cold run found its model in the cache"
                        );
                    }

                    cold.push(runs);
                }
            }
        }
        run_load.observe(pre_gate.allowing_threads(most).sample()?);

        let mut warm = Vec::new();
        for &threads in &self.threads {
            // v0.4.0 caches generation inputs by worker count even on a native code hit
            if case.backend != Backend::Interp
                && threads != most
                && let ControlFlow::Break(outcome) =
                    self.round(case, 0, threads, &caches, CacheState::Priming, samples)?
            {
                run_load.observe(pre_gate.allowing_threads(threads).sample()?);
                return Ok(outcome);
            }
            let mut runs = Vec::new();
            for round in 0..self.rounds.get() {
                match self.round(case, round, threads, &caches, CacheState::Warm, samples)? {
                    ControlFlow::Break(outcome) => {
                        run_load.observe(pre_gate.allowing_threads(threads).sample()?);
                        return Ok(outcome);
                    }
                    ControlFlow::Continue(pair) => {
                        for (side, run) in [
                            (Side::Baseline, &pair.baseline),
                            (Side::Candidate, &pair.candidate),
                        ] {
                            if run.warm_cache_missed(side) {
                                run_load.observe(pre_gate.allowing_threads(threads).sample()?);
                                return Ok(Comparison::WarmCacheMiss {
                                    round: round + 1,
                                    threads,
                                    side,
                                });
                            }
                        }
                        runs.push(pair);
                    }
                }
            }

            run_load.observe(pre_gate.allowing_threads(threads).sample()?);
            warm.push(RunGroup::from_runs(threads, &runs)?);
        }

        // a case's caches are done with, and a full set of them adds up
        fs::remove_dir_all(&dir)?;
        Ok(Comparison::Measured(Ratios {
            cold: Box::new(RunGroup::from_runs(most, &cold)?),
            compile: spreads(&cold, |r| r.compile)?,
            warm,
        }))
    }

    /// Runs both binaries once
    fn round(
        &self,
        case: &Case,
        round: u32,
        threads: NonZeroU32,
        caches: &Pair<PathBuf>,
        cache: CacheState,
        samples: &mut Vec<Sample>,
    ) -> Result<ControlFlow<Comparison, Pair<CliRun>>> {
        let observed = Pair::alternate(round, |side| {
            let (bin, cache) = match side {
                Side::Baseline => (&self.baseline.bin, &caches.baseline),
                Side::Candidate => (&self.candidate, &caches.candidate),
            };
            self.check(case, bin, cache, threads)
        })?;
        if let Ok(TimedRun { run, .. }) = &observed.baseline {
            ensure!(
                run.version == self.baseline.tag.version(),
                "the baseline reports version {}, not {}",
                run.version,
                self.baseline.tag
            );
        }

        if let (Ok(baseline), Ok(candidate)) = (&observed.baseline, &observed.candidate) {
            samples.push(Sample {
                cache,
                round: round + 1,
                requested_threads: threads,
                processes: Pair {
                    baseline: ProcessSample::new(baseline),
                    candidate: ProcessSample::new(candidate),
                },
            });
        }
        settle_runs(
            &case.expect,
            case.backend,
            observed.map(|result| result.map(|timed| timed.run)),
        )
    }

    fn check(
        &self,
        case: &Case,
        bin: &Path,
        cache: &Path,
        threads: NonZeroU32,
    ) -> Result<Result<TimedRun, Observed>> {
        let check = Check {
            bin,
            spec: &case.spec,
            cfg: &case.cfg,
            threads,
            limit: self.limit,
        };
        let mut cmd = check.command(case.backend);
        cmd.arg("--cache-dir").arg(cache);
        if let Some(library) = &self.library {
            cmd.arg("--lib").arg(library);
        }
        // removed with its files once the check is done
        let spill = tempfile::tempdir_in(&self.work)?;
        match case.storage {
            CaseStorage::Auto => {}
            CaseStorage::Compact { buckets } => {
                cmd.arg("--compact").arg(buckets.to_string());
            }
            CaseStorage::Spill { buckets, ram_bytes } => {
                cmd.arg("--compact")
                    .arg(buckets.to_string())
                    .arg("--spill")
                    .arg(spill.path())
                    .arg("--spill-ram")
                    .arg(ram_bytes.to_string());
            }
        }

        if let Some(w) = case.walks {
            cmd.args(["--simulate", "--num-traces", &w.traces.to_string()])
                .args(["--depth", &w.depth.to_string()])
                .args(["--seed", &w.seed.to_string()]);
        }

        Ok(check.execute(&mut cmd))
    }
}

impl RunGroup {
    fn from_runs(threads: NonZeroU32, runs: &[Pair<CliRun>]) -> Result<Self> {
        Ok(Self {
            threads,
            search: spreads(runs, |r| r.search)?,
            wall: spreads(runs, |r| r.wall)?,
            peak_rss: spreads(runs, |r| r.peak_rss)?,
        })
    }
}

fn spreads<T: Quantity>(
    runs: &[Pair<CliRun>],
    pick: impl Fn(&CliRun) -> T,
) -> Result<Pair<Spread<T>>> {
    let of = |side: fn(&Pair<CliRun>) -> &CliRun| {
        Spread::of(runs.iter().map(|r| pick(side(r))).collect())
            .ok_or_else(|| eyre!("no runs to sum up"))
    };
    Ok(Pair {
        baseline: of(|r| &r.baseline)?,
        candidate: of(|r| &r.candidate)?,
    })
}

fn print_case(case: &Case, outcome: &Comparison, samples: &[Sample], failures: &[GateFailure]) {
    println!("\n{}", case.name);
    if let Comparison::Measured(r) = outcome {
        let time = |label: &str, p: &Pair<Spread<Duration>>| {
            let show = |s: &Spread<Duration>| {
                format!(
                    "{:.4} s ({:.4}-{:.4})",
                    s.median.as_secs_f64(),
                    s.min.as_secs_f64(),
                    s.max.as_secs_f64()
                )
            };
            println!(
                "  {label:<18} {} -> {}  {:.2}x",
                show(&p.baseline),
                show(&p.candidate),
                p.ratio()
            );
        };
        for runs in &r.warm {
            let n = runs.threads;
            time(&format!("search, {n} thr"), &runs.search);
            time(&format!("process, {n} thr"), &runs.wall);
            let mib = runs.peak_rss.map(|s| s.median.value() / f64::from(1 << 20));
            println!(
                "  {:<18} {:.1} MiB -> {:.1} MiB  {:.2}x",
                format!("peak, {n} thr"),
                mib.baseline,
                mib.candidate,
                runs.peak_rss.ratio()
            );
        }

        time("cold compile", &r.compile);
        if case.jit_exception.is_some()
            && samples
                .iter()
                .all(|s| s.processes.candidate.engine == CpuEngine::Jit)
        {
            println!("  runs on the JIT again: remove its exception");
        }
    }

    if let (Comparison::EngineLost { now, .. }, Some(why), []) =
        (outcome, &case.jit_exception, failures)
    {
        println!("  allowed off the JIT ({why}): {now}");
    }

    for failure in failures {
        println!("  FAIL {failure}");
    }
}

// ---------------------------------------------------------------------------------------------
// `cargo xtask bench jit-coverage`

/// `cargo xtask bench jit-coverage`
#[derive(Debug, Args)]
pub struct JitCoverageArgs {
    #[command(flatten)]
    pub baseline: BaselineArgs,
    /// The `warpspec` binary to test [default: this checkout's target/release/warpspec]
    #[arg(long)]
    pub candidate: Option<PathBuf>,
    /// The models to run [default: specs/regress/manifest.json]
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Check every corpus manifest entry under corpus/examples, with JIT exceptions disabled
    #[arg(long, conflicts_with = "manifest")]
    pub corpus: bool,
    /// Run only the models whose cfg path contains this text
    #[arg(long)]
    pub filter: Option<String>,
    /// Where the allowed exceptions are (ignored for --corpus) [default: specs/bench/cases.toml]
    #[arg(long)]
    pub cases_file: Option<PathBuf>,
    /// Models checked at once, each with one thread
    #[arg(long, default_value = "4")]
    pub jobs: NonZeroU32,
    /// One check's limit in seconds
    #[arg(long, default_value = "60")]
    pub timeout: NonZeroU64,
    /// Maximum candidate/baseline ratio for one-thread JIT run time
    #[arg(long, value_parser = ratio)]
    pub max_slowdown: Option<f64>,
    /// Ignore timing changes below this baseline run time in seconds
    #[arg(long, default_value = "0.5", value_parser = baseline_duration)]
    pub min_baseline_s: Duration,
    /// Fail on unexcused JIT losses, changed or lost answers, faults, unknown results,
    /// timeouts or a slowdown above --max-slowdown. With --corpus, accept a candidate
    /// answer after a baseline timeout
    #[arg(long)]
    pub gate: bool,
    /// Also fail the gate when a previously stopped model is newly answered (requires TLC check)
    #[arg(long)]
    pub fail_on_newly_answered: bool,
}

fn baseline_duration(text: &str) -> Result<Duration, String> {
    text.parse()
        .ok()
        .and_then(|s| Duration::try_from_secs_f64(s).ok())
        .ok_or_else(|| format!("{text:?} is not a nonnegative duration in seconds"))
}

struct CoverageInputs {
    models: Vec<util::ManifestModel>,
    exceptions: BTreeMap<RegressionConfig, String>,
}

fn corpus_models(root: &Path) -> Result<Vec<util::ManifestModel>> {
    let examples = root.join("corpus/examples");
    let mut models = BTreeMap::new();
    let mut dirs = vec![examples.join("specifications")];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))? {
            let entry = entry?;
            if entry.file_type()?.is_dir() {
                dirs.push(entry.path());
                continue;
            }
            if entry.file_name() != "manifest.json" {
                continue;
            }
            for model in util::load_manifest(&examples, &entry.path())? {
                if let Some(previous) = models.insert(model.cfg_path.clone(), model) {
                    bail!("duplicate corpus model {}", previous.cfg_path);
                }
            }
        }
    }
    Ok(models.into_values().collect())
}

impl CoverageInputs {
    fn load(root: &Path, args: &JitCoverageArgs) -> Result<Self> {
        let mut inputs = if args.corpus {
            Self {
                models: corpus_models(root)?,
                exceptions: BTreeMap::new(),
            }
        } else {
            let manifest = args
                .manifest
                .clone()
                .unwrap_or_else(|| util::regress_manifest(root));
            let cases = args.cases_file.clone().unwrap_or_else(|| root.join(CASES));
            Self {
                models: util::load_manifest(root, &manifest)?,
                exceptions: CaseSet::load(root, &cases)?.jit_exceptions,
            }
        };
        if let Some(text) = &args.filter {
            inputs.models.retain(|m| m.cfg_path.contains(text));
        }
        ensure!(!inputs.models.is_empty(), "no models to check");
        for model in &inputs.models {
            if inputs.exceptions.contains_key(model.cfg_path.as_str()) {
                require_fixture(root, &model.spec)?;
            }
            for path in [&model.spec, &model.cfg] {
                ensure!(path.is_file(), "missing model input {}", path.display());
            }
        }
        Ok(inputs)
    }
}

/// One-thread search times for identical answers from two JIT runs
struct JitTiming<'a> {
    cfg: &'a str,
    baseline: Duration,
    candidate: Duration,
}

impl JitTiming<'_> {
    fn slowdown(&self) -> f64 {
        if self.baseline == self.candidate {
            return 1.0;
        }
        self.candidate.div_duration_f64(self.baseline)
    }
}

fn timing_failures(
    mut timings: Vec<JitTiming<'_>>,
    minimum: Duration,
    maximum: Option<f64>,
) -> usize {
    let threshold = maximum.unwrap_or(1.0);
    timings.retain(|t| t.baseline >= minimum && t.slowdown() > threshold);
    timings.sort_by(|a, b| b.slowdown().total_cmp(&a.slowdown()));
    println!(
        "One-thread JIT run time (baseline >= {} s, slowdown > {threshold}x):",
        minimum.as_secs_f64()
    );
    println!("baseline_s candidate_s slowdown  model");
    for t in &timings {
        println!(
            "{:10.6} {:11.6} {:7.2}x  {}",
            t.baseline.as_secs_f64(),
            t.candidate.as_secs_f64(),
            t.slowdown(),
            t.cfg
        );
    }
    if maximum.is_some() { timings.len() } else { 0 }
}

/// What became of one model's engine and answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// Both binaries ran on the JIT and gave the same answer summary
    Kept,
    /// Only the candidate runs it on the JIT (and matched the baseline's answer when it had one)
    Gained,
    /// The baseline stopped without a verdict and the candidate now produces an answer
    NewlyAnswered {
        was: Stop,
        engine: EngineOutcome,
        answer: Box<Answer>,
    },
    /// Both answered off the JIT and agreed
    OffJit,
    /// Neither binary gave an answer
    BothStopped,
    /// Both binaries answered, but their verdict, exit code, violation, counts or traces differ
    AnswerMismatch {
        baseline_engine: EngineOutcome,
        baseline: Box<Answer>,
        candidate_engine: EngineOutcome,
        candidate: Box<Answer>,
    },
    /// The baseline answered off-JIT and the candidate stopped, timed out or faulted
    AnswerLost {
        baseline_engine: EngineOutcome,
        baseline: Box<Answer>,
        now: EngineOutcome,
    },
    /// The baseline stopped cleanly, but the candidate timed out or faulted
    Faulted { was: Stop, now: EngineOutcome },
    /// The baseline ran on the JIT and the candidate no longer does
    Lost(EngineOutcome),
    /// It left the JIT for a written reason (and any answer still agreed)
    Excused(String),
    /// Neither check finished before its time limit
    MutualTimeout,
    /// Only the candidate finished with an answer, so neither parity nor a JIT gain is known
    AnsweredAfterTimeout,
    /// The baseline faulted, or it timed out and the candidate stopped or faulted
    Unknown(EngineOutcome),
}

impl Coverage {
    fn is_failure(&self, args: &JitCoverageArgs) -> bool {
        match self {
            Self::Kept | Self::Gained | Self::OffJit | Self::BothStopped | Self::Excused(_) => {
                false
            }
            Self::AnsweredAfterTimeout => !args.corpus,
            Self::MutualTimeout => true,
            Self::NewlyAnswered { .. } => args.fail_on_newly_answered,
            Self::AnswerMismatch { .. }
            | Self::AnswerLost { .. }
            | Self::Faulted { .. }
            | Self::Lost(_)
            | Self::Unknown(_) => true,
        }
    }
}

/// Compares which engine answered and whether both answers agree
pub fn coverage(round: &Pair<Observed>, exception: Option<&str>) -> Coverage {
    if let (Some(base_ans), Some(cand_ans)) = (round.baseline.answer(), round.candidate.answer()) {
        let base_summary = base_ans.summary();
        let cand_summary = cand_ans.summary();
        if base_summary != cand_summary {
            return Coverage::AnswerMismatch {
                baseline_engine: round.baseline.engine(),
                baseline: Box::new(base_summary),
                candidate_engine: round.candidate.engine(),
                candidate: Box::new(cand_summary),
            };
        }
    }

    match (&round.baseline, &round.candidate) {
        (Observed::Jit(_), Observed::Jit(_)) => Coverage::Kept,
        (Observed::Jit(_), other) => {
            let now = other.engine();
            match exception {
                Some(why) if excused(exception, &now) => Coverage::Excused(why.to_owned()),
                _ => Coverage::Lost(now),
            }
        }
        (Observed::Stopped(stop), cand) => match cand {
            Observed::Jit(run) => Coverage::NewlyAnswered {
                was: stop.clone(),
                engine: EngineOutcome::Ran(CpuEngine::Jit),
                answer: Box::new(run.answer.summary()),
            },
            Observed::OtherEngine { engine, answer } => Coverage::NewlyAnswered {
                was: stop.clone(),
                engine: EngineOutcome::Ran(*engine),
                answer: Box::new(answer.summary()),
            },
            Observed::Settled(answer) => Coverage::NewlyAnswered {
                was: stop.clone(),
                engine: EngineOutcome::Settled,
                answer: Box::new(answer.summary()),
            },
            Observed::Stopped(_) => Coverage::BothStopped,
            Observed::TimedOut | Observed::Faulted(_) => Coverage::Faulted {
                was: stop.clone(),
                now: cand.engine(),
            },
        },
        (Observed::OtherEngine { .. } | Observed::Settled(_), Observed::Jit(_)) => Coverage::Gained,
        (Observed::TimedOut, Observed::TimedOut) => Coverage::MutualTimeout,
        (
            Observed::TimedOut,
            Observed::Jit(_) | Observed::OtherEngine { .. } | Observed::Settled(_),
        ) => Coverage::AnsweredAfterTimeout,
        (Observed::TimedOut, Observed::Stopped(_) | Observed::Faulted(_)) => {
            Coverage::Unknown(EngineOutcome::TimedOut)
        }
        (Observed::Faulted(why), _) => Coverage::Unknown(EngineOutcome::Faulted(why.clone())),
        (
            Observed::OtherEngine { .. } | Observed::Settled(_),
            Observed::OtherEngine { .. } | Observed::Settled(_),
        ) => Coverage::OffJit,
        (
            base @ (Observed::OtherEngine { .. } | Observed::Settled(_)),
            cand @ (Observed::Stopped(_) | Observed::TimedOut | Observed::Faulted(_)),
        ) => {
            let answer = base
                .answer()
                .expect("OtherEngine and Settled always carry an answer");
            Coverage::AnswerLost {
                baseline_engine: base.engine(),
                baseline: Box::new(answer.summary()),
                now: cand.engine(),
            }
        }
    }
}

/// Runs a manifest with both binaries and lists engine losses, answer mismatches and newly
/// answered models
pub fn jit_coverage(root: &RepoRoot, args: JitCoverageArgs) -> Result<()> {
    let root = root.path();
    let CoverageInputs { models, exceptions } = CoverageInputs::load(root, &args)?;
    let baseline = args.baseline.clone().pin()?;
    let candidate = candidate_bin(root, args.candidate.clone())?;
    let next = AtomicUsize::new(0);
    let found = Mutex::new(Vec::with_capacity(models.len()));
    let limit = Duration::from_secs(args.timeout.get());
    let check = |model: &util::ManifestModel, bin: &Path| {
        // model effects such as SVG frames must not reach the checkout or the other run
        let work = match tempfile::tempdir() {
            Ok(dir) => dir,
            Err(e) => return Observed::Faulted(format!("cannot create check directory: {e}")),
        };
        let check = Check {
            bin,
            spec: &model.spec,
            cfg: &model.cfg,
            threads: NonZeroU32::MIN,
            limit,
        };
        let mut cmd = check.command(Backend::Jit);
        cmd.current_dir(work.path())
            .arg("--no-cache")
            .arg("--lib")
            .arg(root.join("crates/modules"));
        check.observe(&mut cmd)
    };
    thread::scope(|s| {
        for _ in 0..args.jobs.get() {
            s.spawn(|| {
                while let Some(model) = models.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let round = Pair {
                        baseline: check(model, &baseline.bin),
                        candidate: check(model, &candidate),
                    };
                    found
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .push((model.cfg_path.as_str(), round));
                }
            });
        }
    });

    let mut found = found
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    found.sort_by_key(|(cfg, ..)| *cfg);
    let (
        mut gained,
        mut newly_answered,
        mut off_jit,
        mut both_stopped,
        mut excused,
        mut mismatched,
        mut answer_lost,
        mut faulted,
        mut lost,
        mut unknown,
        mut mutual_timeouts,
        mut answered_after_timeout,
    ) = (
        0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
        0usize,
    );
    let mut failed = 0;
    let mut timings = Vec::new();
    for (cfg, round) in &found {
        let exception = exceptions.get(*cfg).map(String::as_str);
        println!(
            "ENGINES {cfg}: baseline {}; candidate {}",
            round.baseline.engine(),
            round.candidate.engine()
        );
        let outcome = coverage(round, exception);
        failed += usize::from(outcome.is_failure(&args));
        match outcome {
            Coverage::Kept => {
                let (Observed::Jit(base), Observed::Jit(candidate)) =
                    (&round.baseline, &round.candidate)
                else {
                    unreachable!("only two JIT answers can keep the JIT");
                };
                timings.push(JitTiming {
                    cfg,
                    baseline: base.search,
                    candidate: candidate.search,
                });
            }
            Coverage::Gained => gained += 1,
            Coverage::NewlyAnswered {
                was,
                engine,
                answer,
            } => {
                newly_answered += 1;
                println!("NEWLY_ANSWERED {cfg}: {engine} answered {answer} (was stopped: {was})");
            }
            Coverage::OffJit => off_jit += 1,
            Coverage::BothStopped => {
                both_stopped += 1;
                println!("UNRESOLVED {cfg}: both stopped");
            }
            Coverage::Excused(why) => {
                excused += 1;
                println!("ALLOWED {cfg} ({why}): {}", round.candidate.engine());
            }
            Coverage::AnswerMismatch {
                baseline_engine,
                baseline,
                candidate_engine,
                candidate,
            } => {
                mismatched += 1;
                println!(
                    "DIFF {cfg}: baseline ({baseline_engine}) gave {baseline}; candidate ({candidate_engine}) gave {candidate}"
                );
            }
            Coverage::AnswerLost {
                baseline_engine,
                baseline,
                now,
            } => {
                answer_lost += 1;
                println!(
                    "ANSWER_LOST {cfg}: baseline ({baseline_engine}) answered {baseline}; candidate gave {now}"
                );
            }
            Coverage::Faulted { was, now } => {
                faulted += 1;
                println!("FAULTED {cfg}: candidate gave {now} (baseline stopped: {was})");
            }
            Coverage::Lost(now) => {
                lost += 1;
                println!("LOST {cfg}: {now}");
            }
            Coverage::MutualTimeout => {
                mutual_timeouts += 1;
                println!("MUTUAL_TIMEOUT {cfg}: both checks timed out");
            }
            Coverage::AnsweredAfterTimeout => {
                answered_after_timeout += 1;
                println!(
                    "BASELINE_TIMEOUT {cfg}: candidate gave {}",
                    round.candidate.engine()
                );
            }
            Coverage::Unknown(was) => {
                unknown += 1;
                println!(
                    "UNKNOWN {cfg}: baseline gave {was}; candidate gave {}",
                    round.candidate.engine()
                );
            }
        }
    }

    let totals = |side: fn(&Pair<Observed>) -> &Observed| -> EngineTotals {
        found
            .iter()
            .map(|(_, round)| side(round).engine())
            .collect()
    };
    println!("ENGINE_TOTALS baseline: {}", totals(|r| &r.baseline));
    println!("ENGINE_TOTALS candidate: {}", totals(|r| &r.candidate));
    let kept = timings.len();
    failed += timing_failures(timings, args.min_baseline_s, args.max_slowdown);
    println!(
        "{} models: {kept} kept the JIT, {gained} gained it, {newly_answered} newly answered, {off_jit} agreed off JIT, {both_stopped} both stopped, {excused} allowed off it, {mismatched} mismatched, {answer_lost} answer lost, {faulted} faulted, {lost} lost, {unknown} unknown, {mutual_timeouts} mutual timeouts, {answered_after_timeout} answered after baseline timeout",
        found.len()
    );
    finish(failed, args.gate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[derive(Parser)]
    struct TestCommand {
        #[command(flatten)]
        args: JitCoverageArgs,
    }

    #[derive(Parser)]
    struct BenchCommand {
        #[command(flatten)]
        args: CliBenchArgs,
    }

    #[test]
    fn release_is_opt_in_and_keeps_the_pr_cases() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let file = root.join(CASES);
        let standard = CaseSet::load(root, &file).unwrap();
        assert_eq!(standard.cases.len(), 13);
        let quick = standard.select(&[], true).unwrap();
        assert_eq!(
            quick.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(),
            [
                "grid",
                "view",
                "symmetry",
                "liveness",
                "deep-failure",
                "tiny-levels"
            ]
        );
        let raw: RawCaseSet = toml::from_str(&fs::read_to_string(&file).unwrap()).unwrap();
        let names: BTreeSet<_> = raw.cases.iter().map(|c| (c.suite, &c.name)).collect();
        assert_eq!(names.len(), raw.cases.len());
        let release: Vec<_> = raw
            .cases
            .iter()
            .filter(|c| c.suite == Suite::Release)
            .map(|c| c.name.as_str())
            .collect();
        assert_eq!(
            release,
            [
                "ReadersWriters",
                "MCPaxosSmall",
                "PConProof",
                "MCDisruptor_SPMC",
                "MCbtree",
                "EWD840",
                "MCKVSSafetyMedium",
                "ElevatorSafetySmall",
                "MCKVsnap"
            ]
        );
        let loaded = CaseSet::load_suite(root, &file, Suite::Release);
        if root.join("corpus/examples/specifications").is_dir() {
            let cases = loaded.unwrap().cases;
            assert_eq!(cases.len(), 9);
            assert!(cases.iter().all(|c| c.spec.is_file() && c.cfg.is_file()));
            assert_eq!(cases.last().unwrap().backend, Backend::Auto);
        } else {
            assert!(format!("{:#}", loaded.unwrap_err()).contains("which is missing"));
        }

        let parse = |args: &[&str]| {
            BenchCommand::parse_from(
                ["bench", "--baseline", "old"]
                    .into_iter()
                    .chain(args.iter().copied()),
            )
            .args
        };
        let ordinary = parse(&["--quick"]);
        assert_eq!(ordinary.suite, Suite::Default);
        assert_eq!(
            ordinary.threads.iter().map(|n| n.get()).collect::<Vec<_>>(),
            [1, 8]
        );
        let release = parse(&["--suite", "release"]);
        assert_eq!(release.suite, Suite::Release);
        assert_eq!(
            release.threads.iter().map(|n| n.get()).collect::<Vec<_>>(),
            [1, 4]
        );
    }

    #[test]
    fn legacy_native_hit_can_still_regenerate_inputs() {
        let mut fixture: serde_json::Value =
            serde_json::from_str(include_str!("../../tests/fixtures/bench/v0.4.0-pass.json"))
                .unwrap();
        fixture["cache"] = json!({"hit":true,"inputs_hit":false});
        let CheckReport::Ran(mut run) = CheckReport::parse(&Exited {
            code: 0,
            stdout: fixture.to_string(),
            wall: Duration::from_secs(1),
            peak_rss: Bytes(1024),
        })
        .unwrap() else {
            panic!("expected an engine")
        };
        assert!(run.warm_cache_missed(Side::Baseline));
        run.inputs_hit = None;
        assert!(!run.warm_cache_missed(Side::Baseline));
        run.inputs_hit = Some(false);
        run.version = "0.5.0".into();
        assert!(!run.warm_cache_missed(Side::Candidate));
    }

    #[test]
    fn child_usage_and_reported_batches_reach_the_same_sample() {
        let mut fixture: serde_json::Value =
            serde_json::from_str(include_str!("../../tests/fixtures/bench/master-pass.json"))
                .unwrap();
        fixture["threads"] = json!(4);
        fixture["parallel_batches"] = json!(17);
        let check = Check {
            bin: Path::new("printf"),
            spec: Path::new("GridView.tla"),
            cfg: Path::new("GridView.cfg"),
            threads: NonZeroU32::new(4).unwrap(),
            limit: Duration::from_secs(10),
        };
        let mut cmd = Command::new(check.bin);
        cmd.arg("%s").arg(fixture.to_string());
        let timed = check.execute(&mut cmd).unwrap();
        let sample = ProcessSample::new(&timed);
        assert_eq!(sample.parallel_batches, Some(17));
        assert_eq!(sample.threads.get(), 4);
        assert!(sample.cpu > Duration::ZERO && sample.wall > Duration::ZERO);
        assert!(sample.peak_rss_bytes > 0);
        let report = json!(sample);
        assert_eq!(report["cpu_s"], timed.cpu.as_secs_f64());
        assert_eq!(report["peak_rss_bytes"], timed.run.peak_rss.0);
    }

    #[test]
    fn interpreter_cases_force_both_binaries_and_use_the_release_worker_counts() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let raw: RawCaseSet =
            toml::from_str(&fs::read_to_string(root.join(CASES)).unwrap()).unwrap();
        let cases = raw
            .cases
            .into_iter()
            .filter(|c| c.suite == Suite::Interp)
            .map(|c| (c.name, c.backend))
            .collect::<Vec<_>>();
        assert_eq!(
            cases,
            [
                ("MCInnerSerial".into(), Backend::Interp),
                ("SchedulingAllocator".into(), Backend::Interp),
                ("MCKVsnap".into(), Backend::Interp)
            ]
        );
        for n in ["3", "5", "9"] {
            let args = BenchCommand::parse_from([
                "bench",
                "--baseline",
                "old",
                "--suite",
                "interp",
                "--confirm-rounds",
                n,
            ])
            .args;
            assert_eq!(
                args.threads.iter().map(|n| n.get()).collect::<Vec<_>>(),
                [1, 4]
            );
            assert_eq!(args.confirm_rounds.unwrap().rounds().to_string(), n);
        }
        assert!(
            BenchCommand::try_parse_from(["bench", "--baseline", "old", "--confirm-rounds", "7"])
                .is_err()
        );
    }

    #[test]
    fn release_limits_use_strict_ratios_and_inclusive_deltas() {
        fn spread<T: Quantity>(value: T) -> Spread<T> {
            Spread::of(vec![value]).unwrap()
        }
        let check = |old_ms, new_ms, old_mb: u64, new_mb: u64| {
            let wall = Pair {
                baseline: spread(Duration::from_millis(old_ms)),
                candidate: spread(Duration::from_millis(new_ms)),
            };
            let runs = RunGroup {
                threads: NonZeroU32::MIN,
                wall,
                search: wall,
                peak_rss: Pair {
                    baseline: spread(Bytes(old_mb * 1_000_000_u64)),
                    candidate: spread(Bytes(new_mb * 1_000_000_u64)),
                },
            };
            let warm = release_failures(&runs, Metric::Wall, Metric::PeakRss);
            let cold = release_failures(&runs, Metric::ColdWall, Metric::ColdPeakRss);
            assert_eq!(warm.len(), cold.len());
            if !warm.is_empty() {
                assert!(matches!(
                    cold.as_slice(),
                    [
                        GateFailure::OverLimit {
                            metric: Metric::ColdWall,
                            ..
                        },
                        GateFailure::OverLimit {
                            metric: Metric::ColdPeakRss,
                            ..
                        },
                    ]
                ));
            }
            warm
        };
        assert_eq!(check(1000, 1240, 100, 149), []);
        assert_eq!(check(1000, 1250, 100, 150), []);
        assert_eq!(check(200, 290, 20, 39), []);
        for failures in [
            check(1000, 1260, 100, 151),
            check(400, 510, 40, 61),
            check(300, 400, 30, 50),
        ] {
            assert!(matches!(
                failures.as_slice(),
                [
                    GateFailure::OverLimit {
                        metric: Metric::Wall,
                        ..
                    },
                    GateFailure::OverLimit {
                        metric: Metric::PeakRss,
                        ..
                    },
                ]
            ));
        }
    }

    #[test]
    fn release_checks_each_parallel_run_against_its_own_wall_clock() {
        let check = |threads, batches, wall_ms, cpu_ms| {
            let candidate = ProcessSample {
                cache_hit: Some(true),
                inputs_hit: Some(true),
                search: Duration::ZERO,
                compile: Duration::ZERO,
                engine: CpuEngine::Jit,
                threads: NonZeroU32::new(threads).unwrap(),
                parallel_batches: batches,
                wall: Duration::from_millis(wall_ms),
                cpu: Duration::from_millis(cpu_ms),
                peak_rss_bytes: 1234,
            };
            Pair {
                baseline: ProcessSample {
                    cpu: Duration::from_secs(7),
                    wall: Duration::from_secs(2),
                    parallel_batches: None,
                    ..candidate
                },
                candidate,
            }
            .warm_cpu_failure(2)
        };
        assert_eq!(
            check(4, Some(3), 1001, 2001),
            Some(GateFailure::UnderusedCpu {
                round: 2,
                baseline_effective_cores: 3.5,
                cpu_s: 2.001,
                wall_s: 1.001,
                parallel_batches: 3,
            })
        );
        assert_eq!(check(4, Some(3), 1000, 1000), None);
        assert_eq!(check(4, Some(3), 1001, 2002), None);
        assert_eq!(check(4, Some(3), 1001, 3000), None);
        assert_eq!(check(4, Some(0), 1000, 1000), None);
        assert!(matches!(
            check(4, Some(0), 1001, 1000),
            Some(GateFailure::UnderusedCpu {
                parallel_batches: 0,
                ..
            })
        ));
        assert_eq!(
            check(4, None, 1000, 1000),
            Some(GateFailure::MissingParallelBatches { round: 2 })
        );
        assert_eq!(check(1, None, 1001, 1000), None);
        assert_eq!(check(1, Some(3), 1001, 1000), None);
    }

    #[test]
    fn release_exceptions_cover_only_the_named_jit_loss() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let text = r#"
[[case]]
name = "view"
suite = "release"
spec = "specs/bench/GridView.tla"
cfg = "specs/bench/GridView.cfg"
[case.expect]
result = "ok"
exit_code = 0
totals = { distinct = 226981, generated = 896762, depth = 181 }
"#;
        let case = |input| {
            CaseSet::parse(root, input, Suite::Release)
                .unwrap()
                .cases
                .remove(0)
        };
        let plain = case(text);
        let allowed = case(&format!(
            "{}[[jit_exception]]\ncfg = \"specs/regress/AcCdot.cfg\"\nreason = \"needs interpreter\"",
            text.replace("specs/bench/GridView", "specs/regress/AcCdot")
        ));
        let CheckReport::Ran(run) = CheckReport::parse(&Exited {
            code: 0,
            stdout: include_str!("../../tests/fixtures/bench/master-pass.json").into(),
            wall: Duration::from_secs(1),
            peak_rss: Bytes(1024),
        })
        .unwrap() else {
            panic!("expected a JIT run")
        };
        let mut interp = run.clone();
        interp.engine = CpuEngine::Interp(InterpRole::Chosen);
        let compare = |baseline, candidate| {
            settle_runs(
                &plain.expect,
                Backend::Auto,
                Pair {
                    baseline: Ok(baseline),
                    candidate,
                },
            )
            .unwrap()
        };
        assert!(compare(interp.clone(), Ok(interp.clone())).is_continue());
        let stop = Stop {
            tag: StopTag::Declined,
            message: "cannot compile".into(),
        };
        for candidate in [Ok(interp.clone()), Err(Observed::Stopped(stop))] {
            let outcome = compare(run.clone(), candidate).break_value().unwrap();
            assert!(matches!(
                judge_comparison(&plain, &outcome, Policy::Release).as_slice(),
                [GateFailure::EngineLost { .. }]
            ));
            assert_eq!(judge_comparison(&allowed, &outcome, Policy::Release), []);
        }
        interp.answer.totals = None;
        let wrong = compare(run.clone(), Ok(interp)).break_value().unwrap();
        assert!(matches!(
            judge_comparison(&allowed, &wrong, Policy::Release).as_slice(),
            [GateFailure::WrongAnswer { .. }]
        ));
    }

    #[test]
    fn mutual_timeouts_fail_both_gates_but_corpus_accepts_a_new_answer() {
        let corpus =
            TestCommand::parse_from(["test", "--baseline", "old", "--gate", "--corpus"]).args;
        let manifest = TestCommand::parse_from([
            "test",
            "--baseline",
            "old",
            "--gate",
            "--manifest",
            "models.json",
        ])
        .args;
        let of = |baseline, candidate| {
            coverage(
                &Pair {
                    baseline,
                    candidate,
                },
                None,
            )
        };
        let CheckReport::Ran(run) = CheckReport::parse(&Exited {
            code: 0,
            stdout: include_str!("../../tests/fixtures/bench/master-pass.json").into(),
            wall: Duration::from_secs(1),
            peak_rss: Bytes(1024),
        })
        .unwrap() else {
            panic!("expected a JIT answer")
        };
        let settled = Observed::Settled(Box::new(run.answer.clone()));
        let jit = Observed::Jit(run);
        let mutual = of(Observed::TimedOut, Observed::TimedOut);
        assert_eq!(mutual, Coverage::MutualTimeout);
        assert!(mutual.is_failure(&corpus));
        assert!(mutual.is_failure(&manifest));
        for answer in [settled, jit] {
            let answered = of(Observed::TimedOut, answer.clone());
            assert_eq!(answered, Coverage::AnsweredAfterTimeout);
            assert!(!answered.is_failure(&corpus));
            assert!(answered.is_failure(&manifest));
            let lost = of(answer, Observed::TimedOut);
            assert!(lost.is_failure(&corpus));
            assert!(lost.is_failure(&manifest));
        }
    }

    #[test]
    fn a_baseline_timeout_never_hides_a_stop_or_fault() {
        let args =
            TestCommand::parse_from(["test", "--baseline", "old", "--gate", "--corpus"]).args;
        let stopped = Observed::Stopped(Stop {
            tag: StopTag::Declined,
            message: "unsupported operator".into(),
        });
        let fault = Observed::Faulted("bad report".into());
        for (baseline, candidate) in [
            (Observed::TimedOut, fault.clone()),
            (Observed::TimedOut, stopped.clone()),
            (fault, Observed::TimedOut),
            (stopped, Observed::TimedOut),
        ] {
            let outcome = coverage(
                &Pair {
                    baseline,
                    candidate,
                },
                None,
            );
            assert!(matches!(
                outcome,
                Coverage::Unknown(_) | Coverage::Faulted { .. }
            ));
            assert!(outcome.is_failure(&args));
        }
    }

    #[test]
    fn corpus_uses_manifest_pairs_without_waivers() {
        let root = tempfile::tempdir().unwrap();
        let examples = root.path().join("corpus/examples");
        let specs = [("nested/NanoBlockchain", "MCNano"), ("Paxos", "MCPaxos")];
        for (dir, module) in specs {
            let dir = format!("specifications/{dir}");
            fs::create_dir_all(examples.join(&dir)).unwrap();
            fs::write(examples.join(format!("{dir}/{module}.tla")), "").unwrap();
            fs::write(examples.join(format!("{dir}/{module}Small.cfg")), "").unwrap();
            fs::write(
                examples.join(&dir).join("manifest.json"),
                json!({
                    "modules": [{
                        "path": format!("{dir}/{module}.tla"),
                        "models": [{"path": format!("{dir}/{module}Small.cfg")}]
                    }]
                })
                .to_string(),
            )
            .unwrap();
        }
        let cases = root.path().join(CASES);
        fs::create_dir_all(cases.parent().unwrap()).unwrap();
        fs::write(
            cases,
            r#"[[jit_exception]]
cfg = "specifications/Paxos/MCPaxosSmall.cfg"
reason = "not a corpus waiver"
"#,
        )
        .unwrap();
        let args = TestCommand::parse_from(["test", "--baseline", "old", "--corpus"]).args;
        let inputs = CoverageInputs::load(root.path(), &args).unwrap();
        assert_eq!(inputs.models.len(), 2);
        for (dir, module) in specs {
            let prefix = format!("specifications/{dir}/{module}");
            let cfg = format!("{prefix}Small.cfg");
            let model = inputs.models.iter().find(|m| m.cfg_path == cfg).unwrap();
            assert_eq!(model.spec, examples.join(format!("{prefix}.tla")));
            assert_eq!(model.cfg, examples.join(&cfg));
            assert!(!inputs.exceptions.contains_key(cfg.as_str()));
        }
        assert!(
            TestCommand::try_parse_from([
                "test",
                "--baseline",
                "old",
                "--corpus",
                "--manifest",
                "other"
            ])
            .is_err()
        );
    }

    #[test]
    fn timing_gate_uses_inclusive_floor_and_strict_ratio() {
        let args = TestCommand::parse_from([
            "test",
            "--baseline",
            "old",
            "--max-slowdown",
            "1.5",
            "--gate",
        ])
        .args;
        let check = |base, candidate, maximum| {
            timing_failures(
                vec![JitTiming {
                    cfg: "Model.cfg",
                    baseline: Duration::from_millis(base),
                    candidate: Duration::from_millis(candidate),
                }],
                args.min_baseline_s,
                maximum,
            )
        };
        assert_eq!(check(500, 750, args.max_slowdown), 0);
        assert_eq!(check(499, 2000, args.max_slowdown), 0);
        assert_eq!(check(500, 2000, None), 0);
        let failures = check(500, 751, args.max_slowdown);
        assert_eq!(failures, 1);
        assert!(finish(failures, args.gate).is_err());
        assert!(finish(failures, false).is_ok());
        assert!(baseline_duration("NaN").is_err());
        assert!(baseline_duration("-1").is_err());
    }

    #[test]
    fn parse_vmhwm_reads_linux_proc_status() {
        let status =
            "Name:\ttrue\nVmPeak:\t    5120 kB\nVmHWM:\t    1704 kB\nVmRSS:\t    1536 kB\n";
        assert_eq!(parse_vmhwm(status).unwrap(), Bytes(1704 * 1024));
        assert!(parse_vmhwm("Name:\ttrue\nVmRSS:\t1536 kB\n").is_err());
        assert!(parse_vmhwm("VmHWM:\t1704 MB\n").is_err());
        assert!(parse_vmhwm("VmHWM:\tnotanumber kB\n").is_err());
    }
}
