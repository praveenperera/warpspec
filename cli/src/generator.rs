//! Running `tla-gpu-gen`, the spec-to-Rust generator

use std::collections::BTreeMap;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use warpspec_interp::AfterAssigned;
use warpspec_lir::gpu::Blocker;

use crate::eligibility;
use crate::outcome::{
    EvalError, IntError, OverflowAt, Stop, StopKind, Verdict, parse_generator_failure, strip_ansi,
};

/// How the generator encodes an integer whose type and constraints leave a side open
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Ints {
    /// The generator's default room past the known side
    #[default]
    Default,
    /// `--int-bits N`: N bits of room
    Bits(u32),
    /// `--tlc-ints`: out to TLC's 32-bit bound, with TLC's integer overflow errors reported
    /// as TLC reports them
    Tlc,
}

/// Which Java system-property defaults apply when `TLCGet("-Dname")` or `\cdot` runs
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum JvmProfile {
    /// Native warpspec commands (`check`, `tlc`, `gen`, `conform`): `\cdot` enabled by default
    #[default]
    Native,
    /// `warpspec java`: only `-D` properties passed on the `java` command line are set,
    /// matching plain `java -cp tla2tools.jar tlc2.TLC`
    Java,
}

/// Prefixes of Java system properties owned by the JVM itself: `-D` overrides on these keys
/// are overwritten or mutated by the JVM at startup and must never be trusted as effective
/// values for `TLCGet("-D...")`
const JVM_OWNED_PREFIXES: &[&str] = &[
    "java.", "javax.", "jdk.", "sun.", "com.sun.", "os.", "user.", "file.", "path.", "line.",
    "native.", "stdin.", "stdout.", "stderr.", "jvmci.", "awt.",
];

/// Whether `name` is a JVM-owned system property whose effective runtime value the JVM sets or
/// overrides itself regardless of `-D<name>=VALUE`
pub fn is_jvm_owned_property(name: &str) -> bool {
    JVM_OWNED_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// The Java system properties a `java` command line sets (`-Dname=value`), which
/// `TLCGet("-Dname")` reads in TLC: by name, the last one given winning, as in Java, paired
/// with the [`JvmProfile`] selecting whether warpspec's native defaults apply. JVM-owned
/// properties are ignored as CLI overrides so the generator never treats a `-D` value as the
/// JVM's effective value
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JvmProperties {
    profile: JvmProfile,
    given: BTreeMap<String, String>,
}

impl JvmProperties {
    /// Properties for a `warpspec java` invocation (no implicit `cdot=true`)
    pub fn java() -> Self {
        Self {
            profile: JvmProfile::Java,
            given: BTreeMap::new(),
        }
    }

    /// Sets `name` to `value`, replacing any value given before; ignores JVM-owned properties
    /// whose effective value the JVM sets or overrides itself
    pub fn set(&mut self, name: &str, value: &str) {
        if is_jvm_owned_property(name) {
            return;
        }
        self.given.insert(name.to_string(), value.to_string());
    }

    /// The value of property `name`, if one was given
    pub fn get(&self, name: &str) -> Option<&str> {
        self.given.get(name).map(String::as_str)
    }

    /// The properties in name order
    pub fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.given.iter().map(|(n, v)| (n.as_str(), v.as_str()))
    }

    /// Passes the profile and each property to the generator
    fn pass(&self, cmd: &mut Command) {
        if self.profile == JvmProfile::Java {
            cmd.arg("--jvm-profile").arg("java");
        }
        // attached, so a name that starts with `-` (`-D-foo=bar`) is not read as a flag
        for (name, value) in self.iter() {
            cmd.arg(format!("--jvm-property={name}={value}"));
        }
    }
}

/// A lowering the generator writes beside the model: MSL for Metal, CUDA C++ for NVRTC, or
/// the IR the CPU runner's Cranelift JIT compiles
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lowering {
    Msl,
    Cuda,
    Lir,
}

/// The generator flags `check` and `gen` share
#[derive(Clone, Debug, Default)]
pub struct GenFlags {
    pub libs: Vec<PathBuf>,
    pub ints: Ints,
    /// Directories searched before the spec's own (`--lib-first`), as TLC searches its
    /// working directory first; empty for `warpspec check`
    pub lib_first: Vec<PathBuf>,
    /// `--seq-words`: the words a sequence with no length bound may fill; the generator's
    /// own choice of one or two when unset
    pub seq_words: Option<u32>,
    /// `--seq-cap-room`: a sequence a CONSTRAINT caps holds one element past its cap, so a
    /// successor the CONSTRAINT prunes keeps the element TLC reads on it
    pub seq_cap_room: bool,
    pub skip_liveness: bool,
    /// Which of the states Init emits the model keeps
    pub init: InitStates,
    /// What Next does with its conjuncts once every variable is assigned: TLC's Boolean test,
    /// or under `warpspec tlc -nowarning` its walk (`--no-assigned-shortcut`)
    pub after_assigned: AfterAssigned,
    /// TLC's `-maxSetSize` bound on constructed enumerated sets (`--max-set-size`); `None`
    /// uses TLC's default 1,000,000
    pub max_set_size: Option<u64>,
    /// TLC's `-postCondition Mod!Op`s: the root module extends each Mod, and each Op is
    /// evaluated once the check is done, before the cfg's checks
    pub postconditions: Vec<crate::postcondition::Operator>,
    /// The modules of TLC's `-postCondition`s a run never evaluates, as its depth-first search
    /// never does: TLC still parses each beside the root module, so one that fails to parse
    /// stops the check, but it never looks up the operator
    pub parsed_modules: Vec<String>,
    /// The run's seed, as the bits of TLC's Java long: what the constants draw from and
    /// `TLCGet("config").seed` reports, as generated, searched and evaluated after the run
    /// alike; `check` sets it
    pub seed: RunSeed,
    /// TLC's `-simulate num=N` and `-depth`, or None for its breadth-first search: the mode
    /// `TLCGet("config")` reports, which every generator run is given (`--simulate-num`,
    /// `--simulate-depth`); `check` sets it from the run's simulation
    pub simulate: Option<SimulateMode>,
    /// TLC's `-fp` (`--fp`), which `TLCGet("config").fingerprint` reports; without it TLC
    /// picks one at random, so the generator refuses to read it
    pub fp: Option<FpIndex>,
    /// TLC's workers (`--workers`), which `TLCGet("config").worker` reports and `_POSSIBLE`'s
    /// and the named registers' copies follow; `check` sets it
    pub workers: TlcWorkers,
    /// TLC's `-deadlock` (`--no-deadlock`): `TLCGet("config").deadlock` is FALSE whatever the
    /// cfg's CHECK_DEADLOCK; `check` sets it
    pub no_deadlock: bool,
    /// The Java system properties `warpspec java` was given, which `TLCGet("-D...")` reads
    pub jvm_properties: JvmProperties,
}

/// How many workers TLC runs, as `TLCGet("config").worker` reports them: 1 unless given, as
/// TLC's default, and at most 2^31 - 1, as TLC's count is a Java int
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlcWorkers(NonZeroU32);

impl TlcWorkers {
    /// The workers TLC runs for `threads`: `check::parse_threads` keeps a given count within
    /// TLC's, and `auto` is the machine's cores, which TLC's `-workers auto` runs too
    pub fn of(threads: crate::check::Threads) -> Self {
        let n = u32::try_from(threads.count())
            .unwrap_or(u32::MAX)
            .min(i32::MAX as u32);
        Self(NonZeroU32::new(n).unwrap_or(NonZeroU32::MIN))
    }

    pub fn get(self) -> u32 {
        self.0.get()
    }
}

impl Default for TlcWorkers {
    fn default() -> Self {
        Self(NonZeroU32::MIN)
    }
}

/// TLC's `-fp N`: which of its 131 irreducible polynomials fingerprints the states;
/// warpspec's own fingerprints do not depend on it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FpIndex(u8);

impl FpIndex {
    /// The largest index TLC takes
    pub const MAX: u8 = 130;

    /// Index `n`, when TLC takes it
    pub fn new(n: i64) -> Option<Self> {
        u8::try_from(n).ok().filter(|n| *n <= Self::MAX).map(Self)
    }

    pub fn get(self) -> u8 {
        self.0
    }
}

/// A simulation's settings `TLCGet("config")` reports
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimulateMode {
    /// TLC's `-simulate num=N`, the Java long it parsed, or Long.MAX_VALUE when not given;
    /// None when no TLC run walks the run's behaviors on its workers
    pub num: Option<i64>,
    /// The most steps each takes, `-depth N`
    pub depth: u64,
}

/// Where the run's seed comes from, which the generator's `--seed` and `--picked-seed` pass on
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RunSeed {
    /// None: TLC picks one at random, so `TLCGet("config").seed` is refused, and a draw on
    /// constants is one TLC's random seed could give
    #[default]
    Random,
    /// warpspec picked it for a run whose seed TLC would pick: it is reported, and a draw on
    /// constants comes from it
    Picked(u64),
    /// An explicit `-seed N` or `--seed N` on the command line: it is reported, but a draw on
    /// constants is refused, as TLC draws from its own Java sequence for it
    Given(u64),
}

/// The run's settings `TLCGet("config")` reports, which every generator run over the spec
/// is given so that each evaluates as the others did
fn run_settings(cmd: &mut Command, flags: &GenFlags) {
    cmd.arg("--workers").arg(flags.workers.get().to_string());
    match flags.seed {
        RunSeed::Random => {}
        RunSeed::Picked(s) => {
            cmd.arg("--picked-seed").arg(s.to_string());
        }
        RunSeed::Given(s) => {
            cmd.arg("--seed").arg(s.to_string());
        }
    }
    if let Some(fp) = flags.fp {
        cmd.arg("--fp").arg(fp.get().to_string());
    }
    if let Some(sim) = flags.simulate {
        if let Some(num) = sim.num {
            cmd.arg("--simulate-num").arg(num.to_string());
        }
        cmd.arg("--simulate-depth").arg(sim.depth.to_string());
    }
    if flags.no_deadlock {
        cmd.arg("--no-deadlock");
    }
}

/// Which of the states Init emits a generated model keeps
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InitStates {
    /// Each state once, with each VIEW evaluated as TLC's search fingerprints them; the search
    /// keeps the first state of each view
    #[default]
    Distinct,
    /// Each state once with no VIEW evaluated (`--all-init`), as `warpspec conform` matches a
    /// log that may start in any of them
    All,
    /// Every state Init emits, in its order, repeats included (`--emitted-init`), as TLC's
    /// simulator checks each emission and picks a behavior's first state among them
    Emitted,
}

/// What one generator run does with the effects of evaluating the constants: TLC's prints, the
/// files the IOUtils, CBOR, CSV and Json operators write and the processes IOUtils starts. Not
/// part of the input key, as the model is the same
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum EffectMode {
    /// Print and write them, as TLC does once before its search
    #[default]
    Perform,
    /// Perform them, and record at this path in warpspec's own scratch space what each
    /// written file held before (`--io-record`), for a second run over the same inputs
    Record(PathBuf),
    /// Skip them (`--no-effects`), for a run over inputs another run performs them for, or one
    /// whose model may be set aside; the run's [`Effects`] still name them
    Skip {
        /// The record of a run that performed them (`--io-replay`), so this one reads the
        /// files as that one found them
        replay: Option<PathBuf>,
    },
}

/// One thing evaluating the constants did outside the spec and cfg, as an `effects:` line
/// from the generator names it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Printed through TLC's Print or PrintT (`prints`)
    Prints,
    /// Wrote a file (`writes <path>`)
    Writes(String),
    /// Started an IOUtils process (`runs <command>`), which `--no-effects` refuses unless
    /// its `--io-replay` record holds what it gave
    Runs(String),
    /// Read the environment, the time or a file (`reads <what>`)
    Reads(String),
    /// A line this warpspec does not know, from another generator
    Other(String),
}

impl Effect {
    fn parse(line: &str) -> Self {
        if line == "prints" {
            Effect::Prints
        } else if let Some(p) = line.strip_prefix("writes ") {
            Effect::Writes(p.to_string())
        } else if let Some(c) = line.strip_prefix("runs ") {
            Effect::Runs(c.to_string())
        } else if let Some(w) = line.strip_prefix("reads ") {
            Effect::Reads(w.to_string())
        } else {
            Effect::Other(line.to_string())
        }
    }

    /// Whether `--no-effects` skips it; a read happens regardless, as evaluating needs its
    /// value, and an effect this warpspec cannot name may be one it skips
    fn skipped(&self) -> bool {
        !matches!(self, Effect::Reads(_))
    }
}

impl std::fmt::Display for Effect {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Effect::Prints => f.write_str("prints"),
            Effect::Writes(p) => write!(f, "writes {p}"),
            Effect::Runs(c) => write!(f, "runs {c}"),
            Effect::Reads(w) => write!(f, "reads {w}"),
            Effect::Other(l) => f.write_str(l),
        }
    }
}

/// What evaluating the constants read, printed or wrote outside the spec and cfg, in the
/// generator's order, whether the run performed the prints and writes or skipped them
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "Vec<String>", into = "Vec<String>")]
pub enum Effects {
    /// Every one, as the generator said it named them all (`effects reported`); a recorded
    /// generation is one of these, with none
    Reported(Vec<Effect>),
    /// Not known: the generator stopped before it said it named them all, or predates
    /// saying so, which a generator that fails without naming them did
    #[default]
    Unknown,
}

impl Effects {
    fn parse(text: &str) -> Self {
        if !text.lines().any(|l| l == EFFECTS_REPORTED) {
            return Effects::Unknown;
        }
        Effects::Reported(
            text.lines()
                .filter_map(|l| l.strip_prefix(EFFECTS))
                .map(Effect::parse)
                .collect(),
        )
    }

    /// No effect at all, so another run over the same inputs sees and does the same
    pub fn is_empty(&self) -> bool {
        matches!(self, Effects::Reported(es) if es.is_empty())
    }

    /// Whether a run with [`EffectMode::Skip`] may have left out something a run that
    /// performs the effects does, so its outcome cannot stand for that run's
    pub fn any_skipped(&self) -> bool {
        match self {
            Effects::Reported(es) => es.iter().any(Effect::skipped),
            Effects::Unknown => true,
        }
    }
}

impl From<Vec<String>> for Effects {
    fn from(lines: Vec<String>) -> Self {
        Effects::Reported(lines.iter().map(|l| Effect::parse(l)).collect())
    }
}

impl From<Effects> for Vec<String> {
    fn from(e: Effects) -> Self {
        match e {
            Effects::Reported(es) => es.iter().map(Effect::to_string).collect(),
            // never recorded, as it is not empty
            Effects::Unknown => Vec::new(),
        }
    }
}

/// The prefix of the generator's lines naming an effect
const EFFECTS: &str = "effects: ";

/// The generator's line after its `effects:` lines, once it has named every effect
const EFFECTS_REPORTED: &str = "effects reported";

/// A model the generator wrote, recorded in the cache under its inputs' key so that a check
/// whose inputs are unchanged skips the generator
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Generated {
    /// Lowercase hex SHA-256 of the model's source
    pub digest: String,
    /// The generator's `note:` lines, such as liveness skipped
    pub notes: Vec<String>,
    /// Words, slots, initial states and whether deadlock is checked
    pub summary: Option<String>,
    /// What keeps the model off the backend the run lowered it for (a GPU, or the zero-rustc
    /// CPU backend for `--emit-lir`), when the run was asked (`--gpu-eligibility`); a recorded
    /// generation without it cannot stand in for such a check's
    #[serde(default)]
    pub gpu_blockers: Option<Vec<Blocker>>,
    /// The SHA-256 of the CPU lowering's description and IR, when the run lowered the model
    /// for the zero-rustc CPU backend; the cache stores them under it, since another generator
    /// may lower the same Rust model differently
    #[serde(default)]
    pub lowered: Option<String>,
    /// What the ASSUMEs and constant definitions printed through TLC's Print and PrintT, as
    /// TLC prints them before its search
    #[serde(default)]
    pub prints: Vec<String>,
    /// What evaluating the constants read, printed or wrote outside the spec and cfg; a
    /// generation with any is never recorded, since another run may read or write differently
    #[serde(default)]
    pub effects: Effects,
    /// Next's actions in the order TLC's coverage lists them (`action:` lines), the ones the
    /// generator proved can never be taken among them, which no slot counts
    #[serde(default)]
    pub actions: Vec<String>,
    /// The temporal checks of a cfg with a SYMMETRY (the `symmetry-liveness:` line), which
    /// the liveness pass checks over every state or over the orbits; None for a model without
    /// both, or from a generator that predates the line, whose models the pass checks over
    /// every state
    #[serde(default)]
    pub under_symmetry: Option<crate::symmetry_liveness::UnderSymmetry>,
    /// The overflow sites the model's failed checks name (`site:` lines), which say what
    /// value left the encoding when a run stops on an overflow; empty for a recording
    /// older than them
    #[serde(default)]
    pub sites: Vec<crate::widen::Site>,
    /// The SPECIFICATION has no `[][Next]_v` (the `no-next-action` line), so any error the
    /// search raises computing a successor is TLC's TLC_STATES_AND_NO_NEXT_ACTION
    #[serde(default)]
    pub no_next_action: bool,
    /// Time the generator took; zero for a recorded generation
    #[serde(skip)]
    pub seconds: f64,
    /// What the files this run wrote held before it (`--io-record`), for a second run over
    /// the same inputs to replay
    #[serde(skip)]
    pub io_record: Option<PathBuf>,
}

/// `$WARPSPEC_GEN`, else `tla-gpu-gen` next to this executable, else on PATH, as an
/// absolute path because the generator runs in the spec's directory
pub fn locate() -> Result<PathBuf, Stop> {
    find().map(|(path, _)| path)
}

/// Where [`find`] found the generator
#[derive(Clone, Debug, PartialEq, Eq)]
enum Found {
    /// `$WARPSPEC_GEN`
    Env,
    /// Beside this executable, where `warpspec upgrade` replaces both binaries together
    Sibling(PathBuf),
    /// On PATH
    Path,
}

fn find() -> Result<(PathBuf, Found), Stop> {
    let (found, how) = find_relative()?;
    let path = std::path::absolute(&found)
        .map_err(|e| Stop::new(StopKind::Usage, format!("{}: {e}", found.display())))?;
    Ok((path, how))
}

fn find_relative() -> Result<(PathBuf, Found), Stop> {
    if let Some(p) = std::env::var_os("WARPSPEC_GEN").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(p);
        return if p.is_file() {
            Ok((p, Found::Env))
        } else {
            Err(Stop::new(
                StopKind::Usage,
                format!("WARPSPEC_GEN={} is not a file", p.display()),
            ))
        };
    }

    let name = format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX);
    if let Ok(exe) = std::env::current_exe()
        && let Some(sibling) = exe.parent().map(|d| d.join(&name)).filter(|p| p.is_file())
    {
        return Ok((sibling, Found::Sibling(exe)));
    }

    if let Some(found) = std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join(&name))
            .find(|p| p.is_file())
    }) {
        return Ok((found, Found::Path));
    }

    Err(Stop::new(
        StopKind::Usage,
        "tla-gpu-gen not found next to warpspec or on PATH",
    )
    .with_hint(format!(
        "reinstall warpspec, whose release ships both binaries ({REINSTALL}), or set WARPSPEC_GEN to tla-gpu-gen's path"
    )))
}

/// The lock file `warpspec upgrade` holds exclusively in an install directory while it
/// replaces the binaries there
pub const UPGRADE_LOCK: &str = ".warpspec-upgrade.lock";

/// The executable identity the generator processes of one check report (`generator-id:`).
/// It names the running file (device, inode, times, path), which a byte-identical reinstall
/// changes, so it lives only in memory for one check and is never recorded with a cached
/// generation: across checks the cache key's digest of the generator's bytes says which
/// generator wrote a model. A check whose model came from the cache records the identity of
/// its first evaluation after the search, and every later one must match it
#[derive(Clone, Debug, Default, PartialEq, Eq)]
enum ProcessIdentity {
    /// No generator process has completed yet in this check
    #[default]
    Unobserved,
    /// A generator process reported this executable identity
    Verified(String),
    /// A generator process ran without reporting a verifiable identity
    Missing,
}

/// The generator one check runs for its generation and for every evaluation after its
/// search, pinned when the check starts. A check whose model came from one generator and
/// whose trace, POSTCONDITIONs or integer errors another evaluates may answer differently from
/// TLC, so every run first checks the file is the one pinned and every process reports the
/// same generator identity, and a changed one stops the check
#[derive(Clone, Debug)]
pub struct Generator {
    path: PathBuf,
    /// `cache::file_identity` of `path` when the check started
    identity: String,
    /// Executable identity reported by the generator process itself, shared across every
    /// generation and post-search evaluation of one check so a launcher cannot silently
    /// switch underlying generators mid-check
    process_id: std::sync::Arc<std::sync::Mutex<ProcessIdentity>>,
    /// A shared hold on the upgrade lock in the generator's directory, which keeps
    /// `warpspec upgrade` from replacing it until every clone is dropped; none where that
    /// directory has no lock file and this check cannot create one
    _hold: Option<std::sync::Arc<std::fs::File>>,
}

impl Generator {
    /// Finds the generator ([`locate`]) and pins it for one check
    pub fn pin() -> Result<Self, Stop> {
        let (path, found) = find()?;
        let cli_before = match &found {
            Found::Sibling(exe) => crate::cache::file_identity(exe),
            Found::Env | Found::Path => None,
        };
        // held before the identity is read, so an upgrade either finished first or waits
        let hold = path
            .parent()
            .and_then(|dir| upgrade_hold(dir, matches!(found, Found::Sibling(_))))
            .map(std::sync::Arc::new);
        if let Found::Sibling(exe) = &found {
            verify_sibling_cli(exe, cli_before.as_deref())?;
        }
        let identity = crate::cache::file_identity(&path)
            .ok_or_else(|| Stop::new(StopKind::Usage, format!("read {}", path.display())))?;
        Ok(Self {
            path,
            identity,
            process_id: std::sync::Arc::new(std::sync::Mutex::new(ProcessIdentity::Unobserved)),
            _hold: hold,
        })
    }

    /// The generator's absolute path
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Stops when the file at the generator's path is no longer the one this check pinned
    pub fn verify(&self) -> Result<(), Stop> {
        if crate::cache::file_identity(&self.path).as_deref() == Some(self.identity.as_str()) {
            return Ok(());
        }
        Err(self.changed_stop())
    }

    fn observe_process(&self, reported: Option<String>) -> Result<(), Stop> {
        let mut state = self.process_id.lock().unwrap_or_else(|e| e.into_inner());
        match (&*state, reported) {
            (ProcessIdentity::Unobserved, Some(id)) => {
                *state = ProcessIdentity::Verified(id);
                Ok(())
            }
            (ProcessIdentity::Unobserved, None) => {
                *state = ProcessIdentity::Missing;
                Ok(())
            }
            (ProcessIdentity::Verified(prev), Some(id)) if *prev == id => Ok(()),
            (ProcessIdentity::Missing, None) => Ok(()),
            _ => Err(self.changed_stop()),
        }
    }

    fn verify_process(&self, reported: Option<String>) -> Result<(), Stop> {
        let mut state = self.process_id.lock().unwrap_or_else(|e| e.into_inner());
        match (&*state, reported) {
            (ProcessIdentity::Verified(prev), Some(id)) if *prev == id => Ok(()),
            (ProcessIdentity::Unobserved, Some(id)) => {
                *state = ProcessIdentity::Verified(id);
                Ok(())
            }
            (ProcessIdentity::Missing, _) | (_, None) => Err(Stop::new(
                StopKind::Usage,
                format!(
                    "{} did not report a verifiable generator identity, so this check cannot confirm post-search evaluation ran the same generator",
                    self.path.display()
                ),
            )
            .with_hint(format!(
                "install the tla-gpu-gen released with this warpspec ({REINSTALL}), or point WARPSPEC_GEN at it"
            ))),
            (ProcessIdentity::Verified(_), Some(_)) => Err(self.changed_stop()),
        }
    }

    fn changed_stop(&self) -> Stop {
        Stop::new(
            StopKind::Usage,
            format!(
                "{} changed while the check ran, so the generator that wrote the model can no longer evaluate its results",
                self.path.display()
            ),
        )
        .with_hint("run the check again once the install or upgrade that replaced it is done")
    }
}

/// The generator of a whole check, pinned when the check first needs it and reused by every
/// run the check makes after, as each wider layout auto-widening tries is generated by the
/// generator that generated the narrow one and must report the same process identity
#[derive(Debug, Default)]
pub struct CheckGenerator(Option<Generator>);

impl CheckGenerator {
    /// The check's generator, pinning it ([`Generator::pin`]) on first use
    pub fn get(&mut self) -> Result<Generator, Stop> {
        if let Some(g) = &self.0 {
            return Ok(g.clone());
        }
        let g = Generator::pin()?;
        self.0 = Some(g.clone());
        Ok(g)
    }
}

/// Verifies after acquiring the sibling install lock that this running `warpspec` process is
/// still the binary installed at `exe`. If an upgrade replaced both binaries while this
/// process started or waited on the lock, stop rather than pairing the old CLI with the new
/// generator
fn verify_sibling_cli(exe: &Path, before: Option<&str>) -> Result<(), Stop> {
    let same_path_identity =
        before.is_some() && crate::cache::file_identity(exe).as_deref() == before;
    #[cfg(target_os = "linux")]
    let same_running_inode = {
        use std::os::unix::fs::MetadataExt;
        match (std::fs::metadata("/proc/self/exe"), std::fs::metadata(exe)) {
            (Ok(running), Ok(installed)) => {
                running.dev() == installed.dev() && running.ino() == installed.ino()
            }
            _ => false,
        }
    };
    #[cfg(not(target_os = "linux"))]
    let same_running_inode = true;
    if same_path_identity && same_running_inode {
        return Ok(());
    }
    Err(Stop::new(
        StopKind::Usage,
        format!(
            "{} was replaced before this check acquired the upgrade lock, so this warpspec no longer matches the installed generator",
            exe.display()
        ),
    )
    .with_hint("run the check again with the installed warpspec"))
}

/// A shared lock on `dir`'s upgrade lock file: an existing one, or for the install this
/// warpspec runs from (`create`), one this check creates. A lock file that cannot be opened
/// or locked leaves the check to [`Generator::verify`] alone
fn upgrade_hold(dir: &Path, create: bool) -> Option<std::fs::File> {
    let path = dir.join(UPGRADE_LOCK);
    let file = match std::fs::File::open(&path) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && create => std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .ok()?,
        Err(_) => return None,
    };
    file.lock_shared().ok()?;
    Some(file)
}

/// The install command for this platform's release, which puts tla-gpu-gen beside warpspec
const REINSTALL: &str = if cfg!(windows) {
    "powershell -ExecutionPolicy Bypass -c \"& ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))\""
} else {
    "curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh"
};

/// Generates the model for `spec` and `cfg` into `out` with the check's pinned `generator`,
/// stopping if it changed; with `gpu` also what keeps it off
/// the GPU there (`--gpu-eligibility`), and with `lowering` its MSL, CUDA C++ or IR there
/// (metadata beside it as .json). `bundled` is the directory holding the generator's own modules,
/// searched after the spec's directory and `--lib`. `cancel` kills the generator from another
/// thread, which fails the generation
#[allow(clippy::too_many_arguments)]
pub fn generate(
    generator: &Generator,
    spec: &Path,
    cfg: &Path,
    out: &Path,
    gpu: Option<&Path>,
    lowering: Option<(Lowering, &Path)>,
    flags: &GenFlags,
    effects: &EffectMode,
    bundled: &Path,
    cancel: Option<&crate::proc::Cancel>,
) -> Result<Generated, Failed> {
    let mut said = Said::default();
    run(
        generator, spec, cfg, out, gpu, lowering, flags, effects, bundled, cancel, &mut said,
    )
    .map_err(|verdict| Failed {
        verdict,
        prints: said.prints,
        effects: said.effects,
    })
}

/// A generator run that failed: why, and what the ASSUMEs and constants printed and did
/// before the one that failed, as TLC prints and does it before stopping
#[derive(Debug)]
pub struct Failed {
    // boxed, as a verdict is large and the failure is the rare path
    pub verdict: Box<Verdict>,
    pub prints: Vec<String>,
    pub effects: Effects,
}

impl From<Verdict> for Failed {
    fn from(verdict: Verdict) -> Self {
        Failed {
            verdict: Box::new(verdict),
            prints: Vec::new(),
            effects: Effects::default(),
        }
    }
}

/// What a generator run said of the constants on stderr, whether it fails or not
#[derive(Default)]
struct Said {
    prints: Vec<String>,
    effects: Effects,
}

/// [`generate`], with what the run said of the constants collected into `said`
#[allow(clippy::too_many_arguments)]
fn run(
    generator: &Generator,
    spec: &Path,
    cfg: &Path,
    out: &Path,
    gpu: Option<&Path>,
    lowering: Option<(Lowering, &Path)>,
    flags: &GenFlags,
    effects: &EffectMode,
    bundled: &Path,
    cancel: Option<&crate::proc::Cancel>,
    said: &mut Said,
) -> Result<Generated, Box<Verdict>> {
    let bin = generator.path();
    generator.verify()?;
    let dir = spec_dir(spec);
    let mut cmd = Command::new(bin);
    cmd.arg(spec)
        .arg(cfg)
        .arg(out)
        .arg("--contract")
        .current_dir(dir)
        .env("RUST_BACKTRACE", "0")
        .env("RUST_LIB_BACKTRACE", "0");
    match flags.ints {
        Ints::Default => {}
        Ints::Bits(bits) => {
            cmd.arg("--int-bits").arg(bits.to_string());
        }
        Ints::Tlc => {
            cmd.arg("--tlc-ints");
        }
    }
    if let Some(words) = flags.seq_words {
        cmd.arg("--seq-words").arg(words.to_string());
    }
    if flags.seq_cap_room {
        cmd.arg("--seq-cap-room");
    }
    if flags.skip_liveness {
        cmd.arg("--skip-liveness");
    }
    match flags.init {
        InitStates::Distinct => {}
        InitStates::All => {
            cmd.arg("--all-init");
        }
        InitStates::Emitted => {
            cmd.arg("--emitted-init");
        }
    }
    flags.jvm_properties.pass(&mut cmd);
    if flags.after_assigned == AfterAssigned::Walk {
        cmd.arg("--no-assigned-shortcut");
    }
    if let Some(n) = flags.max_set_size
        && n != warpspec_interp::DEFAULT_MAX_SET_SIZE
    {
        cmd.arg("--max-set-size").arg(n.to_string());
    }
    run_settings(&mut cmd, flags);
    let record = match effects {
        EffectMode::Perform => None,
        EffectMode::Record(r) => {
            let _ = std::fs::remove_file(r);
            cmd.arg("--io-record").arg(r);
            Some(r.as_path())
        }
        EffectMode::Skip { replay } => {
            cmd.arg("--no-effects");
            if let Some(r) = replay {
                cmd.arg("--io-replay").arg(r);
            }
            None
        }
    };
    java_io_args(&mut cmd);
    if let Some(g) = gpu {
        cmd.arg("--gpu-eligibility").arg(g);
    }
    if let Some((l, p)) = lowering {
        let flag = match l {
            Lowering::Msl => "--emit-msl",
            Lowering::Cuda => "--emit-cuda",
            Lowering::Lir => "--emit-lir",
        };
        cmd.arg(flag).arg(p);
    }
    for lib in absolute(&flags.lib_first) {
        cmd.arg("--lib-first").arg(lib);
    }
    for lib in lib_dirs(flags, bundled) {
        cmd.arg("--lib").arg(lib);
    }
    for p in &flags.postconditions {
        cmd.arg("--postcondition").arg(p.to_string());
    }
    for m in &flags.parsed_modules {
        cmd.arg("--parse-module").arg(m);
    }

    let start = Instant::now();
    let output = match cancel {
        Some(c) => crate::proc::output_until(&mut cmd, c),
        None => crate::proc::output(&mut cmd),
    }
    .map_err(|e| Stop::new(StopKind::Usage, format!("run {}: {e}", bin.display())))?;
    let seconds = start.elapsed().as_secs_f64();
    let stderr = String::from_utf8_lossy(&output.stderr);
    let text = strip_ansi(&stderr);
    // a failed run names what it printed and did before it stopped, as a finished one does
    *said = Said {
        prints: text
            .lines()
            .filter_map(|l| l.strip_prefix("print: "))
            .map(str::to_string)
            .collect(),
        effects: Effects::parse(&text),
    };
    // what another generator writes is read wrong, as when an overflow's site is taken for an
    // error TLC raises, so nothing it says is read; one that refused a flag printed nothing
    contract(bin, &stderr)?;
    let reported_id = reported_generator_id(&stderr);
    // a generator replaced while it ran may have written another's model, and a failed run's
    // error is this check's verdict as much as a finished run's model
    generator.verify()?;
    generator.observe_process(reported_id)?;
    let stderr: String = stderr
        .lines()
        .filter(|l| !l.starts_with("contract: ") && !l.starts_with(GENERATOR_ID))
        .map(|l| format!("{l}\n"))
        .collect();
    if !output.status.success() {
        let v = parse_generator_failure(&stderr, output.status.code());
        return Err(Box::new(match flags.ints {
            Ints::Tlc => init_overflow(v),
            Ints::Default | Ints::Bits(_) => v,
        }));
    }

    let notes = text
        .lines()
        .filter_map(|l| l.strip_prefix("note: "))
        .map(str::to_string)
        .collect();
    // `<out>: 4 words, 45 slots, 1 initial states, deadlock check true`, which an effect's
    // file name before it may resemble
    let summary = text
        .lines()
        .filter(|l| !l.starts_with(EFFECTS))
        .find(|l| l.contains(" words, ") && l.contains(" slots, "))
        .and_then(|l| l.rsplit_once(": "))
        .map(|(_, s)| s.to_string());
    let gpu_blockers = gpu.map(eligibility::read).transpose()?;
    let lowered = match lowering {
        // the description says the lowering succeeded; a model with a liveness pass has no IR
        Some((Lowering::Lir, lir)) if lir.with_extension("json").is_file() => Some(
            lowering_hash(&lir.with_extension("json"), lir)
                .map_err(|e| Stop::new(StopKind::Generation, e))?,
        ),
        _ => None,
    };
    let source = std::fs::read(out).map_err(|e| {
        Stop::new(
            StopKind::Generation,
            format!("read the generated model {}: {e}", out.display()),
        )
    })?;
    let actions = text
        .lines()
        .filter_map(|l| l.strip_prefix("action: "))
        .map(str::to_string)
        .collect();
    let under_symmetry = text
        .lines()
        .find_map(crate::symmetry_liveness::UnderSymmetry::parse);
    let sites = text
        .lines()
        .filter_map(|l| l.strip_prefix("site: "))
        .map(crate::widen::Site::parse)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| Stop::new(StopKind::Generation, e))?;
    let no_next_action = text.lines().any(|l| l == "no-next-action");
    Ok(Generated {
        digest: hex(&Sha256::digest(&source)),
        notes,
        summary,
        gpu_blockers,
        lowered,
        prints: said.prints.clone(),
        effects: said.effects.clone(),
        actions,
        under_symmetry,
        sites,
        no_next_action,
        seconds,
        io_record: record.filter(|r| r.is_file()).map(Path::to_path_buf),
    })
}

/// The prefix of the generator's line naming its running executable identity
const GENERATOR_ID: &str = "generator-id: ";

/// Reads the `generator-id:` line `--contract` asks the generator to print beside `contract:`
fn reported_generator_id(stderr: &str) -> Option<String> {
    strip_ansi(stderr).lines().find_map(|l| {
        l.strip_prefix(GENERATOR_ID)
            .map(str::trim)
            .filter(|id| !id.is_empty())
            .map(str::to_string)
    })
}

/// Refuses a generator whose `contract:` line, which `--contract` asks it to print first,
/// names another `GENERATOR_CONTRACT` than this warpspec reads, or that prints none, as one
/// from before the flag refuses it
fn contract(bin: &Path, stderr: &str) -> Result<(), Stop> {
    let found = strip_ansi(stderr)
        .lines()
        .find_map(|l| l.strip_prefix("contract: ").map(|n| n.trim().to_string()));
    let want = warpspec_trace::GENERATOR_CONTRACT;
    if found.as_deref() == Some(want.to_string().as_str()) {
        return Ok(());
    }
    let what = match found {
        Some(n) => format!("writes generator contract {n}"),
        None => "names no generator contract, so it predates this warpspec".into(),
    };
    Err(Stop::new(
        StopKind::Usage,
        format!(
            "{} {what}, and this warpspec reads contract {want}",
            bin.display()
        ),
    )
    .with_hint(format!(
        "install the tla-gpu-gen released with this warpspec ({REINSTALL}), or point WARPSPEC_GEN at it"
    )))
}

/// Gives the generator what TLC's Java operators read: the caller's environment and working
/// directory
fn java_io_args(cmd: &mut Command) {
    // IOEnv reports the environment warpspec was given, not the quieter one the generator
    // runs with
    for k in ["RUST_BACKTRACE", "RUST_LIB_BACKTRACE"] {
        cmd.arg("--ioenv").arg(match std::env::var_os(k) {
            Some(v) => format!("{k}={}", v.to_string_lossy()),
            None => k.to_string(),
        });
    }
    // TLC resolves the file names its IOUtils, Json and CSV operators take against its working
    // directory, which for a check is the one warpspec runs in, not the spec's
    if let Ok(cwd) = std::env::current_dir() {
        cmd.arg("--io-dir").arg(cwd);
    }
}

/// What the generator evaluates over a finished check, from what the check printed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum After {
    /// The trace states through the cfg's ALIAS (`tla-gpu-gen --eval-alias`)
    Alias,
    /// The cfg's POSTCONDITIONs over the run's counts and counterexample
    /// (`tla-gpu-gen --eval-postcondition`)
    Postcondition,
    /// Under `--tlc-ints`, the error TLC raises at a counterexample's last state
    /// (`tla-gpu-gen --explain-error`, see gen/src/explain.rs)
    Explain,
}

/// The generator and the inputs a check generated its model from, which evaluate TLC's
/// integer errors, the cfg's ALIAS and its POSTCONDITIONs once the check is done
#[derive(Clone, Debug)]
pub struct AfterCheck {
    pub generator: Generator,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub flags: GenFlags,
    pub bundled: crate::runtime::Bundled,
    pub cache: crate::cache::Cache,
    /// The I/O record of the generation that checked the model (`--io-record`), whose
    /// processes the POSTCONDITIONs' replay of the ASSUMEs reads instead of running again
    pub assumed_io: Option<String>,
}

/// Why an evaluation after the check gave no answer
#[derive(Debug)]
pub enum EvalFailure {
    /// The pinned generator cannot answer for this check: it was replaced, or writes another
    /// contract. The check stops, as any answer could differ from TLC's
    Generator(Stop),
    /// The generator ran and could not evaluate, which the report states beside the
    /// unevaluated result
    Failed(String),
}

impl From<String> for EvalFailure {
    fn from(message: String) -> Self {
        Self::Failed(message)
    }
}

impl AfterCheck {
    /// Evaluates `what` over the request in `input`, writing the result into `out`, or says
    /// why it could not
    pub fn eval(&self, what: After, input: &Path, out: &Path) -> Result<(), EvalFailure> {
        let bin = self.generator.path();
        self.generator.verify().map_err(EvalFailure::Generator)?;
        let mut cmd = Command::new(bin);
        cmd.arg(&self.spec)
            .arg(&self.cfg)
            .arg(out)
            .arg(match what {
                After::Alias => "--eval-alias",
                After::Postcondition => "--eval-postcondition",
                After::Explain => "--explain-error",
            })
            .arg(input)
            .arg("--contract")
            .current_dir(spec_dir(&self.spec))
            .env("RUST_BACKTRACE", "0")
            .env("RUST_LIB_BACKTRACE", "0");
        // each evaluates as the generation that checked the model did: with its integers, and
        // reading files and the environment
        if self.flags.ints == Ints::Tlc {
            cmd.arg("--tlc-ints");
        }
        run_settings(&mut cmd, &self.flags);
        self.flags.jvm_properties.pass(&mut cmd);
        java_io_args(&mut cmd);
        for lib in absolute(&self.flags.lib_first) {
            cmd.arg("--lib-first").arg(lib);
        }
        let bundled_dir = self.bundled.modules_dir();
        for lib in lib_dirs(&self.flags, &bundled_dir) {
            cmd.arg("--lib").arg(lib);
        }
        for p in &self.flags.postconditions {
            cmd.arg("--postcondition").arg(p.to_string());
        }
        for m in &self.flags.parsed_modules {
            cmd.arg("--parse-module").arg(m);
        }
        let output =
            crate::proc::output(&mut cmd).map_err(|e| format!("run {}: {e}", bin.display()))?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        // what another generator answers is not this check's, nor is one replaced as it ran
        contract(bin, &stderr).map_err(EvalFailure::Generator)?;
        self.generator.verify().map_err(EvalFailure::Generator)?;
        self.generator
            .verify_process(reported_generator_id(&stderr))
            .map_err(EvalFailure::Generator)?;
        if output.status.success() {
            return Ok(());
        }
        let stderr: String = stderr
            .lines()
            .filter(|l| !l.starts_with("contract: ") && !l.starts_with(GENERATOR_ID))
            .map(|l| format!("{l}\n"))
            .collect();
        Err(EvalFailure::Failed(
            match parse_generator_failure(&stderr, output.status.code()) {
                Verdict::Stopped(s) => s.message,
                v => format!("{v:?}"),
            },
        ))
    }
}

/// Under `--tlc-ints`, a generation stopped by TLC's integer overflow: the generator
/// computes the initial states and the constants they need, and checks an overflow in an
/// action as the model runs, so this is TLC's error computing the initial states
fn init_overflow(v: Verdict) -> Verdict {
    const AT: &str = "evaluation error: ";
    // how gen/src/main.rs's Rejected::Init words its error
    const INIT_FAILED: &str = "Evaluating Init failed: ";
    let error = match &v {
        Verdict::Stopped(s) if s.kind == StopKind::Generation => s
            .message
            .split_once(AT)
            .and_then(|(_, rest)| IntError::parse(rest)),
        // the generator's Rejected::Init, TLC's error evaluating Init
        Verdict::Error(EvalError::Init(m)) => m.strip_prefix(INIT_FAILED).and_then(IntError::parse),
        _ => None,
    };
    match error {
        Some(error) => Verdict::Error(EvalError::Int {
            at: OverflowAt::Init,
            error,
        }),
        None => v,
    }
}

/// The spec's directory, where the generator runs and looks for modules first
fn spec_dir(spec: &Path) -> &Path {
    spec.parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

/// The generator's `--lib` directories in the order it searches them, after the spec's
/// directory: `flags.libs`, then `bundled`. It runs in the spec's directory, so a relative
/// one is made absolute here
fn lib_dirs<'a>(flags: &'a GenFlags, bundled: &'a Path) -> impl Iterator<Item = PathBuf> + 'a {
    absolute(&flags.libs).chain(absolute(&[bundled]).collect::<Vec<_>>())
}

/// `dirs`, each made absolute, as the generator runs in the spec's directory
fn absolute<P: AsRef<Path>>(dirs: &[P]) -> impl Iterator<Item = PathBuf> + '_ {
    dirs.iter()
        .map(AsRef::as_ref)
        .map(|lib| std::path::absolute(lib).unwrap_or_else(|_| lib.to_path_buf()))
}

/// What the generator reads for one set of inputs, from `input_key`; with the generator's
/// digest, the key its generation is recorded under (`key`)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InputKey {
    /// The inputs' bytes, apart from the generator's own
    content: String,
    /// Also covers each file's length and modification time, which a save changes even when
    /// it restores earlier bytes, and the generator executable's identity
    stamp: String,
}

impl InputKey {
    /// The key a generation by the executable whose SHA-256 is `bin_digest`
    /// (`Cache::exe_digest`) is recorded under
    pub fn key(&self, bin_digest: &str) -> String {
        crate::cache::hash_parts([
            b"warpspec generator inputs v4".as_slice(),
            // a generation is recorded once its contract was read, and never read back by a
            // warpspec that reads another
            &warpspec_trace::GENERATOR_CONTRACT.to_le_bytes(),
            bin_digest.as_bytes(),
            self.content.as_bytes(),
        ])
    }
}

/// What the generator reads for `spec` and `cfg`, or `None` when some of it cannot be read or
/// `bin` is a script that launches the generator. The generator reads the cfg,
/// `<dir>/<Module>.tla` for each module the spec extends or instances in each directory it
/// searches (`lib_first`, the spec's, then `lib_dirs`), and the modules built into its executable. The
/// key covers the executable (`InputKey::key`), the flags, the cfg and every `.tla` file
/// directly in those directories, so editing, adding or removing any module the spec could
/// load changes it. The executable's bytes are not read here: hashing them took longer than
/// the rest of a check, so `Cache::exe_digest` remembers them, and a check that has no
/// digest yet hashes it while the generator runs
pub fn input_key(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    flags: &GenFlags,
    bundled: &Path,
    lowering: Option<Lowering>,
) -> Option<InputKey> {
    // a script launcher's bytes say nothing about the generator it runs
    if bin
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| ["cmd", "bat", "ps1"].contains(&e.to_ascii_lowercase().as_str()))
    {
        return None;
    }
    let mut h = Sha256::new();
    let mut part = |bytes: &[u8]| {
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    let mut stamps = Sha256::new();
    // a generator replaced while it ran may not have written what the key would name
    stamps.update(crate::cache::file_identity(bin)?.as_bytes());
    let mut read = |path: &Path| -> Option<Vec<u8>> {
        let meta = std::fs::metadata(path).ok()?;
        let modified = meta
            .modified()
            .ok()?
            .duration_since(std::time::UNIX_EPOCH)
            .ok()?;
        stamps.update(path.as_os_str().as_encoded_bytes());
        stamps.update(meta.len().to_le_bytes());
        stamps.update(modified.as_nanos().to_le_bytes());
        std::fs::read(path).ok()
    };
    part(spec.as_os_str().as_encoded_bytes());
    part(cfg.as_os_str().as_encoded_bytes());
    part(&read(cfg)?);
    let max_set_size = flags
        .max_set_size
        .unwrap_or(warpspec_interp::DEFAULT_MAX_SET_SIZE);
    part(
        format!(
            "{:?} {:?} {} {} {:?} {:?} {} {:?} {:?} {:?} {:?} {:?} {} {} {:?}",
            flags.ints,
            flags.seq_words,
            flags.seq_cap_room,
            flags.skip_liveness,
            flags.init,
            flags.after_assigned,
            max_set_size,
            flags.postconditions,
            flags.parsed_modules,
            flags.seed,
            flags.simulate,
            flags.fp.map(FpIndex::get),
            flags.workers.get(),
            flags.no_deadlock,
            flags.jvm_properties
        )
        .as_bytes(),
    );
    // a generation that lowered the model records that lowering's blockers
    part(format!("lowering {lowering:?}").as_bytes());
    // in the generator's search order: `--lib-first`, the spec's directory, then `--lib`
    let dirs = absolute(&flags.lib_first)
        .chain([spec_dir(spec).to_path_buf()])
        .chain(lib_dirs(flags, bundled));
    for dir in dirs {
        part(dir.as_os_str().as_encoded_bytes());
        // a directory that is not there holds no module, and creating it changes the key;
        // one that cannot be listed may hold modules the generator can still open
        let mut modules = Vec::new();
        match std::fs::read_dir(&dir) {
            Ok(rd) => {
                for entry in rd {
                    let path = entry.ok()?.path();
                    if !path
                        .extension()
                        .is_some_and(|e| e.eq_ignore_ascii_case("tla"))
                    {
                        continue;
                    }
                    // a module name that is no file (a directory named Naturals.tla) may fail
                    // the generator's load, which a recorded generation would hide
                    if !path.is_file() {
                        return None;
                    }
                    modules.push(path);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(_) => return None,
        }
        modules.sort();
        part(&(modules.len() as u64).to_le_bytes());
        for m in modules {
            part(m.file_name()?.as_encoded_bytes());
            part(&read(&m)?);
        }
    }
    let content = hex(&h.finalize());
    stamps.update(content.as_bytes());
    Some(InputKey {
        content,
        stamp: hex(&stamps.finalize()),
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The SHA-256 a CPU lowering's description `desc` and its IR `lir` are cached under
/// ([`Generated::lowered`]); a lowering without IR, of a model with a liveness pass, hashes
/// apart from one with it
pub fn lowering_hash(desc: &Path, lir: &Path) -> Result<String, String> {
    let read = |p: &Path, e: std::io::Error| format!("read the CPU lowering {}: {e}", p.display());
    let desc_file = std::fs::File::open(desc).map_err(|e| read(desc, e))?;
    let lir_file = match std::fs::File::open(lir) {
        Ok(f) => Some(f),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(read(lir, e)),
    };
    lowering_hash_files(desc_file, lir_file)
        .map_err(|e| format!("hash the CPU lowering {}: {e}", desc.display()))
}

/// Streams the lowering digest from the open description `desc` and IR `lir`, so a large
/// IR is never held in memory whole
pub fn lowering_hash_files(
    desc: std::fs::File,
    lir: Option<std::fs::File>,
) -> std::io::Result<String> {
    let mut h = Sha256::new();
    // each file's length first, so no two pairs hash alike
    hash_sized(&mut h, desc)?;
    if let Some(file) = lir {
        h.update(b"lir");
        hash_sized(&mut h, file)?;
    }
    Ok(hex(&h.finalize()))
}

/// Feeds `file`'s length, then its bytes, to `h`; an error when the file changes length as it
/// is read, since the digest would then name neither its old nor its new content
fn hash_sized(h: &mut Sha256, file: std::fs::File) -> std::io::Result<()> {
    use std::io::Read;

    let len = file.metadata()?.len();
    h.update(len.to_le_bytes());
    let mut file = file;
    let mut buf = vec![0u8; 64 * 1024];
    let mut seen = 0u64;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        seen += n as u64;
        if seen > len {
            break;
        }
        h.update(&buf[..n]);
    }
    if seen != len {
        return Err(std::io::Error::other(format!(
            "the file changed size from {len} bytes while it was hashed"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use sha2::{Digest, Sha256};

    use super::{hex, lowering_hash};

    /// The digest of reading both files whole: each length, then its bytes, the IR's after a
    /// `lir` tag
    fn whole_digest(desc: &[u8], lir: Option<&[u8]>) -> String {
        let mut h = Sha256::new();
        h.update((desc.len() as u64).to_le_bytes());
        h.update(desc);
        if let Some(bytes) = lir {
            h.update(b"lir");
            h.update((bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        }
        hex(&h.finalize())
    }

    /// Streaming an IR many read chunks long gives the digest reading it whole does, and a
    /// lowering without IR, or with an empty one, hashes apart from it
    #[test]
    fn streamed_lowering_hash_matches_whole_files() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let desc = dir.path().join("model.json");
        let lir = dir.path().join("model.lir");
        let desc_bytes = br#"{"words": 4}"#;
        std::fs::write(&desc, desc_bytes).expect("write model.json");
        let lir_bytes: Vec<u8> = (0..300_000u32).map(|i| (i % 251) as u8).collect();
        std::fs::write(&lir, &lir_bytes).expect("write model.lir");

        let with_ir = lowering_hash(&desc, &lir).expect("hash the lowering");
        assert_eq!(with_ir, whole_digest(desc_bytes, Some(&lir_bytes)));

        std::fs::write(&lir, b"").expect("empty model.lir");
        let empty_ir = lowering_hash(&desc, &lir).expect("hash the lowering");
        assert_eq!(empty_ir, whole_digest(desc_bytes, Some(b"")));

        std::fs::remove_file(&lir).expect("remove model.lir");
        let without_ir = lowering_hash(&desc, &lir).expect("hash the lowering");
        assert_eq!(without_ir, whole_digest(desc_bytes, None));

        assert_ne!(with_ir, without_ir);
        assert_ne!(empty_ir, without_ir);
    }
}
