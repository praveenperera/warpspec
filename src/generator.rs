//! Running the built-in `warpspec-gen` spec-to-Rust generator, either directly in-process
//! (`warpspec_gen::run_in_process`) or via `warpspec __gen` when OS-level cancellation is needed

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use warpspec_interp::AfterAssigned;
use warpspec_lir::gpu::Blocker;

use crate::eligibility;
use crate::outcome::{Stop, StopKind, Verdict, generator_failure};
use warpspec_trace::gen_meta::{GenFailure, GenMeta, InitCut, StoredSets};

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

    /// Converts into the shared semantic representation used by `warpspec-interp`.
    pub fn to_sema(&self) -> warpspec_interp::JvmProperties {
        let profile = match self.profile {
            JvmProfile::Native => warpspec_interp::JvmProfile::Native,
            JvmProfile::Java => warpspec_interp::JvmProfile::Java,
        };
        warpspec_interp::JvmProperties::from_parts(profile, self.given.clone())
    }

    /// Appends the profile and each property to generator arguments
    fn push_args(&self, args: &mut Vec<OsString>) {
        if self.profile == JvmProfile::Java {
            args.push(OsString::from("--jvm-profile"));
            args.push(OsString::from("java"));
        }
        // attached, so a name that starts with `-` (`-D-foo=bar`) is not read as a flag
        for (name, value) in self.iter() {
            args.push(OsString::from(format!("--jvm-property={name}={value}")));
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
#[derive(Clone, Debug)]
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
    /// `--set-cap`: member capacity for an unbounded sparse set (default 16, up to 64)
    pub set_cap: Option<u32>,
    pub skip_liveness: bool,
    /// The most generated Rust, in MB (`--max-code-mb`), or None for the generator's default
    pub max_code_mb: Option<u64>,
    /// The most temporaries staging makes (`--max-temps`), or None for the generator's default
    pub max_temps: Option<u64>,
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
    /// TLC's `-dfid`: `DFIDModelChecker` inherits `AbstractChecker`'s `-1` counters for
    /// `TLCGet("distinct" / "generated" / "queue" / "diameter")` during `ASSUME`s; `check`
    /// sets it from `opts.dfid`
    pub dfid: bool,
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
    /// Whether TLC loads `_TLCTrace.tla` at startup (`false` under `-noGenerateSpecTE` /
    /// `-noTE` / `-noGenerateSpecTEBin` / `-noTEBin` / `-tool` / `-continue` and `*_TTrace*`)
    pub generate_spec_te: bool,
}

impl Default for GenFlags {
    fn default() -> Self {
        Self {
            libs: Vec::new(),
            ints: Ints::default(),
            lib_first: Vec::new(),
            seq_words: None,
            seq_cap_room: false,
            set_cap: None,
            skip_liveness: false,
            max_code_mb: None,
            max_temps: None,
            init: InitStates::default(),
            after_assigned: AfterAssigned::default(),
            max_set_size: None,
            postconditions: Vec::new(),
            parsed_modules: Vec::new(),
            seed: RunSeed::default(),
            simulate: None,
            dfid: false,
            fp: None,
            workers: TlcWorkers::default(),
            no_deadlock: false,
            jvm_properties: JvmProperties::default(),
            generate_spec_te: true,
        }
    }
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
fn push_run_settings(args: &mut Vec<OsString>, flags: &GenFlags) {
    args.push(OsString::from("--workers"));
    args.push(OsString::from(flags.workers.get().to_string()));
    match flags.seed {
        RunSeed::Random => {}
        RunSeed::Picked(s) => {
            args.push(OsString::from("--picked-seed"));
            args.push(OsString::from(s.to_string()));
        }
        RunSeed::Given(s) => {
            args.push(OsString::from("--seed"));
            args.push(OsString::from(s.to_string()));
        }
    }
    if let Some(fp) = flags.fp {
        args.push(OsString::from("--fp"));
        args.push(OsString::from(fp.get().to_string()));
    }
    if let Some(sim) = flags.simulate {
        if let Some(num) = sim.num {
            args.push(OsString::from("--simulate-num"));
            args.push(OsString::from(num.to_string()));
        }
        args.push(OsString::from("--simulate-depth"));
        args.push(OsString::from(sim.depth.to_string()));
    } else if flags.dfid {
        args.push(OsString::from("--dfid"));
    }
    if flags.no_deadlock {
        args.push(OsString::from("--no-deadlock"));
    }
    if !flags.generate_spec_te {
        args.push(OsString::from("--no-generate-spec-te"));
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
        /// Where to record what this run read (`--io-record`), for the evaluations after a
        /// check that adopts this run's model
        record: Option<PathBuf>,
    },
}

pub use warpspec_trace::gen_meta::Effect;

/// What evaluating the constants read, printed or wrote outside the spec and cfg, in the
/// generator's order, whether the run performed the prints and writes or skipped them
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "Vec<Effect>", into = "Vec<Effect>")]
pub enum Effects {
    /// Every one, as the generator named them all; a recorded generation is one of these,
    /// with none
    Reported(Vec<Effect>),
    /// Not known: the generator stopped before it named them all
    #[default]
    Unknown,
}

impl Effects {
    /// What a generator's record says, None being a run that stopped before naming them
    fn of(named: Option<Vec<Effect>>) -> Self {
        named.map_or(Effects::Unknown, Effects::Reported)
    }

    /// No effect at all, so another run over the same inputs sees and does the same
    pub fn is_empty(&self) -> bool {
        matches!(self, Effects::Reported(es) if es.is_empty())
    }

    /// Events in generation order, absent if the generator stopped before reporting
    pub(crate) fn events(
        &self,
    ) -> Option<impl Iterator<Item = warpspec_abi::effect_gate::EffectEvent> + '_> {
        use warpspec_abi::effect_gate::{EffectEvent, ExternalEffect, Observation};
        let Self::Reported(events) = self else {
            return None;
        };
        Some(events.iter().map(|event| match event {
            Effect::Prints => EffectEvent::External(ExternalEffect::Print),
            Effect::Writes(_) => EffectEvent::External(ExternalEffect::FILE_WRITE),
            Effect::Runs(_) => EffectEvent::External(ExternalEffect::PROCESS_RUN),
            // the generator replays files and clocks from its record and draws from Seed::stream
            Effect::Reads(_) => EffectEvent::Observe(Observation::Recorded),
        }))
    }
}

impl From<Vec<Effect>> for Effects {
    fn from(es: Vec<Effect>) -> Self {
        Effects::Reported(es)
    }
}

impl From<Effects> for Vec<Effect> {
    fn from(e: Effects) -> Self {
        match e {
            Effects::Reported(es) => es,
            // never recorded, as it is not empty
            Effects::Unknown => Vec::new(),
        }
    }
}

/// A model the generator wrote, recorded in the cache under its inputs' key so that a check
/// whose inputs are unchanged skips the generator
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Generated<R = warpspec_trace::gen_meta::RunnerFeatures> {
    /// Entry points the generator emitted, optional only when identifying older cache files
    pub runner: R,
    /// Lowercase hex SHA-256 of the model's source
    pub digest: String,
    /// The generator's notes, such as liveness skipped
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
    /// Next's actions in the order TLC's coverage lists them, the ones the generator proved
    /// can never be taken among them, which no slot counts
    #[serde(default)]
    pub actions: Vec<String>,
    /// The temporal checks of a cfg with a SYMMETRY, which the liveness pass checks over
    /// every state or over the orbits; None for a model without both
    #[serde(default)]
    pub under_symmetry: Option<crate::symmetry_liveness::UnderSymmetry>,
    /// What the model leaves out of Init after the first initial state that fails an
    /// invariant, which a `--continue` search or a simulation cannot do without
    #[serde(default)]
    pub init_cut: InitCut,
    /// The overflow sites the model's failed checks name, which say what value left the
    /// encoding when a run stops on an overflow
    #[serde(default)]
    pub sites: Vec<crate::widen::Site>,
    /// The SPECIFICATION has no `[][Next]_v` (the `no-next-action` line), so any error the
    /// search raises computing a successor is TLC's TLC_STATES_AND_NO_NEXT_ACTION
    #[serde(default)]
    pub no_next_action: bool,
    /// How TLC holds the sets each state variable stores, as the model reads them, which the
    /// evaluations after the check read a printed state through. Every generator of the
    /// current contract writes it; a record of an older one, read only to tell that the cache
    /// owns it, has none, as its contract keys it apart from any lookup
    #[serde(default)]
    pub stored_sets: StoredSets,
    /// Time the generator took; zero for a recorded generation
    #[serde(skip)]
    pub seconds: f64,
    /// What the files this run wrote held before it (`--io-record`), for a second run over
    /// the same inputs to replay
    #[serde(skip)]
    pub io_record: Option<PathBuf>,
}

/// This `warpspec` executable's absolute path, which hosts the built-in generator and keys
/// cached generations
pub fn locate() -> Result<PathBuf, Stop> {
    let exe = std::env::current_exe().map_err(|e| {
        Stop::new(
            StopKind::Usage,
            format!("locate current warpspec binary: {e}"),
        )
    })?;
    std::path::absolute(&exe)
        .map_err(|e| Stop::new(StopKind::Usage, format!("{}: {e}", exe.display())))
}

/// The lock file `warpspec upgrade` holds exclusively in an install directory while it
/// replaces the binary there
pub const UPGRADE_LOCK: &str = ".warpspec-upgrade.lock";

/// The built-in generator pinned for one check: holds this executable's path and identity
/// (for input cache keys and cancellable `warpspec __gen` subprocesses) and a shared hold on
/// the install directory's upgrade lock so `warpspec upgrade` waits until the check finishes
#[derive(Clone, Debug)]
pub struct Generator {
    path: PathBuf,
    /// `cache::file_identity` of `path` when the check started
    identity: String,
    /// A shared hold on the upgrade lock in this executable's directory, which keeps
    /// `warpspec upgrade` from replacing it until every clone is dropped; none where that
    /// directory has no lock file and this check cannot create one
    _hold: Option<std::sync::Arc<std::fs::File>>,
}

impl Generator {
    /// Pins this `warpspec` executable and its built-in generator for one check
    pub fn pin() -> Result<Self, Stop> {
        let path = locate()?;
        let before = crate::cache::file_identity(&path);
        // held before verifying and reading the final identity, so an upgrade either finished
        // first (detected below) or waits until this check finishes
        let hold = path
            .parent()
            .and_then(|dir| upgrade_hold(dir, true))
            .map(std::sync::Arc::new);
        verify_running_exe(&path, before.as_deref())?;
        let identity = crate::cache::file_identity(&path)
            .ok_or_else(|| Stop::new(StopKind::Usage, format!("read {}", path.display())))?;
        Ok(Self {
            path,
            identity,
            _hold: hold,
        })
    }

    /// This `warpspec` executable's absolute path
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Stops when the file at `self.path` is no longer the running binary this check pinned
    /// (checked around cancellable `warpspec __gen` subprocesses)
    pub fn verify(&self) -> Result<(), Stop> {
        if crate::cache::file_identity(&self.path).as_deref() == Some(self.identity.as_str())
            && matches_running_exe(&self.path)
        {
            return Ok(());
        }
        Err(Stop::new(
            StopKind::Usage,
            format!(
                "{} changed while the check ran, so a speculative generator subprocess could not confirm it matched this warpspec",
                self.path.display()
            ),
        )
        .with_hint("run the check again once the install or upgrade that replaced it is done"))
    }
}

/// Whether `exe` on disk still names the binary mapped into this running process:
/// - Linux compares `(dev, ino)` against `/proc/self/exe`
/// - macOS queries `PROC_PIDREGIONPATHINFO` for this executable's mapped text vnode `(dev, ino)`
/// - Windows opens the mapped section's live NT path (`K32GetMappedFileNameW` via
///   `\\?\GLOBALROOT`) and `exe`, comparing `(dwVolumeSerialNumber, nFileIndexHigh,
///   nFileIndexLow)` via `GetFileInformationByHandle`
/// - Other platforms fail closed rather than trusting an unverified path
pub fn matches_running_exe(exe: &Path) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        match (std::fs::metadata("/proc/self/exe"), std::fs::metadata(exe)) {
            (Ok(running), Ok(installed)) => {
                running.dev() == installed.dev() && running.ino() == installed.ino()
            }
            _ => false,
        }
    }
    #[cfg(target_os = "macos")]
    {
        use std::ffi::{c_int, c_void};
        use std::os::unix::fs::MetadataExt;

        // mirrors `struct proc_regioninfo` and `struct proc_regionwithpathinfo` in <sys/proc_info.h>
        const PROC_PIDREGIONPATHINFO: c_int = 8;
        #[repr(C)]
        struct ProcRegionInfo {
            _pri_protection: u32,
            _pri_max_protection: u32,
            _pri_inheritance: u32,
            _pri_flags: u32,
            _pri_offset: u64,
            _pri_behavior: u32,
            _pri_user_wired_count: u32,
            _pri_user_tag: u32,
            _pri_pages_resident: u32,
            _pri_pages_shared_now_private: u32,
            _pri_pages_swapped_out: u32,
            _pri_pages_dirtied: u32,
            _pri_ref_count: u32,
            _pri_shadow_depth: u32,
            _pri_share_mode: u32,
            _pri_private_pages_resident: u32,
            _pri_shared_pages_resident: u32,
            _pri_obj_id: u32,
            _pri_depth: u32,
            pri_address: u64,
            pri_size: u64,
        }
        #[repr(C)]
        struct ProcRegionWithPathInfo {
            prp_prinfo: ProcRegionInfo,
            prp_vip: libc::vnode_info_path,
        }
        const _: () = assert!(std::mem::size_of::<ProcRegionInfo>() == 96);

        let Ok(installed) = std::fs::metadata(exe) else {
            return false;
        };
        let addr = matches_running_exe as *const () as usize as u64;
        let mut info = std::mem::MaybeUninit::<ProcRegionWithPathInfo>::zeroed();
        let size = std::mem::size_of::<ProcRegionWithPathInfo>() as c_int;
        // SAFETY: info is a zeroed buffer of size `size` matching PROC_PIDREGIONPATHINFO
        let n = unsafe {
            libc::proc_pidinfo(
                libc::getpid(),
                PROC_PIDREGIONPATHINFO,
                addr,
                info.as_mut_ptr().cast::<c_void>(),
                size,
            )
        };
        if n < size {
            return false;
        }
        // SAFETY: proc_pidinfo populated the full ProcRegionWithPathInfo struct
        let info = unsafe { info.assume_init() };
        let start = info.prp_prinfo.pri_address;
        let end = start.saturating_add(info.prp_prinfo.pri_size);
        if addr < start || addr >= end {
            return false;
        }
        let stat = info.prp_vip.vip_vi.vi_stat;
        stat.vst_ino != 0
            && stat.vst_dev == installed.dev() as u32
            && stat.vst_ino == installed.ino()
    }
    #[cfg(windows)]
    {
        use std::ffi::c_void;
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};

        use windows_sys::Win32::Foundation::{HANDLE, INVALID_HANDLE_VALUE};
        use windows_sys::Win32::Storage::FileSystem::{
            BY_HANDLE_FILE_INFORMATION, CreateFileW, FILE_ATTRIBUTE_NORMAL, FILE_SHARE_DELETE,
            FILE_SHARE_READ, FILE_SHARE_WRITE, GetFileInformationByHandle, OPEN_EXISTING,
        };
        use windows_sys::Win32::System::ProcessStatus::K32GetMappedFileNameW;
        use windows_sys::Win32::System::Threading::GetCurrentProcess;

        fn file_id(handle: HANDLE) -> Option<(u32, u32, u32)> {
            let mut info = BY_HANDLE_FILE_INFORMATION::default();
            // SAFETY: handle is open and info points to valid storage
            let ok = unsafe { GetFileInformationByHandle(handle, &raw mut info) };
            if ok == 0 || (info.nFileIndexHigh == 0 && info.nFileIndexLow == 0) {
                return None;
            }
            Some((
                info.dwVolumeSerialNumber,
                info.nFileIndexHigh,
                info.nFileIndexLow,
            ))
        }

        let mapped = {
            let mut cap = 512usize;
            let addr = matches_running_exe as *const () as *const c_void;
            loop {
                let mut buf = vec![0u16; cap];
                // SAFETY: GetCurrentProcess returns the current-process pseudo-handle, addr points
                // into this executable's mapped text section, and buf holds cap UTF-16 code units
                let len = unsafe {
                    K32GetMappedFileNameW(
                        GetCurrentProcess(),
                        addr,
                        buf.as_mut_ptr(),
                        buf.len() as u32,
                    )
                } as usize;
                if len == 0 {
                    return false;
                }
                if len < buf.len() - 1 {
                    buf.truncate(len);
                    break buf;
                }
                if cap >= 32_768 {
                    return false;
                }
                cap *= 2;
            }
        };

        // K32GetMappedFileNameW returns an NT device path (`\Device\HarddiskVolumeX\...`), which
        // Win32 CreateFileW opens through `\\?\GLOBALROOT`
        let mut globalroot: Vec<u16> = r"\\?\GLOBALROOT".encode_utf16().collect();
        globalroot.extend_from_slice(&mapped);
        globalroot.push(0);

        let share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
        // SAFETY: globalroot is NUL-terminated UTF-16; access 0 queries metadata without blocking
        let raw_running = unsafe {
            CreateFileW(
                globalroot.as_ptr(),
                0,
                share,
                std::ptr::null(),
                OPEN_EXISTING,
                FILE_ATTRIBUTE_NORMAL,
                std::ptr::null_mut(),
            )
        };
        if raw_running.is_null() || raw_running == INVALID_HANDLE_VALUE {
            return false;
        }
        // SAFETY: raw_running is a valid handle newly opened by CreateFileW
        let running_handle = unsafe { OwnedHandle::from_raw_handle(raw_running) };

        let Ok(installed_file) = std::fs::File::open(exe) else {
            return false;
        };

        let Some(running_id) = file_id(running_handle.as_raw_handle() as HANDLE) else {
            return false;
        };
        let Some(installed_id) = file_id(installed_file.as_raw_handle() as HANDLE) else {
            return false;
        };
        running_id == installed_id
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        let _ = exe;
        false
    }
}

/// Verifies after acquiring the install lock that this running `warpspec` process is still
/// the binary installed at `exe`. If an upgrade replaced it while this process started or
/// waited on the lock, stop rather than keying cached generations on the replacement binary's
/// digest or spawning the replacement for `warpspec __gen`
fn verify_running_exe(exe: &Path, before: Option<&str>) -> Result<(), Stop> {
    let same_path_identity =
        before.is_some() && crate::cache::file_identity(exe).as_deref() == before;
    if same_path_identity && matches_running_exe(exe) {
        return Ok(());
    }
    Err(Stop::new(
        StopKind::Usage,
        format!(
            "{} was replaced before this check acquired the upgrade lock, so this warpspec no longer matches the installed binary",
            exe.display()
        ),
    )
    .with_hint("run the check again with the installed warpspec"))
}

/// The generator of a whole check, pinned when the check first needs it and reused by every
/// run the check makes after
#[derive(Debug)]
pub struct CheckGenerator {
    pinned: Option<Generator>,
    pub(crate) effects: std::sync::Arc<crate::effects::CheckEffects>,
    pub(crate) startup: Option<(serde_json::Value, Vec<String>)>,
}

impl CheckGenerator {
    /// Starts a check with no authoritative owner
    pub fn new(after: warpspec_abi::effect_gate::AfterSearch) -> Result<Self, Stop> {
        Ok(Self {
            pinned: None,
            effects: crate::effects::CheckEffects::new(after)?,
            startup: None,
        })
    }

    /// The check's generator, pinning it ([`Generator::pin`]) on first use
    pub fn get(&mut self) -> Result<Generator, Stop> {
        if let Some(g) = &self.pinned {
            return Ok(g.clone());
        }
        let g = Generator::pin()?;
        self.pinned = Some(g.clone());
        Ok(g)
    }
}

/// A shared lock on `dir`'s upgrade lock file: an existing one, or for the install this
/// warpspec runs from (`create`), one this check creates. A lock file that cannot be opened
/// or locked leaves the check without a hold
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
        refusal: said.refusal,
        prints: said.prints,
        effects: said.effects,
        withheld: said.withheld,
        init_cut: said.init_cut,
    })
}

/// A generator run that failed: why, and what the ASSUMEs and constants printed and did
/// before the one that failed, as TLC prints and does it before stopping
#[derive(Debug)]
pub struct Failed {
    /// A completed generator's refusal, safe to report while racing the interpreter
    pub refusal: Option<String>,
    // boxed, as a verdict is large and the failure is the rare path
    pub verdict: Box<Verdict>,
    pub prints: Vec<String>,
    pub effects: Effects,
    /// Whether `--no-effects` refused a process, or a write before one, that the run
    /// needed the result of, so a run that performs the effects may get further
    pub withheld: bool,
    /// What Init left out before failing, such as a CONSTRAINT error that hides an initial
    /// invariant check in `--simulate`
    pub init_cut: InitCut,
}

impl From<Verdict> for Failed {
    fn from(verdict: Verdict) -> Self {
        Failed {
            verdict: Box::new(verdict),
            refusal: None,
            prints: Vec::new(),
            effects: Effects::default(),
            withheld: false,
            init_cut: InitCut::default(),
        }
    }
}

/// What a generator run said of the constants on stderr, whether it fails or not
#[derive(Default)]
struct Said {
    refusal: Option<String>,
    prints: Vec<String>,
    effects: Effects,
    withheld: bool,
    init_cut: InitCut,
}

/// An interrupted child or a withheld effect cannot establish that a model was refused
fn confirmed_refusal(
    verdict: &Verdict,
    meta: &GenMeta,
    exit: Option<i32>,
    cancel: Option<&crate::proc::Cancel>,
) -> Option<String> {
    let GenFailure::Other(message) = meta.failure.as_ref()? else {
        return None;
    };
    (matches!(verdict, Verdict::Stopped(stop) if stop.kind == StopKind::Generation)
        && meta.finished
        && exit? != 0
        && !meta.withheld
        && meta
            .effects
            .as_ref()?
            .iter()
            .all(|effect| matches!(effect, Effect::Reads(_)))
        && !cancel.is_some_and(crate::proc::Cancel::cancelled))
    .then(|| message.clone())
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
    let mut args = vec![
        OsString::from("warpspec-gen"),
        spec.as_os_str().to_os_string(),
        cfg.as_os_str().to_os_string(),
        out.as_os_str().to_os_string(),
    ];
    match flags.ints {
        Ints::Default => {}
        Ints::Bits(bits) => {
            args.push(OsString::from("--int-bits"));
            args.push(OsString::from(bits.to_string()));
        }
        Ints::Tlc => {
            args.push(OsString::from("--tlc-ints"));
        }
    }
    if let Some(words) = flags.seq_words {
        args.push(OsString::from("--seq-words"));
        args.push(OsString::from(words.to_string()));
    }
    if flags.seq_cap_room {
        args.push(OsString::from("--seq-cap-room"));
    }
    if let Some(cap) = flags.set_cap {
        args.push(OsString::from("--set-cap"));
        args.push(OsString::from(cap.to_string()));
    }
    if flags.skip_liveness {
        args.push(OsString::from("--skip-liveness"));
    }
    if let Some(mb) = flags.max_code_mb {
        args.push(OsString::from("--max-code-mb"));
        args.push(OsString::from(mb.to_string()));
    }
    if let Some(n) = flags.max_temps {
        args.push(OsString::from("--max-temps"));
        args.push(OsString::from(n.to_string()));
    }
    match flags.init {
        InitStates::Distinct => {}
        InitStates::All => {
            args.push(OsString::from("--all-init"));
        }
        InitStates::Emitted => {
            args.push(OsString::from("--emitted-init"));
        }
    }
    flags.jvm_properties.push_args(&mut args);
    if flags.after_assigned == AfterAssigned::Walk {
        args.push(OsString::from("--no-assigned-shortcut"));
    }
    if let Some(n) = flags.max_set_size
        && n != warpspec_interp::DEFAULT_MAX_SET_SIZE
    {
        args.push(OsString::from("--max-set-size"));
        args.push(OsString::from(n.to_string()));
    }
    push_run_settings(&mut args, flags);
    let record = match effects {
        EffectMode::Perform => None,
        EffectMode::Record(r) => {
            let _ = std::fs::remove_file(r);
            args.push(OsString::from("--io-record"));
            args.push(r.as_os_str().to_os_string());
            Some(r.as_path())
        }
        EffectMode::Skip { replay, record } => {
            args.push(OsString::from("--no-effects"));
            if let Some(r) = replay {
                args.push(OsString::from("--io-replay"));
                args.push(r.as_os_str().to_os_string());
            }
            record.as_deref().inspect(|r| {
                let _ = std::fs::remove_file(r);
                args.push(OsString::from("--io-record"));
                args.push(r.as_os_str().to_os_string());
            })
        }
    };
    // TLC resolves relative paths for IOUtils, Json and CSV against the working directory
    if let Ok(cwd) = std::env::current_dir() {
        args.push(OsString::from("--io-dir"));
        args.push(cwd.into_os_string());
    }
    if let Some(g) = gpu {
        args.push(OsString::from("--gpu-eligibility"));
        args.push(g.as_os_str().to_os_string());
    }
    if let Some((l, p)) = lowering {
        let flag = match l {
            Lowering::Msl => "--emit-msl",
            Lowering::Cuda => "--emit-cuda",
            Lowering::Lir => "--emit-lir",
        };
        args.push(OsString::from(flag));
        args.push(p.as_os_str().to_os_string());
    }
    for lib in absolute(&flags.lib_first) {
        args.push(OsString::from("--lib-first"));
        args.push(lib.into_os_string());
    }
    for lib in lib_dirs(flags, bundled) {
        args.push(OsString::from("--lib"));
        args.push(lib.into_os_string());
    }
    for p in &flags.postconditions {
        args.push(OsString::from("--postcondition"));
        args.push(OsString::from(p.to_string()));
    }
    for m in &flags.parsed_modules {
        args.push(OsString::from("--parse-module"));
        args.push(OsString::from(m));
    }

    let start = Instant::now();
    let (meta, ok, exit_code, stderr) = if let Some(c) = cancel {
        // cancellable speculative generation runs in a `warpspec __gen` child so `Speculative::drop`
        // can terminate it immediately with OS-level process-group cancellation
        let bin = generator.path();
        generator.verify()?;
        let meta_file = MetaFile::beside(out)?;
        let mut cmd = Command::new(bin);
        cmd.arg("__gen")
            .args(&args[1..])
            .arg("--meta-out")
            .arg(&meta_file.path)
            .current_dir(spec_dir(spec))
            .env("RUST_BACKTRACE", "0")
            .env("RUST_LIB_BACKTRACE", "0");
        pass_backtrace_ioenv(&mut cmd);
        let output = crate::proc::output_until(&mut cmd, c)
            .map_err(|e| Stop::new(StopKind::Usage, format!("run {} __gen: {e}", bin.display())))?;
        let meta = meta_file.read(bin)?;
        generator.verify()?;
        (
            meta,
            output.status.success(),
            output.status.code(),
            output.stderr,
        )
    } else {
        let out = warpspec_gen::run_in_process(&args);
        (
            out.meta,
            out.exit_code.is_none(),
            out.exit_code,
            out.stderr.into_bytes(),
        )
    };
    let seconds = start.elapsed().as_secs_f64();

    // a failed run names what it printed and did before it stopped, as a finished one does
    *said = Said {
        refusal: None,
        prints: meta.prints.clone(),
        effects: Effects::of(meta.effects.clone()),
        withheld: meta.withheld,
        init_cut: meta.init_cut,
    };
    if !ok {
        let verdict = generator_failure(&meta, &stderr, exit_code);
        said.refusal = confirmed_refusal(&verdict, &meta, exit_code, cancel);
        return Err(Box::new(verdict));
    }

    // a generator that wrote its model names how the model reads the variables' sets
    let stored_sets = meta.stored_sets.ok_or_else(|| {
        Stop::new(
            StopKind::Generation,
            "the generator wrote a model without how it holds the variables' sets",
        )
    })?;
    let summary = meta.summary.map(|s| s.to_string());
    let gpu_blockers = gpu.map(eligibility::read).transpose()?;
    let lowered = match lowering {
        // a successful lowering always has both files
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
    Ok(Generated {
        runner: meta
            .runner
            .ok_or_else(|| Stop::new(StopKind::Generation, "missing model runner metadata"))?,
        digest: hex(&Sha256::digest(&source)),
        notes: meta.notes,
        summary,
        gpu_blockers,
        lowered,
        prints: said.prints.clone(),
        effects: said.effects.clone(),
        actions: meta.actions,
        under_symmetry: meta.symmetry_liveness,
        init_cut: meta.init_cut,
        sites: meta.sites,
        no_next_action: meta.no_next_action,
        stored_sets,
        seconds,
        io_record: record.filter(|r| r.is_file()).map(Path::to_path_buf),
    })
}

/// Where a cancellable `warpspec __gen` run writes its `--meta-out` record: beside its
/// output, so it shares that output's scratch directory and lifetime
struct MetaFile {
    path: PathBuf,
}

impl MetaFile {
    /// The record's path for a run writing `out`, with any earlier run's record removed
    fn beside(out: &Path) -> Result<Self, Stop> {
        let mut name = out.file_name().unwrap_or_default().to_os_string();
        name.push(".meta.json");
        let path = out.with_file_name(name);
        match std::fs::remove_file(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(Stop::new(
                    StopKind::Usage,
                    format!("remove {}: {e}", path.display()),
                ));
            }
        }
        Ok(Self { path })
    }

    /// Reads the record written by `warpspec __gen`
    fn read(&self, bin: &Path) -> Result<GenMeta, Stop> {
        let text = std::fs::read_to_string(&self.path).ok();
        let _ = std::fs::remove_file(&self.path);
        let value = text
            .as_deref()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(t).ok());
        let found = value
            .as_ref()
            .and_then(|v| v.get("contract"))
            .and_then(serde_json::Value::as_u64);
        let want = warpspec_trace::GENERATOR_CONTRACT;
        if found == Some(u64::from(want)) {
            let meta = value
                .map(serde_json::from_value::<GenMeta>)
                .and_then(Result::ok)
                .ok_or_else(|| {
                    Stop::new(
                        StopKind::Generation,
                        format!(
                            "{} __gen wrote a --meta-out record that does not parse",
                            bin.display()
                        ),
                    )
                })?;
            if meta.abi_hash != warpspec_abi::ABI_SCHEMA_HASH {
                return Err(Stop::new(
                    StopKind::Generation,
                    format!(
                        "{} __gen wrote ABI schema hash {:#x}, expected {:#x}",
                        bin.display(),
                        meta.abi_hash,
                        warpspec_abi::ABI_SCHEMA_HASH
                    ),
                ));
            }
            return Ok(meta);
        }
        Err(Stop::new(
            StopKind::Generation,
            format!(
                "{} __gen exited without a valid contract {want} --meta-out record",
                bin.display()
            ),
        ))
    }
}

/// Gives a subprocess `warpspec __gen` the caller's original `RUST_BACKTRACE` values so
/// `IOEnv` sees them instead of the quieter `0` set on the subprocess
fn pass_backtrace_ioenv(cmd: &mut Command) {
    for k in ["RUST_BACKTRACE", "RUST_LIB_BACKTRACE"] {
        cmd.arg("--ioenv").arg(match std::env::var_os(k) {
            Some(v) => format!("{k}={}", v.to_string_lossy()),
            None => k.to_string(),
        });
    }
}

/// What the generator evaluates over a finished check, from what the check printed
#[derive(Debug)]
pub enum After<'a> {
    /// The trace states through the cfg's ALIAS (`--eval-alias`)
    Alias,
    /// The cfg's POSTCONDITIONs over the run's counts and counterexample (`--eval-postcondition`)
    Finalizer(warpspec_gen::Finalizer<'a>),
    /// Search-time witness evaluation has no permission to change the world
    Witness,
    /// Under `--tlc-ints`, the error TLC raises at a counterexample's last state
    /// (`--explain-error`, see gen/src/explain.rs)
    Explain,
}

/// The inputs a check generated its model from, which evaluate TLC's integer errors, the
/// cfg's ALIAS and its POSTCONDITIONs once the check is done
#[derive(Clone, Debug)]
pub struct AfterCheck {
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub flags: GenFlags,
    pub bundled: crate::runtime::Bundled,
    pub cache: crate::cache::Cache,
    /// The I/O record of the generation that checked the model (`--io-record`), whose
    /// processes the POSTCONDITIONs' replay of the ASSUMEs reads instead of running again,
    /// parsed once as the check reads it
    pub assumed_io: Option<serde_json::Value>,
    /// The completed interpreter run supplies both startup draws and field order
    pub interpreted: Option<warpspec_interp::ReplayInputs>,
    /// How the model the check ran holds the sets its variables store, which the evaluations
    /// read a printed state through; None where no generation settled them, as for tier 0
    pub stored_sets: Option<StoredSets>,
    /// Final numeric TLC registers (`TLCSet`/`TLCGet`) after search and recovery,
    /// as TLA+ text, for `POSTCONDITION` evaluation when the engine retained them
    pub regs: Option<std::collections::BTreeMap<i64, String>>,
}

/// Why an evaluation after the check gave no answer
#[derive(Debug)]
pub enum EvalFailure {
    /// The generator could not answer for this check; the check stops rather than risking a
    /// wrong answer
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
    /// Supply every after-check evaluation with the same startup observations
    pub fn startup_request(&self, request: &mut serde_json::Value) {
        if let Some(record) = &self.assumed_io {
            request["assumed_io"] = record.clone();
        }
        if let Some(run) = &self.interpreted {
            request["startup_draws"] = serde_json::json!(run.draws);
            request["replay_names"] = serde_json::json!(run.names);
        }
    }

    /// Evaluates `what` over the request in `input`, writing the result into `out`, or says
    /// why it could not
    pub fn eval(&self, what: After<'_>, input: &Path, out: &Path) -> Result<(), EvalFailure> {
        let mut args = vec![
            OsString::from("warpspec-gen"),
            self.spec.as_os_str().to_os_string(),
            self.cfg.as_os_str().to_os_string(),
            out.as_os_str().to_os_string(),
            OsString::from(match what {
                After::Alias | After::Finalizer(warpspec_gen::Finalizer::Replay(..)) => {
                    "--eval-alias"
                }
                After::Finalizer(warpspec_gen::Finalizer::Post(..)) | After::Witness => {
                    "--eval-postcondition"
                }
                After::Explain => "--explain-error",
            }),
            input.as_os_str().to_os_string(),
        ];
        // each evaluates as the generation that checked the model did: with its integers, its
        // staging and set-size limits, and reading files and the environment
        if self.flags.ints == Ints::Tlc {
            args.push(OsString::from("--tlc-ints"));
        }
        if let Some(n) = self.flags.max_temps {
            args.push(OsString::from("--max-temps"));
            args.push(OsString::from(n.to_string()));
        }
        if let Some(n) = self.flags.max_set_size
            && n != warpspec_interp::DEFAULT_MAX_SET_SIZE
        {
            args.push(OsString::from("--max-set-size"));
            args.push(OsString::from(n.to_string()));
        }
        push_run_settings(&mut args, &self.flags);
        self.flags.jvm_properties.push_args(&mut args);
        if let Ok(cwd) = std::env::current_dir() {
            args.push(OsString::from("--io-dir"));
            args.push(cwd.into_os_string());
        }
        for lib in absolute(&self.flags.lib_first) {
            args.push(OsString::from("--lib-first"));
            args.push(lib.into_os_string());
        }
        let bundled_dir = self.bundled.modules_dir();
        for lib in lib_dirs(&self.flags, &bundled_dir) {
            args.push(OsString::from("--lib"));
            args.push(lib.into_os_string());
        }
        for p in &self.flags.postconditions {
            args.push(OsString::from("--postcondition"));
            args.push(OsString::from(p.to_string()));
        }
        for m in &self.flags.parsed_modules {
            args.push(OsString::from("--parse-module"));
            args.push(OsString::from(m));
        }
        let res = match what {
            After::Finalizer(phase) => {
                if matches!(phase, warpspec_gen::Finalizer::Replay(..)) {
                    args.push(OsString::from("--no-effects"));
                }
                warpspec_gen::run_finalizers(&args, phase)
            }
            After::Alias | After::Witness | After::Explain => {
                args.push(OsString::from("--no-effects"));
                warpspec_gen::run_in_process(&args)
            }
        };
        if res.meta.withheld {
            return Err(EvalFailure::Generator(Stop::new(
                StopKind::Generation,
                match res.meta.failure {
                    Some(GenFailure::Other(reason) | GenFailure::DrawReplay(reason)) => reason,
                    _ => "cannot reproduce external effects during trace evaluation".into(),
                },
            )));
        }
        if res.exit_code.is_none() {
            return Ok(());
        }
        if let Some(GenFailure::DrawReplay(reason)) = res.meta.failure {
            return Err(EvalFailure::Generator(Stop::new(
                StopKind::Generation,
                reason,
            )));
        }
        Err(EvalFailure::Failed(
            match generator_failure(&res.meta, res.stderr.as_bytes(), res.exit_code) {
                Verdict::Stopped(s) => s.message,
                v => format!("{v:?}"),
            },
        ))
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
            &warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes(),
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
    if !matches_running_exe(bin) {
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
            "{:?} {:?} {} {:?} {} {:?} {:?} {} {:?} {:?} {:?} {:?} {} {:?} {} {} {} {:?} {:?} {:?}",
            flags.ints,
            flags.seq_words,
            flags.seq_cap_room,
            flags.set_cap,
            flags.skip_liveness,
            flags.init,
            flags.after_assigned,
            max_set_size,
            flags.postconditions,
            flags.parsed_modules,
            flags.seed,
            flags.simulate,
            flags.dfid,
            flags.fp.map(FpIndex::get),
            flags.workers.get(),
            flags.no_deadlock,
            flags.generate_spec_te,
            flags.jvm_properties,
            flags.max_code_mb,
            flags.max_temps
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
        let mut classes = Vec::new();
        match std::fs::read_dir(&dir) {
            Ok(rd) => {
                for entry in rd {
                    let path = entry.ok()?.path();
                    if path
                        .extension()
                        .is_some_and(|e| e.eq_ignore_ascii_case("class"))
                    {
                        if path.is_file() {
                            classes.push(path);
                        }
                        continue;
                    }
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
        classes.sort();
        part(&(classes.len() as u64).to_le_bytes());
        for c in classes {
            part(c.file_name()?.as_encoded_bytes());
        }
        let has_tlc_overrides = dir
            .join("tlc2")
            .join("overrides")
            .join("TLCOverrides.class")
            .is_file();
        part(&[u8::from(has_tlc_overrides)]);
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
/// ([`Generated::lowered`])
pub fn lowering_hash(desc: &Path, lir: &Path) -> Result<String, String> {
    let read = |p: &Path, e: std::io::Error| format!("read the CPU lowering {}: {e}", p.display());
    let desc_file = std::fs::File::open(desc).map_err(|e| read(desc, e))?;
    let lir_file = std::fs::File::open(lir).map_err(|e| read(lir, e))?;
    lowering_hash_files(desc_file, lir_file)
        .map_err(|e| format!("hash the CPU lowering {}: {e}", desc.display()))
}

/// Streams the lowering digest from the open description `desc` and IR `lir`, so a large
/// IR is never held in memory whole
pub fn lowering_hash_files(desc: std::fs::File, lir: std::fs::File) -> std::io::Result<String> {
    let mut h = Sha256::new();
    // each file's length first, so no two pairs hash alike
    hash_sized(&mut h, desc)?;
    h.update(b"lir");
    hash_sized(&mut h, lir)?;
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
    use crate::outcome::EvalError;
    use sha2::{Digest, Sha256};

    use super::{
        Effect, GenFailure, GenMeta, Verdict, confirmed_refusal, generator_failure, hex,
        lowering_hash, matches_running_exe,
    };

    #[test]
    fn a_refusal_requires_a_completed_uncancelled_run_without_skipped_effects() {
        let mut meta = GenMeta {
            finished: true,
            failure: Some(GenFailure::Other("unbounded queue".into())),
            effects: Some(Vec::new()),
            ..GenMeta::started()
        };
        let cancel = crate::proc::Cancel::default();
        let verdict = generator_failure(&meta, b"", Some(1));
        let reason = |meta: &GenMeta| confirmed_refusal(&verdict, meta, Some(1), Some(&cancel));
        assert_eq!(reason(&meta).as_deref(), Some("unbounded queue"));
        assert_eq!(confirmed_refusal(&verdict, &meta, None, None), None);
        meta.finished = false;
        assert_eq!(reason(&meta), None);
        meta.finished = true;
        meta.effects = Some(vec![Effect::Prints]);
        assert_eq!(reason(&meta), None);
        meta.effects = Some(Vec::new());
        cancel.cancel();
        assert_eq!(reason(&meta), None);
    }

    #[test]
    fn a_refusal_excludes_tlc_integer_errors_in_init() {
        let meta = GenMeta {
            finished: true,
            failure: Some(GenFailure::InitInteger(
                warpspec_trace::gen_meta::IntError::Overflow {
                    computing: "2147483647 + 1".into(),
                },
            )),
            effects: Some(Vec::new()),
            ..GenMeta::started()
        };
        let verdict = generator_failure(&meta, b"", Some(1));
        assert!(matches!(
            verdict,
            Verdict::Error(EvalError::Int {
                at: crate::outcome::OverflowAt::Init,
                ..
            })
        ));
        assert_eq!(confirmed_refusal(&verdict, &meta, Some(1), None), None);
    }

    /// The digest of reading both files whole: each length, then its bytes, the IR's after a
    /// `lir` tag
    fn whole_digest(desc: &[u8], lir: &[u8]) -> String {
        let mut h = Sha256::new();
        h.update((desc.len() as u64).to_le_bytes());
        h.update(desc);
        {
            let bytes = lir;
            h.update(b"lir");
            h.update((bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        }
        hex(&h.finalize())
    }

    /// Streaming an IR many read chunks long gives the digest reading it whole does, and a
    /// missing module is not a cacheable lowering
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
        assert_eq!(with_ir, whole_digest(desc_bytes, &lir_bytes));

        std::fs::write(&lir, b"").expect("empty model.lir");
        let empty_ir = lowering_hash(&desc, &lir).expect("hash the lowering");
        assert_eq!(empty_ir, whole_digest(desc_bytes, b""));

        std::fs::remove_file(&lir).expect("remove model.lir");
        assert!(lowering_hash(&desc, &lir).is_err());
        assert_ne!(with_ir, empty_ir);
    }

    #[test]
    fn matches_running_exe_distinguishes_running_binary_from_other_file() {
        let running = std::env::current_exe().expect("current_exe");
        assert!(matches_running_exe(&running));

        let dir = tempfile::tempdir().expect("a temporary directory");
        let other = dir.path().join("other-exe");
        std::fs::write(&other, b"not the running binary").expect("write other file");
        assert!(!matches_running_exe(&other));
        assert!(!matches_running_exe(&dir.path().join("missing")));
    }
}
