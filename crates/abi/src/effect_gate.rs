//! Single-writer ownership of a check's external effects: TLC's prints, the files its IOUtils,
//! CBOR, CSV and Json operators write, and the processes IOUtils starts
//!
//! TLC evaluates its startup (constant definitions and `ASSUME`s) once, so each of startup's
//! effects happens once. A check may run a cold tier-0 probe beside its own machine, and the
//! gate decides which of the two owns the check:
//!
//! - [`LiveExecutionPhase`] holds the owner. The gate grants the check once, to the check's own
//!   run ([`EffectGate::grant_live`]) or to an adopted probe
//!   ([`EffectGate::adopt_speculative`]). Its [`LiveAuthority`] names the gate that issued it,
//!   is neither `Clone` nor `Copy`, and is consumed by the run's end, so two owners never coexist
//! - A [`ProbeLedger`] can only record refusals. A [`SpeculativeLedger`] can also record private
//!   register writes, buffered prints and reads. Neither can cause an effect. Completion
//!   consumes either ledger, and only [`can_reuse_speculative`] turns the completed ledger into
//!   a [`SpeculativeReuseProof`], and only when nothing was skipped, so the check never adopts a
//!   run that left out an effect
//! - World effects ([`WorldEffect`]) happen only under a permit the gate issues to the owner.
//!   [`StartupPhase`] commits startup's once. The writes a search reserves
//!   ([`SearchAuthority::reserve_write`]) wait until the run ends with a verdict and
//!   [`EffectGate::verify_writes`] has checked the whole batch
//!
//! A ledger records nothing once completed, and a proof cannot be copied:
//!
//! ```compile_fail,E0382
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
//! let mut ledger = gate.speculative_ledger(SpeculativeRun::Generation);
//! let done = ledger.complete(StartupOutcome::Evaluated);
//! ledger.record(EffectEvent::External(ExternalEffect::Print));
//! ```
//!
//! ```compile_fail,E0599
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
//! let ledger = gate.speculative_ledger(SpeculativeRun::Generation);
//! let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap();
//! let copy = proof.clone();
//! ```

use core::fmt;
use core::marker::PhantomData;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicU32, Ordering};

use crate::effect::DeniedEffect;

/// Permission for one file write by the running owner
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _ = WorldWritePermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: WorldWritePermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: WorldWritePermit<'_>) { let _pair = (p, p); }
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn speculative(l: &mut SpeculativeLedger) { let _ = l.authorize_write(); }
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn speculative(g: &mut EffectGate, l: &SpeculativeLedger) { let _ = g.authorize_write(l); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct WorldWritePermit<'a>(PhantomData<&'a mut EffectGate>);

/// Permission for one process launch by the running owner
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _ = ProcessPermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ProcessPermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ProcessPermit<'_>) { let _pair = (p, p); }
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn speculative(l: &mut SpeculativeLedger) { let _ = l.authorize_process(); }
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn speculative(g: &mut EffectGate, l: &SpeculativeLedger) { let _ = g.authorize_process(l); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct ProcessPermit<'a>(PhantomData<&'a mut EffectGate>);

/// Permission for one print into the running owner's private output
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _ = PrintPermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: PrintPermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: PrintPermit<'_>) { let _pair = (p, p); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct PrintPermit<'a>(PhantomData<&'a mut EffectGate>);

impl PrintPermit<'_> {
    /// Transfer one line to the running evaluator's private output
    pub fn buffer<T>(self, output: &mut impl Extend<T>, line: T) {
        output.extend(core::iter::once(line));
    }
}

/// What the gate has a new owner do about startup
///
/// A grant alone cannot issue a permit. Use [`EffectGate::begin_startup`] to receive the
/// handle, then consume it to enter the search
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn skip(gate: &mut EffectGate, grant: LiveGrant) {
///     let _ = gate.authorize_write(&grant.authority);
/// }
/// ```
#[must_use]
#[non_exhaustive]
#[derive(Debug, PartialEq, Eq)]
pub enum StartupHandle {
    /// Evaluate startup, causing its effects
    Perform(LiveStartup),
}

/// A live owner evaluating startup before its commit
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn twice(startup: LiveStartup, gate: &mut EffectGate) {
///     let _search = startup.commit_startup(gate).unwrap();
///     let _again = startup.commit_startup(gate);
/// }
/// ```
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub struct LiveStartup(LiveAuthority);

/// An owner that has completed startup
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub struct SearchAuthority(LiveAuthority);

/// The current phase of a live evaluation, including a failed startup
#[derive(Debug)]
pub enum RunHandle {
    /// Performing startup
    Startup(StartupHandle),
    /// Ready to search
    Search(SearchAuthority),
    /// A startup that cannot enter search
    Stopped(LiveAuthority),
}

impl RunHandle {
    /// Enter the startup phase of a new grant
    pub fn begin(gate: &mut EffectGate, grant: LiveGrant) -> Result<Self, EffectGateError> {
        gate.begin_startup(grant.authority)
            .map(Self::Startup)
            .map_err(|r| r.error)
    }

    /// Continue the startup and search already evaluated by the adopted run
    pub fn adopted(gate: &mut EffectGate, grant: LiveGrant) -> Result<Self, EffectGateError> {
        let LiveGrant { authority } = grant;
        gate.running(&authority)?;
        let outcome = match gate.startup {
            StartupPhase::Adopted(outcome) => outcome,
            StartupPhase::Pending | StartupPhase::InProgress => {
                return Err(EffectGateError::StartupNotCommitted);
            }
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        };
        gate.startup = StartupPhase::Committed(outcome.into());
        Ok(match outcome {
            StartupOutcome::Evaluated => Self::Search(SearchAuthority(authority)),
            StartupOutcome::Failed => Self::Stopped(authority),
        })
    }

    /// Complete the interpreter's startup before accepting any search effect
    pub fn evaluated(
        self,
        gate: &mut EffectGate,
        outcome: StartupOutcome,
    ) -> Result<Self, EffectGateError> {
        match (self, outcome) {
            (Self::Startup(StartupHandle::Perform(start)), StartupOutcome::Evaluated) => start
                .commit_startup(gate)
                .map(Self::Search)
                .map_err(|r| r.error),
            (Self::Startup(StartupHandle::Perform(start)), StartupOutcome::Failed) => {
                gate.commit(&start.0, outcome)?;
                Ok(Self::Stopped(start.0))
            }
            (search @ Self::Search(_), StartupOutcome::Evaluated) => Ok(search),
            (Self::Search(_), StartupOutcome::Failed) | (Self::Stopped(_), _) => {
                Err(EffectGateError::StartupAlreadyCommitted)
            }
        }
    }

    /// End this run. A verdict needs startup committed, and one TLC follows with its finalizers
    /// needs startup evaluated. A run that stops during startup commits it as unresolved
    pub fn end(self, gate: &mut EffectGate, ending: RunEnding) -> Result<(), EffectGateError> {
        let authority = match &self {
            Self::Startup(StartupHandle::Perform(startup)) => &startup.0,
            Self::Search(search) => &search.0,
            Self::Stopped(authority) => authority,
        };
        gate.running(authority)?;
        let owner = authority.owner();
        gate.live = match (&self, ending) {
            (Self::Startup(_), RunEnding::Unresolved) => {
                gate.startup = StartupPhase::Committed(StartupStatus::Unresolved);
                LiveExecutionPhase::Stopped { owner }
            }
            (Self::Search(_) | Self::Stopped(_), RunEnding::Unresolved) => {
                LiveExecutionPhase::Stopped { owner }
            }
            (Self::Startup(_), RunEnding::Verdict(_)) => {
                return Err(EffectGateError::StartupInProgress);
            }
            (Self::Stopped(_), RunEnding::Verdict(Finalizers::Follow)) => {
                return Err(EffectGateError::StartupDidNotEvaluate);
            }
            (Self::Search(_), RunEnding::Verdict(Finalizers::Follow | Finalizers::Skip))
            | (Self::Stopped(_), RunEnding::Verdict(Finalizers::Skip)) => {
                LiveExecutionPhase::Finished { owner }
            }
        };
        Ok(())
    }
}

impl LiveStartup {
    /// Account for a read without surrendering the startup handle
    pub fn observe(&self, gate: &mut EffectGate, _: Observation) -> Result<(), EffectGateError> {
        gate.running(&self.0)
    }

    /// Account for a TLCSet during startup
    pub fn register_write(&self, gate: &mut EffectGate) -> Result<(), EffectGateError> {
        gate.running(&self.0)
    }

    /// Commit successful startup once and transfer the running owner to the search
    pub fn commit_startup(self, gate: &mut EffectGate) -> Result<SearchAuthority, Refused<Self>> {
        match gate.commit(&self.0, StartupOutcome::Evaluated) {
            Ok(()) => Ok(SearchAuthority(self.0)),
            Err(error) => Err(Refused { kept: self, error }),
        }
    }
}

impl SearchAuthority {
    /// Reserve one search write for publication under this check's final verdict
    pub fn reserve_write(&self, gate: &mut EffectGate) -> Result<PendingWrite, EffectGateError> {
        gate.running(&self.0)?;
        let sequence = gate
            .reserved
            .checked_add(1)
            .ok_or(EffectGateError::WriteSequenceExhausted)?;
        gate.reserved = sequence;
        Ok(PendingWrite {
            gate: gate.id,
            sequence,
        })
    }
}

mod sealed {
    use super::{EffectGate, EffectGateError, ExternalEffect};

    pub trait Owner {
        fn permits(&self, gate: &EffectGate, effect: ExternalEffect)
        -> Result<(), EffectGateError>;
    }
}

/// Only fresh startup and a search that completed startup can request live effects
pub trait LiveEffects: sealed::Owner {}

impl LiveEffects for LiveStartup {}
impl LiveEffects for SearchAuthority {}

impl sealed::Owner for LiveStartup {
    fn permits(&self, gate: &EffectGate, _: ExternalEffect) -> Result<(), EffectGateError> {
        gate.running(&self.0)
    }
}

impl sealed::Owner for SearchAuthority {
    fn permits(&self, gate: &EffectGate, effect: ExternalEffect) -> Result<(), EffectGateError> {
        gate.running(&self.0)?;
        match effect {
            ExternalEffect::World(_) if gate.reserved != 0 => {
                Err(EffectGateError::DeferredWritePending)
            }
            ExternalEffect::World(_) | ExternalEffect::Print => Ok(()),
        }
    }
}

/// Define the standard-library boundary in a consumer that links std
///
/// Each operation consumes its token. No file handle or command builder escapes
///
/// The runner form defines only the framed protocol for the parent process, which captures the
/// runner's output
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// use effect_io::WriteMode;
/// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
/// let grant = gate.grant_live(FirstOwner::Tier0).unwrap();
/// let StartupHandle::Perform(owner) = gate.begin_startup(grant.authority).unwrap() else { unreachable!() };
/// let path = std::env::temp_dir().join(format!("warpspec-output-{}", std::process::id()));
/// for (bytes, mode) in [(b"a", WriteMode::Replace), (b"b", WriteMode::Append)] {
///     let permit = gate.authorize_write(&owner).unwrap();
///     effect_io::write_with_options(permit, &path, bytes, mode, false).unwrap();
/// }
/// let bytes = std::fs::read(&path).unwrap();
/// std::fs::remove_file(&path).unwrap();
/// assert_eq!(bytes, b"ab");
/// let missing = path.join("missing-program");
/// let command = effect_io::Process { program: missing.as_os_str(), args: &[], cwd: None, env: &[] };
/// let result = effect_io::process(gate.authorize_process(&owner).unwrap(), command);
/// assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::NotFound);
/// ```
///
/// ```compile_fail,E0599
/// fn lost(ledger: &mut warpspec_abi::SpeculativeLedger) {
///     let _permit = ledger.authorize_print();
/// }
/// ```
#[macro_export]
macro_rules! effect_io {
    (runner) => {
        mod effect_io {
            use ::std::io::{self, Write};

            /// A single framed message to the parent, which decides whether to publish it
            pub(super) struct RunnerPipe(::std::string::String);

            impl RunnerPipe {
                pub(super) fn frame(text: &str) -> Self {
                    let mut message = ::std::string::String::new();
                    for line in text.split('\n') {
                        message.push_str("print: ");
                        message.push_str(line);
                        message.push('\n');
                    }
                    Self(message)
                }

                pub(super) fn as_bytes(&self) -> &[u8] {
                    self.0.as_bytes()
                }

                pub(super) fn send(self) -> io::Result<()> {
                    let mut pipe = io::stdout().lock();
                    pipe.write_all(self.as_bytes())?;
                    pipe.flush()
                }
            }
        }
    };
    () => {
        /// TLA+ operations authorized by the effect gate
        // consumers use different subsets of the sealed operations
        #[allow(dead_code)]
        pub(crate) mod effect_io {
            use ::std::ffi::{OsStr, OsString};
            use ::std::io::{self, Write};
            use ::std::path::Path;
            use ::std::process::{Command, Output, Stdio};
            use $crate::effect_gate::{ProcessPermit, WorldWritePermit};

            /// Probe write access without creating, truncating or returning a file
            pub fn probe_write(path: &Path) -> io::Result<()> {
                ::std::fs::OpenOptions::new()
                    .write(true)
                    .open(path)
                    .map(drop)
            }

            /// Create missing directories only as part of an authorized file operation
            pub fn write_with_options(
                _: WorldWritePermit<'_>,
                path: &Path,
                data: &[u8],
                mode: WriteMode,
                create_parents: bool,
            ) -> io::Result<()> {
                if create_parents
                    && let Some(parent) = path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    ::std::fs::create_dir_all(parent)?;
                }
                match mode {
                    WriteMode::Replace => ::std::fs::write(path, data),
                    WriteMode::Append => ::std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(path)?
                        .write_all(data),
                }
            }

            /// A pending file operation whose bytes and path travel with its single-use token
            #[must_use]
            pub struct DeferredWrite {
                ticket: $crate::effect_gate::PendingWrite,
                path: ::std::path::PathBuf,
                bytes: ::std::vec::Vec<u8>,
                mode: WriteMode,
                create_parents: bool,
            }

            impl AsRef<$crate::effect_gate::PendingWrite> for DeferredWrite {
                fn as_ref(&self) -> &$crate::effect_gate::PendingWrite {
                    &self.ticket
                }
            }

            /// How publication updates the file
            #[derive(Debug, Clone, Copy, PartialEq, Eq)]
            pub enum WriteMode {
                /// Replace the file contents
                Replace,
                /// Add bytes to the end of the file
                Append,
            }

            impl DeferredWrite {
                /// Keep this write in memory until the gate publishes its verdict
                pub fn new(
                    ticket: $crate::effect_gate::PendingWrite,
                    path: ::std::path::PathBuf,
                    bytes: ::std::vec::Vec<u8>,
                    mode: WriteMode,
                ) -> Self {
                    Self {
                        ticket,
                        path,
                        bytes,
                        mode,
                        create_parents: false,
                    }
                }

                /// Request parent creation at publication, leaving the filesystem untouched until then
                pub fn create_parents(mut self, enabled: bool) -> Self {
                    self.create_parents = enabled;
                    self
                }

                /// Make this write, once its batch's tickets are verified
                pub fn apply(&self, permit: WorldWritePermit<'_>) -> io::Result<()> {
                    write_with_options(
                        permit,
                        &self.path,
                        &self.bytes,
                        self.mode,
                        self.create_parents,
                    )
                }
            }

            /// Launch data for one TLC process with closed input and captured output
            pub struct Process<'a> {
                /// Program name or path
                pub program: &'a OsStr,
                /// Arguments after the program name
                pub args: &'a [OsString],
                /// Working directory, inherited when absent
                pub cwd: Option<&'a Path>,
                /// Environment overrides in order, removing keys with no value
                pub env: &'a [(OsString, Option<OsString>)],
            }

            /// Build and run the command only after receiving its permit
            pub fn process(permit: ProcessPermit<'_>, data: Process<'_>) -> io::Result<Output> {
                process_with(permit, data, Command::output)
            }

            /// Keep process group tracking and Java's shell retry under one authorization
            pub fn process_with(
                _: ProcessPermit<'_>,
                data: Process<'_>,
                run: fn(&mut Command) -> io::Result<Output>,
            ) -> io::Result<Output> {
                let launch = |shell| {
                    let mut command = if shell {
                        let mut sh = Command::new("/bin/sh");
                        sh.arg(data.program);
                        sh
                    } else {
                        Command::new(data.program)
                    };
                    command.args(data.args).stdin(Stdio::null());
                    if let Some(dir) = data.cwd {
                        command.current_dir(dir);
                    }
                    for (key, value) in data.env {
                        match value {
                            Some(value) => command.env(key, value),
                            None => command.env_remove(key),
                        };
                    }
                    run(&mut command)
                };
                const ENOEXEC: i32 = 8;
                match launch(false) {
                    Err(e) if cfg!(unix) && e.raw_os_error() == Some(ENOEXEC) => launch(true),
                    result => result,
                }
            }
        }
    };
}

/// A count of effects that saturates at `u32::MAX` rather than wrapping, so a run with more
/// effects than the field holds never reads as one with none
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectCount(u32);

impl EffectCount {
    /// No effect
    pub const ZERO: Self = Self(0);

    /// The value at which the count stops growing
    pub const SATURATED: Self = Self(u32::MAX);

    /// The count, `u32::MAX` once saturated
    #[inline]
    pub const fn get(self) -> u32 {
        self.0
    }

    /// Whether no effect was counted
    #[inline]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// Whether the count reached `u32::MAX` and may stand for more effects than it says
    #[inline]
    pub const fn is_saturated(self) -> bool {
        self.0 == u32::MAX
    }

    /// The count plus one, staying at [`EffectCount::SATURATED`] once there
    #[inline]
    #[must_use]
    pub const fn incremented(self) -> Self {
        Self(self.0.saturating_add(1))
    }
}

impl fmt::Display for EffectCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_saturated() {
            write!(f, "at least {}", self.0)
        } else {
            write!(f, "{}", self.0)
        }
    }
}

/// An effect that changes what a later read of the environment or a file sees, and that
/// happens when it is evaluated
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorldEffect {
    /// A file written by an IOUtils, CBOR, CSV or Json operator
    FileWrite,
    /// A process started by IOUtils (`IOExec`, `IOEnvExec`). What it gives is a read the
    /// caller records as an [`Observation`]
    ProcessRun,
}

/// An effect another process or person sees
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExternalEffect {
    /// A line printed through `Print` or `PrintT`, which goes into the run's output
    Print,
    /// A file write or a process
    World(WorldEffect),
}

impl ExternalEffect {
    /// A file write
    pub const FILE_WRITE: Self = ExternalEffect::World(WorldEffect::FileWrite);

    /// A process
    pub const PROCESS_RUN: Self = ExternalEffect::World(WorldEffect::ProcessRun);
}

/// A read of something outside the spec and cfg
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Observation {
    /// A read whose value the run's IO record keeps, which every later evaluation replays,
    /// so they see what this one saw
    Recorded,
    /// A draw saved in evaluation order for replay after this search
    RecordedDraw,
    /// An unrecorded read of the environment or a file, which a later evaluation makes again
    /// and sees the same unless the check changed the world after it
    World,
    /// An unrecorded read of the clock or a random draw, which a later evaluation makes again
    /// and may see differently
    Nondeterministic,
}

/// One thing an evaluation did that the gate accounts for
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectEvent {
    /// A `TLCSet` register write, which stays inside the run that makes it
    RegisterWrite,
    /// A print or a world effect
    External(ExternalEffect),
    /// A read of something outside the spec and cfg
    Observe(Observation),
}

/// How startup evaluation ended, as the run that finished it commits it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupOutcome {
    /// Every constant definition and `ASSUME` evaluated, so the search may start
    Evaluated,
    /// TLC's error at startup (a failed `ASSUME`, an evaluation error), which is the check's
    /// verdict, so no search follows
    Failed,
}

/// How startup evaluation ended, including a run that stopped during it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupStatus {
    /// Every constant definition and `ASSUME` evaluated
    Evaluated,
    /// TLC's error at startup
    Failed,
    /// The run stopped during startup
    Unresolved,
}

impl From<StartupOutcome> for StartupStatus {
    fn from(outcome: StartupOutcome) -> Self {
        match outcome {
            StartupOutcome::Evaluated => StartupStatus::Evaluated,
            StartupOutcome::Failed => StartupStatus::Failed,
        }
    }
}

/// Where the check's startup stands
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StartupPhase {
    /// No authoritative run has started startup evaluation
    #[default]
    Pending,
    /// The authoritative run is evaluating startup
    InProgress,
    /// The adopted run evaluated startup before it became the owner, and has yet to continue
    /// ([`RunHandle::adopted`])
    Adopted(StartupOutcome),
    /// Startup's world effects happened once and never happen again
    Committed(StartupStatus),
}

/// Whether anything evaluates startup again after the search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AfterSearch {
    /// Nothing does: every later evaluation reads the values startup left
    Nothing,
}

/// The engine that owns the check's live execution
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiveOwner {
    /// The interpreter checking the spec itself: the check's own machine, or a probe whose
    /// answer the check adopted
    Tier0,
    /// The compiled pipeline: the generated model on the CPU or a GPU
    Compiled,
}

/// An engine whose own run may own the check
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FirstOwner {
    /// The tier-0 interpreter
    Tier0,
    /// The compiled pipeline
    Compiled,
}

impl From<FirstOwner> for LiveOwner {
    fn from(owner: FirstOwner) -> Self {
        match owner {
            FirstOwner::Tier0 => LiveOwner::Tier0,
            FirstOwner::Compiled => LiveOwner::Compiled,
        }
    }
}

/// What a speculative run is, which decides whose run it becomes once adopted
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeRun {
    /// A cold or racing tier-0 check
    Tier0,
    /// A run of the compiled pipeline whose rows may be discarded
    Generation,
}

impl From<SpeculativeRun> for LiveOwner {
    fn from(run: SpeculativeRun) -> Self {
        match run {
            SpeculativeRun::Tier0 => LiveOwner::Tier0,
            SpeculativeRun::Generation => LiveOwner::Compiled,
        }
    }
}

/// Whether TLC follows a verdict with its finalizers (`POSTCONDITION` and `_POSSIBLE`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Finalizers {
    /// TLC runs them, as after a passed check, a violation or a deadlock
    Follow,
    /// TLC skips them, as after an evaluation error
    Skip,
}

/// How the authoritative run ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunEnding {
    /// A verdict TLC would give
    Verdict(Finalizers),
    /// Stopped or unresolved, with no TLC verdict, so no held write is published
    Unresolved,
}

/// Where the check's live execution stands
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LiveExecutionPhase {
    /// No authoritative owner yet: only speculative runs, which cause nothing
    #[default]
    Unowned,
    /// `owner` runs the check
    Running {
        /// The engine running it
        owner: LiveOwner,
    },
    /// The authoritative run reached a verdict
    Finished {
        /// The engine that reached it
        owner: LiveOwner,
    },
    /// The authoritative run stopped with no verdict, or its held writes failed
    Stopped {
        /// The engine that stopped
        owner: LiveOwner,
    },
    /// Publication has started and still needs confirmation of all reserved writes
    Publishing {
        /// The engine releasing its writes
        owner: LiveOwner,
    },
    /// The owner's writes were published, which ends the check
    Published {
        /// The engine whose writes they were
        owner: LiveOwner,
    },
}

/// Identifies one gate, so an authority, ledger or proof from another is refused
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GateId(NonZeroU32);

/// Issues one gate's speculative ledgers to a run that cannot borrow the gate, such as a
/// recorded run whose every machine keeps a ledger of its own. It neither causes an effect nor
/// adopts a run: only the gate does that, with a ledger's proof
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerIssuer {
    gate: GateId,
}

impl LedgerIssuer {
    /// A ledger for a speculative run of the issuing gate's check
    pub const fn speculative_ledger(self, run: SpeculativeRun) -> SpeculativeLedger {
        SpeculativeLedger {
            gate: self.gate,
            run,
            stage: LedgerStage::Startup,
            skipped: EffectCount::ZERO,
        }
    }
}

/// The next gate's id; never wraps, so no two gates in a process share one
static NEXT_GATE_ID: AtomicU32 = AtomicU32::new(1);

impl GateId {
    /// A fresh id, `None` once the counter reached `u32::MAX`
    fn allocate() -> Option<Self> {
        // a compare-exchange loop, as newer toolchains deprecate `fetch_update`
        let mut current = NEXT_GATE_ID.load(Ordering::Relaxed);
        loop {
            let next = current.checked_add(1)?;
            match NEXT_GATE_ID.compare_exchange_weak(
                current,
                next,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return NonZeroU32::new(current).map(GateId),
                Err(seen) => current = seen,
            }
        }
    }
}

/// The right to cause the check's world effects and reach its verdict, held by exactly one
/// run. Neither `Clone` nor `Copy`: the run's end consumes it
#[must_use = "a dropped authority leaves the check running with no owner"]
#[derive(Debug, PartialEq, Eq)]
pub struct LiveAuthority {
    gate: GateId,
    owner: LiveOwner,
}

impl LiveAuthority {
    /// The engine holding it
    pub const fn owner(&self) -> LiveOwner {
        self.owner
    }
}

/// The authority of the check's new owner
#[must_use = "a dropped authority leaves the check running with no owner"]
#[derive(Debug, PartialEq, Eq)]
pub struct LiveGrant {
    /// The right to cause the check's world effects
    pub authority: LiveAuthority,
}

/// A probe can only report denials, not record successful reads or buffer prints. The first
/// denial consumes the candidate ledger even if the evaluator catches the error and continues
///
/// ```compile_fail,E0599
/// use warpspec_abi::ProbeLedger;
/// fn print(probe: &mut ProbeLedger) { probe.buffer_print(&mut Vec::new(), "x"); }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct ProbeLedger(Result<SpeculativeLedger, DeniedEffect>);

impl ProbeLedger {
    /// Mark a skipped operation before returning control to the evaluator
    pub fn deny(&mut self, effect: DeniedEffect) {
        if self.0.is_ok() {
            self.0 = Err(effect);
        }
    }

    /// The reason a stopped probe lost its candidate, if the evaluator denied an operation
    pub fn refusal(&self) -> Option<ReuseBlockedReason> {
        self.0
            .as_ref()
            .err()
            .copied()
            .map(ReuseBlockedReason::Denied)
    }

    /// Submit the candidate to the same reuse check as a private recording
    pub fn complete(self, outcome: StartupOutcome) -> Result<CompletedLedger, ReuseBlockedReason> {
        self.0
            .map_err(ReuseBlockedReason::Denied)?
            .complete(outcome)
    }
}

/// How a speculative run handled one effect
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeEffect {
    /// The register write applied to the run's own registers only
    PrivateRegisterWrite,
    /// The effect did not happen, and the ledger counts it as skipped
    Skipped(ExternalEffect),
    /// The world effect did not happen, as the committed startup caused it already
    Withheld(WorldEffect),
    /// The read happened, as evaluating needs its value
    Observed(Observation),
}

/// Which part of the spec a speculative run is evaluating
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LedgerStage {
    /// Constant definitions and `ASSUME`s, which adoption commits
    Startup,
    /// The search after startup
    Search,
}

/// What a running speculative run did in place of effects. Neither `Clone` nor `Copy`, and
/// with no way to cause an effect; [`SpeculativeLedger::complete`] consumes it, so nothing is
/// recorded after the run says it is done
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeLedger {
    gate: GateId,
    run: SpeculativeRun,
    stage: LedgerStage,
    skipped: EffectCount,
}

impl SpeculativeLedger {
    /// Accounts for `event`, never causing an effect: a print or world effect is skipped. A
    /// run that keeps prints in private output uses [`SpeculativeLedger::buffer_print`] instead
    pub fn record(&mut self, event: EffectEvent) -> SpeculativeEffect {
        match event {
            EffectEvent::RegisterWrite => SpeculativeEffect::PrivateRegisterWrite,
            EffectEvent::External(effect) => {
                self.skipped = self.skipped.incremented();
                SpeculativeEffect::Skipped(effect)
            }
            EffectEvent::Observe(observation) => SpeculativeEffect::Observed(observation),
        }
    }

    /// Store one structured line in the evaluator's private output
    pub fn buffer_print<T>(&mut self, output: &mut impl Extend<T>, line: T) {
        PrintPermit(PhantomData).buffer(output, line);
    }

    /// Marks the end of the run's startup, after which startup can no longer fail
    pub fn begin_search(&mut self) {
        self.stage = LedgerStage::Search;
    }

    /// Ends the run with startup ending as `outcome`. A run that stops before it knows is
    /// dropped instead, as is a cancelled one: it caused nothing, so dropping it, output and
    /// all, loses no effect another run must make
    pub fn complete(self, outcome: StartupOutcome) -> Result<CompletedLedger, ReuseBlockedReason> {
        match (outcome, self.stage) {
            (StartupOutcome::Failed, LedgerStage::Search) => {
                Err(ReuseBlockedReason::FailedAfterSearch)
            }
            (StartupOutcome::Failed, LedgerStage::Startup) | (StartupOutcome::Evaluated, _) => {
                Ok(CompletedLedger {
                    gate: self.gate,
                    run: self.run,
                    skipped: self.skipped,
                    outcome,
                })
            }
        }
    }
}

/// A completed speculative run's ledger, to which nothing more is recorded
#[derive(Debug, PartialEq, Eq)]
pub struct CompletedLedger {
    gate: GateId,
    run: SpeculativeRun,
    skipped: EffectCount,
    outcome: StartupOutcome,
}

/// Why a speculative run's outcome cannot stand for the authoritative run's
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReuseBlockedReason {
    /// A probe refused this operation, even if evaluation went on to return a value
    Denied(DeniedEffect),
    /// A run that entered search cannot report that startup failed
    FailedAfterSearch,
    /// The run skipped effects the authoritative run must make
    SkippedExternalEffect {
        /// How many it skipped
        skipped: EffectCount,
    },
}

impl fmt::Display for ReuseBlockedReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Denied(effect) => write!(f, "the probe denied {effect:?}"),
            Self::FailedAfterSearch => f.write_str("startup cannot fail after search began"),
            Self::SkippedExternalEffect { skipped } => {
                write!(f, "the speculative run skipped {skipped} external effects")
            }
        }
    }
}

impl core::error::Error for ReuseBlockedReason {}

/// Evidence that a completed speculative run skipped no effect, so adopting it leaves none
/// undone. Only [`can_reuse_speculative`] makes one, and adopting it consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeReuseProof {
    gate: GateId,
    run: SpeculativeRun,
    outcome: StartupOutcome,
}

/// Whether a completed speculative run's outcome may stand for the authoritative run's: only
/// with no effect skipped. The run keeps its own draws and reads, as nothing evaluates its
/// startup again
pub fn can_reuse_speculative(
    ledger: Result<CompletedLedger, ReuseBlockedReason>,
) -> Result<SpeculativeReuseProof, ReuseBlockedReason> {
    let CompletedLedger {
        gate,
        run,
        skipped,
        outcome,
    } = ledger?;
    if !skipped.is_zero() {
        return Err(ReuseBlockedReason::SkippedExternalEffect { skipped });
    }
    Ok(SpeculativeReuseProof { gate, run, outcome })
}

/// One deferred file operation, redeemable in order under the same gate
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
/// let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
/// let run = RunHandle::begin(&mut gate, grant).unwrap();
/// let run = run.evaluated(&mut gate, StartupOutcome::Evaluated).unwrap();
/// let RunHandle::Search(search) = &run else { unreachable!() };
/// let tickets = [search.reserve_write(&mut gate).unwrap(), search.reserve_write(&mut gate).unwrap()];
/// assert!(matches!(gate.authorize_write(search), Err(EffectGateError::DeferredWritePending)));
/// run.end(&mut gate, RunEnding::Verdict(Finalizers::Follow)).unwrap();
/// let mut released = 0;
/// gate.verify_writes(&tickets).unwrap().commit(|_permit, _| {
///     released += 1;
///     Ok::<_, ()>(())
/// }).unwrap();
/// assert_eq!(released, 2);
/// assert_eq!(gate.live(), LiveExecutionPhase::Published { owner: LiveOwner::Compiled });
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn twice(pending: PendingWrite) {
///     let _tickets = [pending, pending];
/// }
/// ```
#[must_use = "keep this write with the result until publication"]
#[derive(Debug, PartialEq, Eq)]
pub struct PendingWrite {
    gate: GateId,
    sequence: u32,
}

impl AsRef<PendingWrite> for PendingWrite {
    fn as_ref(&self) -> &PendingWrite {
        self
    }
}

/// The complete ordered batch, borrowed until every write has been applied
#[must_use = "abandoning a verified batch stops the check"]
#[derive(Debug)]
pub struct VerifiedWrites<'a, T> {
    phase: &'a mut LiveExecutionPhase,
    owner: LiveOwner,
    writes: &'a [T],
}

impl<T> VerifiedWrites<'_, T> {
    /// Issue one short-lived permit per write, stopping the check at the first that fails
    pub fn commit<E>(
        self,
        mut apply: impl FnMut(WorldWritePermit<'_>, &T) -> Result<(), E>,
    ) -> Result<(), E> {
        for write in self.writes {
            apply(WorldWritePermit(PhantomData), write)?;
        }
        *self.phase = LiveExecutionPhase::Published { owner: self.owner };
        Ok(())
    }
}

impl<T> Drop for VerifiedWrites<'_, T> {
    fn drop(&mut self) {
        if matches!(self.phase, LiveExecutionPhase::Publishing { .. }) {
            *self.phase = LiveExecutionPhase::Stopped { owner: self.owner };
        }
    }
}

/// Why the gate refused a transition or stopped publication of an invalid batch
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectGateError {
    /// Every gate id a `u32` holds was handed out in this process
    GateIdsExhausted,
    /// The authority, proof or ticket came from another gate
    ForeignGate,
    /// An authoritative owner already runs the check
    LiveAlreadyOwned,
    /// The authoritative run already ended, so no owner takes over
    RunAlreadyEnded,
    /// No authoritative owner runs the check
    NoLiveOwner,
    /// An immediate world effect would run before an earlier deferred write
    DeferredWritePending,
    /// The ticket does not identify the next write to publish
    WriteOutOfOrder,
    /// No further write can be numbered without reusing a ticket
    WriteSequenceExhausted,
    /// Startup's world effects were committed already, and never happen twice
    StartupAlreadyCommitted,
    /// The run is still evaluating startup
    StartupInProgress,
    /// The run is not an adopted one, so it has no evaluated startup to continue from
    StartupNotCommitted,
    /// Startup did not evaluate, so no finalizers follow the verdict
    StartupDidNotEvaluate,
    /// No authoritative run has reached a verdict yet
    NotFinished,
    /// The authoritative run stopped with no verdict, so no held write is published
    RunStopped,
    /// The held writes were published, which ended the check
    OutputPublished,
}

impl fmt::Display for EffectGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::GateIdsExhausted => "every effect gate id was handed out",
            Self::ForeignGate => "the token belongs to another check",
            Self::LiveAlreadyOwned => "an authoritative run already owns the check",
            Self::RunAlreadyEnded => "the authoritative run already ended",
            Self::NoLiveOwner => "no authoritative run owns the check",
            Self::DeferredWritePending => "a deferred write must be published before this effect",
            Self::WriteOutOfOrder => "deferred writes must be published in reservation order",
            Self::WriteSequenceExhausted => "the deferred write sequence is exhausted",
            Self::StartupAlreadyCommitted => "startup's effects were committed",
            Self::StartupInProgress => "startup evaluation is under way",
            Self::StartupNotCommitted => "startup has not been committed",
            Self::StartupDidNotEvaluate => "startup did not evaluate",
            Self::NotFinished => "no authoritative run reached a verdict",
            Self::RunStopped => "the authoritative run stopped with no verdict",
            Self::OutputPublished => "the check's output was published",
        })
    }
}

impl core::error::Error for EffectGateError {}

/// A refused transition that consumed something, given back unchanged with the reason
#[derive(Debug, PartialEq, Eq)]
pub struct Refused<T> {
    /// What the transition would have consumed
    pub kept: T,
    /// Why it was refused
    pub error: EffectGateError,
}

/// The single writer of one check's external effects: which run owns the check, where its
/// startup stands, and the writes it holds. Neither `Clone` nor `Copy`, as a copy would be a
/// second writer
#[derive(Debug, PartialEq, Eq)]
pub struct EffectGate {
    id: GateId,
    startup: StartupPhase,
    live: LiveExecutionPhase,
    reserved: u32,
}

impl EffectGate {
    /// A gate for one check, with startup pending and no owner
    pub fn new(after: AfterSearch) -> Result<Self, EffectGateError> {
        let AfterSearch::Nothing = after;
        Ok(Self {
            id: GateId::allocate().ok_or(EffectGateError::GateIdsExhausted)?,
            startup: StartupPhase::Pending,
            live: LiveExecutionPhase::Unowned,
            reserved: 0,
        })
    }

    /// Where startup stands
    pub const fn startup(&self) -> StartupPhase {
        self.startup
    }

    /// Where live execution stands
    pub const fn live(&self) -> LiveExecutionPhase {
        self.live
    }

    /// Refuses `gate` unless it is this one
    fn own(&self, gate: GateId) -> Result<(), EffectGateError> {
        if self.id == gate {
            Ok(())
        } else {
            Err(EffectGateError::ForeignGate)
        }
    }

    /// A ledger for a speculative run of this check, which the check may later adopt
    pub const fn speculative_ledger(&self, run: SpeculativeRun) -> SpeculativeLedger {
        self.issuer().speculative_ledger(run)
    }

    /// What issues this check's ledgers to a run that cannot borrow the gate
    pub const fn issuer(&self) -> LedgerIssuer {
        LedgerIssuer { gate: self.id }
    }

    /// The denial-only event stream for an effect-free run of this check
    pub const fn probe_ledger(&self, run: SpeculativeRun) -> ProbeLedger {
        ProbeLedger(Ok(self.speculative_ledger(run)))
    }

    fn install(&mut self, owner: LiveOwner, startup: StartupPhase) -> LiveGrant {
        self.startup = startup;
        self.live = LiveExecutionPhase::Running { owner };
        LiveGrant {
            authority: LiveAuthority {
                gate: self.id,
                owner,
            },
        }
    }

    /// Refuses an owner unless none ever ran
    fn unowned(&self) -> Result<(), EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned => Ok(()),
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::LiveAlreadyOwned),
            LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::RunAlreadyEnded),
        }
    }

    /// Refuses `authority` unless its run owns this check
    fn running(&self, authority: &LiveAuthority) -> Result<(), EffectGateError> {
        self.own(authority.gate)?;
        match self.live {
            LiveExecutionPhase::Running { .. } => Ok(()),
            LiveExecutionPhase::Unowned
            | LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::NoLiveOwner),
        }
    }

    /// Makes the check's own run its owner
    pub fn grant_live(&mut self, owner: FirstOwner) -> Result<LiveGrant, EffectGateError> {
        self.unowned()?;
        Ok(self.install(owner.into(), StartupPhase::Pending))
    }

    /// Makes a completed speculative run the check's owner. It skipped nothing, so nothing is
    /// left to cause, and its output is the owner's. Continue it with [`RunHandle::adopted`]
    pub fn adopt_speculative(
        &mut self,
        proof: SpeculativeReuseProof,
    ) -> Result<LiveGrant, Refused<SpeculativeReuseProof>> {
        match self.own(proof.gate).and_then(|()| self.unowned()) {
            Ok(()) => Ok(self.install(proof.run.into(), StartupPhase::Adopted(proof.outcome))),
            Err(error) => Err(Refused { kept: proof, error }),
        }
    }

    /// Move the live owner into startup, once
    pub fn begin_startup(
        &mut self,
        authority: LiveAuthority,
    ) -> Result<StartupHandle, Refused<LiveAuthority>> {
        let entry = self.running(&authority).and(match self.startup {
            StartupPhase::Pending => Ok(()),
            StartupPhase::InProgress => Err(EffectGateError::StartupInProgress),
            StartupPhase::Adopted(_) | StartupPhase::Committed(_) => {
                Err(EffectGateError::StartupAlreadyCommitted)
            }
        });
        match entry {
            Ok(()) => {
                self.startup = StartupPhase::InProgress;
                Ok(StartupHandle::Perform(LiveStartup(authority)))
            }
            Err(error) => Err(Refused {
                kept: authority,
                error,
            }),
        }
    }

    fn commit(
        &mut self,
        authority: &LiveAuthority,
        outcome: StartupOutcome,
    ) -> Result<(), EffectGateError> {
        self.running(authority)?;
        self.startup = StartupPhase::Committed(outcome.into());
        Ok(())
    }

    /// Permit one file write and borrow the owner until the write
    pub fn authorize_write<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<WorldWritePermit<'a>, EffectGateError> {
        authority.permits(self, ExternalEffect::FILE_WRITE)?;
        Ok(WorldWritePermit(PhantomData))
    }

    /// Permit one process and borrow the owner until launch
    pub fn authorize_process<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<ProcessPermit<'a>, EffectGateError> {
        authority.permits(self, ExternalEffect::PROCESS_RUN)?;
        Ok(ProcessPermit(PhantomData))
    }

    /// Permit one print to the running owner's output
    pub fn authorize_print<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<PrintPermit<'a>, EffectGateError> {
        authority.permits(self, ExternalEffect::Print)?;
        Ok(PrintPermit(PhantomData))
    }

    /// Validate all reservations before issuing any publication permit
    /// An incomplete or invalid batch stops the check and leaves the caller's writes intact
    pub fn verify_writes<'a, T: AsRef<PendingWrite>>(
        &'a mut self,
        writes: &'a [T],
    ) -> Result<VerifiedWrites<'a, T>, EffectGateError> {
        let owner = match self.live {
            LiveExecutionPhase::Finished { owner } => owner,
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                return Err(EffectGateError::NotFinished);
            }
            LiveExecutionPhase::Stopped { .. } => return Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Publishing { .. } | LiveExecutionPhase::Published { .. } => {
                return Err(EffectGateError::OutputPublished);
            }
        };
        self.live = LiveExecutionPhase::Publishing { owner };
        let batch = VerifiedWrites {
            phase: &mut self.live,
            owner,
            writes,
        };
        if u32::try_from(writes.len()) != Ok(self.reserved) {
            return Err(EffectGateError::DeferredWritePending);
        }
        for (expected, write) in (1..=self.reserved).zip(writes) {
            let ticket = write.as_ref();
            if ticket.gate != self.id {
                return Err(EffectGateError::ForeignGate);
            }
            if ticket.sequence != expected {
                return Err(EffectGateError::WriteOutOfOrder);
            }
        }
        Ok(batch)
    }
}

#[cfg(test)]
mod tests {
    use std::string::ToString;
    use std::vec::Vec;

    use super::*;

    const PRINT: EffectEvent = EffectEvent::External(ExternalEffect::Print);
    const WRITE: EffectEvent = EffectEvent::External(ExternalEffect::FILE_WRITE);
    const RUN: EffectEvent = EffectEvent::External(ExternalEffect::PROCESS_RUN);

    fn gate() -> EffectGate {
        EffectGate::new(AfterSearch::Nothing).unwrap()
    }

    fn startup(gate: &mut EffectGate) -> LiveStartup {
        let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
        let StartupHandle::Perform(startup) = gate.begin_startup(grant.authority).unwrap();
        startup
    }

    fn proof(
        gate: &EffectGate,
        run: SpeculativeRun,
        outcome: StartupOutcome,
    ) -> SpeculativeReuseProof {
        can_reuse_speculative(gate.probe_ledger(run).complete(outcome)).unwrap()
    }

    /// A run that ended with a verdict and holds `N` writes
    fn staged<const N: usize>() -> (EffectGate, [PendingWrite; N]) {
        let mut gate = gate();
        let search = startup(&mut gate).commit_startup(&mut gate).unwrap();
        let tickets = [(); N].map(|()| search.reserve_write(&mut gate).unwrap());
        RunHandle::Search(search)
            .end(&mut gate, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        (gate, tickets)
    }

    #[test]
    fn permits_need_the_authority_of_the_same_gate() {
        assert_eq!(size_of::<WorldWritePermit<'_>>(), 0);
        assert_eq!(size_of::<ProcessPermit<'_>>(), 0);
        assert_eq!(size_of::<PrintPermit<'_>>(), 0);
        let mut live = gate();
        let owner = startup(&mut live);
        let mut other = gate();
        let foreign = EffectGateError::ForeignGate;
        assert_eq!(other.authorize_write(&owner).unwrap_err(), foreign);
        assert_eq!(other.authorize_process(&owner).unwrap_err(), foreign);
        assert_eq!(other.authorize_print(&owner).unwrap_err(), foreign);
        assert_eq!(
            owner.observe(&mut other, Observation::World),
            Err(EffectGateError::ForeignGate)
        );
        assert_eq!(
            owner.register_write(&mut other),
            Err(EffectGateError::ForeignGate)
        );
        assert_eq!(other.startup(), StartupPhase::Pending);

        let _write = live.authorize_write(&owner).unwrap();
        let _process = live.authorize_process(&owner).unwrap();
        owner.observe(&mut live, Observation::World).unwrap();
        owner.register_write(&mut live).unwrap();
        let mut output = Vec::new();
        live.authorize_print(&owner)
            .unwrap()
            .buffer(&mut output, "startup");
        let search = owner.commit_startup(&mut live).unwrap();
        live.authorize_print(&search)
            .unwrap()
            .buffer(&mut output, "search");
        assert_eq!(output, ["startup", "search"]);
        let _write = live.authorize_write(&search).unwrap();
        let _process = live.authorize_process(&search).unwrap();
    }

    #[test]
    fn startup_begins_and_commits_once() {
        let mut live = gate();
        let run = {
            let grant = live.grant_live(FirstOwner::Tier0).unwrap();
            assert_eq!(live.startup(), StartupPhase::Pending);
            RunHandle::begin(&mut live, grant).unwrap()
        };
        assert_eq!(live.startup(), StartupPhase::InProgress);
        let again = LiveAuthority {
            gate: live.id,
            owner: LiveOwner::Tier0,
        };
        let refused = live.begin_startup(again).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let run = run.evaluated(&mut live, StartupOutcome::Evaluated).unwrap();
        assert_eq!(
            live.startup(),
            StartupPhase::Committed(StartupStatus::Evaluated)
        );
        let refused = live.begin_startup(refused.kept).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
        let run = run.evaluated(&mut live, StartupOutcome::Evaluated).unwrap();
        assert!(matches!(run, RunHandle::Search(_)));
        assert_eq!(
            run.evaluated(&mut live, StartupOutcome::Failed)
                .unwrap_err(),
            EffectGateError::StartupAlreadyCommitted
        );
    }

    #[test]
    fn a_probe_cannot_recover_from_denial_by_finishing_or_failing() {
        let gate = gate();
        for run in [SpeculativeRun::Generation, SpeculativeRun::Tier0] {
            for outcome in [StartupOutcome::Evaluated, StartupOutcome::Failed] {
                assert_eq!(gate.probe_ledger(run).refusal(), None);
                assert_eq!(proof(&gate, run, outcome).run, run);
                for event in [
                    PRINT,
                    WRITE,
                    RUN,
                    EffectEvent::RegisterWrite,
                    EffectEvent::Observe(Observation::Recorded),
                    EffectEvent::Observe(Observation::RecordedDraw),
                    EffectEvent::Observe(Observation::World),
                    EffectEvent::Observe(Observation::Nondeterministic),
                ] {
                    let mut probe = gate.probe_ledger(run);
                    probe.deny(event.into());
                    probe.deny(DeniedEffect::Print);
                    let denied = ReuseBlockedReason::Denied(event.into());
                    assert_eq!(probe.refusal(), Some(denied));
                    assert_eq!(can_reuse_speculative(probe.complete(outcome)), Err(denied));
                }
            }
        }
    }

    #[test]
    fn a_ledger_keeps_prints_and_blocks_reuse_once_an_effect_is_skipped() {
        let gate = gate();
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
        let mut output = Vec::new();
        ledger.buffer_print(&mut output, "line");
        assert_eq!(output, ["line"]);
        assert_eq!(
            ledger.record(EffectEvent::RegisterWrite),
            SpeculativeEffect::PrivateRegisterWrite
        );
        assert_eq!(
            ledger.record(EffectEvent::Observe(Observation::World)),
            SpeculativeEffect::Observed(Observation::World)
        );
        assert!(can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).is_ok());
        for effect in [
            ExternalEffect::Print,
            ExternalEffect::FILE_WRITE,
            ExternalEffect::PROCESS_RUN,
        ] {
            let mut ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
            assert_eq!(
                ledger.record(EffectEvent::External(effect)),
                SpeculativeEffect::Skipped(effect)
            );
            let blocked = ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1),
            };
            assert_eq!(
                can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)),
                Err(blocked)
            );
        }
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
        assert_eq!(gate.startup(), StartupPhase::Pending);
    }

    #[test]
    fn a_saturated_skip_count_still_blocks_reuse() {
        let gate = gate();
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
        ledger.skipped = EffectCount(u32::MAX - 1);
        ledger.record(PRINT);
        ledger.record(PRINT);
        let blocked = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated));
        assert_eq!(
            blocked,
            Err(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount::SATURATED
            })
        );
        assert_eq!(
            blocked.unwrap_err().to_string(),
            "the speculative run skipped at least 4294967295 external effects"
        );
    }

    #[test]
    fn a_search_cannot_report_failed_startup() {
        let mut ledger = gate().speculative_ledger(SpeculativeRun::Tier0);
        ledger.begin_search();
        assert_eq!(
            ledger.complete(StartupOutcome::Failed),
            Err(ReuseBlockedReason::FailedAfterSearch)
        );
    }

    #[test]
    fn an_adopted_run_continues_its_search_and_cannot_repeat_startup() {
        for (run, owner) in [
            (SpeculativeRun::Tier0, LiveOwner::Tier0),
            (SpeculativeRun::Generation, LiveOwner::Compiled),
        ] {
            let mut live = gate();
            let grant = live
                .adopt_speculative(proof(&live, run, StartupOutcome::Evaluated))
                .unwrap();
            assert_eq!(grant.authority.owner(), owner);
            let refused = live.begin_startup(grant.authority).unwrap_err();
            assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
            let grant = LiveGrant {
                authority: refused.kept,
            };
            let run = RunHandle::adopted(&mut live, grant).unwrap();
            let RunHandle::Search(search) = &run else {
                panic!("an evaluated startup leads to the search")
            };
            let ticket = [search.reserve_write(&mut live).unwrap()];
            run.end(&mut live, RunEnding::Verdict(Finalizers::Follow))
                .unwrap();
            assert_eq!(
                live.verify_writes(&ticket)
                    .unwrap()
                    .commit(|_, _| Ok::<_, ()>(())),
                Ok(())
            );
            assert_eq!(live.live(), LiveExecutionPhase::Published { owner });
        }
    }

    #[test]
    fn failed_startup_accepts_only_its_adopted_grant() {
        let mut adopted = gate();
        let failed = proof(&adopted, SpeculativeRun::Tier0, StartupOutcome::Failed);
        let grant = adopted.adopt_speculative(failed).unwrap();
        let foreign = gate().grant_live(FirstOwner::Tier0).unwrap();
        assert_eq!(
            RunHandle::adopted(&mut adopted, foreign).unwrap_err(),
            EffectGateError::ForeignGate
        );
        let run = RunHandle::adopted(&mut adopted, grant).unwrap();
        assert!(matches!(run, RunHandle::Stopped(_)));
        assert_eq!(
            adopted.startup(),
            StartupPhase::Committed(StartupStatus::Failed)
        );

        let mut live = gate();
        let grant = live.grant_live(FirstOwner::Tier0).unwrap();
        assert_eq!(
            RunHandle::adopted(&mut live, grant).unwrap_err(),
            EffectGateError::StartupNotCommitted
        );
    }

    #[test]
    fn the_check_has_one_owner_and_refuses_other_gates_proofs() {
        let mut live = gate();
        let tier0 =
            |gate: &EffectGate| proof(gate, SpeculativeRun::Tier0, StartupOutcome::Evaluated);
        let foreign = tier0(&gate());
        let refused = live.adopt_speculative(foreign).unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        assert_eq!(live.live(), LiveExecutionPhase::Unowned);

        let owner = startup(&mut live);
        let refused = live.adopt_speculative(tier0(&live)).unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
        assert_eq!(
            live.grant_live(FirstOwner::Tier0).unwrap_err(),
            EffectGateError::LiveAlreadyOwned
        );
        RunHandle::Startup(StartupHandle::Perform(owner))
            .end(&mut live, RunEnding::Unresolved)
            .unwrap();
        assert_eq!(
            live.startup(),
            StartupPhase::Committed(StartupStatus::Unresolved)
        );
        let refused = live.adopt_speculative(refused.kept).unwrap_err();
        assert_eq!(refused.error, EffectGateError::RunAlreadyEnded);
        assert_eq!(
            live.verify_writes::<PendingWrite>(&[]).unwrap_err(),
            EffectGateError::RunStopped
        );
    }

    #[test]
    fn a_verdict_needs_a_committed_startup_and_its_finalizers_an_evaluated_one() {
        let mut live = gate();
        let run = RunHandle::Startup(StartupHandle::Perform(startup(&mut live)));
        assert_eq!(
            run.end(&mut live, RunEnding::Verdict(Finalizers::Skip)),
            Err(EffectGateError::StartupInProgress)
        );

        for (finalizers, expected) in [
            (
                Finalizers::Follow,
                Err(EffectGateError::StartupDidNotEvaluate),
            ),
            (Finalizers::Skip, Ok(())),
        ] {
            let mut live = gate();
            let run = RunHandle::Startup(StartupHandle::Perform(startup(&mut live)))
                .evaluated(&mut live, StartupOutcome::Failed)
                .unwrap();
            assert_eq!(run.end(&mut live, RunEnding::Verdict(finalizers)), expected);
        }
    }

    #[test]
    fn a_reserved_write_blocks_immediate_world_effects() {
        let mut live = gate();
        let search = startup(&mut live).commit_startup(&mut live).unwrap();
        let ticket = search.reserve_write(&mut live).unwrap();
        assert_eq!(ticket.sequence, 1);
        let pending = EffectGateError::DeferredWritePending;
        assert_eq!(live.authorize_write(&search).unwrap_err(), pending);
        assert_eq!(live.authorize_process(&search).unwrap_err(), pending);
        let _print = live.authorize_print(&search).unwrap();
        assert_eq!(
            live.verify_writes(&[ticket]).unwrap_err(),
            EffectGateError::NotFinished
        );
        live.reserved = u32::MAX;
        assert_eq!(
            search.reserve_write(&mut live),
            Err(EffectGateError::WriteSequenceExhausted)
        );
        assert_eq!(live.reserved, u32::MAX);
    }

    #[test]
    fn an_invalid_batch_stops_the_check_before_any_write() {
        for expected in [
            EffectGateError::DeferredWritePending,
            EffectGateError::WriteOutOfOrder,
            EffectGateError::ForeignGate,
        ] {
            let (mut live, tickets) = staged::<3>();
            let mut tickets = Vec::from(tickets);
            match expected {
                EffectGateError::DeferredWritePending => drop(tickets.pop()),
                EffectGateError::WriteOutOfOrder => tickets.swap(1, 2),
                _ => {
                    let (_, [_, _, foreign]) = staged::<3>();
                    tickets[2] = foreign;
                }
            }
            assert_eq!(live.verify_writes(&tickets).unwrap_err(), expected);
            let owner = LiveOwner::Compiled;
            assert_eq!(live.live(), LiveExecutionPhase::Stopped { owner });
            assert_eq!(
                live.verify_writes(&tickets).unwrap_err(),
                EffectGateError::RunStopped
            );
        }
    }

    #[test]
    fn writes_are_released_in_order_once_and_an_error_stops_the_rest() {
        let (mut live, tickets) = staged::<3>();
        let mut released = Vec::new();
        live.verify_writes(&tickets)
            .unwrap()
            .commit(|_, ticket| {
                released.push(ticket.sequence);
                Ok::<_, ()>(())
            })
            .unwrap();
        assert_eq!(released, [1, 2, 3]);
        assert_eq!(
            live.verify_writes(&tickets).unwrap_err(),
            EffectGateError::OutputPublished
        );

        let (mut live, tickets) = staged::<2>();
        let mut attempts = Vec::new();
        let result = live.verify_writes(&tickets).unwrap().commit(|_, ticket| {
            attempts.push(ticket.sequence);
            Err("write failed")
        });
        assert_eq!((result, attempts), (Err("write failed"), Vec::from([1])));
        assert_eq!(
            live.verify_writes(&tickets).unwrap_err(),
            EffectGateError::RunStopped
        );

        let (mut live, tickets) = staged::<1>();
        drop(live.verify_writes(&tickets).unwrap());
        assert_eq!(
            live.verify_writes(&tickets).unwrap_err(),
            EffectGateError::RunStopped
        );
    }

    #[test]
    fn effect_counts_saturate_instead_of_wrapping() {
        assert_eq!(
            EffectCount(u32::MAX - 1).incremented(),
            EffectCount::SATURATED
        );
        assert_eq!(EffectCount::SATURATED.incremented(), EffectCount::SATURATED);
        assert_eq!(EffectCount(3).to_string(), "3");
    }
}
