//! Options that control how the interpreter loads and checks a specification

use std::path::PathBuf;

/// TLC's default `-maxSetSize` limit (`TLCGlobals.setBound`) on constructed sets
pub use warpspec_value::DEFAULT_MAX_SET_SIZE;

pub use warpspec_abi::check_order::CycleSearch;
pub use warpspec_sema::evaluation::AfterAssigned;

/// How to load and check a spec, beyond the spec and cfg themselves
#[derive(Clone, Debug)]
pub struct Options {
    /// Literal and arithmetic semantics fixed before loading
    pub integers: crate::IntegerPolicy,
    /// Directories searched for modules before the spec's own, in order, as TLC searches its
    /// working directory first
    pub lib_first: Vec<PathBuf>,
    /// Directories searched for modules after the spec's own, in order
    pub libs: Vec<PathBuf>,
    /// Leave the PROPERTIES that need the liveness pass unchecked, with a note, rather than
    /// refuse the spec (`--skip-liveness`)
    pub skip_liveness: bool,
    /// Whether a breadth-first search looks for cycles that violate a temporal property once
    /// it is done (TLC's `-lncheck off` skips that). A simulation always does, as TLC's does
    pub cycle_search: CycleSearch,
    /// Report no deadlock whatever the cfg says (`--no-deadlock`)
    pub no_deadlock: bool,
    /// The distinct states a search may keep (`--slots`). One that passes them stops with
    /// [`crate::check::Stop::TableFull`] at the end of the level it is in
    pub slots: Option<u64>,
    /// What Next does with its conjuncts once every variable is assigned
    pub after_assigned: AfterAssigned,
    /// TLC's `-maxSetSize` bound on constructed enumerated sets (default 1,000,000)
    pub max_set_size: u64,
    /// A finalizer the caller runs after a breadth-first check consumes the worker
    /// counterexample or its register writes (breadth-first search; a run that finalizes in the
    /// interpreter reads its cfg instead)
    pub counterexample: bool,
    /// Who runs the cfg's ALIAS and POSTCONDITIONs once a breadth-first check ends
    pub finalizers: FinalizerOwner,
    /// TLC's `-fp`, the fingerprint polynomial whose hash codes order TLC's Java hash maps
    /// and `TLCGet("config").fingerprint` reports, at random where it is not given
    pub fp: Option<u8>,
    /// TLC's `-seed`, as the bits of its Java long, which `TLCGet("config").seed` reports, at
    /// random where it is not given
    pub seed: Option<u64>,
    /// Threads the search may use
    pub workers: u32,
    /// Who chose `workers`, which decides whether the spec sees it
    pub worker_choice: WorkerChoice,
    /// Collect per-action coverage counts (`--coverage`)
    pub coverage: bool,
    /// Write explored states / state graph (`--dump-dot`, `--dump-states`)
    pub dump: Option<crate::diag::DumpOption>,
    /// Every file the command writes, which loading refuses where one is a file it reads
    pub outputs: super::Outputs,
    /// The checks the command line adds once the search ends, in its order: counterexample
    /// files to write (`--dump-trace-json`, `--dump-trace-tla`) and TLC's `-postCondition`s
    pub command_checks: Vec<crate::diag::CommandCheck>,
    /// Print each state of a counterexample as the cfg's VIEW of it (TLC's `-view`)
    pub view_trace: Option<ViewTraceOption>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub continue_search: bool,
    /// How to group continued failures and choose the exit code
    pub continue_policy: warpspec_abi::check_order::ContinueExitPolicy,
    /// True when running under `--simulate`, so `TLCGet("config").mode` returns `"simulate"`
    pub simulate_mode: bool,
    /// Maximum behavior length in states for iterative deepening
    pub dfid: Option<std::num::NonZeroU32>,
    /// Java system properties (`-Dname=value`) and profile (`Native` vs `Java`), controlling
    /// `TLCGet("-D...")` and action composition (`\cdot`)
    pub jvm: warpspec_sema::JvmProperties,
    /// Whether TLC loads `_TLCTrace.tla` at startup for trace-exploration spec generation
    /// (`false` under `-noGenerateSpecTE` / `-noTE` / `-noGenerateSpecTEBin` / `-noTEBin` /
    /// `-tool` / `-continue` or for `*_TTrace*` spec files)
    pub generate_spec_te: bool,
    /// TLC's `-tool` framing for error messages held as ALIAS values
    pub tool_messages: bool,
}

impl Options {
    /// The workers TLC is taken to run the check on, which `TLCGet("config").worker` reports
    /// and which decide the totals and registers a finalizer can read
    pub fn tlc_workers(&self) -> u32 {
        match self.worker_choice {
            WorkerChoice::Requested => self.workers,
            WorkerChoice::Automatic => 1,
        }
    }
}

/// Who chose the threads in [`Options::workers`]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum WorkerChoice {
    /// The command line, as TLC's `-workers` does, so the spec runs as on that many of TLC's
    /// workers
    #[default]
    Requested,
    /// WarpSpec, to fit the machine. The spec runs as on the one worker TLC has by default,
    /// so its answer does not depend on how many cores the machine has
    Automatic,
}

/// How TLC's `-view` prints a counterexample
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewTraceOption {
    /// Print the states TLC's `-difftrace` does not show whole by the variables that changed
    pub diff: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            integers: crate::IntegerPolicy::Math,
            lib_first: Vec::new(),
            libs: Vec::new(),
            skip_liveness: false,
            cycle_search: CycleSearch::Run,
            no_deadlock: false,
            slots: None,
            after_assigned: AfterAssigned::default(),
            max_set_size: DEFAULT_MAX_SET_SIZE,
            counterexample: false,
            finalizers: FinalizerOwner::Interpreter,
            fp: None,
            seed: None,
            workers: 1,
            worker_choice: WorkerChoice::default(),
            coverage: false,
            dump: None,
            outputs: super::Outputs::default(),
            command_checks: Vec::new(),
            view_trace: None,
            continue_search: false,
            continue_policy: warpspec_abi::check_order::ContinueExitPolicy::RankedPrimary,
            simulate_mode: false,
            dfid: None,
            jvm: warpspec_sema::JvmProperties::default(),
            generate_spec_te: true,
            tool_messages: false,
        }
    }
}

/// Who runs the cfg's ALIAS and POSTCONDITIONs once a breadth-first check ends
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FinalizerOwner {
    /// The check, on its own machine, in TLC's order
    #[default]
    Interpreter,
    /// The caller, which orders them after finalizers of its own (`_POSSIBLE`, `-dumpTrace`)
    Caller,
}
