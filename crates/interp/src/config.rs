//! What one run of the interpreter is given, as one value: the effects its grant allows, the
//! resources it may hold and how it loads and evaluates the spec. Every entry point (a check,
//! a simulation, conformance and the typed [`crate::startup`]) takes a [`RunConfig`], and the
//! grant is the only authority over the run's effects
//!
//! A run's thread gets its stack only from an [`AdmittedStack`], which the memory gate admits
//! before the thread exists, so no entry point spawns a stack the limits leave no room for

use crate::capability::{Recorded, RunGrant};
use crate::check::{Limits, Stop};
use crate::load::Options;
use crate::memory::{Gate, MemoryLimit};
#[cfg(not(target_arch = "wasm32"))]
use warpspec_sema::hir::IdSpace;

/// One run's grant, limits and evaluation options
#[derive(Debug)]
pub struct RunConfig<C: RunGrant> {
    /// What the run may do outside its evaluation, for its whole life
    pub grant: C,
    /// What the run may hold, and how long it may take
    pub limits: Limits,
    /// How the run loads and evaluates the spec
    pub options: Options,
}

impl RunConfig<Recorded> {
    /// A run with `options` and `limits` that keeps its prints and register writes privately
    /// and reads nothing of the host
    pub fn recorded(options: Options, limits: Limits) -> Self {
        RunConfig {
            grant: Recorded::default(),
            limits,
            options,
        }
    }
}

/// A thread stack the memory gate admitted under a run's limits, the one allocation a run
/// makes before it can admit any
#[derive(Debug)]
pub(crate) struct AdmittedStack {
    bytes: usize,
    #[cfg(not(target_arch = "wasm32"))]
    allocation: usize,
}

impl AdmittedStack {
    /// The stack a run under `limit` gets, once the gate admits it
    pub(crate) fn admit(limits: &Limits, options: &Options) -> Result<Self, Stop> {
        if cfg!(target_arch = "wasm32")
            && limits.max_elapsed.is_some()
            && !options.clock.is_injected()
        {
            return Err(Stop::Unsupported(
                "a time limit on wasm32 requires an injected clock".into(),
            ));
        }
        let limit: MemoryLimit = limits.memory;
        let default = crate::eval::stack_for(limit.address_space);
        let bytes = options.stack_bytes.unwrap_or(default);
        #[cfg(not(target_arch = "wasm32"))]
        let allocation = bytes.max(crate::eval::MIN_STACK);
        #[cfg(target_arch = "wasm32")]
        let allocation = bytes;
        let gate = Gate::new(limit);
        match gate.admit(allocation as u64, || {
            format!(
                "no room for the interpreter's {} MiB stack",
                allocation >> 20
            )
        }) {
            Ok(()) => Ok(AdmittedStack {
                bytes,
                #[cfg(not(target_arch = "wasm32"))]
                allocation,
            }),
            Err(fault) => Err(Stop::Memory(
                gate.stopped()
                    .unwrap_or_else(|| fault.message().to_string()),
            )),
        }
    }

    /// Runs `work` on a thread named `name` with this stack, which `work` is told the size
    /// of. `stop` makes the caller's error from a stop the thread itself causes
    #[cfg(target_arch = "wasm32")]
    pub(crate) fn run<T: Send, E: Send>(
        self,
        _name: &str,
        work: impl FnOnce(usize) -> Result<T, E> + Send,
        _stop: impl Fn(Stop) -> E,
    ) -> Result<T, E> {
        work(self.bytes)
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn run<T: Send, E: Send>(
        self,
        name: &str,
        work: impl FnOnce(usize) -> Result<T, E> + Send,
        stop: impl Fn(Stop) -> E,
    ) -> Result<T, E> {
        let bytes = self.bytes;
        // the run numbers the nodes it loads as its caller does
        let space = IdSpace::current();
        std::thread::scope(|scope| {
            let worker = std::thread::Builder::new()
                .name(name.into())
                .stack_size(self.allocation)
                .spawn_scoped(scope, move || space.enter(|| work(bytes)));
            match worker {
                Ok(h) => h.join().unwrap_or_else(|_| {
                    Err(stop(Stop::Fault(format!(
                        "the interpreter panicked on {name}, which is a bug in it"
                    ))))
                }),
                Err(e) => Err(stop(Stop::Memory(format!(
                    "the interpreter's thread did not get its {} MiB stack: {e}",
                    self.allocation >> 20
                )))),
            }
        })
    }
}
