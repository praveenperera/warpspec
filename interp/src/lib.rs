//! warpspec's Tier-0 model checker: a dynamic TLA+ interpreter that checks a spec in process,
//! with no code generation and no compiler, as TLC would
//!
//! It reads the spec with [`warpspec_syntax`] (SANY's checks, the lowered expression tree and
//! TLC's cfg), resolves every name once, and searches breadth first, counting, ranking and
//! printing what it finds as warpspec's CPU runner does. Values are compact (integers,
//! Booleans, strings and model values inline; sets, sequences, records and functions shared
//! behind `Rc`), ordered as TLC orders them, and hashed structurally.
//!
//! Soundness comes first: whatever the interpreter does not evaluate as TLC does stops the
//! check with [`Stop::Unsupported`] instead of a guess, so a caller can hand the spec to
//! another engine. A search that grows past its [`Limits`] stops with [`Stop::Limit`], and
//! one that would pass the memory they let it hold with [`Stop::Memory`]
//!
//! ```no_run
//! use std::path::Path;
//! use warpspec_interp::{Limits, Options, check};
//!
//! let report = check(Path::new("HourClock.tla"), Path::new("HourClock.cfg"), &Options::default(), Limits::default());
//! println!("{:?}", report.map(|r| r.verdict));
//! ```

mod action;
mod builtins;
mod bundled;
mod cbor;
mod check;
mod compile;
mod early;
mod error;
mod eval;
mod formats;
mod fp64;
mod ir;
mod java;
mod list;
mod live;
mod load;
mod memory;
mod par;
mod tlc_bin;
mod value;

use std::path::{Path, PathBuf};

pub use check::{
    Cancel, InitCount, InitStep, InitTotals, InvariantErrorAt, Lasso, Limits, MemoryLimit,
    NextCause, PropertyKind, Pruner, Replay, Report, Stats, Stop, Trace, UnderSymmetry, Verdict,
};
pub use java::EffectPolicy;
pub use load::{AfterAssigned, DEFAULT_MAX_SET_SIZE, Options, SymmetryLiveness};

/// Loads and checks the spec `spec` under the cfg `cfg`, on a thread of its own with a stack
/// deep enough for recursive definitions, or as deep as the address-space limit in `limits`
/// leaves room for
pub fn check(spec: &Path, cfg: &Path, opts: &Options, limits: Limits) -> Result<Report, Stop> {
    let (spec, cfg, opts): (PathBuf, PathBuf, Options) =
        (spec.to_path_buf(), cfg.to_path_buf(), opts.clone());
    let stack = eval::stack_for(limits.memory.address_space);
    // the thread's stack is the one allocation a check makes before it can admit any, and
    // loading the spec allocates before the search measures anything: both need room
    let gate = memory::Gate::new(limits.memory);
    if gate
        .admit(stack as u64, || {
            format!("no room for the interpreter's {} MiB stack", stack >> 20)
        })
        .is_err()
        && let Some(why) = gate.stopped()
    {
        return Err(Stop::Memory(why));
    }
    let worker = std::thread::Builder::new()
        .name("warpspec-interp".into())
        .stack_size(stack)
        .spawn(move || check_here(&spec, &cfg, &opts, limits, stack));
    match worker {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(Stop::Unsupported(
                "the interpreter panicked, which is a bug in it".into(),
            ))
        }),
        Err(e) => Err(Stop::Memory(format!(
            "the interpreter's thread did not get its {} MiB stack: {e}",
            stack >> 20
        ))),
    }
}

/// [`check`] on the calling thread, whose stack is `stack` bytes deep
fn check_here(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    limits: Limits,
    stack: usize,
) -> Result<Report, Stop> {
    let prog = load::load(spec, cfg, opts)?;
    check::run(&prog, limits, stack)
}
