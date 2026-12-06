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
mod check;
mod compile;
mod error;
mod eval;
mod ir;
mod load;
mod memory;
mod value;

use std::path::{Path, PathBuf};

pub use check::{
    InitCount, InitStep, InitTotals, InvariantErrorAt, Limits, MemoryLimit, NextCause,
    PropertyKind, Replay, Report, Stats, Stop, Trace, Verdict,
};
pub use load::{AfterAssigned, DEFAULT_MAX_SET_SIZE, Options};

/// Loads and checks the spec `spec` under the cfg `cfg`, on a thread of its own with a stack
/// deep enough for recursive definitions
pub fn check(spec: &Path, cfg: &Path, opts: &Options, limits: Limits) -> Result<Report, Stop> {
    let (spec, cfg, opts): (PathBuf, PathBuf, Options) =
        (spec.to_path_buf(), cfg.to_path_buf(), opts.clone());
    let worker = std::thread::Builder::new()
        .name("warpspec-interp".into())
        .stack_size(eval::STACK)
        .spawn(move || check_here(&spec, &cfg, &opts, limits));
    match worker {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(Stop::Unsupported(
                "the interpreter panicked, which is a bug in it".into(),
            ))
        }),
        Err(e) => Err(Stop::Unsupported(format!(
            "the interpreter's thread did not start: {e}"
        ))),
    }
}

/// [`check`] on the calling thread, whose stack must be [`eval::STACK`] deep
fn check_here(spec: &Path, cfg: &Path, opts: &Options, limits: Limits) -> Result<Report, Stop> {
    let prog = load::load(spec, cfg, opts)?;
    check::run(&prog, limits)
}
