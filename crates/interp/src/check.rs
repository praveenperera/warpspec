//! The breadth-first search, as warpspec's CPU runner makes it: level by level, each level's
//! states expanded in order, every successor counted as generated, duplicates and the ones a
//! CONSTRAINT prunes included, and a level's failures reported once the level is expanded,
//! a deadlock before a failed invariant before an error computing a successor

mod dfid;
mod expand;
mod failure;
mod initial;
mod judge;
mod limits;
mod liveness_step;
mod parallel;
mod recovery;
mod report;
mod search;
mod stop;
mod store;
mod symmetry;
mod verdict;
mod witness;

use std::cell::Cell;
use std::time::Instant;

use crate::eval::Machine;
use crate::finalize::{Finalized, Finalizers, finish_search};
use crate::load::Program;
use crate::startup::{Begun, StartupMode, run_startup};
use crate::value::Cutoff;

pub use crate::memory::MemoryLimit;
pub use crate::value::Cancel;
pub use limits::{Limits, Progress};
pub use report::{
    CheckMessages, InitCount, InitialAction, Outdegree, POSSIBLE_REGISTER, PossibleRegisters,
    PrintAt, PrintEntry, PrintLog, PrintPhase, RecoveredTrace, Report, Stats, Trace, Unshown,
};
pub use stop::{NumeralSite, SpecError, Stop};
pub use verdict::{
    CheckError, InitDiagnostic, InitReported, InitStep, InitTotals, InitialContext,
    InvariantErrorAt, Lasso, NextCause, NonBooleanInit, PropertyKind, Pruner, Replay, StateCheck,
    Verdict, ViolatedProperties,
};
pub use warpspec_sema::startup::UnderSymmetry;

pub(crate) use judge::{Breach, Checks, InModel, first_invariant};
pub(crate) use recovery::{Ending, Finalizing};
pub(crate) use report::Printing;
use report::possible_registers;
pub(crate) use search::{SearchInput, TraceRequest, run_started};
pub(crate) use stop::{after_startup, settle_result, stop, stop_without_verdict};
pub(crate) use symmetry::{
    Permutations, check_view_symmetry_order, failing_images, min_orbit, permutations, too_large,
};
pub(crate) use verdict::CheckRaised;
pub(crate) use witness::claim::{
    BoundEvidence, ClaimedOrbits, ClaimedRow, ClaimedRows, GraphEvidence, Lookups, MatchedClaim,
    SearchedEffects, SeenInput, WireReplay,
};
pub use witness::claim::{DumpedSets, GraphWritten};
pub(crate) use witness::cursor::Cursor;
pub(crate) use witness::words::{StateWords, replay_matches};
pub(crate) use witness::{WitnessMismatch, mismatch};

/// Checks `prog` on a thread whose stack is `stack` bytes deep, giving up past `limits`
pub(crate) fn run<'p, F: FnMut(Progress)>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    limits: Limits,
    stack: usize,
    progress: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F,
) -> Result<Report, Stop> {
    let cutoff = Cutoff {
        deadline: Cell::new(limits.max_elapsed.map(|d| Instant::now() + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let mut notes = prog.notes.clone();
    let r = run_with(&m, prog, limits.clone(), &mut notes, progress);
    conclude(&m, prog, &limits, notes, r).map(|(mut report, finalized)| {
        report.finalized = finalized;
        report
    })
}

/// The report of a check on `m` that ended with `r`, the search's findings and what followed
/// them, once nothing after can stop it
pub(crate) fn conclude<T>(
    m: &Machine<'_>,
    prog: &Program,
    limits: &Limits,
    notes: Vec<String>,
    r: Result<(Found, T), Stop>,
) -> Result<(Report, T), Stop> {
    let ((verdict, stats, trace, under_symmetry, coverage, dump), after) =
        settle_result(m, limits, r)?;
    // the finalizers' writes follow the trace TLC printed, once each
    let searched = m
        .output
        .pending_writes
        .borrow()
        .iter()
        .any(crate::java::PendingWrite::by_search);
    if searched && !matches!(verdict, Verdict::Passed) {
        return Err(after_startup(
            m,
            Stop::Unsupported("runtime file writes with a trace that TLC may reconstruct".into()),
        ));
    }
    let regs = m
        .registers
        .values
        .borrow()
        .iter()
        .filter_map(|(k, v)| match k {
            crate::eval::Register::Index(id) => {
                // TLC reads no register here, so this may not count as the spec's read of one
                let text = prog.exec_names.rehearse(|| v.to_string());
                Some((*id, text))
            }
            crate::eval::Register::Named(_) => None,
        })
        .collect();
    let report = Report {
        messages: m.output.messages.take(),
        pending_writes: m.prepare_writes().map_err(|f| after_startup(m, stop(f)))?,
        verdict,
        stats,
        trace,
        prints: m.output.prints.take(),
        notes,
        changed_world: m.output.changed_world.get(),
        under_symmetry,
        draws: m.random.draws.get(),
        init_diagnostic: m.output.init_diagnostic.take(),
        replay_inputs: m.take_replay_inputs(),
        coverage,
        dump,
        possible: prog.possible.then(|| possible_registers(m)),
        regs,
        finalized: None,
    };
    Ok((report, after))
}

pub(crate) type Found = (
    Verdict,
    Stats,
    Option<Trace>,
    Option<UnderSymmetry>,
    Option<crate::diag::CoverageReport>,
    Option<crate::diag::DumpReport>,
);

fn run_with<'a, F: FnMut(Progress)>(
    m: &Machine<'a>,
    prog: &'a Program,
    limits: Limits,
    notes: &mut Vec<String>,
    progress: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F,
) -> Result<(Found, Option<Finalized>), Stop> {
    let finalizers = match prog.finalizes {
        true => Finalizers::of(prog),
        false => None,
    };
    let failed = |verdict, under_symmetry| {
        let finalized = finalizers.as_ref().map(|f| Finalized::nothing(f.not_run()));
        Ok((
            (
                verdict,
                Stats::default(),
                None,
                under_symmetry,
                None,
                crate::diag::empty_dump(prog, &m.authority).map_err(stop)?,
            ),
            finalized,
        ))
    };
    let started = match run_startup(m, StartupMode::Search, notes)? {
        Begun::Searching(started) => *started,
        Begun::Settled {
            verdict,
            under_symmetry,
        } => return failed(verdict, under_symmetry),
    };
    let finalizing = finalizers.map(Finalizing::new);
    let (found, ending) = run_started(
        m,
        prog,
        started,
        limits,
        progress,
        TraceRequest {
            finalizing,
            input: SearchInput::Full,
        },
    )?;
    let finalized = ending
        .map(|ending| finish_search(m, &found.0, &found.1, ending))
        .transpose()?;
    Ok((found, finalized))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{LoadMode, Options, load};
    use std::path::Path;

    /// Next and eight invariants each make a function a state, and no state keeps one
    #[test]
    fn a_serial_search_holds_a_bounded_number_of_closures() {
        let sentinel = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/sentinel");
        let prog = load(
            &sentinel.join("Closures.tla"),
            &sentinel.join("Closures2000.cfg"),
            &Options::default(),
            LoadMode::Bfs,
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let quiet = |_: &PrintLog, _: Option<&UnderSymmetry>| |_: Progress| {};
        let (found, _) = run_with(&m, &prog, Limits::default(), &mut Vec::new(), quiet).unwrap();
        assert_eq!(found.0, Verdict::Passed);
        let stats = &found.1;
        assert_eq!(
            (stats.generated, stats.distinct, stats.depth),
            (2001, 2001, 2001)
        );
        let held = m.lazy.funs.borrow().len();
        assert!(held <= 256 + 8, "{held} functions held after 2001 states");
    }
}
