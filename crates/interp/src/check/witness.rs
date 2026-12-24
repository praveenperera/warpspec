//! What a run of the search has to agree with: nothing where it searches on its own ([`Live`]),
//! or a compiled search's claim, whose every fact the run confirms ([`claimed::Claimed`])

pub(super) mod claim;
pub(super) mod claimed;
pub(super) mod cursor;
pub(super) mod path;
pub(super) mod words;

use std::ops::Deref;

use warpspec_abi::wire::claim::Admission;

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::fingerprint::State;
use crate::list::List;
use crate::live::{Expansion, Plan};
use crate::value::Value;

use crate::check::failure::Failure;
use crate::check::initial::InitAtomError;
use crate::check::report::Stats;
use crate::check::search::Search;
use crate::check::verdict::Verdict;

pub(crate) fn mismatch() -> Fault {
    Fault::Internal("compiled evidence differs from the started interpreter".into())
}

pub(super) fn require(ok: bool) -> R<()> {
    ok.then_some(()).ok_or_else(mismatch)
}

/// Where the totals of an expanded state come from
pub(super) enum RowPlan {
    /// The run expands every state, so it counts them itself
    Counted,
    /// The run expands only the state the claimed search stopped in, whose totals these are
    Claimed(Stats),
}

/// What to do with a successor the constraints keep
pub(super) enum Take {
    /// Keep it unless the run's own seen set holds it
    Admit,
    /// Check it repeats `prior`, a discovery outside the states the run keeps
    Repeats { discovery: u64, prior: List<Value> },
}

/// What the search made of a successor TLC's replay of the failing step meets
pub(super) enum RowStanding {
    /// It stood for no discovery before the row, or the run's own seen set tells
    New,
    /// It repeated a discovery, whose key the replay of the row has checked
    CheckedRepeat,
    /// The search says it repeats this discovery, whose key is still to be checked
    Repeats(List<Value>),
}

/// A failure the evidence agrees with, which only [`Evidence::accept`] gives. Nothing else can
/// be recovered or reported as the check's verdict
pub(super) struct VerifiedFailure(Failure);

impl VerifiedFailure {
    pub(super) fn into_failure(self) -> Failure {
        self.0
    }

    /// The false invariant TLC's call-stack replay of this failure goes past, which the
    /// evidence confirmed when the search went past it
    pub(super) fn replayed_step(&self) -> ContinueStep {
        ContinueStep(())
    }
}

impl Deref for VerifiedFailure {
    type Target = Failure;

    fn deref(&self) -> &Failure {
        &self.0
    }
}

/// Proof that the evidence holds the false invariant `--continue` goes past, given by
/// [`Evidence::violation`]
pub(super) struct ContinueStep(());

/// What each step of a run is checked against. A run with nothing to agree with costs nothing:
/// every method of [`Live`] is empty
pub(super) trait Evidence: Sized {
    /// Whether the run searches on its own, so it may expand in parallel, stop at a limit and
    /// record its graph
    const LIVE: bool;

    /// Whether the claimed search deepened iteratively
    fn deepened(&self) -> bool;

    /// Goes on to the next expanded state, kept state `parent`
    fn begin_row(&mut self, parent: u32) -> R<()>;

    fn row_plan(&self) -> RowPlan;

    /// What to do with the next successor
    fn take(&self) -> R<Take>;

    /// Checks the next state, built by the action `split` or by Init, and what became of it
    fn candidate(&mut self, state: State<'_>, split: Option<u64>, admission: Admission) -> R<()>;

    /// Checks that an error generating a successor, or a constraint's error on one, was met in
    /// the action `split`
    fn generated(&mut self, split: Option<u64>) -> R<()>;

    /// Checks the VIEW's `error` on the next state, as [`Evidence::candidate`]
    fn failed_view(&mut self, state: State<'_>, split: Option<u64>, error: &Fault) -> R<()>;

    /// Checks that invariant `index` is the next one the search went past
    fn violation(&mut self, index: usize, name: &str) -> R<ContinueStep>;

    /// What the search made of successor `at` of the failing step, which is `t`
    fn standing(&self, at: u64, t: &List<Value>) -> R<RowStanding>;

    /// The error the claimed search met in TLC's liveness step on `from`, just expanded again
    fn raised_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
    ) -> R<Option<Expansion>>;

    /// How the claimed search's liveness step on `from` ended after a failure stopped its
    /// expansion
    fn stopped_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
    ) -> R<Expansion>;

    /// Checks the temporal predicate that raised on an initial state, where Init's first pass
    /// stops before the state's own checks
    fn initial_atom(s: &Search<'_, '_, Self>, error: &InitAtomError) -> R<()>;

    /// Checks an Init that left a variable of the state `vars` unassigned
    fn initial_incomplete(s: &Search<'_, '_, Self>, vars: &[Option<Value>]) -> R<()>;

    /// Checks the TLC error Init itself raised
    fn initial_raised(s: &Search<'_, '_, Self>, error: &Fault) -> R<()>;

    /// Checks what stopped Init's first pass at an initial state: `failure`, or an error of the
    /// VIEW or a constraint where there is none
    fn initial_check(s: &Search<'_, '_, Self>, failure: Option<Failure>) -> R<()>;

    /// Checks the failure the search stopped at, after which its effects may run
    fn accept(s: &Search<'_, '_, Self>, failure: Failure) -> R<VerifiedFailure>;

    /// Checks that a search which ended with `verdict` left nothing of the evidence unconfirmed
    fn finish(s: &Search<'_, '_, Self>, verdict: &Verdict) -> R<()>;
}

/// A run that searches on its own
pub(super) struct Live;

impl Evidence for Live {
    const LIVE: bool = true;

    #[inline]
    fn deepened(&self) -> bool {
        false
    }

    #[inline]
    fn begin_row(&mut self, _: u32) -> R<()> {
        Ok(())
    }

    #[inline]
    fn row_plan(&self) -> RowPlan {
        RowPlan::Counted
    }

    #[inline]
    fn take(&self) -> R<Take> {
        Ok(Take::Admit)
    }

    #[inline]
    fn candidate(&mut self, _: State<'_>, _: Option<u64>, _: Admission) -> R<()> {
        Ok(())
    }

    #[inline]
    fn generated(&mut self, _: Option<u64>) -> R<()> {
        Ok(())
    }

    #[inline]
    fn failed_view(&mut self, _: State<'_>, _: Option<u64>, _: &Fault) -> R<()> {
        Ok(())
    }

    #[inline]
    fn violation(&mut self, _: usize, _: &str) -> R<ContinueStep> {
        Ok(ContinueStep(()))
    }

    #[inline]
    fn standing(&self, _: u64, _: &List<Value>) -> R<RowStanding> {
        Ok(RowStanding::New)
    }

    #[inline]
    fn raised_step<'p>(
        &self,
        _: &Machine<'p>,
        _: &Plan<'p>,
        _: &List<Value>,
    ) -> R<Option<Expansion>> {
        Ok(None)
    }

    fn stopped_step<'p>(&self, _: &Machine<'p>, _: &Plan<'p>, _: &List<Value>) -> R<Expansion> {
        // only a claimed search leaves its liveness step to the evidence
        Err(mismatch())
    }

    #[inline]
    fn initial_atom(_: &Search<'_, '_, Self>, _: &InitAtomError) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_incomplete(_: &Search<'_, '_, Self>, _: &[Option<Value>]) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_raised(_: &Search<'_, '_, Self>, _: &Fault) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_check(_: &Search<'_, '_, Self>, _: Option<Failure>) -> R<()> {
        Ok(())
    }

    #[inline]
    fn accept(_: &Search<'_, '_, Self>, failure: Failure) -> R<VerifiedFailure> {
        Ok(VerifiedFailure(failure))
    }

    #[inline]
    fn finish(_: &Search<'_, '_, Self>, _: &Verdict) -> R<()> {
        Ok(())
    }
}
