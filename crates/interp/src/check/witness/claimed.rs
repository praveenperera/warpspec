//! A run that confirms a compiled search's claim: the claim's side of [`Evidence`], and
//! [`Search::verify`], the one way a claim becomes a verdict

use warpspec_abi::SiteRef;
use warpspec_abi::finalization::SearchCounts;
use warpspec_abi::wire::claim::{self, Admission, Unchecked};

use crate::error::{Fault, R, TlcError};
use crate::eval::{Effects, Machine};
use crate::fingerprint::State;
use crate::list::List;
use crate::live::{AtomFault, Expansion, Plan, WalkedStates};
use crate::startup::{Invariant, Ordinal};
use crate::value::Value;

use crate::check::dfid::RowTotals;
use crate::check::failure::{FailedPart, Failure};
use crate::check::initial::InitAtomError;
use crate::check::judge::{Breach, Checks};
use crate::check::limits::Progress;
use crate::check::liveness_step::Unrecorded;
use crate::check::recovery::view::StateReplay;
use crate::check::report::{InitCount, Stats};
use crate::check::search::{Explored, LassoShown, Search};
use crate::check::verdict::{CheckRaised, NextCause, Pruner, Verdict};
use crate::check::witness::claim::{AdmissionFault, Terminal, WireReplay};
use crate::check::witness::path::ClaimedLasso;
use crate::check::witness::{
    ContinueStep, Evidence, RowPlan, RowStanding, Take, VerifiedFailure, WitnessMismatch, check,
    mismatch,
};

/// The global count never comes from a local node index, even after path-only replay
#[derive(Default)]
pub(in crate::check) struct SearchTotals(Stats);

impl std::ops::Deref for SearchTotals {
    type Target = Stats;
    fn deref(&self) -> &Stats {
        &self.0
    }
}

impl SearchTotals {
    pub(in crate::check) fn admit(&mut self, m: &Machine<'_>, checks: Checks, level: u64) -> R<()> {
        self.0.distinct = self
            .0
            .distinct
            .checked_add(1)
            .ok_or_else(|| Fault::unsupported("distinct state count overflow"))?;
        if checks == Checks::All {
            m.search.distinct.set(Some(self.0.distinct));
            m.search
                .diameter
                .set(Some(m.search.diameter.get().unwrap_or(1).max(level)));
        }
        Ok(())
    }

    pub(in crate::check) fn finish_init(&mut self) {
        self.0.init = Some(InitCount {
            generated: self.generated,
            distinct: self.distinct,
        });
    }

    pub(in crate::check) fn generated(&mut self, count: u64) {
        self.0.generated = count;
    }

    pub(in crate::check) fn credit(&mut self, count: u64) -> R<()> {
        self.0.generated = self
            .generated
            .checked_add(count)
            .ok_or_else(|| Fault::unsupported("generated state count overflow"))?;
        Ok(())
    }

    pub(in crate::check) fn queue(&mut self, count: u64) {
        self.0.queue = count;
    }

    pub(in crate::check) fn close_depth(&mut self, depth: u64) {
        self.0.depth = depth;
    }

    pub(in crate::check) fn expanded(&mut self, width: usize) {
        self.0.widest_level = self.widest_level.max(width as u64);
    }

    pub(in crate::check) fn finish(self, seconds: f64) -> Stats {
        Stats { seconds, ..self.0 }
    }

    pub(in crate::check) fn workers(&mut self, workers: u32, dispatch: claim::Dispatch) {
        self.0.workers = std::num::NonZeroU32::new(workers);
        self.0.dispatch = Some(dispatch);
    }
}

/// BFS cannot go past a child of the expanded parent. DFID may descend one
/// level past the deepest state retained on its replay path
pub(in crate::check) enum ReplayDepth {
    Bfs { parent: u64 },
    Dfid,
}

/// Only a bound claim can supply whole-search totals
pub(crate) struct ClaimTotals(Stats);

impl WireReplay {
    /// What the failing action gave after the successor it failed on
    fn left_unchecked(&self) -> R<Unchecked> {
        match self.last_row()?.visit {
            claim::Visit::Iteration { unchecked, .. } => Ok(unchecked),
            claim::Visit::Dequeue => Err(mismatch()),
        }
    }

    /// Whether the search left its last row at a check that raised, before the last successor of
    /// the action. The run makes that row's effects, as the search did not come to all of them
    pub(super) fn cut(&self) -> R<bool> {
        Ok(match self.last_row()?.visit {
            claim::Visit::Iteration { unchecked, .. } => {
                matches!(unchecked, Unchecked::AtLeast(_))
            }
            claim::Visit::Dequeue => false,
        })
    }

    /// Ends the claim before the action `split`, in which the run found Next raising
    fn supersede(&mut self, split: u64) -> R<()> {
        let history = self.history()?;
        let row = self.last_row()?;
        let action = row.emissions.get(self.emitted..).ok_or_else(mismatch)?;
        let same = |o: &claim::Occurrence| u64::from(o.action) == split;
        check(action.iter().all(|e| same(&e.occurrence)), || {
            WitnessMismatch::SupersededAction { split }
        })?;
        let (emitted, before) = (row.emissions.len(), row.emissions.len() - action.len());
        let rows = history.rows.split_last().ok_or_else(mismatch)?.1;
        let whole = rows.iter().map(|row| (&row.visit, &row.emissions[..]));
        let totals = RowTotals::of(whole.chain([(&row.visit, &row.emissions[..before])]))?;
        let init = (self.expected.init)
            .ok_or_else(|| WitnessMismatch::MissingInitialTotals.into_fault())?;
        self.expected.generated = init.generated + totals.generated;
        self.expected.distinct = init.distinct + totals.distinct;
        self.expected.depth = totals.deepest;
        self.emitted = emitted;
        self.superseded = true;
        Ok(())
    }

    pub(super) fn totals(&self) -> ClaimTotals {
        ClaimTotals(self.expected.clone())
    }
}

impl ClaimTotals {
    fn check_bounds(&self, seen: &SearchTotals, retained: u64, depth: ReplayDepth) -> R<()> {
        let upper = match depth {
            ReplayDepth::Bfs { parent } => parent,
            ReplayDepth::Dfid => retained,
        }
        .saturating_add(1);
        super::require(
            self.0.generated >= seen.generated
                && self.0.distinct >= seen.distinct
                && (retained..=upper).contains(&self.0.depth),
        )
    }

    /// Publish the bound search totals to TLCGet and the final report
    pub(crate) fn install(self, m: &Machine<'_>) -> Stats {
        m.search.distinct.set(Some(self.0.distinct));
        m.search.diameter.set(Some(self.0.depth));
        self.0
    }
}

impl RowPlan {
    pub(in crate::check) fn settle<E: Evidence>(
        self,
        search: &mut Search<'_, '_, E>,
        depth: ReplayDepth,
    ) -> R<()> {
        if let Self::Claimed(totals) = self {
            totals.check_bounds(&search.stats, search.depth(), depth)?;
            search.stats = SearchTotals(totals.install(search.m));
        }
        Ok(())
    }
}

/// The claim a run confirms, step by step
pub(in crate::check) struct Claimed(pub(super) Box<WireReplay>);

impl Claimed {
    pub(in crate::check) fn new(claim: Box<WireReplay>) -> Self {
        Claimed(claim)
    }
}

impl<'m, 'p> Search<'m, 'p, Claimed> {
    /// Runs again the part of the search the claim says decided it, and gives the claim's
    /// verdict if every step agrees
    pub(in crate::check) fn verify(&mut self, publish: &mut dyn FnMut(Progress)) -> R<Explored> {
        if let Terminal::Cycle { .. } = self.evidence.0.terminal()? {
            return self.verify_cycle();
        }
        if self.evidence.0.continued.is_some() {
            return self.search(publish).map(Explored::from);
        }
        // the graph limit bounds exploration, not the supplied witness
        self.limits.max_distinct = None;
        match self.evidence.0.terminal()? {
            Terminal::Expansion { .. } | Terminal::TemporalNext { .. } => {
                let stem = self.evidence.0.stem()?;
                // the witness holds one path of the graph TLC's liveness step runs over
                if let Some(g) = self.live.take()
                    && !g.plan.is_vacuous()
                {
                    self.unrecorded = Some(Unrecorded::Claimed(Box::new(g.plan)));
                }
                self.witness_expansion(stem)
            }
            Terminal::SafetyTemporal { .. } => self.witness_safety(),
            Terminal::Init(_) => self.initial_failure(
                publish,
                WitnessMismatch::InitialFailureDidNotRepeat.into_fault(),
            ),
            Terminal::Pass(_) | Terminal::Cycle { .. } => {
                Err(WitnessMismatch::UnexpectedTerminalInVerify.into_fault())
            }
        }
        .map(Explored::from)
    }

    pub(super) fn install_claim(&mut self) {
        self.stats = SearchTotals(self.evidence.0.totals().install(self.m));
    }

    fn verify_cycle(&mut self) -> R<Explored> {
        // the cycle verifies the supplied seen set against the whole search
        self.install_claim();
        let w = &self.evidence.0;
        let Terminal::Cycle {
            source,
            lasso,
            status,
        } = w.terminal()?
        else {
            return Err(WitnessMismatch::ExpectedCycleTerminal.into_fault());
        };
        if w.continued.is_some() {
            let count = w.events()?.len();
            check(count == 0, || {
                WitnessMismatch::ContinuedCycleHasEarlierEvents { count }
            })?;
        }
        let full_states =
            self.live.is_none() && matches!(self.unrecorded, Some(Unrecorded::Symmetry(_)));
        if full_states {
            // an unreduced SYMMETRY lasso walks concrete states that were not orbit
            // representatives, so safety checks do not run on them during replay
            self.checks = Checks::Temporal;
        }
        let plan = match (&self.live, &self.unrecorded) {
            (Some(g), _) => &g.plan,
            (None, Some(Unrecorded::Symmetry(plan))) => plan.as_ref(),
            _ => return Err(WitnessMismatch::MissingLivenessPlan.into_fault()),
        };
        let ClaimedLasso { violation, states } =
            self.evidence
                .0
                .cycle(self, plan, source, lasso, status, full_states)?;
        let (properties, shown) = if violation.walk.is_some() {
            self.m.set_effects(Effects::Run);
            let walked = WalkedStates {
                plan,
                states: &states,
            };
            let replay = StateReplay {
                search: self,
                states: &states,
            };
            let finalizers = self.finalizing.as_ref().map(|f| &f.finalizers);
            let counts = self.stop_counts();
            let (properties, finalized) =
                violation.print(self.m, walked, &replay, finalizers, counts)?;
            (properties, LassoShown::Recovered(finalized))
        } else {
            let properties = violation.name(self.m, plan)?;
            self.m.set_effects(Effects::Run);
            (properties, LassoShown::Unprinted(violation.states))
        };
        let lasso = violation.lasso;
        Ok(Explored::Lasso(
            Verdict::LivenessViolated { properties, lasso },
            shown,
        ))
    }
}

impl Evidence for Claimed {
    const LIVE: bool = false;

    fn deepened(&self) -> bool {
        matches!(self.0.claim.request().search, claim::Search::Dfid { .. })
    }

    fn feeds_graph(&self) -> R<bool> {
        Ok(match self.0.terminal()? {
            Terminal::Init(_) => true,
            Terminal::Pass(_)
            | Terminal::Expansion { .. }
            | Terminal::TemporalNext { .. }
            | Terminal::SafetyTemporal { .. }
            | Terminal::Cycle { .. } => false,
        })
    }

    fn begin_row(&mut self, parent: u32) -> R<()> {
        self.0.begin_row(parent)
    }

    fn row_plan(&self) -> RowPlan {
        match self.0.continued {
            Some(_) => RowPlan::Counted,
            None => RowPlan::Claimed(self.0.totals()),
        }
    }

    fn take(&self) -> R<Take> {
        // a continued claim is a whole search, whose repeats the run keeps itself
        if self.0.continued.is_some() {
            return Ok(Take::Admit);
        }
        Ok(match self.0.prior()? {
            Some((discovery, prior)) => Take::Repeats { discovery, prior },
            None => Take::Admit,
        })
    }

    fn candidate(
        &mut self,
        b: crate::value::Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        admission: Admission,
    ) -> R<()> {
        self.0.candidate(b, state, split, admission)
    }

    fn dropped(&mut self, split: u64) -> R<()> {
        self.0.cursor.advance(split).map(drop)
    }

    fn superseded(&mut self, split: Option<u64>) -> R<bool> {
        if !self.0.cut()? {
            return Ok(false);
        }
        let split = split.ok_or_else(|| WitnessMismatch::MissingGenerationSplit.into_fault())?;
        self.0.supersede(split)?;
        Ok(true)
    }

    fn unchecked(&mut self, count: u64) -> R<()> {
        let claimed = self.0.left_unchecked()?;
        let missed = claimed
            .missed(count)
            .ok_or_else(|| WitnessMismatch::UncheckedCount { claimed, count }.into_fault())?;
        self.0.expected.generated += missed;
        Ok(())
    }

    fn generated(&mut self, split: Option<u64>) -> R<()> {
        // the VIEW's error already agreed with the claim, on the state it was computed for
        if matches!(self.0.admission_fault, Some(AdmissionFault::View(_))) {
            return Ok(());
        }
        self.0.generation(split)
    }

    fn failed_view(
        &mut self,
        b: crate::value::Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        error: &Fault,
    ) -> R<()> {
        self.0.failed_view(b, state, split, error)
    }

    fn failed_constraint(
        &mut self,
        m: &Machine<'_>,
        state: State<'_>,
        index: usize,
        raised: CheckRaised,
    ) -> R<()> {
        let mismatch = || WitnessMismatch::InitialConstraintMismatch { index };
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Check(claim::InitialCheck::Constraint { which, fault }),
            ..
        }) = self.0.terminal()?
        else {
            return Err(mismatch().into_fault());
        };
        let (constraints, _) = m.constraints().project(&m.prog.written_constraints);
        check(
            which.index as usize == index
                && constraints.get(index).map(|c| c.name) == Some(which.name.as_str())
                && raised.may_be_claimed(fault.raised),
            mismatch,
        )?;
        self.0
            .candidate(m.budget(), state, None, Admission::BeforeInsertion)?;
        self.0.admission_fault = Some(AdmissionFault::Constraint);
        Ok(())
    }

    fn violation(&mut self, index: Ordinal<Invariant>, name: &str) -> R<ContinueStep> {
        self.0.violation(index, name)?;
        Ok(ContinueStep(()))
    }

    fn standing(&self, b: crate::value::Budget<'_>, at: u64, t: &List<Value>) -> R<RowStanding> {
        self.0.standing(b, at, t)
    }

    fn raised_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
    ) -> R<Option<Expansion>> {
        let Terminal::TemporalNext { raised, .. } = self.0.terminal()? else {
            return Ok(None);
        };
        Ok(Some(Expansion::AtomFault {
            atom: raised.atom.name.as_str().to_owned(),
            fault: self.0.atom_fault(m, plan, from, raised)?,
        }))
    }

    // the claim's own search refuses a safety-temporal violation there, and no compiled
    // temporal PROPERTY prints or writes
    fn stopped_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
    ) -> R<Expansion> {
        let Terminal::Expansion { step, .. } = self.0.terminal()? else {
            return Err(WitnessMismatch::StoppedStepWithoutExpansion.into_fault());
        };
        Ok(match step {
            Some(claim::StoppedStep::Passed) => Expansion::Complete,
            Some(claim::StoppedStep::Raised(raised)) => Expansion::AtomFault {
                atom: raised.atom.name.as_str().to_owned(),
                fault: self.0.atom_fault(m, plan, from, raised)?,
            },
            None => {
                return Err(Fault::unsupported(
                    "the liveness step after a stop, which the compiled search did not make",
                ));
            }
        })
    }

    fn initial_atom(s: &Search<'_, '_, Self>, error: &InitAtomError) -> R<()> {
        let w = &s.evidence.0;
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Check(claim::InitialCheck::Atom { which, fault }),
            ..
        }) = w.terminal()?
        else {
            return Err(WitnessMismatch::ExpectedInitialAtomFault.into_fault());
        };
        check(raises(which, *fault, &error.atom, &error.error), || {
            WitnessMismatch::InitialAtomFaultMismatch {
                expected_atom: which.name.as_str().to_owned(),
                actual_atom: error.atom.clone(),
                expected_raised: fault.raised,
                actual_raised: CheckRaised::of(&error.error.to_fault())
                    .and_then(CheckRaised::claimed),
            }
        })?;
        w.settle(s)
    }

    fn initial_incomplete(s: &Search<'_, '_, Self>, vars: &[Option<Value>]) -> R<()> {
        let w = &s.evidence.0;
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Incomplete(state),
            ..
        }) = w.terminal()?
        else {
            return Err(WitnessMismatch::ExpectedInitialIncomplete.into_fault());
        };
        check(w.partial_matches(s.m.budget(), vars, state)?, || {
            WitnessMismatch::InitialIncompleteStateMismatch
        })?;
        // the wire counts the incomplete emission, the diagnostic excludes it
        let mut counts = crate::finalize::search_counts(s.m, &s.stats);
        if !s.deepens() {
            counts.generated = counts
                .generated
                .checked_add(1)
                .ok_or_else(|| WitnessMismatch::InitialIncompleteCountOverflow.into_fault())?;
            counts.initial = counts.generated;
        }
        w.settle_at(s, counts)
    }

    fn initial_raised(s: &Search<'_, '_, Self>, error: &Fault) -> R<()> {
        let w = &s.evidence.0;
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Generation(site),
            ..
        }) = w.terminal()?
        else {
            return Err(WitnessMismatch::ExpectedInitialGenerationFault.into_fault());
        };
        let actual_raised = CheckRaised::of(error).and_then(CheckRaised::claimed);
        check(site.site == 0 && actual_raised == Some(site.raised), || {
            WitnessMismatch::InitialGenerationFaultMismatch {
                site: site.site,
                expected_raised: site.raised,
                actual_raised,
            }
        })?;
        w.settle(s)
    }

    fn initial_check(s: &Search<'_, '_, Self>, failure: Option<Failure>) -> R<()> {
        let w = &s.evidence.0;
        if w.admission_fault.is_some() {
            check(failure.is_none(), || {
                WitnessMismatch::UnexpectedFailureAfterAdmissionError
            })?;
            return w.settle(s);
        }
        Self::accept(
            s,
            failure.ok_or_else(|| WitnessMismatch::MissingInitialCheckFailure.into_fault())?,
        )
        .map(drop)
    }

    fn initial_class(s: &Search<'_, '_, Self>, raised: CheckRaised) -> R<()> {
        use claim::{InitFault, InitialCheck as I, Predicate};
        let Terminal::Init(claim::InitExit {
            failure: InitFault::Check(claimed),
            ..
        }) = s.evidence.0.terminal()?
        else {
            return Err(WitnessMismatch::MissingInitialCheckFailure.into_fault());
        };
        let stated = match claimed {
            I::Constraint { fault, .. }
            | I::Atom { fault, .. }
            | I::Invariant {
                predicate: Predicate::Raised { fault },
                ..
            }
            | I::Property {
                predicate: Predicate::Raised { fault },
                ..
            } => fault.raised,
            // the first pass fingerprints without sources, as the claim does, and checked it
            I::View { .. } => return Ok(()),
            // the model kept no class, so the replayed error supplies it
            I::Invariant {
                predicate: Predicate::Unclassified {},
                ..
            }
            | I::Property {
                predicate: Predicate::Unclassified {},
                ..
            } => return Ok(()),
            I::Invariant {
                predicate: Predicate::Violated {} | Predicate::EncodingOverflow { .. },
                ..
            }
            | I::Property {
                predicate: Predicate::Violated {} | Predicate::EncodingOverflow { .. },
                ..
            } => return Err(WitnessMismatch::MissingInitialCheckFailure.into_fault()),
        };
        let actual_raised = raised.claimed();
        check(actual_raised == Some(stated), || {
            WitnessMismatch::InitialClassMismatch {
                expected_raised: stated,
                actual_raised,
            }
        })
    }

    fn accept(s: &Search<'_, '_, Self>, failure: Failure) -> R<VerifiedFailure> {
        let w = &s.evidence.0;
        w.names(s, &failure)?;
        w.settle(s)?;
        Ok(VerifiedFailure(failure))
    }

    fn finish(s: &Search<'_, '_, Self>, verdict: &Verdict) -> R<()> {
        let w = &s.evidence.0;
        if w.continued.is_some() && matches!(w.terminal()?, Terminal::Pass(Some(_))) {
            check(
                matches!(verdict, Verdict::Passed | Verdict::Continued(_)),
                || WitnessMismatch::ContinuedPassVerdictMismatch,
            )?;
            w.settle(s)?;
        }
        check(w.stands(), || WitnessMismatch::UnconfirmedClaim)
    }
}

impl WireReplay {
    /// Confirms what is left of the claim where the search `s` stopped, after which its effects
    /// may run
    fn settle(&self, s: &Search<'_, '_, Claimed>) -> R<()> {
        self.settle_at(s, crate::finalize::search_counts(s.m, &s.stats))
    }

    /// [`Self::settle`], for a search that counted `c`
    fn settle_at(&self, s: &Search<'_, '_, Claimed>, c: SearchCounts) -> R<()> {
        if let Some(cursor) = &self.continued {
            let expected_events = self.events()?.len();
            check(cursor.events == expected_events, || {
                WitnessMismatch::UnconsumedContinuedEvents {
                    expected: expected_events,
                    actual: cursor.events,
                }
            })?;
            if !matches!(self.terminal()?, Terminal::Init(_)) {
                let expected_rows = self.history()?.rows.len();
                check(cursor.rows == expected_rows, || {
                    WitnessMismatch::UnconsumedContinuedRows {
                        expected: expected_rows,
                        actual: cursor.rows,
                    }
                })?;
            }
        }
        let len = match self.terminal()? {
            Terminal::Pass(Some(h)) => self.row_len(h.rows.len())?,
            Terminal::Init(e) => e.checked.len(),
            Terminal::Expansion { .. } | Terminal::TemporalNext { .. } => {
                self.last_row()?.emissions.len()
            }
            Terminal::Pass(None) | Terminal::SafetyTemporal { .. } | Terminal::Cycle { .. } => {
                return Err(WitnessMismatch::UnexpectedTerminalAtSettle.into_fault());
            }
        };
        check(self.emitted == len, || {
            WitnessMismatch::SettleEmissionCount {
                expected: len,
                actual: self.emitted,
            }
        })?;
        let t = &self.expected;
        let expected_totals = (
            t.init
                .ok_or_else(|| WitnessMismatch::MissingInitialTotals.into_fault())?
                .generated,
            t.generated,
            t.distinct,
            t.queue,
            t.depth,
        );
        let actual_totals = (c.initial, c.generated, c.distinct, c.queue, c.diameter);
        check(expected_totals == actual_totals, || {
            WitnessMismatch::SettleTotalsMismatch {
                expected: expected_totals,
                actual: actual_totals,
            }
        })?;
        self.confirm_lookups(s)?;
        s.m.set_effects(Effects::Run);
        Ok(())
    }

    /// Whether the claim stopped at failure `f`
    fn names(&self, s: &Search<'_, '_, Claimed>, f: &Failure) -> R<()> {
        use claim::{ExpansionFault as X, InitFault, InitialCheck as I, SuccessorCheck as S};
        if self.superseded {
            let raised = matches!(f, Failure::Next(b) if !b.cause.constraint() && b.cause != NextCause::Incomplete);
            return check(raised, || WitnessMismatch::FailureMismatch {
                expected: "next error".into(),
                actual: describe_failure(s, f),
            });
        }
        let (initial, expansion) = match self.terminal()? {
            Terminal::Init(i) => (Some(&i.failure), None),
            Terminal::Expansion { failure, .. } => (None, Some(failure)),
            Terminal::TemporalNext { raised, .. } => {
                let Failure::Liveness { atom, error, .. } = f else {
                    return Err(WitnessMismatch::ExpectedLivenessFailure {
                        actual: describe_failure(s, f),
                    }
                    .into_fault());
                };
                return check(raises(&raised.atom, raised.fault, atom, error), || {
                    WitnessMismatch::LivenessAtomFaultMismatch {
                        expected_atom: raised.atom.name.as_str().to_owned(),
                        actual_atom: atom.clone(),
                        expected_raised: raised.fault.raised,
                        actual_raised: CheckRaised::of(&error.to_fault())
                            .and_then(CheckRaised::claimed),
                    }
                });
            }
            Terminal::Pass(_) | Terminal::SafetyTemporal { .. } | Terminal::Cycle { .. } => {
                return Err(WitnessMismatch::UnexpectedTerminalForFailure {
                    actual: describe_failure(s, f),
                }
                .into_fault());
            }
        };
        let invariant = |which: &claim::Check, k| s.props.invariants.names(k, which);
        let initial_part = |which: &claim::Check, k| s.props.init_props.names(k, which);
        let action_part = |which: &claim::Check, k| s.props.action_props.names(k, which);
        let predicate = |p: &claim::Predicate, raised: Option<CheckRaised>| match (p, raised) {
            (claim::Predicate::Violated {}, None) => true,
            (claim::Predicate::Raised { fault }, Some(r)) => {
                fault.site == 0
                    && match initial {
                        Some(_) => r.may_be_claimed(fault.raised),
                        None => r.claimed() == Some(fault.raised),
                    }
            }
            // the model kept no class, so the replayed error supplies it
            (claim::Predicate::Unclassified {}, Some(r)) => r.claimed().is_some(),
            _ => false,
        };
        let matches = match (f, initial, expansion) {
            (Failure::Deadlock(_), _, Some(X::Deadlock)) => true,
            (
                Failure::Invariant(k, _, breach),
                Some(InitFault::Check(I::Invariant {
                    which,
                    predicate: p,
                    ..
                })),
                _,
            )
            | (
                Failure::Invariant(k, _, breach),
                _,
                Some(X::Check(S::Invariant {
                    which,
                    predicate: p,
                    ..
                })),
            ) => {
                invariant(which, *k)
                    && predicate(
                        p,
                        match breach {
                            Breach::False => None,
                            Breach::Error { raised, .. } => Some(*raised),
                        },
                    )
            }
            // the model kept no class, so the replayed error supplies it
            (
                Failure::Invariant(k, _, Breach::Error { raised, .. }),
                _,
                Some(X::Check(S::Unclassified { which, .. })),
            ) => invariant(which, *k) && raised.claimed().is_some(),
            (
                Failure::Property(FailedPart::Initial(k), _) | Failure::InitPropertyError { k, .. },
                Some(InitFault::Check(I::Property {
                    which,
                    predicate: p,
                    ..
                })),
                _,
            ) => {
                initial_part(which, *k)
                    && predicate(
                        p,
                        if let Failure::InitPropertyError { raised, .. } = f {
                            Some(*raised)
                        } else {
                            None
                        },
                    )
            }
            (
                Failure::Property(FailedPart::Action(k), _)
                | Failure::ActionPropertyError { k, .. },
                _,
                Some(X::Check(S::ActionProperty {
                    which,
                    predicate: p,
                    ..
                })),
            ) => {
                action_part(which, *k)
                    && predicate(
                        p,
                        if let Failure::ActionPropertyError { raised, .. } = f {
                            Some(*raised)
                        } else {
                            None
                        },
                    )
            }
            (Failure::Next(b), _, Some(X::SuccessorUnassigned { state, .. })) => {
                b.cause == NextCause::Incomplete
                    && b.successor.as_ref().is_some_and(|(values, _)| {
                        state.as_ref().is_none_or(|state| {
                            self.partial_matches(s.m.budget(), values, state)
                                .unwrap_or(false)
                        })
                    })
            }
            (Failure::Next(b), _, Some(X::Check(S::View { fault }))) => {
                self.admission_fault == Some(AdmissionFault::View(fault.raised))
                    && b.successor.is_none()
                    && b.raised() == fault.raised
            }
            (Failure::Next(b), _, Some(X::Next { fault, .. })) => {
                let composed = b.in_compose && b.raised() == warpspec_abi::RaisedKind::Module;
                !b.cause.constraint()
                    && b.successor.is_none()
                    && match warpspec_abi::classify_site(fault.site) {
                        // a table entry names a check in the compiled code, where the error
                        // was met and not what it is
                        SiteRef::EvalError | SiteRef::Table(_) => !composed,
                        SiteRef::Composed => composed,
                        SiteRef::Generated
                        | SiteRef::Incomplete
                        | SiteRef::Fork
                        | SiteRef::Truncated
                        | SiteRef::None => false,
                    }
                    && b.raised() == fault.raised
            }
            (
                Failure::Next(b),
                _,
                Some(X::Constraint {
                    constraint, fault, ..
                }),
            ) => {
                b.cause.pruner().map(Pruner::kind) == Some(*constraint)
                    && b.successor.is_some()
                    && b.raised() == fault.raised
            }
            _ => false,
        };
        super::check(matches, || WitnessMismatch::FailureMismatch {
            expected: describe_claimed_failure(initial, expansion),
            actual: describe_failure(s, f),
        })
    }

    /// The temporal predicate `step` names, raising again on the claimed step of `from`, the
    /// parent of the search's last row
    fn atom_fault<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
        step: &claim::RaisedStep,
    ) -> R<AtomFault> {
        let to = match &step.edge {
            claim::Edge::Stutter {} => from.clone(),
            claim::Edge::Real { occurrence } => {
                let emission = self
                    .last_row()?
                    .emissions
                    .iter()
                    .find(|e| e.occurrence == *occurrence)
                    .ok_or_else(|| {
                        WitnessMismatch::MissingAtomFaultEdge {
                            action: occurrence.action,
                            emission: occurrence.emission,
                        }
                        .into_fault()
                    })?;
                self.decode(&emission.candidate.state)?.into()
            }
        };
        plan.raised(m, step.atom.name.as_str(), step.fault.raised, from, &to)?
            .ok_or_else(|| {
                WitnessMismatch::AtomFaultDidNotRepeat {
                    atom: step.atom.name.as_str().to_owned(),
                    expected_raised: step.fault.raised,
                }
                .into_fault()
            })
    }
}

/// Whether `error`, raised by the temporal predicate `atom`, is the claimed `fault` of `which`
fn raises(which: &claim::Check, fault: claim::Fault, atom: &str, error: &TlcError) -> bool {
    which.name.as_str() == atom
        && fault.site == 0
        && CheckRaised::of(&error.to_fault()).and_then(CheckRaised::claimed) == Some(fault.raised)
}

fn describe_predicate(p: &claim::Predicate) -> String {
    match p {
        claim::Predicate::Violated {} => "violated".into(),
        claim::Predicate::EncodingOverflow { .. } => "encoding overflow".into(),
        claim::Predicate::Raised { fault } => {
            format!("raised {:?} at site {}", fault.raised, fault.site)
        }
        claim::Predicate::Unclassified {} => "raised (unclassified)".into(),
    }
}

fn describe_claimed_failure(
    initial: Option<&claim::InitFault>,
    expansion: Option<&claim::ExpansionFault>,
) -> String {
    use claim::{ExpansionFault as X, InitFault, InitialCheck as I, SuccessorCheck as S};
    match (initial, expansion) {
        (
            Some(InitFault::Check(I::Invariant {
                which, predicate, ..
            })),
            _,
        ) => format!(
            "initial invariant #{} {} ({})",
            which.index,
            which.name.as_str(),
            describe_predicate(predicate)
        ),
        (
            Some(InitFault::Check(I::Property {
                which, predicate, ..
            })),
            _,
        ) => format!(
            "initial property #{} {} ({})",
            which.index,
            which.name.as_str(),
            describe_predicate(predicate)
        ),
        (Some(InitFault::Check(I::Atom { which, fault })), _) => format!(
            "initial atom #{} {} (raised {:?})",
            which.index,
            which.name.as_str(),
            fault.raised
        ),
        (Some(InitFault::Check(I::Constraint { which, fault })), _) => format!(
            "initial constraint #{} {} (raised {:?})",
            which.index,
            which.name.as_str(),
            fault.raised
        ),
        (Some(InitFault::Check(I::View { fault })), _) => {
            format!("initial view (raised {:?})", fault.raised)
        }
        (Some(InitFault::Generation(fault)), _) => {
            format!("initial generation (raised {:?})", fault.raised)
        }
        (Some(InitFault::Incomplete(_)), _) => "initial incomplete".into(),
        (_, Some(X::Deadlock)) => "deadlock".into(),
        (
            _,
            Some(X::Check(S::Invariant {
                which, predicate, ..
            })),
        ) => format!(
            "invariant #{} {} ({})",
            which.index,
            which.name.as_str(),
            describe_predicate(predicate)
        ),
        (_, Some(X::Check(S::Unclassified { which, .. }))) => format!(
            "invariant #{} {} (raised unclassified)",
            which.index,
            which.name.as_str()
        ),
        (
            _,
            Some(X::Check(S::ActionProperty {
                which, predicate, ..
            })),
        ) => format!(
            "action property #{} {} ({})",
            which.index,
            which.name.as_str(),
            describe_predicate(predicate)
        ),
        (_, Some(X::Check(S::Constraint { which, fault }))) => format!(
            "successor constraint #{} {} (raised {:?})",
            which.index,
            which.name.as_str(),
            fault.raised
        ),
        (_, Some(X::Check(S::ActionConstraint { which, fault }))) => format!(
            "action constraint #{} {} (raised {:?})",
            which.index,
            which.name.as_str(),
            fault.raised
        ),
        (_, Some(X::Check(S::View { fault }))) => {
            format!("successor view (raised {:?})", fault.raised)
        }
        (_, Some(X::SuccessorUnassigned { .. })) => "successor unassigned".into(),
        (_, Some(X::Next { fault, .. })) => {
            format!(
                "next error (raised {:?} at site {})",
                fault.raised, fault.site
            )
        }
        (
            _,
            Some(X::Constraint {
                constraint, fault, ..
            }),
        ) => {
            format!("constraint {constraint:?} (raised {:?})", fault.raised)
        }
        (None, None) => "none".into(),
    }
}

fn describe_failure(s: &Search<'_, '_, Claimed>, f: &Failure) -> String {
    match f {
        Failure::Deadlock(_) => "deadlock".into(),
        Failure::Invariant(k, _, Breach::False) => {
            format!("invariant #{k} {} (violated)", s.props.invariants[*k].name)
        }
        Failure::Invariant(k, _, Breach::Error { raised, .. }) => format!(
            "invariant #{k} {} (raised {:?})",
            s.props.invariants[*k].name,
            raised.claimed()
        ),
        Failure::Property(FailedPart::Initial(k), _) => format!(
            "initial property #{k} {} (violated)",
            s.props.init_props[*k].name
        ),
        Failure::Property(FailedPart::Action(k), _) => format!(
            "action property #{k} {} (violated)",
            s.props.action_props[*k].name
        ),
        Failure::InitPropertyError { k, raised, .. } => format!(
            "initial property #{k} {} (raised {:?})",
            s.props.init_props[*k].name,
            raised.claimed()
        ),
        Failure::ActionPropertyError { k, raised, .. } => format!(
            "action property #{k} {} (raised {:?})",
            s.props.action_props[*k].name,
            raised.claimed()
        ),
        Failure::Next(b) => format!("next {:?} (raised {:?})", b.cause, b.raised()),
        Failure::Liveness { atom, error, .. } => format!(
            "liveness atom {atom} (raised {:?})",
            CheckRaised::of(&error.to_fault()).and_then(CheckRaised::claimed)
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_claim_covers_the_replayed_prefix_and_only_the_allowed_depth() {
        let seen = SearchTotals(Stats {
            generated: 5,
            distinct: 3,
            ..Stats::default()
        });
        let claim = |generated, distinct, depth| {
            ClaimTotals(Stats {
                generated,
                distinct,
                depth,
                ..Stats::default()
            })
        };
        let bfs = || ReplayDepth::Bfs { parent: 2 };
        assert!(claim(12, 8, 3).check_bounds(&seen, 3, bfs()).is_ok());
        for invalid in [
            claim(4, 3, 3),
            claim(12, 2, 3),
            claim(12, 8, 2),
            claim(12, 8, 4),
        ] {
            assert!(invalid.check_bounds(&seen, 3, bfs()).is_err());
        }
        assert!(
            claim(12, 8, 4)
                .check_bounds(&seen, 3, ReplayDepth::Dfid)
                .is_ok()
        );
        assert!(
            claim(12, 8, 5)
                .check_bounds(&seen, 3, ReplayDepth::Dfid)
                .is_err()
        );
    }
}
