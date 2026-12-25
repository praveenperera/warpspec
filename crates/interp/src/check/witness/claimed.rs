//! A run that confirms a compiled search's claim: the claim's side of [`Evidence`], and
//! [`Search::verify`], the one way a claim becomes a verdict

use warpspec_abi::SiteRef;
use warpspec_abi::finalization::SearchCounts;
use warpspec_abi::wire::claim::{self, Admission};

use crate::error::{Fault, R, TlcError};
use crate::eval::{Effects, Machine};
use crate::fingerprint::State;
use crate::list::List;
use crate::live::{AtomFault, Expansion, Plan};
use crate::value::Value;

use crate::check::failure::Failure;
use crate::check::initial::InitAtomError;
use crate::check::judge::{Breach, Checks};
use crate::check::limits::Progress;
use crate::check::liveness_step::Unrecorded;
use crate::check::search::{Explored, Search};
use crate::check::verdict::{NextCause, PropertyKind, Pruner, Raised, Verdict};
use crate::check::witness::claim::{Terminal, WireReplay};
use crate::check::witness::{
    ContinueStep, Evidence, RowPlan, RowStanding, Take, VerifiedFailure, mismatch, require,
};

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
            Terminal::Init(_) => self.initial_failure(publish, mismatch()),
            Terminal::Pass(_) | Terminal::Cycle { .. } => Err(mismatch()),
        }
        .map(Explored::from)
    }

    fn verify_cycle(&mut self) -> R<Explored> {
        self.stats = self.evidence.0.stats();
        let w = &self.evidence.0;
        let Terminal::Cycle {
            source,
            lasso,
            status,
        } = w.terminal()?
        else {
            return Err(mismatch());
        };
        if w.continued.is_some() {
            require(w.events()?.is_empty())?;
        }
        let full_states =
            self.live.is_none() && matches!(self.unrecorded, Some(Unrecorded::Symmetry(_)));
        if full_states {
            // an unreduced SYMMETRY lasso walks concrete states that were not orbit
            // representatives, so safety checks do not run on them during replay
            self.checks = Checks::Temporal;
        }
        let (verdict, states) = match (&self.live, &self.unrecorded) {
            (Some(g), _) => {
                let plan = &g.plan;
                self.evidence
                    .0
                    .cycle(self, plan, source, lasso, status, false)?
            }
            (None, Some(Unrecorded::Symmetry(plan))) => {
                let plan = plan.as_ref();
                self.evidence
                    .0
                    .cycle(self, plan, source, lasso, status, true)?
            }
            _ => return Err(mismatch()),
        };
        self.install_counts();
        self.m.set_effects(Effects::Run);
        Ok(Explored::Lasso(verdict, states))
    }
}

impl Evidence for Claimed {
    const LIVE: bool = false;

    fn deepened(&self) -> bool {
        matches!(self.0.claim.request().search, claim::Search::Dfid { .. })
    }

    fn begin_row(&mut self, parent: u32) -> R<()> {
        self.0.begin_row(parent)
    }

    fn row_plan(&self) -> RowPlan {
        match self.0.continued {
            Some(_) => RowPlan::Counted,
            None => RowPlan::Claimed(self.0.stats()),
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

    fn candidate(&mut self, state: State<'_>, split: Option<u64>, admission: Admission) -> R<()> {
        self.0.candidate(state, split, admission)
    }

    fn generated(&mut self, split: Option<u64>) -> R<()> {
        // the VIEW's error already agreed with the claim, on the state it was computed for
        if self.0.view_failure.is_some() {
            return Ok(());
        }
        self.0.generation(split)
    }

    fn failed_view(&mut self, state: State<'_>, split: Option<u64>, error: &Fault) -> R<()> {
        self.0.failed_view(state, split, error)
    }

    fn violation(&mut self, index: usize, name: &str) -> R<ContinueStep> {
        self.0.violation(index, name)?;
        Ok(ContinueStep(()))
    }

    fn standing(&self, at: u64, t: &List<Value>) -> R<RowStanding> {
        self.0.standing(at, t)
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
            return Err(mismatch());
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
            return Err(mismatch());
        };
        require(raises(which, *fault, &error.atom, &error.error))?;
        w.settle(s)
    }

    fn initial_incomplete(s: &Search<'_, '_, Self>, vars: &[Option<Value>]) -> R<()> {
        let w = &s.evidence.0;
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Incomplete(state),
            ..
        }) = w.terminal()?
        else {
            return Err(mismatch());
        };
        require(w.partial_matches(vars, state)?)?;
        // the wire counts the incomplete emission, the diagnostic excludes it
        let mut counts = crate::finalize::search_counts(s.m, &s.stats);
        if !s.deepens() {
            counts.generated = counts.generated.checked_add(1).ok_or_else(mismatch)?;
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
            return Err(mismatch());
        };
        require(
            site.site == 0 && Raised::of(error).and_then(Raised::claimed) == Some(site.raised),
        )?;
        w.settle(s)
    }

    fn initial_check(s: &Search<'_, '_, Self>, failure: Option<Failure>) -> R<()> {
        let w = &s.evidence.0;
        if w.view_failure.is_some() {
            require(failure.is_none())?;
            return w.settle(s);
        }
        Self::accept(s, failure.ok_or_else(mismatch)?).map(drop)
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
            require(matches!(verdict, Verdict::Passed | Verdict::Continued(_)))?;
            w.settle(s)?;
        }
        require(w.stands())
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
            require(cursor.events == self.events()?.len())?;
            if !matches!(self.terminal()?, Terminal::Init(_)) {
                require(cursor.rows == self.history()?.rows.len())?;
            }
        }
        let len = match self.terminal()? {
            Terminal::Pass(Some(h)) => self.row_len(h.rows.len())?,
            Terminal::Init(e) => e.checked.len(),
            Terminal::Expansion { .. } | Terminal::TemporalNext { .. } => {
                self.last_row()?.emissions.len()
            }
            Terminal::Pass(None) | Terminal::SafetyTemporal { .. } | Terminal::Cycle { .. } => {
                return Err(mismatch());
            }
        };
        let t = &self.expected;
        require(
            self.emitted == len
                && (
                    t.init.ok_or_else(mismatch)?.generated,
                    t.generated,
                    t.distinct,
                    t.queue,
                    t.depth,
                ) == (c.initial, c.generated, c.distinct, c.queue, c.diameter),
        )?;
        self.confirm_lookups(s)?;
        s.m.set_effects(Effects::Run);
        Ok(())
    }

    /// Whether the claim stopped at failure `f`
    fn names(&self, s: &Search<'_, '_, Claimed>, f: &Failure) -> R<()> {
        use claim::{ExpansionFault as X, InitFault, InitialCheck as I, SuccessorCheck as S};
        let (initial, expansion) = match self.terminal()? {
            Terminal::Init(i) => (Some(&i.failure), None),
            Terminal::Expansion { failure, .. } => (None, Some(failure)),
            Terminal::TemporalNext { raised, .. } => {
                let Failure::Liveness { atom, error, .. } = f else {
                    return Err(mismatch());
                };
                return require(raises(&raised.atom, raised.fault, atom, error));
            }
            Terminal::Pass(_) | Terminal::SafetyTemporal { .. } | Terminal::Cycle { .. } => {
                return Err(mismatch());
            }
        };
        let check = |which: &claim::Check, k: usize, name: &str| {
            which.index as usize == k && which.name.as_str() == name
        };
        let predicate = |p: &claim::Predicate, raised: Option<Raised>| match (p, raised) {
            (claim::Predicate::Violated {}, None) => true,
            (claim::Predicate::Raised { fault }, Some(r)) => {
                fault.site == 0 && r.claimed() == Some(fault.raised)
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
                check(which, *k, &s.props.invariants[*k].name)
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
            ) => check(which, *k, &s.props.invariants[*k].name) && raised.claimed().is_some(),
            (
                Failure::Property(PropertyKind::Initial, k, _)
                | Failure::InitPropertyError { k, .. },
                Some(InitFault::Check(I::Property {
                    which,
                    predicate: p,
                    ..
                })),
                _,
            ) => {
                check(which, *k, &s.props.init_props[*k].name)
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
                Failure::Property(PropertyKind::Action, k, _)
                | Failure::ActionPropertyError { k, .. },
                _,
                Some(X::Check(S::ActionProperty {
                    which,
                    predicate: p,
                    ..
                })),
            ) => {
                check(which, *k, &s.props.action_props[*k].name)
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
                        self.partial_matches(values, state).unwrap_or(false)
                    })
            }
            (Failure::Next(b), _, Some(X::Check(S::View { fault }))) => {
                self.view_failure == Some(fault.raised)
                    && b.successor.is_none()
                    && b.raised() == fault.raised
            }
            (Failure::Next(b), _, Some(X::Next { fault, .. })) => {
                !b.cause.constraint()
                    && b.successor.is_none()
                    && match warpspec_abi::classify_site(fault.site) {
                        // a table entry names a check in the compiled code, where the error
                        // was met and not what it is
                        SiteRef::EvalError | SiteRef::Table(_) => b.cause != NextCause::Composed,
                        SiteRef::Composed => {
                            !matches!(b.cause, NextCause::Module | NextCause::Overflow)
                        }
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
        require(matches)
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
                    .ok_or_else(mismatch)?;
                self.decode(&emission.candidate.state)?.into()
            }
        };
        plan.raised(m, step.atom.name.as_str(), step.fault.raised, from, &to)?
            .ok_or_else(mismatch)
    }
}

/// Whether `error`, raised by the temporal predicate `atom`, is the claimed `fault` of `which`
fn raises(which: &claim::Check, fault: claim::Fault, atom: &str, error: &TlcError) -> bool {
    which.name.as_str() == atom
        && fault.site == 0
        && Raised::of(&error.to_fault()).and_then(Raised::claimed) == Some(fault.raised)
}
