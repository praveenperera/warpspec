//! Where a run stops: each check, the site it reports and the code it returns

use warpspec_abi::initial::{InitialEnd, InitialFault, InitialJudgment};
use warpspec_abi::{FaultCause, FaultKind, FaultStage, SiteRef, TrapReason};
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal,
};
use warpspec_lir::ir::{Int, Misfit, MisfitKind, Pass, SiteNumber, Ty};
use warpspec_sema::hir::VarId;

use super::super::stop::{LR, bug, carry};
use super::super::words_ty;
use super::action::{Delivery, Measurement, Role};
use super::made::{Lengthens, Making};
use super::{Ctx, Ending, Lowering, one, u64v};
use crate::pipeline::DeclineRule;
use crate::pipeline::core_ir::{Block, CoreVal, FaultSiteId};
use crate::pipeline::lower::rep::Rep;
use crate::pipeline::lower::state::{Field, Limits, Room};

/// Where a walk stops
#[derive(Clone, Copy, Debug)]
pub(super) enum At {
    /// At this check of the program
    Check(FaultSiteId),
    /// At a value that does not fit here
    Room(Room),
    /// At a number past what a claim can hold: how often a successor is made, or the place of an
    /// effect among the turns of its loops
    Count,
}

/// A walk of Next stopped on a value the encoding cannot hold
const MISFIT: FaultKind = FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next);

/// Where a slot walk's result holds the code of the fault that ended it, above its outcome
pub const FAULT_SHIFT: u64 = 32;

/// The result of a slot walk the fault of `code` ended
pub fn stopped(code: u32) -> StagedVal {
    u64v(u64::from(one(warpspec_abi::OVERFLOW)) | u64::from(code) << FAULT_SHIFT)
}

/// The checks TLC makes on a successor a CONSTRAINT prunes, in the order it makes them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrunedChecks {
    /// Whether the edge of a successor that breaks no invariant answers to action properties
    pub properties: bool,
}

/// The function answering the first action property a pruned edge breaks
pub const PRUNED_PROPERTIES: &str = "pruned_properties";

/// The function answering the first check a pruned edge breaks
const PRUNED_EDGE: &str = "pruned_edge";

impl PrunedChecks {
    /// Defines the function [`Self::code`] calls, which every place of the walk that prunes a
    /// successor shares. It takes the states by value, as the CPU's code generator writes one
    /// taking references out at each call
    pub fn declare(self, out: &mut ModuleBuilder, words: u64) -> BuildResult<()> {
        out.func(PRUNED_EDGE, Ty::Int(Int::U32), false, |f| {
            let t = f.param("t", words_ty(words), Pass::Value)?;
            let s = match self.properties {
                true => Some(f.param("s", words_ty(words), Pass::Value)?),
                false => None,
            };
            let mut b = f.body();
            let code = b.let_val(
                "check",
                b.call("invariants_hold", vec![StagedArg::local_ref(&t)])?,
            )?;
            if let Some(s) = s {
                b.if_then(code.get().eq(StagedVal::u32(0))?, |b| {
                    let edge = b.call(
                        PRUNED_PROPERTIES,
                        vec![StagedArg::local_ref(&s), StagedArg::local_ref(&t)],
                    )?;
                    b.assign_local(&code, edge)
                })?;
            }
            b.ret(code.get())
        })
    }

    /// The code of the first check the pruned edge from `s` to `t` breaks, 0 when none
    pub fn code(
        self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        t: &StagedLocal,
    ) -> BuildResult<StagedVal> {
        let mut args = vec![StagedArg::local_ref(t)];
        if self.properties {
            args.push(StagedArg::local_ref(s));
        }
        let code = b.call(PRUNED_EDGE, args)?;
        Ok(b.let_val("check", code)?.get())
    }
}

impl Lowering<'_> {
    /// What a stop says of the value `making`, which has no `room`. It names the variable the
    /// value is for, or the operator that makes it where there is none. A sequence `\o` joined is
    /// named by `\o`, and one `Append` made by `Append` where the words that hold it are full:
    /// there the variable has no longer sequence to give
    fn misfit(&self, making: Making, room: Room) -> LR<Misfit> {
        let longer = match (making, room) {
            (
                Making::Value {
                    lengthens, home, ..
                },
                Room::Elements { full, .. },
            ) => lengthens.zip(Some(home.map_or(full, |h| h.full))),
            (Making::Stored { lengthens, .. }, Room::Elements { full, .. }) => {
                lengthens.zip(Some(full))
            }
            (Making::Value { .. } | Making::Stored { .. } | Making::View, _) => None,
        };
        let longer = longer.and_then(|(operator, full)| match operator {
            Lengthens::Concat => Some(r"\o"),
            Lengthens::Append => full.then_some("Append"),
        });
        let name = |var: VarId| match self.names.get(var.index()) {
            Some(name) => Ok(name.as_str()),
            None => bug("a value of an unknown variable"),
        };
        let at = match (longer, making) {
            (Some(operator), _) => operator,
            (None, Making::Value { operator, home, .. }) => match home {
                Some(home) => name(home.variable)?,
                None => operator,
            },
            (None, Making::Stored { variable, .. }) => name(variable)?,
            (None, Making::View) => "VIEW",
        };
        let (kind, detail) = match room {
            Room::Integer { min, max } => (MisfitKind::Int, format!("{min} to {max}")),
            Room::Elements { most, .. } => (MisfitKind::SeqLen, format!("at most {most} elements")),
            Room::Members(n) => (MisfitKind::SetCap, format!("at most {n} members")),
            Room::Range { min, max } => (MisfitKind::Value, format!("members from {min} to {max}")),
            Room::Universe => (MisfitKind::Value, "members of its universe".into()),
            Room::Forms => (MisfitKind::Value, "the values its type holds".into()),
        };
        let stored = match making {
            Making::Stored { variable, .. } => Some(super::super::rep::index(variable.index())?),
            Making::Value { .. } | Making::View => None,
        };
        Ok(Misfit {
            kind,
            at: at.into(),
            detail,
            stored,
        })
    }
}

impl<'m> Ctx<'m> {
    /// Fails check `code`'s walk where the Boolean the block yields is false: an invariant's on
    /// `s`, or a PROPERTY's on the step from `s` to `t`
    pub fn check(
        l: &'m Lowering<'m>,
        s: StagedLocal,
        t: Option<StagedLocal>,
        b: &mut BlockBuilder<'_, '_>,
        body: &Block,
        code: u32,
    ) -> LR<()> {
        let holds = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>, v: &CoreVal| {
            let x = cx.boolean(v)?;
            Ok(b.guard(x, |b| b.ret(StagedVal::u32(code)))?)
        };
        Self::new(l, Role::Check(code), s, t).block_then(b, body, &holds)
    }

    /// Lowers `body`, one of a property's or a temporal atom's, handing its truth value to
    /// `then`
    pub fn truth(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        body: &Block,
        then: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<()>,
    ) -> LR<()> {
        self.block_then(b, body, &|cx, b, v| Ok(then(b, cx.boolean(v)?)?))
    }

    /// Fails the walk at `site` where `ok` does not hold
    pub(super) fn guard_fail(&self, b: &mut BlockBuilder<'_, '_>, ok: StagedVal, at: At) -> LR<()> {
        carry(|k| b.guard(ok, |b| k.hold(self.fail(b, at))))
    }

    /// Runs `f` as the walk makes `what`
    pub(super) fn making<T>(&self, what: Making, f: impl FnOnce() -> T) -> T {
        let outer = self.making.replace(what);
        let made = f();
        self.making.set(outer);
        made
    }

    /// The numbers, one after the other, a build leaves for the value being made where it has no
    /// room of `rooms`, given the first
    fn misfits(&self, rooms: &[Room]) -> LR<SiteNumber> {
        let making = self.making.get();
        let new = rooms.iter().map(|room| self.l.misfit(making, *room));
        let new = new.collect::<LR<Vec<_>>>()?;
        let mut misfits = self.l.misfits.borrow_mut();
        let place = match misfits.windows(new.len()).position(|old| old == new) {
            Some(place) => place,
            None => {
                misfits.extend(new);
                misfits.len() - rooms.len()
            }
        };
        let sites = self.l.sites.len();
        match (SiteNumber::at(sites + place)).zip(SiteNumber::at(sites + misfits.len())) {
            Some((first, _)) => Ok(first),
            None => self.l.no(
                DeclineRule::LoweringCapacityLimit,
                "more checks than a site number counts",
            ),
        }
    }

    /// Stops the walk on `x`, which does not fit `field`, at the limit of it that `x` is past
    pub(super) fn unfit(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &StagedVal,
        (field, rep): (&Field, &Rep),
    ) -> LR<()> {
        if !matches!(self.role, Role::Slot(Delivery::Build(_))) {
            return self.fail(b, At::Room(Room::Forms));
        }
        let limits = Limits::of(field, rep, self.u())?;
        let first = self.misfits(limits.rooms())?.site();
        self.fail_numbered(b, MISFIT, &|b| {
            Ok(match self.l.diagnoses.past(b, x, rep, &limits)? {
                Some(past) => u64v(first.word()).wrapping_add(past)?,
                None => u64v(first.word()),
            })
        })
    }

    /// Stops the walk at `at`
    pub(super) fn fail(&self, b: &mut BlockBuilder<'_, '_>, at: At) -> LR<()> {
        let (kind, check) = match at {
            At::Check(s) => match self.l.sites.get(s.0 as usize) {
                Some(fs)
                    if matches!(fs.cause, crate::pipeline::types::SiteCause::ComposedModule) =>
                {
                    return self.fail_at(b, fs.fault(), SiteRef::Composed);
                }
                Some(fs) => (fs.fault(), Some(s)),
                None => return bug("a check at an unknown site"),
            },
            At::Room(room) => {
                // only a build says which value it was
                let site = if matches!(self.role, Role::Slot(Delivery::Build(_))) {
                    self.misfits(&[room])?.site()
                } else {
                    SiteRef::None
                };
                return self.fail_at(b, MISFIT, site);
            }
            At::Count => (MISFIT, None),
        };
        match self.initial_fault(kind, check)? {
            Some(code) => Ok(b.ret(u64v(code))?),
            None => self.fail_kind(b, kind),
        }
    }

    /// The word Init's walk or a CONSTRAINT on an initial state answers for a fault, none in
    /// any other function
    fn initial_fault(&self, kind: FaultKind, site: Option<FaultSiteId>) -> LR<Option<u64>> {
        let fault = InitialFault {
            kind,
            site: site.map(|s| s.0),
        };
        Ok(match &self.role {
            Role::Slot(Delivery::Initial) => Some(InitialEnd::Fault(fault).to_code()),
            Role::InitialConstraint(Some(index)) => {
                let index = *index;
                Some(InitialJudgment::Fault { index, fault }.to_code())
            }
            Role::InitialConstraint(None) => return bug("a fault outside every constraint"),
            Role::Slot(_)
            | Role::Fault
            | Role::LiveAtom(_)
            | Role::InitialView
            | Role::Check(_)
            | Role::Atom(_)
            | Role::Fingerprint
            | Role::Region(_) => None,
        })
    }

    /// Stops the walk on a successor that leaves a variable unassigned
    pub(super) fn fail_incomplete(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        self.fail_at(b, MISFIT, SiteRef::Incomplete)
    }

    /// Stops the walk where a batch of successors has no room left, a trap no site records
    pub(in crate::pipeline::lower) fn batch_stop(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        if let Delivery::Measure(meter) = self.delivery()?.0 {
            return Ok(b.ret(meter.measured(Measurement::Full))?);
        }
        self.unsited_trap(b, TrapReason::Capacity)
    }

    /// Stops the walk of Next with a trap no site records, which the model's trap places list
    pub(super) fn unsited_trap(&self, b: &mut BlockBuilder<'_, '_>, reason: TrapReason) -> LR<()> {
        let kind = FaultKind::new(FaultCause::Trap(reason), FaultStage::Next);
        self.l.unsited.borrow_mut().push(kind);
        self.fail_kind(b, kind)
    }

    /// Stops the walk with `kind`, a site's or one its caller records
    fn fail_kind(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind) -> LR<()> {
        // the overflow site `build` leaves names no generator site table, which this model
        // has none of: a non-TLC stop names no site, and a TLC error is told apart only
        // by whether it was raised before the successor was generated (0) or on it
        let at = if kind.is_non_tlc_stop() {
            SiteRef::None
        } else if self.generated || kind.stage() != FaultStage::Next {
            SiteRef::Generated
        } else {
            SiteRef::EvalError
        };
        self.fail_at(b, kind, at)
    }

    fn fail_at(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind, at: SiteRef) -> LR<()> {
        self.fail_numbered(b, kind, &|_| Ok(u64v(at.word())))
    }

    /// Stops the walk with `kind` where a build that says so leaves the word `number` computes
    fn fail_numbered(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        kind: FaultKind,
        number: &dyn Fn(&mut BlockBuilder<'_, '_>) -> LR<StagedVal>,
    ) -> LR<()> {
        if let Some(code) = self.initial_fault(kind, None)? {
            return Ok(b.ret(u64v(code))?);
        }
        match &self.role {
            Role::InitialConstraint(_) => bug("a fault no constraint answers"),
            Role::Slot(_) => {
                let (delivery, t) = self.delivery()?;
                match delivery {
                    Delivery::Initial => bug("a fault Init's walk does not answer"),
                    // Leave faults to the real walk, in order with earlier candidates.
                    Delivery::Measure(meter) => Ok(b.ret(meter.measured(Measurement::End))?),
                    Delivery::Search(sink) => {
                        b.sink_overflow()?;
                        Ok(b.ret(sink.result(true))?)
                    }
                    Delivery::Build(c) => {
                        carry(|k| {
                            b.if_then(c.mark_site.get(), |b| {
                                let word = k.hold(number(b))?;
                                b.assign(t.place().index(u64v(0))?, word)
                            })
                        })?;
                        b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                        Ok(b.ret(self.l.build_result(stopped(kind.to_code()), t, &c.it))?)
                    }
                }
            }
            Role::Fault | Role::InitialView => Ok(b.ret(StagedVal::u32(kind.to_code()))?),
            Role::LiveAtom(stopped) => {
                stopped.set(true);
                Ok(b.ret(StagedVal::u32(kind.to_code()))?)
            }
            Role::Region(ending) => {
                self.leave_region(b, ending, StagedVal::u32(kind.to_code()), &[kind])
            }
            Role::Fingerprint => Ok(b.ret(StagedVal::u64(0))?),
            Role::Atom(code) => Ok(b.ret(StagedVal::u32(*code))?),
            Role::Check(code) => Ok(b.ret(StagedVal::u32(kind.cause().check_code(*code)))?),
        }
    }

    /// Ends a shared statement's function without a value, answering `code`, one of `kinds`
    fn leave_region(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        ending: &Ending,
        code: StagedVal,
        kinds: &[FaultKind],
    ) -> LR<()> {
        let mut raised = ending.raised.borrow_mut();
        for kind in kinds {
            if !raised.contains(kind) {
                raised.push(*kind);
            }
        }
        Ok(b.ret(StagedVal::tuple(vec![code, ending.none.get()]))?)
    }

    /// Stops the walk as the shared statement that answered `code` did, with one of `kinds`
    pub(in crate::pipeline::lower) fn fail_code(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        code: &StagedVal,
        kinds: &[FaultKind],
    ) -> LR<()> {
        if let Role::Region(ending) = &self.role {
            return self.leave_region(b, ending, code.clone(), kinds);
        }
        let Some((last, others)) = kinds.split_last() else {
            return bug("a region with no emitted faults cannot fail");
        };
        // these answer alike whatever the fault is
        if !matches!(self.role, Role::Atom(_) | Role::Slot(Delivery::Search(_))) {
            for kind in others {
                let hit = code.clone().eq(StagedVal::u32(kind.to_code()))?;
                carry(|held| b.if_then(hit, |b| held.hold(self.fail_kind(b, *kind))))?;
            }
        }
        self.fail_kind(b, *last)
    }
}
