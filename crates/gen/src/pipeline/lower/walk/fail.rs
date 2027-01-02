//! Where a run stops: each check, the site it reports and the code it returns

use warpspec_abi::{FaultCause, FaultKind, FaultStage, SiteRef, TrapReason};
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal,
};
use warpspec_lir::ir::{Int, Misfit, MisfitKind, Pass, SiteNumber, Ty};

use super::super::stop::{LR, bug, carry};
use super::super::words_ty;
use super::action::{Delivery, Measurement, Role};
use super::{Ctx, Ending, Lowering, Making, one, u64v};
use crate::pipeline::core_ir::{
    Block, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, FaultSiteId, SetOp, SetSource,
};
use crate::pipeline::lower::state::Field;

/// Where a walk stops
#[derive(Clone, Copy, Debug)]
pub(super) enum At {
    /// At this check of the program
    Check(FaultSiteId),
    /// At a value that does not fit here
    Room(Room),
    /// At a successor made more times than a claim can count
    Copies,
}

/// The values there is a place for
#[derive(Clone, Copy, Debug)]
pub(super) enum Room {
    Integer {
        min: i64,
        max: i64,
    },
    /// Sequences up to this long
    Elements(u32),
    /// Sets up to this large
    Members(u32),
    /// Those the form has a code for
    Forms,
}

impl Room {
    /// What `field` holds
    pub(super) fn of(field: &Field) -> Self {
        if let Field::Int { min, max, .. } = field {
            Self::Integer {
                min: *min,
                max: *max,
            }
        } else {
            Self::Forms
        }
    }
}

/// The operator of `e` as TLA+ writes it, in words where it has no name
pub(super) fn operator(e: &CoreExpr) -> &'static str {
    match e {
        CoreExpr::Binary(CoreBinOp::Append, ..) => "Append",
        CoreExpr::Binary(CoreBinOp::Concat, ..) => r"\o",
        CoreExpr::Unary(CoreUnOp::Tail, _) => "Tail",
        CoreExpr::Except { .. } => "EXCEPT",
        CoreExpr::MakeSeq(_) => "a tuple",
        CoreExpr::MakeRecord(_) => "a record",
        CoreExpr::Insert { .. } => "a function",
        CoreExpr::Set(set) => match &set.source {
            SetSource::Listed(_) => "a listed set",
            SetSource::Combine(SetOp::Union, ..) => r"\cup",
            SetSource::Combine(SetOp::Intersect, ..) => r"\cap",
            SetSource::Combine(SetOp::Difference, ..) => r"\",
            SetSource::Flatten(_) => "UNION",
            SetSource::Power(_) => "SUBSET",
            SetSource::Image { .. } => "a set map",
            SetSource::Comprehension { kind, .. } => match kind {
                Collect::Filter => "a set filter",
                Collect::Map => "a set map",
            },
        },
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::First(_)
        | CoreExpr::Convert { .. }
        | CoreExpr::Arena { .. } => "an expression",
    }
}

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

    /// The number a build leaves for the value being made, which has no `room`. Only a build
    /// and the functions it shares say which value it was
    fn misfit(&self, room: Room) -> LR<SiteRef> {
        if !matches!(self.role, Role::Slot(Delivery::Build(_)) | Role::Region(_)) {
            return Ok(SiteRef::None);
        }
        let at = match self.making.get() {
            Making::Variable(var) => match self.l.names.get(var.index()) {
                Some(name) => name.to_string(),
                None => return bug("a value of an unknown variable"),
            },
            Making::Expression(operator) => operator.into(),
            Making::View => "VIEW".into(),
        };
        let (kind, detail) = match room {
            Room::Integer { min, max } => (MisfitKind::Int, format!("{min} to {max}")),
            Room::Elements(n) => (MisfitKind::SeqLen, format!("at most {n} elements")),
            Room::Members(n) => (MisfitKind::SetCap, format!("at most {n} members")),
            Room::Forms => (MisfitKind::Value, "the values its type holds".into()),
        };
        let misfit = Misfit { kind, at, detail };
        let mut misfits = self.l.misfits.borrow_mut();
        let place = match misfits.iter().position(|m| *m == misfit) {
            Some(place) => place,
            None => {
                misfits.push(misfit);
                misfits.len() - 1
            }
        };
        match SiteNumber::at(self.l.sites.len() + place) {
            Some(number) => Ok(number.site()),
            None => self.l.no("more checks than a site number counts"),
        }
    }

    /// Stops the walk at `at`
    pub(super) fn fail(&self, b: &mut BlockBuilder<'_, '_>, at: At) -> LR<()> {
        let kind = match at {
            At::Check(s) => match self.l.sites.get(s.0 as usize) {
                Some(fs)
                    if matches!(fs.cause, crate::pipeline::types::SiteCause::ComposedModule) =>
                {
                    return self.fail_at(b, fs.fault(), SiteRef::Composed);
                }
                Some(fs) => fs.fault(),
                None => return bug("a check at an unknown site"),
            },
            At::Room(room) => {
                let kind = FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next);
                return self.fail_at(b, kind, self.misfit(room)?);
            }
            At::Copies => FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next),
        };
        self.fail_kind(b, kind)
    }

    /// Stops the walk on a successor that leaves a variable unassigned
    pub(super) fn fail_incomplete(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let kind = FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next);
        self.fail_at(b, kind, SiteRef::Incomplete)
    }

    /// Stops the walk where a batch of successors has no room left, a trap no site records
    pub(in crate::pipeline::lower) fn batch_stop(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        if let Delivery::Measure(meter) = self.delivery()?.0 {
            return Ok(b.ret(meter.measured(Measurement::Full))?);
        }
        let kind = FaultKind::new(FaultCause::Trap(TrapReason::Capacity), FaultStage::Next);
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
        match &self.role {
            Role::Slot(_) => {
                let (delivery, t) = self.delivery()?;
                match delivery {
                    // Leave faults to the real walk, in order with earlier candidates.
                    Delivery::Measure(meter) => Ok(b.ret(meter.measured(Measurement::End))?),
                    Delivery::Search(sink) => {
                        b.sink_overflow()?;
                        Ok(b.ret(sink.result(true))?)
                    }
                    Delivery::Build(c) => {
                        b.if_then(c.mark_site.get(), |b| {
                            b.assign(t.place().index(u64v(0))?, u64v(at.word()))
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
