//! Where a run stops: each check, the site it reports and the code it returns

use warpspec_abi::initial::{InitialEnd, InitialFault, InitialJudgment};
use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal,
};
use warpspec_lir::ir::{Int, Pass, Ty};

use super::super::stop::{LR, bug, carry};
use super::super::words_ty;
use super::action::{Delivery, Measurement, Role};
use super::{Ctx, Ending, Lowering, one, u64v};
use crate::pipeline::core_ir::{Block, CoreVal, FaultSiteId};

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
    pub(super) fn guard_fail(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        ok: StagedVal,
        site: Option<FaultSiteId>,
    ) -> LR<()> {
        carry(|k| b.guard(ok, |b| k.hold(self.fail(b, site))))
    }

    /// Stops the walk at `site`, or at the encoding site for a value the state cannot hold
    pub(super) fn fail(&self, b: &mut BlockBuilder<'_, '_>, site: Option<FaultSiteId>) -> LR<()> {
        let kind = match site {
            Some(s) => match self.l.sites.get(s.0 as usize) {
                Some(fs)
                    if matches!(fs.cause, crate::pipeline::types::SiteCause::ComposedModule) =>
                {
                    return self.fail_at(b, fs.fault(), warpspec_abi::COMPOSED_SITE);
                }
                Some(fs) => fs.fault(),
                None => return bug("a check at an unknown site"),
            },
            None => FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next),
        };
        match self.initial_fault(kind, site)? {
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
            _ => None,
        })
    }

    /// Stops the walk with `kind`
    pub(super) fn fail_kind(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind) -> LR<()> {
        // the overflow site `build` leaves names no generator site table, which this model
        // has none of: a non-TLC stop names no site, and a TLC error is told apart only
        // by whether it was raised before the successor was generated (0) or on it
        let at = if kind.is_non_tlc_stop() {
            warpspec_abi::NO_SITE
        } else if self.generated || kind.stage() != FaultStage::Next {
            warpspec_abi::GENERATED_SITE
        } else {
            0
        };
        self.fail_at(b, kind, at)
    }

    pub(super) fn fail_at(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind, at: u64) -> LR<()> {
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
                        b.if_then(c.mark_site.get(), |b| {
                            b.assign(t.place().index(u64v(0))?, u64v(at))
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
