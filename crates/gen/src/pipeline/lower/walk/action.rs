//! Successor delivery: assignments, the constraint and view checks, and what an emission counts

use std::cell::Cell;
use std::rc::Rc;

use warpspec_abi::{BuildOutcome, FaultCause, FaultKind, FaultStage};
use warpspec_lir::build::abi::saturating_add_u32;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, StagedLocal, StagedVal, TypedLocal, TypedVal,
};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use super::super::edge::Side;
use super::super::parts::{Part, Place};
use super::super::rep::Rep;
use super::super::state::Entry;
use super::super::stop::{LR, bug, carry};
use super::super::symmetry;
use super::fail::PrunedChecks;
use super::iterate::Witnesses;
use super::{Course, Ctx, Ending, Lowering, u64v};
use crate::pipeline::core_ir::emission::Storage;
use crate::pipeline::core_ir::{
    Action, CoreExpr, CoreVal, Def, Generated, Judge, Late, MANY, Stmt, TempId,
};
use crate::pipeline::schema::ROW_SITE;
use crate::pipeline::types::Sort;

/// A slot has exactly one consumer. Measurement always has a meter,
/// while search and replay only need one for buffered rows.
#[derive(Clone)]
pub(in crate::pipeline::lower) enum Delivery {
    Search(Rc<SinkWalk>),
    Measure(Rc<Meter>),
    Build(Rc<Cursor>),
}

impl Delivery {
    pub(super) fn meter(&self) -> Option<&Meter> {
        match self {
            Self::Measure(meter) => Some(meter),
            Self::Search(sink) => sink.meter.as_ref(),
            Self::Build(cursor) => cursor.meter.as_ref(),
        }
    }
}

/// Which function a walk lowers into
#[derive(Clone)]
pub enum Role {
    Slot(Delivery),
    /// A replay of one check, where a stop answers its fault code
    Fault,
    /// A liveness atom helper, answering its fault code and recording whether lowering
    /// emitted any stop
    LiveAtom(Rc<Cell<bool>>),
    /// The projection check on a kept initial state, before the runner owns an arena
    InitialView,
    /// The check `code` stands for, an invariant or a PROPERTY of a pruned state: an error
    /// answers the code flagged with what kind it is
    Check(u32),
    /// The liveness atom an error's code names: `live_atom_fault` answers which error it was
    Atom(u32),
    /// The VIEW key a fingerprint hashes: no check can fail there, as every state fingerprinted
    /// passed the VIEW's checks when it was generated, and each initial state when lowered
    Fingerprint,
    /// A statement with a function of its own: a stop records its fault and answers its code
    Region(Ending),
}

/// The cursor of a slot walk: the emission it returns at and the one it is at
pub struct Cursor {
    pub it: StagedLocal,
    pub want: StagedLocal,
    pub at: StagedLocal,
    /// Only build marks the fault site. Fault replay keeps the concrete successor intact.
    pub mark_site: StagedLocal,
    pub meter: Option<Meter>,
}

impl Lowering<'_> {
    /// Outlined walks return the updated state and cursor by value.
    pub(in crate::pipeline::lower) fn build_result(
        &self,
        ended: StagedVal,
        t: &StagedLocal,
        it: &StagedLocal,
    ) -> StagedVal {
        if self.codecs.pass() == Pass::Value {
            StagedVal::tuple(vec![ended, t.get(), it.get()])
        } else {
            ended
        }
    }
}

/// What a `successors` walk keeps across every slot: the successors generated so far, which
/// every stop returns
pub struct SinkWalk {
    pub count: TypedLocal<u32>,
    /// The checks TLC makes on a pruned successor, none where the module leaves them out
    pub pruned: Option<PrunedChecks>,
    /// Whether to return the row's progress to the enclosing search
    pub chunked: bool,
    pub meter: Option<Meter>,
}

impl SinkWalk {
    pub(in crate::pipeline::lower) fn result(&self, stopped: bool) -> StagedVal {
        let count = self.count.get().into_val();
        if !self.chunked {
            return count;
        }
        let mut fields = vec![count, StagedVal::bool(stopped)];
        if let Some(meter) = &self.meter {
            fields.push(meter.used.get().into_val());
        }
        StagedVal::tuple(fields)
    }
}

pub(in crate::pipeline::lower) enum Measurement {
    More,
    End,
    Full,
}

/// A row's retained words, shared across all alternatives of its walk
#[derive(Clone)]
pub(in crate::pipeline::lower) struct Meter {
    storage: Storage,
    pub(in crate::pipeline::lower) used: TypedLocal<u64>,
}

impl Meter {
    pub(in crate::pipeline::lower) fn new(
        b: &mut BlockBuilder<'_, '_>,
        storage: Storage,
    ) -> BuildResult<Self> {
        Ok(Self {
            storage,
            used: b.let_typed("retained", TypedVal::lit(0u64))?,
        })
    }

    pub(in crate::pipeline::lower) fn resume(storage: Storage, used: TypedLocal<u64>) -> Self {
        Self { storage, used }
    }

    /// What measuring part of a row answers
    pub(in crate::pipeline::lower) fn measured_ty() -> Ty {
        Ty::Tuple(vec![Ty::Bool, Ty::Bool, Ty::Int(Int::U64)])
    }

    /// The wire result is (ended, fits, retained).
    pub(in crate::pipeline::lower) fn measured(&self, status: Measurement) -> StagedVal {
        let (ended, fits) = match status {
            Measurement::More => (false, true),
            Measurement::End => (true, true),
            Measurement::Full => (true, false),
        };
        StagedVal::tuple(vec![
            StagedVal::bool(ended),
            StagedVal::bool(fits),
            self.used.get().into_val(),
        ])
    }
}

/// A continuation of a value block: what the walk does with the value a block yields, where
/// it yields it
pub(super) type Then<'k, 'm> =
    &'k dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>, &CoreVal) -> LR<()>;

impl<'m> Ctx<'m> {
    /// Lowers the action region `a`
    pub fn action(&mut self, b: &mut BlockBuilder<'_, '_>, a: &Action) -> LR<()> {
        let Role::Slot(Delivery::Build(cursor)) = &self.role else {
            return self.whole_action(b, a);
        };
        if !self.interns_successor(a) {
            return self.whole_action(b, a);
        }
        // a build walks from the start of its row, and only the successor it is for is kept
        let (at, want) = (cursor.at.clone(), cursor.want.get());
        let passed = at.get().lt(want)?;
        let (past, mut here) = (self.clone(), self.clone());
        carry(|k| {
            b.if_else(
                passed,
                |b| {
                    k.hold(past.charge(b, true, TypedVal::lit(1u64)))?;
                    b.assign_local(&at, at.get().wrapping_add(u64v(1))?)
                },
                |b| k.hold(here.whole_action(b, a)),
            )
        })
    }

    /// Whether `a` does nothing but make one successor whose values are interned. No step of it
    /// is one TLC can fail at: only the encoding or the arena can stop there
    fn interns_successor(&self, a: &Action) -> bool {
        let mut interned = false;
        let mut rest = a;
        while let Action::Do(stmts, next) = rest {
            for s in stmts {
                let Stmt::Let {
                    def: Def::Expr(expr),
                    ..
                } = s
                else {
                    return false;
                };
                match expr {
                    CoreExpr::Convert { .. } => interned = true,
                    CoreExpr::Val(_)
                    | CoreExpr::ReadVar(_)
                    | CoreExpr::MakeSeq(_)
                    | CoreExpr::MakeRecord(_) => {}
                    CoreExpr::ReadPrime(_)
                    | CoreExpr::Unary(..)
                    | CoreExpr::Binary(..)
                    | CoreExpr::Select { .. }
                    | CoreExpr::Set(_)
                    | CoreExpr::First(_)
                    | CoreExpr::Except { .. }
                    | CoreExpr::Put { .. }
                    | CoreExpr::Insert { .. }
                    | CoreExpr::Arena { .. } => return false,
                }
            }
            rest = next;
        }
        let Action::Generate(Generated::Complete {
            state,
            judge: Judge::Keep(late),
        }) = rest
        else {
            return false;
        };
        late.is_empty()
            && (interned
                || (state.iter().zip(self.l.var_reps)).any(|(v, rep)| {
                    *rep == Rep::Handle
                        && matches!(v, Some(CoreVal::Dynamic(_, sort)) if *sort != Sort::Dynamic)
                }))
    }

    fn whole_action(&mut self, b: &mut BlockBuilder<'_, '_>, a: &Action) -> LR<()> {
        match a {
            Action::Disabled => Ok(()),
            Action::Raise(site) => self.fail(b, Some(*site)),
            Action::Do(stmts, rest) => {
                self.stmts(b, stmts)?;
                self.action(b, rest)
            }
            Action::Choose(xs) => {
                // each alternative starts from the same point, and sees nothing another bound
                for x in xs {
                    let mut cx = self.clone();
                    self.searching(b, &mut |b| carry(|k| b.block(|b| k.hold(cx.action(b, x)))))?;
                }
                Ok(())
            }
            Action::If { cond, then, els } => {
                let c = self.boolean(cond)?;
                let (mut x, mut y) = (self.clone(), self.clone());
                carry(|k| {
                    b.if_else(
                        c,
                        |b| k.hold(x.action(b, then)),
                        |b| k.hold(y.action(b, els)),
                    )
                })
            }
            Action::ForEach { plan, body } => {
                let crate::pipeline::core_ir::LoopPlan::Enumerate(plan) = plan else {
                    return bug("a factored guard reached an ordinary walk");
                };
                let step = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>| {
                    let mut inner = cx.clone();
                    cx.searching(b, &mut |b| inner.action(b, body))
                };
                let guard = if let Action::Do(stmts, rest) = body.as_ref()
                    && let Action::If {
                        cond: CoreVal::Dynamic(id, Sort::Bool),
                        els,
                        ..
                    } = rest.as_ref()
                    && **els == Action::Disabled
                {
                    Some((stmts.as_slice(), *id))
                } else {
                    None
                };
                match self.tagged_domain(b, plan, guard)? {
                    Some(domain) => self.nest(b, &[domain], Course::Whole, &step),
                    None => self.plan(b, &plan.bounds, Course::Whole, &step),
                }
            }
            Action::Found => match &self.found {
                Some(Witnesses::Any(found)) => Ok(b.assign_typed(found, TypedVal::lit(true))?),
                Some(Witnesses::Count(n)) => {
                    let many = StagedVal::i64(i64::from(MANY));
                    b.if_then(n.get().lt(many)?, |b| {
                        b.assign_local(n, n.get().wrapping_add(StagedVal::i64(1))?)
                    })?;
                    Ok(())
                }
                None => bug("a witness outside a region of witnesses"),
            },
            Action::Generate(Generated::Intermediate) => match self.delivery()?.0 {
                Delivery::Search(_) => self.count_generated(b),
                Delivery::Build(_) => self.emit_charged(b, BuildOutcome::Intermediate),
                Delivery::Measure(_) => Ok(()),
            },
            Action::Generate(Generated::Incomplete { .. }) => {
                // An incomplete successor counts as generated. Its site tells the host
                // that this encoding fault is TLC's unassigned-variable error.
                self.count_generated(b)?;
                self.fail_at(b, FaultKind::EncodingLimit, warpspec_abi::INCOMPLETE_SITE)
            }
            Action::Generate(Generated::Complete { state, judge }) => {
                self.complete(b, state.iter().map(Option::as_ref))?;
                self.judge(b, judge)
            }
        }
    }

    /// Runs `body` unless the ENABLED being searched found its step already
    fn searching(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        body: &mut dyn FnMut(&mut BlockBuilder<'_, '_>) -> LR<()>,
    ) -> LR<()> {
        let Some(Witnesses::Any(found)) = &self.found else {
            return body(b);
        };
        let open = found.get().into_val().logical_not()?;
        carry(|k| b.if_then(open, |b| k.hold(body(b))))
    }

    /// Stores the complete successor `state` in `t`, each value checked to fit its layout, and
    /// counts it as generated. A variable left unbuilt has the bits of the current state, which
    /// no check of the successor reads before its judge replaces them
    pub(super) fn complete<'v>(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        state: impl ExactSizeIterator<Item = Option<&'v CoreVal>> + Clone,
    ) -> LR<()> {
        if state.len() != self.l.fields.len() {
            return bug("a successor of another number of variables than the layout's");
        }
        // every store below replaces only the bits of its part, so one copy of the whole state
        // settles each variable that stays as it was
        if self.l.parts.keeps_any(state.clone()) {
            b.assign_local(self.delivery()?.1, self.state()?.get())?;
        }
        for (i, v) in state.enumerate() {
            if let Some(v) = v {
                self.store_var(b, VarId::from_index(i), v)?;
            }
        }
        self.count_generated(b)
    }

    fn build_late(&self, b: &mut BlockBuilder<'_, '_>, late: &Late) -> LR<()> {
        late.iter()
            .try_for_each(|(var, v)| self.store_var(b, *var, v))
    }

    /// Stores `v` as variable `var` of the successor, checked to fit its layout
    fn store_var(&self, b: &mut BlockBuilder<'_, '_>, var: VarId, v: &CoreVal) -> LR<()> {
        let t = self.delivery()?.1;
        let i = var.index();
        let place = Place::from(var);
        if let CoreVal::Dynamic(id, _) = v
            && self.updated(b, t, *id, &place)?
        {
            return Ok(());
        }
        let part = Entry::always(&self.l.fields[i], &self.l.var_reps[i]);
        self.assign(b, t, &place, &part, v)
    }

    /// Checks that `v` fits the part at `place` of the successor `t` and stores it there. A
    /// constant that fits is written as the bits it packs to
    pub(super) fn assign(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        place: &Place,
        part: &Entry<'_>,
        v: &CoreVal,
    ) -> LR<()> {
        if let CoreVal::Static(c) = v
            && let Some(words) = self.l.vars().packed(place, c)
        {
            return Ok(words.iter().try_for_each(|w| w.store(b, t, self.l.words))?);
        }
        let val = self.operand_in(b, v, part.rep)?;
        let x = b.let_val(&format!("x{}", place.var().index()), val)?;
        let misfit =
            |b: &mut BlockBuilder<'_, '_>, fits: StagedVal| self.guard_store(b, fits, place.var());
        (self.l.codecs).store(b, (t, &x), place, part, self.u(), &misfit)
    }

    /// Visit just the selected packed slot. An absent key selects none; the Core check
    /// before an application rules that out, while EXCEPT then leaves the base alone
    pub(super) fn selected(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        key: &CoreVal,
        keys: &[CanonValue],
        mut visit: impl FnMut(&mut BlockBuilder<'_, '_>, &CanonValue) -> LR<()>,
    ) -> LR<()> {
        let r = self.rep_of(key)?;
        let at = b.share("key", self.operand(key, &r)?)?;
        for k in keys {
            let Some(c) = r.konst(k, self.u())? else {
                return bug("a fixed key outside its scalar universe");
            };
            carry(|held| b.if_then(at.clone().eq(c)?, |b| held.hold(visit(b, k))))?;
        }
        Ok(())
    }

    /// Writes what changed of the part at `at` in the successor `t`, a copy of the state, where
    /// the temporary `v` is that part as it was, whose bits need no check, or with some entries
    /// replaced, which alone are checked
    pub(super) fn updated(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        v: TempId,
        at: &Place,
    ) -> LR<bool> {
        match self.l.parts.def(v) {
            Some(Part::Read {
                place,
                side: Side::Current,
            }) if place == at => Ok(true),
            Some(Part::Update {
                place,
                base,
                key,
                value,
            }) if place == at => {
                let replace = |b: &mut BlockBuilder<'_, '_>, key: &CanonValue| {
                    let place = at.at(key);
                    let Some(entry) = self.l.vars().entry(&place) else {
                        return bug("an update of an entry its variable does not pack");
                    };
                    self.replace(b, t, v, &place, &entry, value)
                };
                match key {
                    CoreVal::Static(key) => {
                        if !self.updated(b, t, *base, at)? {
                            return bug("an update of another part");
                        }
                        let held = match self.l.vars().entry(&at.at(key)) {
                            Some(entry) => entry.held(&t.get())?,
                            None => None,
                        };
                        match held {
                            // a key outside the domain leaves the function as it is
                            Some(held) => carry(|k| b.if_then(held, |b| k.hold(replace(b, key))))?,
                            None => replace(b, key)?,
                        }
                    }
                    // every preceding update in this chain replaced this same entry. Its
                    // RHS ran at the original statement, but only the final value must fit
                    CoreVal::Dynamic(..) => {
                        let Some((keys, _)) = self.l.vars().fixed(at, key) else {
                            return bug("a dynamic update without its fixed domain");
                        };
                        self.selected(b, key, keys, replace)?;
                    }
                }
                Ok(true)
            }
            Some(Part::Read { .. } | Part::Update { .. }) | None => Ok(false),
        }
    }

    /// Writes `value` over the entry at `place` that the update `v` replaces
    fn replace(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        v: TempId,
        place: &Place,
        entry: &Entry<'_>,
        value: &CoreVal,
    ) -> LR<()> {
        if let Some((within, x)) = self.l.parts.replaced_within(v) {
            return match within == *place && self.updated(b, t, x, place)? {
                true => Ok(()),
                false => bug("an update of another entry"),
            };
        }
        if let CoreVal::Dynamic(id, _) = value
            && let Some(col) = self.l.parts.column(*id)
        {
            let Some(cell) = entry.field.entry(entry.rep, col) else {
                return bug("missing fixed column");
            };
            let x = self.operand_in(b, value, cell.rep)?;
            let fits = cell.field.fits(b, &x, cell.rep, self.u())?;
            self.guard_store(b, fits, place.var())?;
            return cell.field.store(b, &t.place(), x, cell.rep, self.u());
        }
        self.assign(b, t, place, entry, value)
    }

    /// The constraints on a generated successor
    pub(super) fn judge(&mut self, b: &mut BlockBuilder<'_, '_>, j: &Judge) -> LR<()> {
        match j {
            Judge::Constraint { .. } => bug("initial constraint in a successor walk"),
            Judge::Fingerprint(build) => {
                let mut cx = self.clone();
                cx.stage = FaultStage::Fingerprint;
                cx.judge(b, build)
            }
            Judge::Keep(late) => {
                self.build_late(b, late)?;
                self.emission(b, BuildOutcome::Built)
            }
            Judge::Prune(late) => {
                self.build_late(b, late)?;
                self.emission(b, BuildOutcome::Constrained)
            }
            Judge::Raise(site) => self.fail(b, Some(*site)),
            Judge::Do(stmts, rest) => {
                self.stmts(b, stmts)?;
                self.judge(b, rest)
            }
            Judge::If { cond, then, els } => {
                let c = self.boolean(cond)?;
                let (mut x, mut y) = (self.clone(), self.clone());
                carry(|k| b.if_else(c, |b| k.hold(x.judge(b, then)), |b| k.hold(y.judge(b, els))))
            }
        }
    }

    pub(in crate::pipeline::lower) fn batch_stop(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        if let Delivery::Measure(meter) = self.delivery()?.0 {
            return Ok(b.ret(meter.measured(Measurement::Full))?);
        }
        let kind = FaultKind::new(
            FaultCause::Trap(warpspec_abi::TrapReason::Capacity),
            FaultStage::Next,
        );
        self.fail_at(b, kind, ROW_SITE)
    }

    pub(super) fn charge(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        kept: bool,
        copies: TypedVal<u64>,
    ) -> LR<()> {
        let Some(meter) = self.delivery()?.0.meter() else {
            return Ok(());
        };
        // a copy count is at most 2^30 and a retained state fits in u32 words
        let cost = copies.wrapping_mul(TypedVal::lit(meter.storage.cost(kept)));
        b.assign_typed(&meter.used, meter.used.get().wrapping_add(cost))?;
        let fits = meter.used.get().le(TypedVal::lit(meter.storage.capacity));
        carry(|k| b.guard(fits.into_val(), |b| k.hold(self.batch_stop(b))))
    }

    /// Counts the successor as generated, where the search counts one
    fn count_generated(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let Delivery::Search(sink) = self.delivery()?.0 else {
            return Ok(());
        };
        let total = saturating_add_u32(b, sink.count.get(), TypedVal::lit(1u32))?;
        b.assign_typed(&sink.count, total)?;
        Ok(b.sink_generated()?)
    }

    /// An emission: the build returns here when the cursor names it, and the search hands
    /// the successor to its sink
    pub(super) fn emission(&self, b: &mut BlockBuilder<'_, '_>, outcome: BuildOutcome) -> LR<()> {
        self.charge(b, outcome == BuildOutcome::Built, TypedVal::lit(1u64))?;
        self.emit_charged(b, outcome)
    }

    pub(super) fn emit_charged(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        outcome: BuildOutcome,
    ) -> LR<()> {
        // TLC fingerprints a successor the constraints keep, evaluating its VIEW there
        let keyed = outcome == BuildOutcome::Built;
        let (delivery, t) = self.delivery()?;
        match delivery {
            Delivery::Measure(_) => Ok(()),
            Delivery::Search(sink) => {
                if keyed {
                    self.symmetry_checks(b, t)?;
                    self.view_checks(b)?;
                    return Ok(b.sink_emit(t.get())?);
                }
                let Some(checks) = sink.pruned else {
                    return Ok(());
                };
                // TLC checks the invariants on a successor the constraints prune, and stops
                // at the first it breaks
                let code = checks.code(b, self.state()?, t)?;
                Ok(b.if_then(code.clone().ne(StagedVal::u32(0))?, |b| {
                    b.sink_pruned(code)?;
                    b.ret(sink.result(true))
                })?)
            }
            Delivery::Build(c) => {
                let here = c.at.get().eq(c.want.get())?;
                carry(|k| {
                    b.if_then(here, |b| {
                        if keyed {
                            k.hold(self.symmetry_checks(b, t))?;
                            k.hold(self.view_checks(b))?;
                        }
                        b.assign(
                            c.it.place().index(u64v(0))?,
                            c.at.get().wrapping_add(u64v(1))?,
                        )?;
                        b.ret(self.l.build_result(
                            u64v(warpspec_abi::pack_build(outcome, 1).into()),
                            t,
                            &c.it,
                        ))
                    })
                })?;
                Ok(b.assign_local(&c.at, c.at.get().wrapping_add(u64v(1))?)?)
            }
        }
    }

    /// Stops on the successor `t` where the SYMMETRY has no key for it
    fn symmetry_checks(&self, b: &mut BlockBuilder<'_, '_>, t: &StagedLocal) -> LR<()> {
        let Some(mode) = self.l.symmetry_mode else {
            return Ok(());
        };
        let Some(ok) = symmetry::judged(b, mode, t)? else {
            return Ok(());
        };
        let cause = FaultCause::Trap(warpspec_abi::TrapReason::CoupledSymmetry);
        let kind = FaultKind::new(cause, FaultStage::Next);
        carry(|k| b.guard(ok, |b| k.hold(self.fail_kind(b, kind))))
    }

    /// The VIEW's checks on the successor, and that its value fits the key
    fn view_checks(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let (Some(_), Some(t)) = (&self.l.view, self.states.at(Side::Next)) else {
            return Ok(());
        };
        let mut cx = self.clone();
        cx.stage = FaultStage::Fingerprint;
        cx.temps.clear();
        carry(|k| {
            b.block(|b| {
                let keyed = self.l.keyed(b, t.clone())?;
                cx.states.set_current(keyed);
                k.hold(cx.view_fault(b))
            })
        })
    }

    /// The structural fingerprint of the projected value, never the concrete row
    pub fn view_hash(&mut self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let Some(view) = &self.l.view else {
            return bug("missing VIEW projection");
        };
        self.block_then(b, view.body, &|cx, b, v| {
            let Some(view) = &view.shape else {
                return cx.fail(b, None);
            };
            let x = cx.operand_in(b, v, &view.rep)?;
            let h = match view.alternatives {
                Some(values) => {
                    let out = b.let_val("content_hash", u64v(0))?;
                    view.match_value(b, &x, cx.u(), values, Some(&out))?;
                    out.get()
                }
                None => cx.l.view_hash(b, x, &view.rep)?,
            };
            b.if_then(h.clone().eq(u64v(0))?, |b| b.ret(u64v(1)))?;
            Ok(b.ret(h)?)
        })
    }

    /// Writes the VIEW key of state `s` into `key`, whose checks the state passed already
    pub fn view_key(&mut self, b: &mut BlockBuilder<'_, '_>, key: &StagedLocal) -> LR<()> {
        let Some(view) = &self.l.view else {
            return bug("a VIEW key without a VIEW");
        };
        let store = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>, v: &CoreVal| {
            let Some(view) = &view.shape else {
                return cx.fail(b, None);
            };
            let val = cx.operand_in(b, v, &view.rep)?;
            let x = b.let_val("view_value", val)?;
            view.field
                .store(b, &key.place(), x.get(), &view.rep, cx.u())
        };
        self.block_then(b, view.body, &store)
    }

    /// The fault code of the VIEW's first failing check on the state `s`, 0 when none does
    pub fn view_fault(&mut self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let Some(view) = &self.l.view else {
            return bug("a VIEW check without a VIEW");
        };
        let fits = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>, v: &CoreVal| {
            let Some(view) = &view.shape else {
                return cx.fail(b, None);
            };
            let val = cx.operand_in(b, v, &view.rep)?;
            let x = b.let_val("view_value", val)?;
            let mut ok = view.field.fits(b, &x.get(), &view.rep, cx.u())?;
            if let Some(values) = view.alternatives {
                ok = ok.and(view.match_value(b, &x.get(), cx.u(), values, None)?)?;
            }
            cx.guard_fail(b, ok, None)
        };
        self.block_then(b, view.body, &fits)
    }
}
