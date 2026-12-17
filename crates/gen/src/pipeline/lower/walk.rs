//! Lowering one ANF statement list into an LIR block, once per function that walks it
//!
//! `successors` walks each slot once, front to back, calling the search's sink at every
//! emission point and leaving the slot at the first failing check, so a state's expansion
//! costs one walk. A slot's body is lowered again for `build` and for `fault`, which the trace
//! walks replay one successor at a time, all three walking the same paths in the same order:
//! each emission point (an `Emit`, or a `Prune` whose condition fails, which TLC counts as a
//! generated successor it then drops) has an ordinal in walk order, and a call with cursor `c`
//! returns at emission `c`, leaving `c + 1` in the cursor, or reports that none is left with
//! cursor 0. Checks before emission `c` passed on earlier calls, so the first failing check a
//! call meets is the first TLC meets. Invariants lower through the same walk, a failing check
//! there answering the invariant's error code
//!
//! A construct outside the subset this lowering covers stops the walk with a decline, and a
//! broken invariant of the walk itself with a defect ([`Stop`]); a builder closure hands
//! either to its [`carry`]

use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::build::abi::saturating_add_u32;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, StagedArg, StagedLocal, StagedVal, TypedLocal, TypedVal,
};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node, Tree};

mod effect;

pub use effect::write_text;

use super::rep::{Kind, Rep, Universes};
use super::state::{Field, eq};
use super::stop::{LR, Stop, bug, carry};
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{
    CoreBinOp, CoreExpr, CoreStmt, CoreUnOp, CoreVal, DeclineReason, FaultSite, FaultSiteId, Sort,
    TempId,
};

/// The temporaries `stmts` bind at its own level or inside its `If` arms, which outlive it
fn arm_bindings(stmts: &[CoreStmt]) -> Box<dyn Iterator<Item = (TempId, &Sort)> + '_> {
    Box::new(stmts.iter().flat_map(|s| match s {
        CoreStmt::Let { dst, sort, .. } => Box::new(std::iter::once((*dst, sort)))
            as Box<dyn Iterator<Item = (TempId, &Sort)> + '_>,
        CoreStmt::If {
            then_branch,
            else_branch,
            ..
        } => Box::new(arm_bindings(then_branch).chain(arm_bindings(else_branch))),
        _ => Box::new(std::iter::empty()),
    }))
}

/// The packed result of a build that made one successor with `outcome`
pub fn one(outcome: u32) -> u32 {
    (1 << warpspec_abi::COUNT_SHIFT) | outcome
}

/// What the whole model's lowering shares
pub struct Lowering<'m> {
    pub u: &'m Universes,
    pub fields: &'m [Field],
    pub var_reps: &'m [Rep],
    pub sites: &'m [FaultSite],
    /// The startup store the universes' values live in
    pub tree: &'m Tree,
    /// The cfg's VIEW, which keys each state the search keeps
    pub view: Option<ViewKey<'m>>,
    /// The last number the checker's runtime knows an effect of each slot by, effects being
    /// numbered from 1 in slot order and walk order
    pub effect_cuts: Vec<u64>,
}

/// The VIEW's statements and values, and the packed key each value is stored in
pub struct ViewKey<'m> {
    pub stmts: &'m [CoreStmt],
    pub values: &'m [CoreVal],
    pub fields: Vec<Field>,
    pub reps: Vec<Rep>,
    pub words: u64,
}

impl Lowering<'_> {
    /// The positions of record `fs`'s fields (in name order) in TLC's field order, none for
    /// names TLC cannot order
    pub fn record_order(&self, fs: &[(String, Rep)]) -> Option<Vec<usize>> {
        let tree = self.tree;
        let names = tree.names();
        let probe = tree
            .record(
                fs.iter()
                    .map(|(n, _)| (names.name(n), tree.bool(false)))
                    .collect(),
            )
            .ok()?;
        let Node::Rec(xs) = probe.node() else {
            return None;
        };
        xs.iter()
            .map(|(n, _)| fs.iter().position(|(m, _)| m == n.as_str()))
            .collect()
    }

    /// Declines a construct the walk cannot lower
    pub fn no<T>(&self, why: impl Into<String>) -> LR<T> {
        Err(Stop::Decline(DeclineReason::UnsupportedFeature {
            why: why.into(),
        }))
    }

    /// Declines an effect the walk cannot do as TLC does
    pub fn no_effect<T>(&self, why: impl Into<String>) -> LR<T> {
        Err(Stop::Decline(DeclineReason::UnsupportedEffect {
            op: None,
            why: why.into(),
        }))
    }
}

/// Which function a walk lowers into
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// `successors`: each emission point calls the sink, and a failing check reports an
    /// overflow and leaves the slot
    Search,
    /// `build`: a failing check leaves its site in `t[0]` and answers an overflow
    Build,
    /// `fault`: a failing check answers its fault code
    Fault,
    /// Invariant `code` of `invariants_hold`: a failing check answers its error code
    Invariant(u32),
    /// The VIEW key a fingerprint hashes: no check can fail there, as every state fingerprinted
    /// passed the VIEW's checks when it was generated, and each initial state when lowered
    Fingerprint,
}

/// The cursor of a slot walk: the emission it returns at and the one it is at
#[derive(Clone)]
pub struct Cursor {
    pub it: StagedLocal,
    pub want: StagedLocal,
    pub at: StagedLocal,
}

/// What a `successors` walk of one slot keeps: the successors generated so far and whether a
/// failing check left the slot, which every loop around the failure reads to leave too
#[derive(Clone)]
pub struct SinkWalk {
    pub count: TypedLocal<u32>,
    pub stop: StagedLocal,
    /// Whether a pruned successor is checked against the invariants, as TLC does
    pub checking: bool,
}

/// One walk's view of the function it lowers into
#[derive(Clone)]
pub struct Ctx<'m> {
    pub l: &'m Lowering<'m>,
    pub role: Role,
    pub s: StagedLocal,
    pub t: Option<StagedLocal>,
    pub cursor: Option<Cursor>,
    pub sink: Option<SinkWalk>,
    /// Whether the walk evaluates something of a successor already counted as generated (its
    /// VIEW), where a TLC error stops at the generated site rather than Next's
    generated: bool,
    temps: HashMap<TempId, (StagedLocal, Rep)>,
    /// The number of the slot's last effect lowered so far, shared by every branch the walk
    /// clones as they are lowered one after another; none outside a slot walk or inside a
    /// loop over a set known only at run time, where an effect has no number
    fx: Option<Rc<Cell<u64>>>,
}

pub(super) fn u64v(v: u64) -> StagedVal {
    StagedVal::u64(v)
}

impl<'m> Ctx<'m> {
    pub fn new(
        l: &'m Lowering<'m>,
        role: Role,
        s: StagedLocal,
        t: Option<StagedLocal>,
        cursor: Option<Cursor>,
    ) -> Self {
        Ctx {
            l,
            role,
            s,
            t,
            cursor,
            sink: None,
            generated: false,
            temps: HashMap::new(),
            fx: None,
        }
    }

    /// The walk numbering slot `slot`'s effects from where the slots before it left off
    pub fn numbering(mut self, slot: usize) -> Self {
        let base = slot
            .checked_sub(1)
            .and_then(|p| self.l.effect_cuts.get(p))
            .copied()
            .unwrap_or(0);
        self.fx = Some(Rc::new(Cell::new(base)));
        self
    }

    /// Checks that the walk of slot `slot` numbered its effects as the runtime plan did, which
    /// every walk of the slot must for the runtime to do each effect once
    pub fn numbered(&self, slot: usize) -> LR<()> {
        match (&self.fx, self.l.effect_cuts.get(slot)) {
            (Some(n), Some(&cut)) if n.get() == cut => Ok(()),
            _ => bug(format!(
                "the walk of slot {slot} numbers its effects apart from the runtime plan"
            )),
        }
    }

    /// The number of the next effect of a slot walk, none where an effect has none
    fn next_effect(&self) -> Option<u64> {
        let n = self.fx.as_ref()?;
        n.set(n.get() + 1);
        Some(n.get())
    }

    /// A `successors` walk of one slot into the successor `t`
    pub fn search(l: &'m Lowering<'m>, s: StagedLocal, t: StagedLocal, sink: SinkWalk) -> Self {
        let mut cx = Ctx::new(l, Role::Search, s, Some(t), None);
        cx.sink = Some(sink);
        cx
    }

    fn u(&self) -> &'m Universes {
        self.l.u
    }

    // statements

    /// Lowers `stmts` into `b`
    pub fn stmts(&mut self, b: &mut BlockBuilder<'_, '_>, stmts: &[CoreStmt]) -> LR<()> {
        for (i, s) in stmts.iter().enumerate() {
            match s {
                CoreStmt::Let { dst, sort, expr } => {
                    let rep = Rep::of(sort, self.u())?;
                    let v = self.expr(b, expr, &rep)?;
                    match self.temps.get(dst) {
                        Some((local, r)) if *r == rep => b.assign_local(local, v)?,
                        Some(_) => return self.l.no("an accumulator whose form changes"),
                        None => {
                            let local = b.let_val(&format!("v{}", dst.0), v)?;
                            self.temps.insert(*dst, (local, rep));
                        }
                    }
                }
                CoreStmt::Check { cond, site } => {
                    let c = self.operand(cond, &Rep::Bool)?;
                    self.guard_fail(b, c, Some(*site))?;
                }
                CoreStmt::Effect(e) => self.effect(b, e)?,
                CoreStmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    let c = self.operand(cond, &Rep::Bool)?;
                    // an arm's bindings stay readable after it (`core_ir`), so each is
                    // declared here holding its form's zero and assigned inside the arm
                    for (dst, sort) in arm_bindings(then_branch).chain(arm_bindings(else_branch)) {
                        if self.temps.contains_key(&dst) {
                            continue;
                        }
                        let rep = Rep::of(sort, self.u())?;
                        let local = b.let_val(&format!("v{}", dst.0), rep.zero(self.u())?)?;
                        self.temps.insert(dst, (local, rep));
                    }
                    let (mut x, mut y) = (self.clone(), self.clone());
                    carry(|k| {
                        b.if_else(
                            c,
                            |b| k.hold(x.stmts(b, then_branch)),
                            |b| k.hold(y.stmts(b, else_branch)),
                        )
                    })?;
                }
                CoreStmt::Fork { branches } => {
                    for br in branches {
                        let mut x = self.clone();
                        carry(|k| b.block(|b| k.hold(x.stmts(b, br))))?;
                    }
                }
                CoreStmt::Loop {
                    elem,
                    elem_sort,
                    domain,
                    body,
                } => {
                    self.lower_loop(b, *elem, elem_sort, domain, body)?;
                    self.leave_if_stopped(b)?;
                }
                CoreStmt::AssignVar { var, value } => {
                    let (Some(t), Some(field), Some(rep)) = (
                        self.t.clone(),
                        self.l.fields.get(var.index()),
                        self.l.var_reps.get(var.index()),
                    ) else {
                        return bug("an assignment outside a successor walk");
                    };
                    let v = self.operand(value, rep)?;
                    let v = b.let_val(&format!("x{}", var.index()), v)?;
                    let fits = field.fits(&v.get(), rep, self.u())?;
                    self.guard_fail(b, fits, None)?;
                    field.store(b, &t.place(), &v.get(), rep, self.u())?;
                }
                CoreStmt::Prune { cond } => {
                    let c = self.operand(cond, &Rep::Bool)?;
                    let rest = &stmts[i + 1..];
                    let (mut x, y) = (self.clone(), self.clone());
                    return carry(|k| {
                        b.if_else(
                            c,
                            |b| k.hold(x.stmts(b, rest)),
                            |b| k.hold(y.emission(b, warpspec_abi::CONSTRAINED)),
                        )
                    });
                }
                CoreStmt::Emit { copies: None } => self.emission(b, warpspec_abi::BUILT)?,
                CoreStmt::Emit { copies: Some(_) }
                | CoreStmt::Thunk { .. }
                | CoreStmt::Force { .. } => {
                    return self.l.no("a repeated successor or a call-by-need thunk");
                }
            }
        }
        Ok(())
    }

    /// An emission point: the build returns here when the cursor names it, and the search
    /// hands the successor to its sink
    fn emission(&self, b: &mut BlockBuilder<'_, '_>, outcome: u32) -> LR<()> {
        // TLC fingerprints a successor the constraints keep, evaluating its VIEW there
        let keyed = outcome == warpspec_abi::BUILT;
        if self.role == Role::Search {
            if keyed {
                self.view_checks(b)?;
            }
            return self.sink_emission(b, outcome);
        }
        let Some(c) = &self.cursor else {
            return bug("a successor outside a slot walk");
        };
        let role = self.role;
        let it = c.it.clone();
        let here = c.at.get().eq(c.want.get())?;
        carry(|k| {
            b.if_then(here, |b| {
                if keyed {
                    k.hold(self.view_checks(b))?;
                }
                match role {
                    Role::Build => {
                        b.assign(
                            it.place().index(u64v(0))?,
                            c.at.get().wrapping_add(u64v(1))?,
                        )?;
                        b.ret(StagedVal::u32(one(outcome)))
                    }
                    _ => b.ret(StagedVal::u32(0)),
                }
            })
        })?;
        Ok(b.assign_local(&c.at, c.at.get().wrapping_add(u64v(1))?)?)
    }

    /// The VIEW's checks on the successor, and that each of its values fits the key
    fn view_checks(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let (Some(view), Some(t)) = (&self.l.view, &self.t) else {
            return Ok(());
        };
        let mut cx = self.clone();
        cx.s = t.clone();
        cx.generated = true;
        cx.temps.clear();
        // TLC evaluates the VIEW per check, so it numbers no effect of the slot
        cx.fx = None;
        carry(|k| b.block(|b| k.hold(cx.view_values(b, view, true).map(|_| ()))))
    }

    /// The VIEW's statements and values on the state `s`, each value checked to fit the key
    /// when `check`, or else stored in `key`
    fn view_values(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        view: &ViewKey<'_>,
        check: bool,
    ) -> LR<Vec<StagedLocal>> {
        self.stmts(b, view.stmts)?;
        let mut out = Vec::with_capacity(view.values.len());
        for ((v, f), r) in view.values.iter().zip(&view.fields).zip(&view.reps) {
            let x = b.let_val("view_value", self.operand(v, r)?)?;
            if check {
                let fits = f.fits(&x.get(), r, self.u())?;
                self.guard_fail(b, fits, None)?;
            }
            out.push(x);
        }
        Ok(out)
    }

    /// Writes the VIEW key of state `s` into `key`, whose checks the state passed already
    pub fn view_key(&mut self, b: &mut BlockBuilder<'_, '_>, key: &StagedLocal) -> LR<()> {
        let Some(view) = &self.l.view else {
            return bug("a VIEW key without a VIEW");
        };
        let xs = self.view_values(b, view, false)?;
        for ((x, f), r) in xs.iter().zip(&view.fields).zip(&view.reps) {
            f.store(b, &key.place(), &x.get(), r, self.u())?;
        }
        Ok(())
    }

    /// The fault code of the VIEW's first failing check on the state `s`, 0 when none does
    pub fn view_fault(&mut self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let Some(view) = &self.l.view else {
            return bug("a VIEW check without a VIEW");
        };
        self.view_values(b, view, true).map(|_| ())
    }

    /// Fails the walk at `site` where `ok` does not hold
    fn guard_fail(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        ok: StagedVal,
        site: Option<FaultSiteId>,
    ) -> LR<()> {
        carry(|k| b.guard(ok, |b| k.hold(self.fail(b, site))))
    }

    /// One generated successor of the search, counted and given to the sink as `outcome`
    fn sink_emission(&self, b: &mut BlockBuilder<'_, '_>, outcome: u32) -> LR<()> {
        let (Some(sink), Some(t)) = (&self.sink, &self.t) else {
            return bug("a search walk without a successor");
        };
        let total = saturating_add_u32(b, sink.count.get(), TypedVal::lit(1u32))?;
        b.assign_typed(&sink.count, total)?;
        b.sink_generated()?;
        match outcome {
            warpspec_abi::BUILT => Ok(b.sink_emit(t.get())?),
            warpspec_abi::CONSTRAINED if sink.checking => {
                // TLC checks the invariants on a successor the constraints prune
                let code = b.let_val(
                    "pruned_code",
                    b.call("invariants_hold", vec![StagedArg::local_ref(t)])?,
                )?;
                Ok(b.if_then(code.get().ne(StagedVal::u32(0))?, |b| {
                    b.sink_pruned(code.get())
                })?)
            }
            warpspec_abi::CONSTRAINED => Ok(()),
            _ => Ok(b.sink_overflow()?),
        }
    }

    /// Leaves the loop around a search walk's failure too, up to the slot's own
    fn leave_if_stopped(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        match &self.sink {
            Some(sink) => Ok(b.if_then(sink.stop.get(), |b| b.break_loop())?),
            None => Ok(()),
        }
    }

    /// Stops the walk at `site`, or at the encoding site for a value the state cannot hold
    fn fail(&self, b: &mut BlockBuilder<'_, '_>, site: Option<FaultSiteId>) -> LR<()> {
        let kind = match site {
            Some(s) => match self.l.sites.get(s.0 as usize) {
                Some(fs) => fs.fault,
                None => return bug("a check at an unknown site"),
            },
            None => FaultKind::new(FaultCause::EncodingLimit, FaultStage::Next),
        };
        // the overflow site `build` leaves names no generator site table, which this model
        // has none of: an encoding check names no site, and a TLC error is told apart only
        // by whether it was raised before the successor was generated (0) or on it
        let at = if kind.is_encoding_limit() {
            warpspec_abi::NO_SITE
        } else if self.generated || kind.stage() != FaultStage::Next {
            warpspec_abi::GENERATED_SITE
        } else {
            0
        };
        match self.role {
            Role::Search => {
                let Some(sink) = &self.sink else {
                    return bug("a search walk without a sink");
                };
                self.sink_emission(b, warpspec_abi::OVERFLOW)?;
                b.assign_local(&sink.stop, StagedVal::bool(true))?;
                Ok(b.break_loop()?)
            }
            Role::Build => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                b.assign(t.place().index(u64v(0))?, u64v(at))?;
                b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                Ok(b.ret(StagedVal::u32(one(warpspec_abi::OVERFLOW)))?)
            }
            Role::Fault => Ok(b.ret(StagedVal::u32(kind.to_code()))?),
            Role::Fingerprint => Ok(b.ret(StagedVal::u64(0))?),
            Role::Invariant(code) => {
                let flag = if kind.is_encoding_limit() {
                    warpspec_abi::INV_OVERFLOW
                } else {
                    warpspec_abi::INV_EVAL_ERROR
                };
                Ok(b.ret(StagedVal::u32(code | flag))?)
            }
        }
    }

    fn lower_loop(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        elem: TempId,
        elem_sort: &crate::pipeline::types::Sort,
        domain: &CoreVal,
        body: &[CoreStmt],
    ) -> LR<()> {
        let Some(k) = Kind::of(elem_sort) else {
            return self.l.no("a loop over members that are not scalars");
        };
        let mask = self.operand(domain, &Rep::Set(k))?;
        let mask = b.let_val("dom", mask)?;
        let n = self.u().values(k).len() as u64;
        let mut x = self.clone();
        // each iteration would need its own number, so an effect in the body has none
        x.fx = None;
        let rep = match k {
            Kind::Bool => Rep::Bool,
            Kind::Int => Rep::Int,
            Kind::Str | Kind::Model => Rep::Atom(k),
        };
        carry(|held| {
            b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(n), |b, i| {
                let i = i.into_val();
                let on = mask
                    .get()
                    .shift_right(i.clone())?
                    .bit_and(u64v(1))?
                    .ne(u64v(0))?;
                b.if_then(on, |b| {
                    let v = x.member(k, &i)?;
                    let local = b.let_val(&format!("v{}", elem.0), v)?;
                    x.temps.insert(elem, (local, rep));
                    held.hold(x.stmts(b, body))
                })
            })
        })
    }

    /// The member at universe position `i` of kind `k`, in register form
    fn member(&self, k: Kind, i: &StagedVal) -> BuildResult<StagedVal> {
        match k {
            Kind::Bool => i.clone().ne(u64v(0)),
            Kind::Str | Kind::Model => i.clone().cast(Int::U32),
            Kind::Int => {
                let ints = self.u().int_values();
                let mut acc = StagedVal::i64(*ints.last().unwrap_or(&0));
                for (j, v) in ints.iter().enumerate().rev().skip(1) {
                    acc =
                        StagedVal::select(i.clone().eq(u64v(j as u64))?, StagedVal::i64(*v), acc)?;
                }
                Ok(acc)
            }
        }
    }

    // operands and expressions

    /// The Boolean operand `v`, as a guard or an invariant's value
    pub fn guard_value(&self, v: &CoreVal) -> LR<StagedVal> {
        self.boolean(v)
    }

    /// The register form of an operand
    fn rep_of(&self, v: &CoreVal) -> LR<Rep> {
        match v {
            CoreVal::Dynamic(t, _) => match self.temps.get(t) {
                Some((_, r)) => Ok(r.clone()),
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => match Rep::of(&sorts::of_value(c), self.u()) {
                Ok(r) => Ok(r),
                Err(_) => self.l.no(format!("the constant {c} in register form")),
            },
        }
    }

    /// `v` in the register form `rep`; a tuple of one element form is the sequence it is
    fn operand(&self, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        match v {
            CoreVal::Dynamic(t, _) => match (self.temps.get(t), rep) {
                (Some((l, r)), _) if r == rep => Ok(l.get()),
                (Some((l, Rep::Tuple(rs))), Rep::Seq(e, cap))
                    if rs.len() <= *cap as usize && rs.iter().all(|r| r == &**e) =>
                {
                    let parts = (0..rs.len())
                        .map(|i| l.get().field(i as u32))
                        .collect::<BuildResult<_>>()?;
                    Ok(Rep::seq(e, *cap, parts, self.u())?)
                }
                (Some(_), _) => self.l.no("an operand whose form differs from its use"),
                (None, _) => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => match rep.konst(c, self.u())? {
                Some(x) => Ok(x),
                None => self.l.no(format!("the constant {c} in its use's form")),
            },
        }
    }

    /// The common register form of two operands, from whichever is computed at run time
    fn pair_rep(&self, a: &CoreVal, b: &CoreVal) -> LR<Rep> {
        match (a, b) {
            (CoreVal::Dynamic(..), _) => self.rep_of(a),
            (_, CoreVal::Dynamic(..)) => self.rep_of(b),
            _ => self.rep_of(a),
        }
    }

    fn int(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Int)
    }

    fn boolean(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Bool)
    }

    /// Whether the scalar `x` is in kind `k`'s universe, and its position there (0 when not)
    fn position(&self, x: &CoreVal, k: Kind) -> LR<(StagedVal, StagedVal)> {
        if let CoreVal::Static(c) = x {
            return Ok(
                match (Kind::of_value(c) == Some(k))
                    .then(|| self.u().index(c))
                    .flatten()
                {
                    Some(i) => (StagedVal::bool(true), u64v(i as u64)),
                    None => (StagedVal::bool(false), u64v(0)),
                },
            );
        }
        let rep = self.rep_of(x)?;
        let v = self.operand(x, &rep)?;
        match (k, &rep) {
            (Kind::Bool, Rep::Bool) => Ok((StagedVal::bool(true), v.cast(Int::U64)?)),
            (Kind::Str | Kind::Model, Rep::Atom(j)) if *j == k => {
                Ok((StagedVal::bool(true), v.cast(Int::U64)?))
            }
            (Kind::Int, Rep::Int) => {
                let ints = self.u().int_values();
                let contiguous = ints.windows(2).all(|w| w[1] == w[0] + 1);
                match (ints.first(), ints.last()) {
                    (Some(&lo), Some(&hi)) if contiguous => {
                        let found = v
                            .clone()
                            .ge(StagedVal::i64(lo))?
                            .and(v.clone().le(StagedVal::i64(hi))?)?;
                        let idx = v.wrapping_sub(StagedVal::i64(lo))?.cast(Int::U64)?;
                        Ok((found.clone(), StagedVal::select(found, idx, u64v(0))?))
                    }
                    _ => {
                        let mut found = StagedVal::bool(false);
                        let mut idx = u64v(0);
                        for (j, n) in ints.iter().enumerate() {
                            let hit = v.clone().eq(StagedVal::i64(*n))?;
                            found = found.or(hit.clone())?;
                            idx = StagedVal::select(hit, u64v(j as u64), idx)?;
                        }
                        Ok((found, idx))
                    }
                }
            }
            // a scalar of another kind is in no set of this one
            _ => Ok((StagedVal::bool(false), u64v(0))),
        }
    }

    /// The value of `e` in the register form `rep`
    fn expr(&self, b: &mut BlockBuilder<'_, '_>, e: &CoreExpr, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        match e {
            CoreExpr::Val(v) => self.operand(v, rep),
            CoreExpr::ReadVar(x) | CoreExpr::ReadPrime(x) => {
                let state = match (e, &self.t) {
                    (CoreExpr::ReadVar(_), _) => self.s.get(),
                    (_, Some(t)) => t.get(),
                    _ => return self.l.no("a primed read outside a successor walk"),
                };
                let (Some(f), Some(r)) =
                    (self.l.fields.get(x.index()), self.l.var_reps.get(x.index()))
                else {
                    return self.l.no("a read of an unknown variable");
                };
                if r != rep {
                    return self
                        .l
                        .no("a variable read in another form than its layout's");
                }
                Ok(f.read(&state, r, u)?)
            }
            CoreExpr::Unary(op, v) => match op {
                CoreUnOp::Not => Ok(self.boolean(v)?.logical_not()?),
                CoreUnOp::Neg => Ok(self.int(v)?.wrapping_neg()?),
                CoreUnOp::Card => {
                    let r = self.rep_of(v)?;
                    let Rep::Set(_) = r else {
                        return self
                            .l
                            .no("Cardinality of a value that is no represented set");
                    };
                    let m = TypedVal::<u64>::from_val(self.operand(v, &r)?)?;
                    Ok(m.count_ones().cast::<i64>().into_val())
                }
                CoreUnOp::Domain => match self.rep_of(v)? {
                    r @ Rep::Fun(..) => Ok(self.operand(v, &r)?.field(0)?),
                    r @ Rep::Seq(_, cap) => {
                        // the positions up to the length, as a set of integers
                        let n = self.operand(v, &r)?.field(0)?;
                        let mut mask = u64v(0);
                        for j in 1..=u64::from(cap) {
                            let Some(g) = i32::try_from(j)
                                .ok()
                                .and_then(|j| self.u().index(&self.l.tree.int(j)))
                            else {
                                return self.l.no("DOMAIN of a sequence past the integers held");
                            };
                            let bit =
                                StagedVal::select(u64v(j).le(n.clone())?, u64v(1 << g), u64v(0))?;
                            mask = mask.bit_or(bit)?;
                        }
                        Ok(mask)
                    }
                    _ => self
                        .l
                        .no("DOMAIN of a value that is no represented function"),
                },
                CoreUnOp::Len => match self.rep_of(v)? {
                    Rep::Tuple(xs) => Ok(StagedVal::i64(xs.len() as i64)),
                    r @ Rep::Seq(..) => Ok(self.operand(v, &r)?.field(0)?.cast(Int::I64)?),
                    _ => self.l.no("Len of a value that is no represented sequence"),
                },
                CoreUnOp::Head => {
                    let r = self.seq_rep(v)?;
                    let Rep::Seq(e, cap) = &r else {
                        unreachable!("a sequence form")
                    };
                    if *cap == 0 {
                        return Ok(e.zero(u)?);
                    }
                    // the specializer's check rules out the empty sequence
                    Ok(self.operand(v, &r)?.field(1)?.index(u64v(0))?)
                }
                CoreUnOp::Tail => {
                    let r = self.seq_rep(v)?;
                    let Rep::Seq(e, cap) = &r else {
                        unreachable!("a sequence form")
                    };
                    let s = b.let_val("tail_of", self.operand(v, &r)?)?;
                    let n = s.get().field(0)?;
                    let mut parts = Vec::with_capacity(*cap as usize);
                    for j in 0..u64::from(*cap) {
                        parts.push(if j + 1 < u64::from(*cap) {
                            s.get().field(1)?.index(u64v(j + 1))?
                        } else {
                            e.zero(u)?
                        });
                    }
                    // the empty sequence's tail, which only an arm not taken computes, is
                    // itself
                    let len = StagedVal::select(
                        n.clone().eq(u64v(0))?,
                        u64v(0),
                        n.wrapping_sub(u64v(1))?,
                    )?;
                    Ok(StagedVal::tuple(vec![
                        len,
                        StagedVal::array(e.ty(u), parts)?,
                    ]))
                }
                CoreUnOp::Union | CoreUnOp::Subset => {
                    self.l.no(format!("{op:?} of a value computed at run time"))
                }
            },
            CoreExpr::Binary(CoreBinOp::Append, x, y) => self.append(b, x, y, rep),
            CoreExpr::Binary(CoreBinOp::Concat, x, y) => self.concat(b, x, y, rep),
            CoreExpr::Binary(op, x, y) => self.binary(*op, x, y, rep),
            CoreExpr::Select {
                cond,
                then_val,
                else_val,
            } => Ok(StagedVal::select(
                self.boolean(cond)?,
                self.operand(then_val, rep)?,
                self.operand(else_val, rep)?,
            )?),
            CoreExpr::MakeSet(vs) => {
                let Rep::Set(k) = rep else {
                    return self.l.no("a set built in another form");
                };
                let mut mask = u64v(0);
                for v in vs {
                    let (found, idx) = self.position(v, *k)?;
                    self.guard_fail(b, found, None)?;
                    mask = mask.bit_or(u64v(1).shift_left(idx)?)?;
                }
                Ok(mask)
            }
            CoreExpr::MakeSeq(vs) => match rep {
                Rep::Tuple(rs) if rs.len() == vs.len() => Ok(StagedVal::tuple(
                    vs.iter()
                        .zip(rs)
                        .map(|(v, r)| self.operand(v, r))
                        .collect::<LR<_>>()?,
                )),
                Rep::Seq(e, cap) if vs.len() <= *cap as usize => {
                    let parts = vs.iter().map(|v| self.operand(v, e)).collect::<LR<_>>()?;
                    Ok(Rep::seq(e, *cap, parts, u)?)
                }
                _ => self.l.no("a tuple built in another form"),
            },
            CoreExpr::MakeRecord(fs) => match rep {
                Rep::Record(rs) if rs.len() == fs.len() => {
                    let mut parts = Vec::with_capacity(rs.len());
                    for (n, r) in rs {
                        let Some((_, v)) = fs.iter().find(|(m, _)| m == n) else {
                            return self.l.no("a record built with other fields");
                        };
                        parts.push(self.operand(v, r)?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
                _ => self.l.no("a record built in another form"),
            },
            CoreExpr::Except { base, key, value } => self.except(b, base, key, value, rep),
            CoreExpr::InternOp { .. } => self.l.no("an interned-value operation"),
        }
    }

    fn binary(&self, op: CoreBinOp, x: &CoreVal, y: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        use CoreBinOp as O;
        match op {
            O::Eq | O::Ne => {
                let r = self.pair_rep(x, y)?;
                let r_eq = match (x, y) {
                    (CoreVal::Static(a), CoreVal::Static(c)) => StagedVal::bool(a == c),
                    _ => {
                        let (a, c) = (self.konst_or_none(x, &r)?, self.konst_or_none(y, &r)?);
                        match (a, c) {
                            (Some(a), Some(c)) => eq(&r, &a, &c, self.u())?,
                            // a constant of another shape equals no value of this one
                            _ => StagedVal::bool(false),
                        }
                    }
                };
                if op == O::Eq {
                    Ok(r_eq)
                } else {
                    Ok(r_eq.logical_not()?)
                }
            }
            O::Lt => Ok(self.int(x)?.lt(self.int(y)?)?),
            O::Le => Ok(self.int(x)?.le(self.int(y)?)?),
            O::Gt => Ok(self.int(x)?.gt(self.int(y)?)?),
            O::Ge => Ok(self.int(x)?.ge(self.int(y)?)?),
            O::Add => Ok(self.int(x)?.wrapping_add(self.int(y)?)?),
            O::Sub => Ok(self.int(x)?.wrapping_sub(self.int(y)?)?),
            O::Mul => Ok(self.int(x)?.wrapping_mul(self.int(y)?)?),
            O::Div => {
                // total on every input: the specializer's checks rule out a zero divisor
                // where TLC divides, and a hoisted arm binding read where its arm was not
                // taken must not trap
                let p = self.int(x)?;
                let q = self.int(y)?;
                let q = StagedVal::select(
                    q.clone()
                        .eq(StagedVal::i64(0))?
                        .or(q.clone().eq(StagedVal::i64(-1))?)?,
                    StagedVal::i64(1),
                    q.clone(),
                )?;
                let neg_one = self.int(y)?.eq(StagedVal::i64(-1))?;
                let d = p.clone().div_trunc(q.clone())?;
                let r = p.clone().rem_trunc(q.clone())?;
                let adjust = r
                    .clone()
                    .ne(StagedVal::i64(0))?
                    .and(r.lt(StagedVal::i64(0))?.ne(q.lt(StagedVal::i64(0))?)?)?;
                let floor =
                    StagedVal::select(adjust, d.clone().wrapping_sub(StagedVal::i64(1))?, d)?;
                Ok(StagedVal::select(neg_one, p.wrapping_neg()?, floor)?)
            }
            O::Mod => {
                let p = self.int(x)?;
                let q = self.int(y)?;
                let q = StagedVal::select(q.clone().le(StagedVal::i64(0))?, StagedVal::i64(1), q)?;
                let r = p.rem_trunc(q.clone())?;
                Ok(StagedVal::select(
                    r.clone().lt(StagedVal::i64(0))?,
                    r.clone().wrapping_add(q)?,
                    r,
                )?)
            }
            O::In => {
                let r = self.rep_of(y)?;
                let Rep::Set(k) = r else {
                    return self
                        .l
                        .no("membership in a value that is no represented set");
                };
                let mask = self.operand(y, &r)?;
                let (found, idx) = self.position(x, k)?;
                Ok(found.and(mask.shift_right(idx)?.bit_and(u64v(1))?.ne(u64v(0))?)?)
            }
            O::SubsetEq => {
                let r = self.pair_rep(x, y)?;
                let Rep::Set(_) = r else {
                    return self
                        .l
                        .no("\\subseteq of values that are no represented sets");
                };
                Ok(self
                    .operand(x, &r)?
                    .bit_and(self.operand(y, &r)?.bit_not()?)?
                    .eq(u64v(0))?)
            }
            O::SetUnion | O::SetIntersect | O::SetDiff => {
                let Rep::Set(_) = rep else {
                    return self.l.no("a set operation in another form");
                };
                let (a, c) = (self.operand(x, rep)?, self.operand(y, rep)?);
                Ok(match op {
                    O::SetUnion => a.bit_or(c),
                    O::SetIntersect => a.bit_and(c),
                    _ => a.bit_and(c.bit_not()?),
                }?)
            }
            O::And => Ok(self.boolean(x)?.and(self.boolean(y)?)?),
            O::Or => Ok(self.boolean(x)?.or(self.boolean(y)?)?),
            O::Apply => self.apply(x, y, rep),
            O::Pow | O::Range | O::Append | O::Concat => {
                self.l.no(format!("{op:?} of values computed at run time"))
            }
        }
    }

    /// A constant in form `r`, none when it has no such form; a dynamic operand as it is
    fn konst_or_none(&self, v: &CoreVal, r: &Rep) -> LR<Option<StagedVal>> {
        match v {
            CoreVal::Static(c) => Ok(r.konst(c, self.u())?),
            CoreVal::Dynamic(..) => self.operand(v, r).map(Some),
        }
    }

    fn apply(&self, f: &CoreVal, k: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        let fr = self.rep_of(f)?;
        let fv = self.operand(f, &fr)?;
        let u = self.u();
        match &fr {
            Rep::Fun(kind, r) => {
                if **r != *rep {
                    return self.l.no("a function's value in another form");
                }
                let (_, idx) = self.position(k, *kind)?;
                Ok(fv.field(1)?.index(idx)?)
            }
            Rep::Tuple(rs) => match k {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        if rs[i as usize - 1] != *rep {
                            return self.l.no("a tuple part in another form");
                        }
                        Ok(fv.field(i as u32 - 1)?)
                    }
                    // the specializer's domain check failed before this point
                    _ => Ok(rep.zero(u)?),
                },
                CoreVal::Dynamic(..) => {
                    if rs.iter().any(|r| r != rep) {
                        return self.l.no("a tuple of mixed parts indexed at run time");
                    }
                    let i = self.int(k)?;
                    let mut acc = rep.zero(u)?;
                    for j in (0..rs.len()).rev() {
                        acc = StagedVal::select(
                            i.clone().eq(StagedVal::i64(j as i64 + 1))?,
                            fv.clone().field(j as u32)?,
                            acc,
                        )?;
                    }
                    Ok(acc)
                }
            },
            Rep::Seq(e, cap) => {
                if **e != *rep {
                    return self.l.no("a sequence's element in another form");
                }
                // the specializer's domain check rules out a position past the length; an
                // arm not taken may still compute one, which must not trap
                let i = self.int(k)?;
                let inside = i
                    .clone()
                    .ge(StagedVal::i64(1))?
                    .and(i.clone().le(StagedVal::i64(i64::from(*cap)))?)?;
                let idx = StagedVal::select(
                    inside,
                    i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                    u64v(0),
                )?;
                if *cap == 0 {
                    return Ok(rep.zero(u)?);
                }
                Ok(fv.field(1)?.index(idx)?)
            }
            Rep::Record(fs) => match k {
                CoreVal::Static(c) => match (c.node(), field_index(fs, c)) {
                    (_, Some(j)) => {
                        if fs[j].1 != *rep {
                            return self.l.no("a record field in another form");
                        }
                        Ok(fv.field(j as u32)?)
                    }
                    _ => Ok(rep.zero(u)?),
                },
                CoreVal::Dynamic(..) => self.l.no("a record field chosen at run time"),
            },
            _ => self
                .l
                .no("an application of a value that is no represented function"),
        }
    }

    fn except(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        base: &CoreVal,
        key: &CoreVal,
        value: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let fv = self.operand(base, rep)?;
        match rep {
            Rep::Fun(kind, r) => {
                let (found, idx) = self.position(key, *kind)?;
                let f = b.let_val("ex", fv)?;
                let present = found.and(
                    f.get()
                        .field(0)?
                        .shift_right(idx.clone())?
                        .bit_and(u64v(1))?
                        .ne(u64v(0))?,
                )?;
                let v = self.operand(value, r)?;
                b.if_then(present, |b| b.assign(f.place().field(1)?.index(idx)?, v))?;
                Ok(f.get())
            }
            Rep::Tuple(rs) => match key {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        let j = i as usize - 1;
                        let v = self.operand(value, &rs[j])?;
                        let parts = (0..rs.len())
                            .map(|n| {
                                if n == j {
                                    Ok(v.clone())
                                } else {
                                    fv.clone().field(n as u32)
                                }
                            })
                            .collect::<BuildResult<_>>()?;
                        Ok(StagedVal::tuple(parts))
                    }
                    // a key outside the domain leaves the function as it is
                    _ => Ok(fv),
                },
                CoreVal::Dynamic(..) => {
                    let i = self.int(key)?;
                    let mut parts = Vec::with_capacity(rs.len());
                    for (n, r) in rs.iter().enumerate() {
                        let v = self.operand(value, r)?;
                        parts.push(StagedVal::select(
                            i.clone().eq(StagedVal::i64(n as i64 + 1))?,
                            v,
                            fv.clone().field(n as u32)?,
                        )?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
            },
            Rep::Seq(e, cap) => {
                // a position outside the domain leaves the sequence as it is
                let s = b.let_val("ex", fv)?;
                let i = self.int(key)?;
                let n = s.get().field(0)?.cast(Int::I64)?;
                let inside = i.clone().ge(StagedVal::i64(1))?.and(i.clone().le(n)?)?;
                let v = self.operand(value, e)?;
                if *cap > 0 {
                    let idx = StagedVal::select(
                        inside.clone(),
                        i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                        u64v(0),
                    )?;
                    b.if_then(inside, |b| b.assign(s.place().field(1)?.index(idx)?, v))?;
                }
                Ok(s.get())
            }
            Rep::Record(fs) => match key {
                CoreVal::Static(c) => match field_index(fs, c) {
                    Some(j) => {
                        let v = self.operand(value, &fs[j].1)?;
                        let parts = (0..fs.len())
                            .map(|n| {
                                if n == j {
                                    Ok(v.clone())
                                } else {
                                    fv.clone().field(n as u32)
                                }
                            })
                            .collect::<BuildResult<_>>()?;
                        Ok(StagedVal::tuple(parts))
                    }
                    None => Ok(fv),
                },
                CoreVal::Dynamic(..) => self.l.no("a record field chosen at run time"),
            },
            _ => self
                .l
                .no("EXCEPT on a value that is no represented function"),
        }
    }
}

impl Ctx<'_> {
    /// The sequence form of a sequence operand, a tuple's taken as the sequence of its parts
    fn seq_rep(&self, v: &CoreVal) -> LR<Rep> {
        match self.rep_of(v)? {
            r @ Rep::Seq(..) => Ok(r),
            Rep::Tuple(rs) if rs.windows(2).all(|w| w[0] == w[1]) && !rs.is_empty() => {
                let cap = self.u().seq_cap;
                if rs.len() > cap as usize {
                    return self.l.no("a tuple longer than every sequence held");
                }
                Ok(Rep::Seq(Box::new(rs[0].clone()), cap))
            }
            _ => self
                .l
                .no("a sequence operation on a value that is no represented sequence"),
        }
    }

    /// `Append(x, y)`: a sequence one longer, which stops with an encoding error past the
    /// longest a register holds
    fn append(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(e, cap) = rep else {
            return self.l.no("Append in another form");
        };
        let s = b.let_val("app", self.operand(x, rep)?)?;
        let n = s.get().field(0)?;
        self.guard_fail(b, n.clone().lt(u64v(u64::from(*cap)))?, None)?;
        let v = self.operand(y, e)?;
        for j in 0..u64::from(*cap) {
            b.if_then(n.clone().eq(u64v(j))?, |b| {
                b.assign(s.place().field(1)?.index(u64v(j))?, v.clone())
            })?;
        }
        b.assign(s.place().field(0)?, n.wrapping_add(u64v(1))?)?;
        Ok(s.get())
    }

    /// `x \o y`: both sequences' elements, which stop with an encoding error past the longest
    /// a register holds
    fn concat(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(e, cap) = rep else {
            return self.l.no("\\o in another form");
        };
        let p = b.let_val("cat_l", self.operand(x, rep)?)?;
        let q = b.let_val("cat_r", self.operand(y, rep)?)?;
        let (m, n) = (p.get().field(0)?, q.get().field(0)?);
        let total = m.clone().wrapping_add(n)?;
        self.guard_fail(b, total.clone().le(u64v(u64::from(*cap)))?, None)?;
        let mut parts = Vec::with_capacity(*cap as usize);
        for j in 0..u64::from(*cap) {
            // past the left sequence, the right one's element at `j - m`, every position past
            // its length already its zero
            let from_right = StagedVal::select(
                u64v(j).ge(m.clone())?,
                u64v(j).wrapping_sub(m.clone())?,
                u64v(0),
            )?;
            parts.push(StagedVal::select(
                u64v(j).lt(m.clone())?,
                p.get().field(1)?.index(u64v(j))?,
                q.get().field(1)?.index(from_right)?,
            )?);
        }
        Ok(StagedVal::tuple(vec![
            total,
            StagedVal::array(e.ty(self.u()), parts)?,
        ]))
    }
}

/// The position of the field a static string names among `fs`
fn field_index(fs: &[(String, Rep)], c: &CanonValue) -> Option<usize> {
    match c.node() {
        Node::Str(s) => fs.iter().position(|(n, _)| n == s.as_str()),
        _ => None,
    }
}
