//! Lowering the verified Core regions into LIR, once per function that walks them
//!
//! `successors` walks Next's slots once, front to back, calling the search's sink at every
//! event: a kept successor, a pruned one, and a stop. Every stop returns from the function
//! with the count so far, so a fault in any slot ends the expansion and no later slot runs.
//! The slots are lowered again for `build` and for `fault`, which the trace walks replay one
//! successor at a time, all three walking the same paths in the same order: each emission (a
//! kept or a pruned successor) has an ordinal in walk order, and a call with cursor `c` returns
//! at emission `c`, leaving `c + 1` in the cursor, or reports that none is left with cursor 0.
//! Checks before emission `c` passed on earlier calls, so the first failing check a call meets
//! is the first TLC meets. Invariants and the VIEW lower through the same block walk, a
//! failing check there answering the function's error code
//!
//! A stop is one of four events, kept apart by where it happens: a fault before the successor
//! is generated, a successor that leaves a variable unassigned, a fault on a generated
//! successor (its constraints or its VIEW), and a value the layout cannot hold. A conditional
//! value is one join local each arm that yields assigns; an arm that raises leaves the
//! function and never reaches it
//!
//! A construct outside the subset this lowering covers stops the walk with a decline, and a
//! broken invariant of the walk itself with a defect ([`Stop`]); a builder closure hands
//! either to its [`carry`]

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::build::abi::saturating_add_u32;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, StagedArg, StagedLocal, StagedVal, TypedLocal, TypedVal,
};
use warpspec_lir::ir::{ArenaFn, Int};
use warpspec_value::canon::{CanonValue, Node, Tree};

mod effect;
mod parts;

pub use effect::write_text;
pub use parts::Uses;

use parts::Part;

use super::rep::{Keys, Kind, Rep, Universes, ints};
use super::state::{Field, eq, expand_mask, scalar_rep};
use super::stop::{LR, Stop, bug, carry};
use super::symmetry;
use crate::pipeline::core_ir::{
    Action, Block, Bound, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End,
    FaultSite, FaultSiteId, FoldPlan, FoldSource, Generated, Judge, SetOp, SetSource, Stmt, TempId,
};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::DeclineReason;

/// The packed result of a build that made one successor with `outcome`
pub fn one(outcome: u32) -> u32 {
    (1 << warpspec_abi::COUNT_SHIFT) | outcome
}

/// What the whole program's lowering shares
pub struct Lowering<'m> {
    pub u: &'m Universes,
    pub fields: &'m [Field],
    pub var_reps: &'m [Rep],
    pub sites: &'m [FaultSite],
    /// The startup store the universes' values live in, whose name table the lowering only
    /// reads
    pub tree: &'m Tree,
    /// The cfg's VIEW, which keys each state the search keeps
    pub view: Option<ViewKey<'m>>,
    /// The cfg's SYMMETRY, whose least image of a state stands for it in every key
    pub symmetry: Option<&'m Group>,
    /// The temporaries read only as the set of a membership test
    pub tested: &'m HashSet<TempId>,
    /// The temporaries whose value some use needs in a register
    pub uses: &'m Uses,
    /// The words a state is packed in
    pub words: usize,
}

/// A bound's domain as its loop reads it
enum Walked {
    /// A set in its register form
    Set(Rep, StagedLocal),
    /// The integers from `lo` through `hi`
    Interval { lo: StagedLocal, hi: StagedLocal },
}

/// The accumulator of a quantifier and the value that lets its loops go on
#[derive(Clone, Copy)]
struct Undecided<'a> {
    acc: &'a StagedLocal,
    open: bool,
}

/// The VIEW's block and the packed key its value is stored in
pub struct ViewKey<'m> {
    pub body: &'m Block,
    /// Absent if no kept state yields a value
    pub shape: Option<ViewShape<'m>>,
}

/// Register and storage forms of a successful projection
pub struct ViewShape<'m> {
    /// Exhaustive canonical values for a projection containing arena handles
    pub alternatives: Option<&'m [CanonValue]>,
    pub field: Field,
    pub rep: Rep,
}

impl Lowering<'_> {
    /// The state the search keys `s` by: its least image where the cfg has a SYMMETRY
    pub(super) fn keyed(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: StagedLocal,
    ) -> BuildResult<StagedLocal> {
        match self.symmetry {
            Some(_) => symmetry::least(b, &s),
            None => Ok(s),
        }
    }

    /// The positions of record `fs`'s fields (in name order) in TLC's field order. Every
    /// field name has a rank in the startup name table, which the layout check proves, so a
    /// name without one is a defect; the table is never extended here
    pub fn record_order(&self, fs: &[(String, Rep)]) -> LR<Vec<usize>> {
        let tree = self.tree;
        let names = tree.names();
        let ranked = fs
            .iter()
            .map(|(n, _)| match names.get(n) {
                Some(name) => Ok((name, tree.bool(false))),
                None => bug(format!(
                    "the record field {n:?} has no rank in the name table"
                )),
            })
            .collect::<LR<Vec<_>>>()?;
        let probe = match tree.record(ranked) {
            Ok(p) => p,
            Err(e) => return bug(format!("a record of ranked fields does not build: {e:?}")),
        };
        let Node::Rec(xs) = probe.node() else {
            return bug("a record that builds as no record");
        };
        xs.iter()
            .map(
                |(n, _)| match fs.iter().position(|(m, _)| m == n.as_str()) {
                    Some(j) => Ok(j),
                    None => bug("a record field the probe does not hold"),
                },
            )
            .collect()
    }

    /// The strict order used by TLC to normalize a set, with composites compared
    /// by size, domain and then values in the domain's order, never by the packed bits
    pub(super) fn less(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        y: StagedVal,
    ) -> LR<StagedVal> {
        let u = self.u;
        match rep {
            Rep::Handle if self.view.is_some() => self.no("an ambiguous handle order under VIEW"),
            Rep::Handle => Ok(StagedVal::arena(
                warpspec_lir::ir::ArenaFn::SymLess,
                vec![x, y],
            )?),
            Rep::Int | Rep::Atom(_) => Ok(x.lt(y)?),
            Rep::Bool => Ok(x.logical_not()?.and(y)?),
            Rep::Set(_) => bitmask_less(x, y),
            Rep::Seq(e, cap) | Rep::Members(e, cap) => {
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let less = b.let_val("less", m.clone().lt(n.clone())?)?;
                // a length never passes the capacity, and the walk never reads past it
                let cap = u64v(u64::from(*cap));
                let end = StagedVal::select(m.clone().le(cap.clone())?, m.clone(), cap)?;
                carry(|held| {
                    b.if_then(m.clone().eq(n)?, |b| {
                        b.for_range_val("j", u64v(0), end, |b, j| {
                            let a = x.field(1)?.index(j.clone())?;
                            let c = y.field(1)?.index(j)?;
                            let differ = eq(b, e, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, e, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                Ok(less.get())
            }
            Rep::Variants(rows) => {
                let (a, c) = (x.clone().field(0)?, y.clone().field(0)?);
                let mut less = a.clone().lt(c.clone())?;
                for (i, row) in rows.iter().enumerate() {
                    let tag = StagedVal::u32(super::rep::index(i)?);
                    let same = a.clone().eq(tag.clone())?.and(c.clone().eq(tag)?)?;
                    let j = super::rep::index(i + 1)?;
                    let cmp = self.less(b, row, x.clone().field(j)?, y.clone().field(j)?)?;
                    less = StagedVal::select(same, cmp, less)?;
                }
                Ok(less)
            }
            Rep::Record(_) | Rep::Tuple(_) => {
                let order: Vec<_> = if let Rep::Record(fs) = rep {
                    self.record_order(fs)?
                        .into_iter()
                        .map(|j| (j, &fs[j].1))
                        .collect()
                } else if let Rep::Tuple(xs) = rep {
                    xs.iter().enumerate().collect()
                } else {
                    return bug("non-composite member");
                };
                let mut result = StagedVal::bool(false);
                for (j, r) in order.into_iter().rev() {
                    let j = super::rep::index(j)?;
                    let (a, c) = (x.clone().field(j)?, y.clone().field(j)?);
                    let same = eq(b, r, &a, &c, u)?;
                    result = StagedVal::select(same, result, self.less(b, r, a, c)?)?;
                }
                Ok(result)
            }
            Rep::Fun(k, r) => {
                // a domain is a set, compared as one before any value is
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let domains = bitmask_less(m.clone(), n.clone())?;
                let less = b.let_val("less", domains)?;
                let keys = u64v(u.keys(*k).len() as u64);
                carry(|held| {
                    b.if_then(m.eq(n)?, |b| {
                        // an absent key holds the zero in both, so only live values differ
                        b.for_range_val("key", u64v(0), keys, |b, i| {
                            let a = x.field(1)?.index(i.clone())?;
                            let c = y.field(1)?.index(i)?;
                            let differ = eq(b, r, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, r, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                Ok(less.get())
            }
        }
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
    /// `successors`: each event calls the sink, and every stop returns the count so far
    Search,
    /// `build`: a stop leaves its site in `t[0]` and answers an overflow
    Build,
    /// `fault`: a stop answers its fault code
    Fault,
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
}

/// The cursor of a slot walk: the emission it returns at and the one it is at
#[derive(Clone)]
pub struct Cursor {
    pub it: StagedLocal,
    pub want: StagedLocal,
    pub at: StagedLocal,
}

/// What a `successors` walk keeps across every slot: the successors generated so far, which
/// every stop returns
#[derive(Clone)]
pub struct SinkWalk {
    pub count: TypedLocal<u32>,
    /// The checks TLC makes on a pruned successor, none where the module leaves them out
    pub pruned: Option<PrunedChecks>,
}

/// The checks TLC makes on a successor a CONSTRAINT prunes, in the order it makes them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrunedChecks {
    /// Whether the edge of a successor that breaks no invariant answers to action properties
    pub properties: bool,
}

/// The function answering the first action property a pruned edge breaks
pub const PRUNED_PROPERTIES: &str = "pruned_properties";

impl PrunedChecks {
    /// The code of the first check the pruned edge from `s` to `t` breaks, 0 when none
    pub fn code(
        self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedLocal,
        t: &StagedLocal,
    ) -> BuildResult<StagedVal> {
        let code = b.let_val(
            "check",
            b.call("invariants_hold", vec![StagedArg::local_ref(t)])?,
        )?;
        if self.properties {
            b.if_then(code.get().eq(StagedVal::u32(0))?, |b| {
                let edge = b.call(
                    PRUNED_PROPERTIES,
                    vec![StagedArg::local_ref(s), StagedArg::local_ref(t)],
                )?;
                b.assign_local(&code, edge)
            })?;
        }
        Ok(code.get())
    }
}

/// A continuation of a value block: what the walk does with the value a block yields, where
/// it yields it
type Then<'k, 'm> = &'k dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>, &CoreVal) -> LR<()>;

/// What a bound temporary holds: its value in a register, its parts, or both
struct Held<'m> {
    rep: Rep,
    local: Option<StagedLocal>,
    part: Option<Part<'m>>,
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
    /// Whether the walk is past the point its successor was generated (its constraints and
    /// VIEW), where a TLC error stops at the generated site rather than Next's
    generated: bool,
    /// Whether the innermost ENABLED being searched found a step, past which TLC looks no further
    found: Option<TypedLocal<bool>>,
    temps: HashMap<TempId, Rc<Held<'m>>>,
    /// The function or sequence each unlisted domain is of, which its membership tests read
    /// instead of a list of its keys
    domains: HashMap<TempId, CoreVal>,
}

pub(super) fn u64v(v: u64) -> StagedVal {
    StagedVal::u64(v)
}

pub(super) fn u32v(v: u32) -> StagedVal {
    StagedVal::u32(v)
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
            found: None,
            temps: HashMap::new(),
            domains: HashMap::new(),
        }
    }

    /// A `successors` walk into the successor `t`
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
    pub fn stmts(&mut self, b: &mut BlockBuilder<'_, '_>, stmts: &[Stmt]) -> LR<()> {
        stmts.iter().try_for_each(|s| self.stmt(b, s))
    }

    fn stmt(&mut self, b: &mut BlockBuilder<'_, '_>, s: &Stmt) -> LR<()> {
        match s {
            Stmt::Let { dst, sort, def } => {
                if let Def::Expr(CoreExpr::Unary(CoreUnOp::Domain, f)) = def
                    && self.l.tested.contains(dst)
                    && self.tests_keys(f)?
                {
                    self.domains.insert(*dst, f.clone());
                    return Ok(());
                }
                let rep = Rep::of(sort, self.u())?;
                let (v, part) = match def {
                    Def::Expr(e) => {
                        let part = self.parted(e, &rep)?;
                        if let Some(part) = &part
                            && self.stays_parted(*dst, part, &rep)
                        {
                            return self.hold(*dst, None, rep, Some(part.clone()));
                        }
                        let v = match (e, &part) {
                            // decode only the selected part of a value no register holds
                            (
                                CoreExpr::Binary(CoreBinOp::Apply, base, _)
                                | CoreExpr::Unary(CoreUnOp::Head, base),
                                Some(part),
                            ) if !self.in_register(base) => self.register(b, part, &rep)?,
                            _ => match self.asked(e)? {
                                Some(v) => v,
                                None => self.loaded(b, e)?.expr(b, e, &rep)?,
                            },
                        };
                        (v, part)
                    }
                    Def::ReadRegister { key, site } => {
                        (self.read_register(b, key, site, &rep)?, None)
                    }
                };
                let local = b.let_val(&format!("v{}", dst.0), v)?;
                self.hold(*dst, Some(local), rep, part)
            }
            Stmt::Check { cond, site } => {
                let c = self.boolean(cond)?;
                self.guard_fail(b, c, Some(*site))
            }
            Stmt::Effect { effect, site } => self.effect(b, effect, site),
            Stmt::Enabled { dst, search } => {
                let found = b.let_typed(&format!("v{}", dst.0), TypedVal::lit(false))?;
                let mut cx = self.clone();
                cx.found = Some(found.clone());
                carry(|k| b.block(|b| k.hold(cx.action(b, search))))?;
                let local = b.let_val("enabled", found.get().into_val())?;
                self.bind(*dst, local, Rep::Bool)
            }
            Stmt::If {
                cond,
                join,
                sort,
                then,
                els,
            } => {
                let rep = Rep::of(sort, self.u())?;
                let c = self.boolean(cond)?;
                // LIR declares a local with a value; every path past the `If` went through an
                // arm that assigned it, as one that raises leaves the function
                let local = b.let_val(&format!("v{}", join.0), rep.zero(self.u())?)?;
                let assign = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>, v: &CoreVal| {
                    let x = cx.kept(b, v, &rep)?;
                    Ok(b.assign_local(&local, x)?)
                };
                let (mut x, mut y) = (self.clone(), self.clone());
                carry(|k| {
                    b.if_else(
                        c,
                        |b| k.hold(x.block_then(b, then, &assign)),
                        |b| k.hold(y.block_then(b, els, &assign)),
                    )
                })?;
                self.bind(*join, local, rep)
            }
            Stmt::Fold { acc, plan, body } => {
                let (rep, seed) = match plan {
                    FoldPlan::Quantifier { forall, .. } => (Rep::Bool, StagedVal::bool(*forall)),
                    FoldPlan::Value { sort, seed, .. } => {
                        let rep = Rep::of(sort, self.u())?;
                        let init = self.kept(b, seed, &rep)?;
                        (rep, init)
                    }
                };
                let local = b.let_val(&format!("v{}", acc.0), seed)?;
                self.bind(*acc, local.clone(), rep.clone())?;
                match plan {
                    FoldPlan::Quantifier { forall, plan } => {
                        let until = Undecided {
                            acc: &local,
                            open: *forall,
                        };
                        self.plan(b, &plan.bounds, Some(until), &|cx, b| {
                            let open = local.get().eq(StagedVal::bool(*forall))?;
                            carry(|k| {
                                b.if_then(open, |b| k.hold(cx.fold_step(b, body, &local, &rep)))
                            })
                        })
                    }
                    FoldPlan::Value { source, .. } => match source {
                        FoldSource::Members(plan) => self.plan(b, &plan.bounds, None, &|cx, b| {
                            cx.fold_step(b, body, &local, &rep)
                        }),
                        FoldSource::Copies { count, invalid } => {
                            let n = self.int(count)?;
                            self.guard_fail(b, n.clone().gt(StagedVal::i64(0))?, Some(*invalid))?;
                            carry(|k| {
                                b.for_range_val("copy", u64v(0), n.cast(Int::U64)?, |b, _| {
                                    k.hold(self.fold_step(b, body, &local, &rep))
                                })
                            })
                        }
                    },
                }
            }
        }
    }

    /// Only a yielding edge can overwrite the accumulator for the next iteration
    fn fold_step(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        body: &Block,
        local: &StagedLocal,
        rep: &Rep,
    ) -> LR<()> {
        self.clone().block_then(b, body, &|cx, b, v| {
            let x = cx.kept(b, v, rep)?;
            Ok(b.assign_local(local, x)?)
        })
    }

    /// Records the local holding temporary `dst`, which no statement bound before
    fn bind(&mut self, dst: TempId, local: StagedLocal, rep: Rep) -> LR<()> {
        self.hold(dst, Some(local), rep, None)
    }

    /// Records what temporary `dst` holds, which no statement bound before
    fn hold(
        &mut self,
        dst: TempId,
        local: Option<StagedLocal>,
        rep: Rep,
        part: Option<Part<'m>>,
    ) -> LR<()> {
        match self.temps.insert(dst, Rc::new(Held { rep, local, part })) {
            None => Ok(()),
            Some(_) => bug(format!("temporary {} bound twice", dst.0)),
        }
    }

    /// Whether `v` is a constant or a temporary a register holds
    fn in_register(&self, v: &CoreVal) -> bool {
        match v {
            CoreVal::Static(_) => true,
            CoreVal::Dynamic(t, _) => self.temps.get(t).is_some_and(|x| x.local.is_some()),
        }
    }

    /// Lowers `block`, handing the value it yields to `then` where it yields it
    fn block_then(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        block: &Block,
        then: Then<'_, 'm>,
    ) -> LR<()> {
        self.stmts(b, &block.stmts)?;
        match &block.end {
            End::Yield(v) => then(self, b, v),
            End::Raise(site) => self.fail(b, Some(*site)),
            End::If {
                cond,
                then: yes,
                els: no,
            } => {
                let c = self.boolean(cond)?;
                let (mut x, mut y) = (self.clone(), self.clone());
                carry(|k| {
                    b.if_else(
                        c,
                        |b| k.hold(x.block_then(b, yes, then)),
                        |b| k.hold(y.block_then(b, no, then)),
                    )
                })
            }
        }
    }

    /// Runs `body` once per context of `bounds`, the first bound varying fastest, each domain
    /// read before any loop runs. A quantifier's `until` ends an interval's loop, which no
    /// universe bounds, as soon as it is decided
    fn plan(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        bounds: &[Bound],
        until: Option<Undecided<'_>>,
        body: &dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>) -> LR<()>,
    ) -> LR<()> {
        let mut doms = Vec::with_capacity(bounds.len());
        for bound in bounds {
            let walked = match &bound.domain {
                Domain::Set(set) => {
                    let rep = self.rep_of(set)?;
                    let domain = self.operand(set, &rep)?;
                    Walked::Set(rep, b.let_val("dom", domain)?)
                }
                Domain::Interval { lo, hi } => {
                    let lo = b.let_val("lo", self.int(lo)?)?;
                    let hi = b.let_val("hi", self.int(hi)?)?;
                    Walked::Interval { lo, hi }
                }
            };
            doms.push((bound.elem, walked));
        }
        self.nest(b, &doms, until, body)
    }

    /// The loops over `doms`, the last outermost
    fn nest(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        doms: &[(TempId, Walked)],
        until: Option<Undecided<'_>>,
        body: &dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>) -> LR<()>,
    ) -> LR<()> {
        let Some(((elem, walked), inner)) = doms.split_last() else {
            return body(self, b);
        };
        let (set, mask) = match walked {
            Walked::Set(rep, value) => (rep, value),
            Walked::Interval { lo, hi } => {
                let mut x = self.clone();
                return carry(|held| {
                    // the cursor stops on `hi` itself, as one past it may be no integer
                    let more = b.let_val("more", lo.get().le(hi.get())?)?;
                    let next = b.let_val("next", lo.get())?;
                    let go = match until {
                        Some(Undecided { acc, open }) => {
                            more.get().and(acc.get().eq(StagedVal::bool(open))?)?
                        }
                        None => more.get(),
                    };
                    b.while_loop(go, |b| {
                        let i = b.let_val(&format!("v{}", elem.0), next.get())?;
                        b.assign_local(&more, i.get().lt(hi.get())?)?;
                        b.assign_local(&next, i.get().wrapping_add(StagedVal::i64(1))?)?;
                        held.hold(x.bind(*elem, i, Rep::Int))?;
                        held.hold(x.nest(b, inner, until, body))
                    })
                });
            }
        };
        if let Rep::Members(member, _) = set {
            let mut x = self.clone();
            return carry(|held| {
                b.for_range_val("i", u64v(0), mask.get().field(0)?, |b, i| {
                    let v = mask.get().field(1)?.index(i)?;
                    let local = b.let_val(&format!("v{}", elem.0), v)?;
                    held.hold(x.bind(*elem, local, (**member).clone()))?;
                    held.hold(x.nest(b, inner, until, body))
                })
            });
        }
        let Rep::Set(k) = set else {
            return bug("loop without a set domain");
        };
        let n = self.u().values(*k).len() as u64;
        let rep = scalar_rep(*k);
        let mut x = self.clone();
        carry(|held| {
            b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(n), |b, i| {
                let i = i.into_val();
                let on = mask
                    .get()
                    .shift_right(i.clone())?
                    .bit_and(u64v(1))?
                    .ne(u64v(0))?;
                b.if_then(on, |b| {
                    let v = x.member(*k, &i)?;
                    let local = b.let_val(&format!("v{}", elem.0), v)?;
                    held.hold(x.bind(*elem, local, rep))?;
                    held.hold(x.nest(b, inner, until, body))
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
                let ints = ints(self.u().values(Kind::Int));
                let mut acc = StagedVal::i64(*ints.last().unwrap_or(&0));
                for (j, v) in ints.iter().enumerate().rev().skip(1) {
                    acc =
                        StagedVal::select(i.clone().eq(u64v(j as u64))?, StagedVal::i64(*v), acc)?;
                }
                Ok(acc)
            }
        }
    }

    // actions

    pub(super) fn slot(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        prefix: &[super::Prefix<'_>],
        body: &Action,
    ) -> LR<()> {
        match prefix.split_first() {
            None => self.action(b, body),
            Some((super::Prefix::Statements(stmts), rest)) => {
                self.stmts(b, stmts)?;
                self.slot(b, rest, body)
            }
            Some((super::Prefix::Guard(cond), rest)) => {
                let c = self.boolean(cond)?;
                carry(|k| b.if_then(c, |b| k.hold(self.slot(b, rest, body))))
            }
        }
    }

    /// Lowers the action region `a`
    pub fn action(&mut self, b: &mut BlockBuilder<'_, '_>, a: &Action) -> LR<()> {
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
            Action::ForEach { plan, body } => self.plan(b, &plan.bounds, None, &|cx, b| {
                let mut inner = cx.clone();
                cx.searching(b, &mut |b| inner.action(b, body))
            }),
            Action::Found => {
                let Some(found) = &self.found else {
                    return bug("a witness outside an ENABLED");
                };
                Ok(b.assign_typed(found, TypedVal::lit(true))?)
            }
            Action::Generate(Generated::Incomplete { .. }) => self.incomplete(b),
            Action::Generate(Generated::Complete { state, judge }) => {
                self.complete(b, state)?;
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
        let Some(found) = &self.found else {
            return body(b);
        };
        let open = found.get().into_val().logical_not()?;
        carry(|k| b.if_then(open, |b| k.hold(body(b))))
    }

    /// Stores the complete successor `state` in `t`, each value checked to fit its layout, and
    /// counts it as generated
    fn complete(&mut self, b: &mut BlockBuilder<'_, '_>, state: &[CoreVal]) -> LR<()> {
        if state.len() != self.l.fields.len() {
            return bug("a successor of another number of variables than the layout's");
        }
        self.assemble(b, state)?;
        self.count_generated(b)?;
        self.generated = true;
        Ok(())
    }

    /// The constraints on a generated successor
    fn judge(&mut self, b: &mut BlockBuilder<'_, '_>, j: &Judge) -> LR<()> {
        match j {
            Judge::Keep => self.emission(b, warpspec_abi::BUILT),
            Judge::Prune => self.emission(b, warpspec_abi::CONSTRAINED),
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

    /// Counts the successor as generated, where the search counts one
    fn count_generated(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        if self.role != Role::Search {
            return Ok(());
        }
        let Some(sink) = &self.sink else {
            return bug("a search walk without a sink");
        };
        let total = saturating_add_u32(b, sink.count.get(), TypedVal::lit(1u32))?;
        b.assign_typed(&sink.count, total)?;
        Ok(b.sink_generated()?)
    }

    /// Leaves the search with the successors counted so far
    fn leave_search(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let Some(sink) = &self.sink else {
            return bug("a search walk without a sink");
        };
        Ok(b.ret(sink.count.get().into_val())?)
    }

    /// An emission: the build returns here when the cursor names it, and the search hands
    /// the successor to its sink
    fn emission(&self, b: &mut BlockBuilder<'_, '_>, outcome: u32) -> LR<()> {
        // TLC fingerprints a successor the constraints keep, evaluating its VIEW there
        let keyed = outcome == warpspec_abi::BUILT;
        match self.role {
            Role::Search => {
                let (Some(sink), Some(t)) = (&self.sink, &self.t) else {
                    return bug("a search walk without a successor");
                };
                if keyed {
                    self.view_checks(b)?;
                    return Ok(b.sink_emit(t.get())?);
                }
                let Some(checks) = sink.pruned else {
                    return Ok(());
                };
                // TLC checks the invariants on a successor the constraints prune, and stops
                // at the first it breaks
                let code = checks.code(b, &self.s, t)?;
                carry(|k| {
                    b.if_then(code.clone().ne(StagedVal::u32(0))?, |b| {
                        b.sink_pruned(code)?;
                        k.hold(self.leave_search(b))
                    })
                })
            }
            Role::Build | Role::Fault => {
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
                        if role == Role::Build {
                            b.assign(
                                it.place().index(u64v(0))?,
                                c.at.get().wrapping_add(u64v(1))?,
                            )?;
                            b.ret(StagedVal::u32(one(outcome)))
                        } else {
                            b.ret(StagedVal::u32(0))
                        }
                    })
                })?;
                Ok(b.assign_local(&c.at, c.at.get().wrapping_add(u64v(1))?)?)
            }
            Role::InitialView | Role::Check(_) | Role::Atom(_) | Role::Fingerprint => {
                bug("a successor outside a slot walk")
            }
        }
    }

    /// A successor that leaves a variable unassigned, which TLC counts as generated and then
    /// stops on with its error
    fn incomplete(&mut self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        match self.role {
            Role::Search => {
                self.count_generated(b)?;
                b.sink_overflow()?;
                self.leave_search(b)
            }
            Role::Build => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                b.assign(
                    t.place().index(u64v(0))?,
                    u64v(warpspec_abi::INCOMPLETE_SITE),
                )?;
                b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                Ok(b.ret(StagedVal::u32(one(warpspec_abi::OVERFLOW)))?)
            }
            // the host reads an incomplete successor from its site, as an encoding check
            // whose error is TLC's
            Role::Fault => Ok(b.ret(StagedVal::u32(warpspec_abi::FAULT_OVERFLOW))?),
            Role::InitialView | Role::Check(_) | Role::Atom(_) | Role::Fingerprint => {
                bug("a successor outside a slot walk")
            }
        }
    }

    /// The VIEW's checks on the successor, and that its value fits the key
    fn view_checks(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        let (Some(_), Some(t)) = (&self.l.view, &self.t) else {
            return Ok(());
        };
        let mut cx = self.clone();
        cx.generated = true;
        cx.temps.clear();
        carry(|k| {
            b.block(|b| {
                cx.s = self.l.keyed(b, t.clone())?;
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
            let x = cx.operand(v, &view.rep)?;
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
            let x = b.let_val("view_value", cx.operand(v, &view.rep)?)?;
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
            let x = b.let_val("view_value", cx.operand(v, &view.rep)?)?;
            let mut ok = view.field.fits(b, &x.get(), &view.rep, cx.u())?;
            if let Some(values) = view.alternatives {
                ok = ok.and(view.match_value(b, &x.get(), cx.u(), values, None)?)?;
            }
            cx.guard_fail(b, ok, None)
        };
        self.block_then(b, view.body, &fits)
    }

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
        Self::new(l, Role::Check(code), s, t, None).block_then(b, body, &holds)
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
    fn guard_fail(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        ok: StagedVal,
        site: Option<FaultSiteId>,
    ) -> LR<()> {
        carry(|k| b.guard(ok, |b| k.hold(self.fail(b, site))))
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
        self.fail_kind(b, kind)
    }

    /// Stops the walk with `kind`
    fn fail_kind(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind) -> LR<()> {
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
            // a successor generated before the stop was counted where it was generated
            Role::Search => {
                b.sink_overflow()?;
                self.leave_search(b)
            }
            Role::Build => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                b.assign(t.place().index(u64v(0))?, u64v(at))?;
                b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                Ok(b.ret(StagedVal::u32(one(warpspec_abi::OVERFLOW)))?)
            }
            Role::Fault | Role::InitialView => Ok(b.ret(StagedVal::u32(kind.to_code()))?),
            Role::Fingerprint => Ok(b.ret(StagedVal::u64(0))?),
            Role::Atom(code) => Ok(b.ret(StagedVal::u32(code))?),
            Role::Check(code) => {
                let flag = if kind.is_encoding_limit() {
                    warpspec_abi::INV_OVERFLOW
                } else {
                    warpspec_abi::INV_EVAL_ERROR
                };
                Ok(b.ret(StagedVal::u32(code | flag))?)
            }
        }
    }

    /// Consume the success bit before using the result of an arena operation
    fn arena(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: ArenaFn,
        args: Vec<StagedVal>,
    ) -> LR<StagedVal> {
        if self.role == Role::InitialView {
            return self
                .l
                .no("a VIEW computation that needs the runner's arena");
        }
        let result = b.let_val("arena", StagedVal::arena(op, args)?)?;
        self.guard_fail(b, result.get().field(1)?, None)?;
        Ok(result.get().field(0)?)
    }

    // operands and expressions

    /// The register form of an operand
    fn rep_of(&self, v: &CoreVal) -> LR<Rep> {
        match v {
            CoreVal::Dynamic(t, _) => match self.temps.get(t) {
                Some(x) => Ok(x.rep.clone()),
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => Ok(Rep::of(&sorts::of_value(c), self.u())?),
        }
    }

    /// `v` in the register form `rep`; a tuple of one element form is the sequence it is
    fn operand(&self, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        match v {
            CoreVal::Dynamic(t, _) => {
                let Some(held) = self.temps.get(t) else {
                    return bug("a temporary read before it is bound");
                };
                let Some(l) = &held.local else {
                    return bug("a value held by its parts read as a register");
                };
                self.reform(l.get(), &held.rep, rep)
            }
            CoreVal::Static(c) => match rep.konst(c, self.u())? {
                Some(x) => Ok(x),
                None => self.l.no(format!("the constant {c} in its use's form")),
            },
        }
    }

    /// The register `x` of form `held` in the form `rep`, where every value has one there
    fn reform(&self, x: StagedVal, held: &Rep, rep: &Rep) -> LR<StagedVal> {
        let field = |i: usize| x.clone().field(super::rep::index(i)?);
        match (held, rep) {
            _ if held == rep => Ok(x),
            (Rep::Record(_), Rep::Variants(rows)) => self.variant(held, rows, x),
            (Rep::Tuple(rs), Rep::Tuple(to)) if rs.len() == to.len() => {
                let parts = rs.iter().zip(to).enumerate();
                let parts = parts.map(|(i, (r, to))| self.reform(field(i)?, r, to));
                Ok(StagedVal::tuple(parts.collect::<LR<_>>()?))
            }
            (Rep::Record(rs), Rep::Record(to)) if same_names(rs, to) => {
                let parts = rs.iter().zip(to).enumerate();
                let parts = parts.map(|(i, ((_, r), (_, to)))| self.reform(field(i)?, r, to));
                Ok(StagedVal::tuple(parts.collect::<LR<_>>()?))
            }
            (Rep::Tuple(rs), Rep::Seq(e, cap))
                if rs.len() <= *cap as usize && rs.iter().all(|r| r == &**e) =>
            {
                let parts = (0..rs.len()).map(field).collect::<BuildResult<_>>()?;
                Ok(Rep::seq(e, *cap, parts, self.u())?)
            }
            // a tuple or record is the function on its positions or names, which a function
            // whose domain changes may be
            (Rep::Tuple(rs), Rep::Fun(k @ Keys::Scalar(Kind::Int), e))
                if rs.iter().all(|r| r == &**e) =>
            {
                let keys = (1i32..).take(rs.len()).map(|i| Some(self.l.tree.int(i)));
                self.graph(&x, keys, *k, e)
            }
            (Rep::Record(fs), Rep::Fun(k @ Keys::Scalar(Kind::Str), e))
                if fs.iter().all(|(_, r)| r == &**e) =>
            {
                let names = self.l.tree.names();
                let keys = fs.iter().map(|(n, _)| self.l.tree.str(names.get(n)?).ok());
                self.graph(&x, keys, *k, e)
            }
            (Rep::Seq(r, cap), Rep::Fun(k @ Keys::Scalar(Kind::Int), e)) if r == e => {
                self.positions(&x, *cap, *k, e)
            }
            _ => self.l.no("an operand whose form differs from its use"),
        }
    }

    /// `v` as the value of a place of the form `rep`, which every value the analysis gives it
    /// has. A function computed on a set of integers has no sequence form of its own, so one
    /// kept where only sequences go is checked to be on `1..n` and stored as the sequence
    fn kept(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        if let CoreVal::Static(_) = v {
            return self.operand(v, rep);
        }
        let held = self.rep_of(v)?;
        if !checked_form(&held, rep) {
            return self.operand(v, rep);
        }
        let x = self.operand(v, &held)?;
        self.checked(b, x, &held, rep)
    }

    /// The register `x` of form `held` in the form `rep`, stopping where it has none there
    fn checked(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        held: &Rep,
        rep: &Rep,
    ) -> LR<StagedVal> {
        if !checked_form(held, rep) {
            return self.reform(x, held, rep);
        }
        let forms: Vec<(&Rep, &Rep)> = match (held, rep) {
            (Rep::Fun(k, _), Rep::Seq(e, cap)) => return self.sequence(b, x, *k, e, *cap),
            (Rep::Tuple(rs), Rep::Tuple(to)) => rs.iter().zip(to).collect(),
            (Rep::Record(rs), Rep::Record(to)) => {
                rs.iter().zip(to).map(|((_, r), (_, to))| (r, to)).collect()
            }
            _ => return bug("a checked change of form between other forms"),
        };
        let mut parts = Vec::with_capacity(forms.len());
        for (i, (r, to)) in forms.into_iter().enumerate() {
            let part = x.clone().field(super::rep::index(i)?)?;
            parts.push(self.checked(b, part, r, to)?);
        }
        Ok(StagedVal::tuple(parts))
    }

    /// The function `x` on integers as a sequence of up to `cap` values, stopping where its
    /// keys are not `1..n`
    fn sequence(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        k: Keys,
        e: &Rep,
        cap: u32,
    ) -> LR<StagedVal> {
        let u = self.u();
        let f = b.share("graph", x)?;
        let present = f.clone().field(0)?;
        let mut run = StagedVal::bool(true);
        let mut len = u64v(0);
        let mut elems = Vec::with_capacity(cap as usize);
        for i in (1i32..).take(cap as usize) {
            // no function the model holds is on this position, nor on any after it
            let Some(j) = u.key_index(k, &self.l.tree.int(i)) else {
                break;
            };
            let bit = present
                .clone()
                .shift_right(u64v(j as u64))?
                .bit_and(u64v(1))?;
            run = b.share("run", run.and(bit.ne(u64v(0))?)?)?;
            len = StagedVal::select(run.clone(), u64v(elems.len() as u64 + 1), len)?;
            elems.push(f.clone().field(1)?.index(u64v(j as u64))?);
        }
        let len = b.share("positions", len)?;
        let keys = TypedVal::<u64>::from_val(present)?
            .count_ones()
            .cast::<u64>()
            .into_val();
        self.guard_fail(b, len.clone().eq(keys)?, None)?;
        while elems.len() < cap as usize {
            elems.push(e.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            len,
            StagedVal::array(e.ty(u), elems)?,
        ]))
    }

    /// The register `x` of a sequence of up to `cap` values as the function on its positions
    fn positions(&self, x: &StagedVal, cap: u32, k: Keys, e: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let mut mask = u64v(0);
        let mut vals = vec![None; u.keys(k).len()];
        for (at, i) in (0u64..).zip((1i32..).take(cap as usize)) {
            let Some(j) = u.key_index(k, &self.l.tree.int(i)) else {
                return self
                    .l
                    .no("a function on a key no function the model holds has");
            };
            let there = u64v(at).lt(x.clone().field(0)?)?;
            mask = mask.bit_or(StagedVal::select(there, u64v(1 << j), u64v(0))?)?;
            // a slot past the length holds the zero an absent key does
            vals[j] = Some(x.clone().field(1)?.index(u64v(at))?);
        }
        let vals = vals
            .into_iter()
            .map(|v| v.map_or_else(|| e.zero(u), Ok))
            .collect::<BuildResult<Vec<_>>>()?;
        Ok(StagedVal::tuple(vec![
            mask,
            StagedVal::array(e.ty(u), vals)?,
        ]))
    }

    /// The register `x` of the record form `r` as the alternative it is of `rows`
    fn variant(&self, r: &Rep, rows: &[Rep], x: StagedVal) -> LR<StagedVal> {
        let Some(i) = rows.iter().position(|row| row == r) else {
            return self.l.no("unknown record shape");
        };
        Ok(Rep::variant(rows, i, x, self.u())?)
    }

    /// The set `v` in the set form `rep`, whose members may be records of more shapes than
    /// the ones `v` holds
    fn members(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        let (Rep::Members(e, _), CoreVal::Dynamic(..)) = (rep, v) else {
            return self.operand(v, rep);
        };
        let held = self.rep_of(v)?;
        let (Rep::Variants(rows), Rep::Members(r, _)) = (&**e, &held) else {
            return self.operand(v, rep);
        };
        if !matches!(**r, Rep::Record(_)) {
            return self.operand(v, rep);
        }
        let set = b.let_val("one_shape", self.operand(v, &held)?)?;
        let out = b.let_val("widened", rep.zero(self.u())?)?;
        carry(|k| {
            b.for_range_val("i", u64v(0), set.get().field(0)?, |b, i| {
                let item = set.get().field(1)?.index(i)?;
                k.hold((|| self.insert(b, &out, rep, self.variant(r, rows, item)?))())
            })
        })?;
        Ok(out.get())
    }

    /// The function form over `k` of the register `x`, whose fields are the values at `keys`
    fn graph(
        &self,
        x: &StagedVal,
        keys: impl Iterator<Item = Option<CanonValue>>,
        k: Keys,
        range: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let mut mask = 0u64;
        let mut vals = vec![None; u.keys(k).len()];
        for (i, key) in keys.enumerate() {
            let Some(j) = key.and_then(|key| u.key_index(k, &key)) else {
                return self
                    .l
                    .no("a function on a key no function the model holds has");
            };
            mask |= 1 << j;
            vals[j] = Some(x.clone().field(super::rep::index(i)?)?);
        }
        let vals = vals
            .into_iter()
            .map(|v| v.map_or_else(|| range.zero(u), Ok))
            .collect::<BuildResult<Vec<_>>>()?;
        Ok(StagedVal::tuple(vec![
            u64v(mask),
            StagedVal::array(range.ty(u), vals)?,
        ]))
    }

    /// The common register form of two operands, from whichever is computed at run time. Of
    /// two computed at run time, a record and the alternatives it is one of meet as the
    /// alternatives, whichever side holds them
    fn pair_rep(&self, a: &CoreVal, b: &CoreVal) -> LR<Rep> {
        match (a, b) {
            (CoreVal::Dynamic(..), CoreVal::Dynamic(..)) => {
                match (self.rep_of(a)?, self.rep_of(b)?) {
                    (Rep::Record(_), rb @ Rep::Variants(_)) => Ok(rb),
                    // a function computed on integers may be no sequence, and every sequence
                    // is the function on its positions
                    (Rep::Seq(..) | Rep::Tuple(_), rb @ Rep::Fun(Keys::Scalar(Kind::Int), _)) => {
                        Ok(rb)
                    }
                    (ra, _) => Ok(ra),
                }
            }
            (CoreVal::Dynamic(..), _) => self.rep_of(a),
            (_, CoreVal::Dynamic(..)) => self.rep_of(b),
            _ => self.rep_of(a),
        }
    }

    fn int(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Int)
    }

    pub(super) fn boolean(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Bool)
    }

    /// Whether `x` is one of the keys `keys`, and its position there (0 when not). Only a
    /// search that compared `x` with them answers absence: a value TLC cannot compare with
    /// them is declined
    fn key_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        keys: Keys,
    ) -> LR<(StagedVal, StagedVal)> {
        if !self.u().comparable_key(keys, &sorts::of(x)) {
            return self.l.no("a key of another shape than its function's keys");
        }
        if let CoreVal::Static(c) = x {
            return Ok(match self.u().key_index(keys, c) {
                Some(i) => (StagedVal::bool(true), u64v(i as u64)),
                None => (StagedVal::bool(false), u64v(0)),
            });
        }
        if let Keys::Scalar(k) = keys {
            return self.scalar_position(b, x, k);
        }
        let rep = self.rep_of(x)?;
        if rep == Rep::Handle {
            return self.l.no("a key held behind a handle");
        }
        let v = b.let_val("key", self.operand(x, &rep)?)?;
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        for (j, key) in self.u().keys(keys).iter().enumerate() {
            // a key with no value in the form of `x` is one `x` never holds
            let Some(key) = rep.konst(key, self.u())? else {
                continue;
            };
            let hit = eq(b, &rep, &v.get(), &key, self.u())?;
            b.if_then(hit, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.assign_local(&at, u64v(j as u64))
            })?;
        }
        Ok((found.get(), at.get()))
    }

    /// Whether the scalar `x` of kind `k`, which no set of integers is asked of, is in its
    /// kind's universe, and its position there (0 when not). Only a search that compared `x`
    /// with the universe answers absence: a scalar of another kind, which TLC cannot compare,
    /// is declined
    fn position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        k: Kind,
    ) -> LR<(StagedVal, StagedVal)> {
        if let CoreVal::Static(c) = x {
            if Kind::of_value(c) != Some(k) {
                return self
                    .l
                    .no(format!("the constant {c} as a key of another kind"));
            }
            return Ok(match self.u().index(c) {
                Some(i) => (StagedVal::bool(true), u64v(i as u64)),
                None => (StagedVal::bool(false), u64v(0)),
            });
        }
        self.scalar_position(b, x, k)
    }

    /// Whether the computed scalar `x` of kind `k` is in its kind's universe, for an integer
    /// one of the keys functions have, and its position there
    fn scalar_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        k: Kind,
    ) -> LR<(StagedVal, StagedVal)> {
        let rep = self.rep_of(x)?;
        let v = self.operand(x, &rep)?;
        match (k, &rep) {
            (Kind::Bool, Rep::Bool) => Ok((StagedVal::bool(true), v.cast(Int::U64)?)),
            (Kind::Str | Kind::Model, Rep::Atom(j)) if *j == k => {
                Ok((StagedVal::bool(true), v.cast(Int::U64)?))
            }
            (Kind::Int, Rep::Int) => {
                let ints = ints(self.u().keys(Keys::Scalar(Kind::Int)));
                let contiguous = ints.windows(2).all(|w| w[1] == w[0] + 1);
                match (ints.first(), ints.last()) {
                    (Some(&lo), Some(&hi)) if contiguous => {
                        let found = v
                            .clone()
                            .ge(StagedVal::i64(lo))?
                            .and(v.clone().le(StagedVal::i64(hi))?)?;
                        let idx = v.wrapping_sub(StagedVal::i64(lo))?.cast(Int::U64)?;
                        let found = b.share("found", found)?;
                        Ok((found.clone(), StagedVal::select(found, idx, u64v(0))?))
                    }
                    _ => {
                        let mut found = StagedVal::bool(false);
                        let mut idx = u64v(0);
                        for (j, n) in ints.iter().enumerate() {
                            let hit = b.share("hit", v.clone().eq(StagedVal::i64(*n))?)?;
                            found = found.or(hit.clone())?;
                            idx = StagedVal::select(hit, u64v(j as u64), idx)?;
                        }
                        Ok((found, idx))
                    }
                }
            }
            _ => self.l.no("a key whose form is not its domain's kind"),
        }
    }

    /// Whether the register of `f` tells a key of it at once, by its mask of scalar keys or its
    /// length, without a list of the keys
    fn tests_keys(&self, f: &CoreVal) -> LR<bool> {
        Ok(match self.rep_of(f)? {
            Rep::Fun(Keys::Scalar(_), _) | Rep::Seq(..) => true,
            Rep::Fun(Keys::Compound(_), _)
            | Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_) => false,
        })
    }

    /// Whether `x` is a key of `f`, which [`Self::tests_keys`] allowed
    fn has_key(&self, b: &mut BlockBuilder<'_, '_>, f: &CoreVal, x: &CoreVal) -> LR<StagedVal> {
        let rep = self.rep_of(f)?;
        let held = self.operand(f, &rep)?;
        if let Rep::Seq(..) = rep {
            let i = self.int(x)?;
            let len = held.field(0)?.cast(Int::I64)?;
            return Ok(i.clone().ge(StagedVal::i64(1))?.and(i.le(len)?)?);
        }
        let Rep::Fun(keys, _) = rep else {
            return bug("the keys of a value that is no represented function");
        };
        let held = held.field(0)?;
        let (found, at) = self.key_position(b, x, keys)?;
        Ok(found.and(held.shift_right(at)?.bit_and(u64v(1))?.ne(u64v(0))?)?)
    }

    /// The value of `e` in the register form `rep`
    fn expr(&self, b: &mut BlockBuilder<'_, '_>, e: &CoreExpr, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        match e {
            CoreExpr::Val(v) => self.kept(b, v, rep),
            CoreExpr::ReadVar(x) | CoreExpr::ReadPrime(x) => {
                let state = match (e, &self.t) {
                    (CoreExpr::ReadPrime(_), Some(t)) => t.get(),
                    // the verifier allows a primed read only over an edge, whose end is `t`
                    (CoreExpr::ReadPrime(_), None) => {
                        return bug("a primed read outside an edge");
                    }
                    _ => self.s.get(),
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
                Ok(f.read(b, &state, r, u)?)
            }
            CoreExpr::Unary(op, v) => match op {
                CoreUnOp::Not => Ok(self.boolean(v)?.logical_not()?),
                CoreUnOp::Neg => Ok(self.int(v)?.wrapping_neg()?),
                CoreUnOp::Card => {
                    let r = self.rep_of(v)?;
                    if matches!(r, Rep::Members(..)) {
                        return Ok(self.operand(v, &r)?.field(0)?.cast(Int::I64)?);
                    }
                    let Rep::Set(_) = r else {
                        return self
                            .l
                            .no("Cardinality of a value that is no represented set");
                    };
                    let m = TypedVal::<u64>::from_val(self.operand(v, &r)?)?;
                    Ok(m.count_ones().cast::<i64>().into_val())
                }
                CoreUnOp::Domain => match self.rep_of(v)? {
                    r @ Rep::Variants(_) => {
                        let x = self.operand(v, &r)?;
                        let Rep::Variants(rows) = &r else {
                            unreachable!()
                        };
                        let mut result = rep.zero(u)?;
                        for (tag, row) in rows.iter().enumerate() {
                            let Rep::Record(fields) = row else {
                                return bug("non-record variant");
                            };
                            let mut keys = Vec::new();
                            for (name, _) in fields {
                                let Some(n) = self.l.tree.names().get(name) else {
                                    return bug("unranked variant key");
                                };
                                let Ok(k) = self.l.tree.str(n) else {
                                    return bug("invalid variant key");
                                };
                                keys.push(k);
                            }
                            let Ok(dom) = self.l.tree.set(keys) else {
                                return bug("invalid variant domain");
                            };
                            let Some(domain) = rep.konst(&dom, u)? else {
                                return self.l.no("unrepresented variant domain");
                            };
                            result = StagedVal::select(
                                x.clone()
                                    .field(0)?
                                    .eq(StagedVal::u32(super::rep::index(tag)?))?,
                                domain,
                                result,
                            )?;
                        }
                        Ok(result)
                    }
                    r @ Rep::Fun(k, _) => {
                        let mask = self.operand(v, &r)?.field(0)?;
                        match (rep, k) {
                            (Rep::Members(..), _) => expand_mask(b, mask, u.keys(k), rep, u),
                            (_, Keys::Scalar(_)) => Ok(mask),
                            (_, Keys::Compound(_)) => bug("a set of compound keys as a mask"),
                        }
                    }
                    r @ (Rep::Seq(..) | Rep::Handle) => {
                        let val = self.operand(v, &r)?;
                        let (cap, n) = if let Rep::Seq(_, cap) = r {
                            (cap, b.share("len", val.field(0)?)?)
                        } else {
                            let n = self.arena(b, ArenaFn::Len, vec![val])?.cast(Int::U64)?;
                            // a handle has no inline bound to protect the domain buffer
                            self.guard_fail(b, n.clone().le(u64v(u64::from(u.seq_cap)))?, None)?;
                            (u.seq_cap, n)
                        };
                        if let Rep::Members(e, size) = rep {
                            let out = b.let_val("domain", rep.zero(u)?)?;
                            if *size < cap || **e != Rep::Int {
                                return bug("invalid sequence domain");
                            }
                            b.for_range_val("i", u64v(0), n.clone(), |b, i| {
                                let x = i.clone().wrapping_add(u64v(1))?.cast(Int::I64)?;
                                b.assign(out.place().field(1)?.index(i)?, x)
                            })?;
                            b.assign(out.place().field(0)?, n)?;
                            return Ok(out.get());
                        }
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
                    Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Members(..)
                    | Rep::Tuple(_)
                    | Rep::Record(_) => self
                        .l
                        .no("DOMAIN of a value that is no represented function"),
                },
                CoreUnOp::Len => match self.rep_of(v)? {
                    Rep::Tuple(xs) => Ok(StagedVal::i64(xs.len() as i64)),
                    r @ Rep::Seq(..) => Ok(self.operand(v, &r)?.field(0)?.cast(Int::I64)?),
                    Rep::Handle => {
                        self.arena(b, ArenaFn::Len, vec![self.operand(v, &Rep::Handle)?])
                    }
                    Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Members(..)
                    | Rep::Record(_)
                    | Rep::Variants(_)
                    | Rep::Fun(..) => self.l.no("Len of a value that is no represented sequence"),
                },
                CoreUnOp::Head => {
                    let r = self.seq_rep(v)?;
                    let Rep::Seq(_, cap) = &r else {
                        return bug("a sequence form that is no sequence");
                    };
                    if *cap == 0 {
                        return self.l.no("Head of a sequence that holds no element");
                    }
                    // the check before it rules out the empty sequence
                    Ok(self.operand(v, &r)?.field(1)?.index(u64v(0))?)
                }
                CoreUnOp::Tail if rep == &Rep::Handle => {
                    self.arena(b, ArenaFn::Tail, vec![self.operand(v, rep)?])
                }
                CoreUnOp::Tail => {
                    let r = self.seq_rep(v)?;
                    let s = self.operand(v, &r)?;
                    self.tail(b, s, &r)
                }
            },
            CoreExpr::Binary(op @ (CoreBinOp::Append | CoreBinOp::Concat), x, y)
                if rep == &Rep::Handle =>
            {
                let op = if matches!(op, CoreBinOp::Append) {
                    ArenaFn::Append
                } else {
                    ArenaFn::Concat
                };
                self.arena(b, op, vec![self.operand(x, rep)?, self.operand(y, rep)?])
            }
            CoreExpr::Binary(CoreBinOp::Append, x, y) => self.append(b, x, y, rep),
            CoreExpr::Binary(CoreBinOp::Concat, x, y) => self.concat(b, x, y, rep),
            CoreExpr::Binary(CoreBinOp::Apply, x, y) => self.apply(b, x, y, rep),
            CoreExpr::Binary(op, x, y) => self.binary(b, *op, x, y),
            CoreExpr::Select {
                cond,
                then_val,
                else_val,
            } => Ok(StagedVal::select(
                self.boolean(cond)?,
                self.operand(then_val, rep)?,
                self.operand(else_val, rep)?,
            )?),
            CoreExpr::Set(s) => self.set(b, &s.source, rep),
            CoreExpr::First(domain) => {
                let r = self.rep_of(domain)?;
                if let Rep::Set(k) = r {
                    if *rep != scalar_rep(k) {
                        return bug("CHOOSE member sort");
                    }
                    let set = TypedVal::<u64>::from_val(self.operand(domain, &r)?)?;
                    let first = set.trailing_zeros().into_val();
                    return match k {
                        Kind::Bool => Ok(first.ne(StagedVal::u32(0))?),
                        Kind::Int | Kind::Str | Kind::Model => Ok(first),
                    };
                }
                let Rep::Members(e, _) = &r else {
                    return bug("CHOOSE over an unplaced set");
                };
                if **e != *rep {
                    return bug("CHOOSE member sort");
                }
                // the check before it rules out the empty set
                Ok(self.operand(domain, &r)?.field(1)?.index(u64v(0))?)
            }
            CoreExpr::MakeSeq(vs) => match rep {
                Rep::Tuple(rs) if rs.len() == vs.len() => Ok(StagedVal::tuple(
                    vs.iter()
                        .zip(rs)
                        .map(|(v, r)| self.kept(b, v, r))
                        .collect::<LR<_>>()?,
                )),
                Rep::Seq(e, cap) if vs.len() <= *cap as usize => {
                    let parts = vs.iter().map(|v| self.kept(b, v, e)).collect::<LR<_>>()?;
                    Ok(Rep::seq(e, *cap, parts, u)?)
                }
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Members(..)
                | Rep::Tuple(_)
                | Rep::Record(_)
                | Rep::Variants(_)
                | Rep::Fun(..)
                | Rep::Seq(..) => self.l.no("a tuple built in another form"),
            },
            CoreExpr::MakeRecord(fs) => match rep {
                Rep::Record(rs) if rs.len() == fs.len() => {
                    let mut parts = Vec::with_capacity(rs.len());
                    for (n, r) in rs {
                        let Some((_, v)) = fs.iter().find(|(m, _)| m == n) else {
                            return self.l.no("a record built with other fields");
                        };
                        parts.push(self.kept(b, v, r)?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Members(..)
                | Rep::Tuple(_)
                | Rep::Record(_)
                | Rep::Variants(_)
                | Rep::Fun(..)
                | Rep::Seq(..) => self.l.no("a record built in another form"),
            },
            CoreExpr::Except { base, key, value } => self.except(b, base, key, value, rep),
            CoreExpr::Insert { base, key, value } => {
                let Rep::Fun(k, r) = rep else {
                    return bug("a key put into a value that is no represented function");
                };
                let Some(j) = u.key_index(*k, key) else {
                    return bug("a key put into a function whose registers have no slot for it");
                };
                let j = j as u64;
                let f = b.let_val("put", self.operand(base, rep)?)?;
                let keys = f.get().field(0)?.bit_or(u64v(1 << j))?;
                let value = self.kept(b, value, r)?;
                b.assign(f.place().field(1)?.index(u64v(j))?, value)?;
                b.assign(f.place().field(0)?, keys)?;
                Ok(f.get())
            }
            CoreExpr::InternOp { .. } => self.l.no("an interned-value operation"),
        }
    }

    fn contains(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        set: &StagedLocal,
        item: &StagedVal,
        e: &Rep,
    ) -> LR<StagedVal> {
        let found = b.let_val("found", StagedVal::bool(false))?;
        b.for_range_val("j", u64v(0), set.get().field(0)?, |b, j| {
            let current = set.get().field(1)?.index(j)?;
            let same = eq(b, e, &current, item, self.u())?;
            b.if_then(same, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.break_loop()
            })
        })?;
        Ok(found.get())
    }

    /// Insert only a new member. A duplicate in a full set needs no space
    fn insert(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        value: StagedVal,
    ) -> LR<()> {
        if let Rep::Set(_) = rep {
            let bit = u64v(1).shift_left(value.cast(Int::U64)?)?;
            return Ok(b.assign_local(out, out.get().bit_or(bit)?)?);
        }
        let Rep::Members(e, cap) = rep else {
            return bug("insert into a non-set");
        };
        let x = b.let_val("item", value)?;
        let n = out.get().field(0)?;
        let pos = b.let_val("pos", n.clone())?;
        let unique = b.let_val("unique", StagedVal::bool(true))?;
        carry(|held| {
            b.for_range_val("j", u64v(0), n.clone(), |b, j| {
                let other = out.get().field(1)?.index(j.clone())?;
                let same = eq(b, e, &x.get(), &other, self.u())?;
                b.if_then(same, |b| {
                    b.assign_local(&unique, StagedVal::bool(false))?;
                    b.break_loop()
                })?;
                let before = held.hold(self.l.less(b, e, x.get(), other))?;
                b.if_then(before, |b| {
                    b.assign_local(&pos, j)?;
                    b.break_loop()
                })
            })
        })?;
        carry(|held| {
            b.if_then(unique.get(), |b| {
                held.hold(self.guard_fail(b, n.clone().lt(u64v(u64::from(*cap)))?, None))?;
                let j = b.let_val("move_to", n.clone())?;
                b.while_loop(j.get().gt(pos.get())?, |b| {
                    let prev = j.get().wrapping_sub(u64v(1))?;
                    let v = out.get().field(1)?.index(prev.clone())?;
                    b.assign(out.place().field(1)?.index(j.get())?, v)?;
                    b.assign_local(&j, prev)
                })?;
                b.assign(out.place().field(1)?.index(pos.get())?, x.get())?;
                b.assign(out.place().field(0)?, n.wrapping_add(u64v(1))?)
            })
        })
    }

    fn extend(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        src: StagedVal,
    ) -> LR<()> {
        if let Rep::Set(_) = rep {
            return Ok(b.assign_local(out, out.get().bit_or(src)?)?);
        }
        carry(|held| {
            b.for_range_val("i", u64v(0), src.clone().field(0)?, |b, i| {
                let item = src.field(1)?.index(i)?;
                held.hold(self.insert(b, out, rep, item))
            })
        })
    }

    fn set(&self, b: &mut BlockBuilder<'_, '_>, source: &SetSource, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let atom;
        let e = match rep {
            Rep::Members(e, _) => &**e,
            Rep::Set(k) => {
                atom = scalar_rep(*k);
                &atom
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Seq(..) => return bug("a set producer without member storage"),
        };
        let out = b.let_val("set", rep.zero(u)?)?;
        match source {
            SetSource::Listed(xs) => {
                for x in xs {
                    let x = self.kept(b, x, e)?;
                    self.insert(b, &out, rep, x)?;
                }
            }
            SetSource::Combine(op, x, y) if matches!(rep, Rep::Set(_)) => {
                let (x, y) = (self.operand(x, rep)?, self.operand(y, rep)?);
                let both = match op {
                    SetOp::Union => x.bit_or(y)?,
                    SetOp::Intersect => x.bit_and(y)?,
                    SetOp::Difference => x.bit_and(y.bit_not()?)?,
                };
                b.assign_local(&out, both)?;
            }
            SetSource::Combine(op, x, y) => {
                let left = self.members(b, x, rep)?;
                let left = b.let_val("left", left)?;
                let right = self.members(b, y, rep)?;
                let right = b.let_val("right", right)?;
                match op {
                    SetOp::Union => {
                        b.assign_local(&out, left.get())?;
                        self.extend(b, &out, rep, right.get())?;
                    }
                    SetOp::Intersect | SetOp::Difference => {
                        carry(|held| {
                            b.for_range_val("i", u64v(0), left.get().field(0)?, |b, i| {
                                let item = left.get().field(1)?.index(i)?;
                                let found = held.hold(self.contains(b, &right, &item, e))?;
                                let keep = if *op == SetOp::Intersect {
                                    found
                                } else {
                                    found.logical_not()?
                                };
                                b.if_then(keep, |b| held.hold(self.insert(b, &out, rep, item)))
                            })
                        })?;
                    }
                }
            }
            SetSource::Flatten(v) => {
                let r = self.rep_of(v)?;
                let family = b.let_val("sets", self.operand(v, &r)?)?;
                carry(|held| {
                    b.for_range_val("i", u64v(0), family.get().field(0)?, |b, i| {
                        let set = family.get().field(1)?.index(i)?;
                        held.hold(self.extend(b, &out, rep, set))
                    })
                })?;
            }
            SetSource::Power(v) if matches!(e, Rep::Set(_)) => {
                let set = b.share("base", self.operand(v, e)?)?;
                let n = TypedVal::<u64>::from_val(set.clone())?.count_ones();
                let n = b.share("size", n.into_val().cast(Int::U64)?)?;
                self.guard_fail(b, n.clone().le(u64v(12))?, None)?;
                let part = b.let_val("subset", u64v(0))?;
                carry(|held| {
                    b.for_range_val("mask", u64v(0), u64v(1).shift_left(n)?, |b, _| {
                        held.hold(self.insert(b, &out, rep, part.get()))?;
                        // the next larger subset of the members, whose borrows skip the rest
                        let next = part.get().wrapping_sub(set.clone())?;
                        b.assign_local(&part, next.bit_and(set)?)
                    })
                })?;
            }
            SetSource::Power(v) => {
                let set = b.let_val("base", self.operand(v, e)?)?;
                let n = set.get().field(0)?;
                self.guard_fail(b, n.clone().le(u64v(12))?, None)?;
                carry(|held| {
                    b.for_range_val(
                        "mask",
                        u64v(0),
                        u64v(1).shift_left(n.clone())?,
                        |b, mask| {
                            let part = b.let_val("subset", e.zero(u)?)?;
                            b.for_range_val("j", u64v(0), n, |b, j| {
                                let present =
                                    mask.shift_right(j.clone())?.bit_and(u64v(1))?.ne(u64v(0))?;
                                b.if_then(present, |b| {
                                    let item = set.get().field(1)?.index(j)?;
                                    held.hold(self.insert(b, &part, e, item))
                                })
                            })?;
                            held.hold(self.insert(b, &out, rep, part.get()))
                        },
                    )
                })?;
            }
            SetSource::Comprehension { kind, plan, body } => {
                let mut cx = self.clone();
                cx.plan(b, &plan.bounds, None, &|cx, b| {
                    cx.block_then(b, body, &|cx, b, v| match kind {
                        Collect::Map => {
                            let x = cx.kept(b, v, e)?;
                            cx.insert(b, &out, rep, x)
                        }
                        Collect::Filter => {
                            let bound = &plan.bounds[0];
                            let x =
                                cx.operand(&CoreVal::Dynamic(bound.elem, bound.sort.clone()), e)?;
                            let keep = cx.boolean(v)?;
                            carry(|held| b.if_then(keep, |b| held.hold(cx.insert(b, &out, rep, x))))
                        }
                    })
                })?;
            }
        }
        Ok(out.get())
    }

    fn binary(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: CoreBinOp,
        x: &CoreVal,
        y: &CoreVal,
    ) -> LR<StagedVal> {
        use CoreBinOp as O;
        match op {
            O::Eq | O::Ne => {
                // both sides in one form, or declined: a constant with no form there is no
                // proof that the values differ
                let r = self.pair_rep(x, y)?;
                if let (CoreVal::Static(c), v) | (v, CoreVal::Static(c)) = (x, y)
                    && empty(c)
                    && matches!(r, Rep::Seq(..) | Rep::Members(..))
                {
                    let none = self.operand(v, &r)?.field(0)?.eq(u64v(0))?;
                    return Ok(if op == O::Eq {
                        none
                    } else {
                        none.logical_not()?
                    });
                }
                let r_eq = eq(
                    b,
                    &r,
                    &self.operand(x, &r)?,
                    &self.operand(y, &r)?,
                    self.u(),
                )?;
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
                // the check before it rules out a zero divisor, and the division stays total
                // on every input whatever the check proved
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
                let q = b.share("divisor", q)?;
                let d = b.share("quotient", p.clone().div_trunc(q.clone())?)?;
                let r = b.share("remainder", p.clone().rem_trunc(q.clone())?)?;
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
                let q = b.share("divisor", q)?;
                let r = b.share("remainder", p.rem_trunc(q.clone())?)?;
                Ok(StagedVal::select(
                    r.clone().lt(StagedVal::i64(0))?,
                    r.clone().wrapping_add(q)?,
                    r,
                )?)
            }
            O::In => {
                if let CoreVal::Dynamic(t, _) = y
                    && let Some(f) = self.domains.get(t)
                {
                    return self.has_key(b, f, x);
                }
                let r = self.rep_of(y)?;
                if let Rep::Members(e, _) = &r {
                    let item = self.operand(x, e)?;
                    let set = b.let_val("haystack", self.operand(y, &r)?)?;
                    return self.contains(b, &set, &item, e);
                }
                let Rep::Set(k) = r else {
                    return self
                        .l
                        .no("membership in a value that is no represented set");
                };
                let mask = self.operand(y, &r)?;
                let (found, idx) = self.position(b, x, k)?;
                Ok(found.and(mask.shift_right(idx)?.bit_and(u64v(1))?.ne(u64v(0))?)?)
            }
            O::SubsetEq => {
                let r = self.pair_rep(x, y)?;
                if let Rep::Members(e, _) = &r {
                    let left = b.let_val("left", self.operand(x, &r)?)?;
                    let right = b.let_val("right", self.operand(y, &r)?)?;
                    let ok = b.let_val("subset", StagedVal::bool(true))?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), left.get().field(0)?, |b, i| {
                            let item = left.get().field(1)?.index(i)?;
                            let found = held.hold(self.contains(b, &right, &item, e))?;
                            b.if_then(found.logical_not()?, |b| {
                                b.assign_local(&ok, StagedVal::bool(false))?;
                                b.break_loop()
                            })
                        })
                    })?;
                    return Ok(ok.get());
                }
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
            O::And => Ok(self.boolean(x)?.and(self.boolean(y)?)?),
            O::Or => Ok(self.boolean(x)?.or(self.boolean(y)?)?),
            O::Apply | O::Pow | O::Range | O::Append | O::Concat => {
                self.l.no(format!("{op:?} of values computed at run time"))
            }
        }
    }

    fn apply(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        k: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let fr = self.rep_of(f)?;
        let fv = b.share("base", self.operand(f, &fr)?)?;
        let u = self.u();
        match &fr {
            Rep::Handle => {
                let key = self.arena(b, ArenaFn::Int, vec![self.int(k)?])?;
                let x = self.arena(b, ArenaFn::Apply, vec![fv, key])?;
                if *rep == Rep::Handle {
                    return Ok(x);
                }
                if *rep != Rep::Atom(Kind::Model) {
                    return self.l.no("unpacking an interned function result");
                }
                let mut found = StagedVal::bool(false);
                let mut result = StagedVal::u32(0);
                for (i, v) in u.values(Kind::Model).iter().enumerate() {
                    let hit = x.clone().eq(StagedVal::u32(u.handle(v)?))?;
                    found = found.or(hit.clone())?;
                    result = StagedVal::select(hit, StagedVal::u32(super::rep::index(i)?), result)?;
                }
                self.guard_fail(b, found, None)?;
                Ok(result)
            }
            Rep::Fun(kind, r) => {
                if **r != *rep {
                    return self.l.no("a function's value in another form");
                }
                if self.u().keys(*kind).is_empty() {
                    // verify_core precedes every Apply with a domain check that always fails
                    // for an empty domain; emit an evaluation fault here too so this dead
                    // branch can never fabricate a zero if reached directly
                    self.fail_kind(b, FaultKind::new(FaultCause::EvalError, FaultStage::Next))?;
                    return Ok(rep.zero(u)?);
                }
                let (_, idx) = self.key_position(b, k, *kind)?;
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
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => self
                        .l
                        .no(format!("the tuple applied to {c}, outside its domain")),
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
                // the check before the application rules out a position past the length, and
                // the index stays in bounds whatever the check proved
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
                    return self
                        .l
                        .no("an application of a sequence that holds no element");
                }
                Ok(fv.field(1)?.index(idx)?)
            }
            Rep::Variants(rows) => {
                let CoreVal::Static(key) = k else {
                    return self.l.no("a variant field chosen at run time");
                };
                let mut result = rep.zero(u)?;
                for (tag, row) in rows.iter().enumerate() {
                    let Rep::Record(fs) = row else {
                        return bug("non-record variant");
                    };
                    if let Some(i) = field_index(fs, key) {
                        if fs[i].1 != *rep {
                            return self.l.no("a variant field of another sort");
                        }
                        let field = fv
                            .clone()
                            .field(super::rep::index(tag + 1)?)?
                            .field(super::rep::index(i)?)?;
                        result = StagedVal::select(
                            fv.clone()
                                .field(0)?
                                .eq(StagedVal::u32(super::rep::index(tag)?))?,
                            field,
                            result,
                        )?;
                    }
                }
                Ok(result)
            }
            Rep::Record(fs) => {
                match k {
                    CoreVal::Static(c) => match (c.node(), field_index(fs, c)) {
                        (_, Some(j)) => {
                            if fs[j].1 != *rep {
                                return self.l.no("a record field in another form");
                            }
                            Ok(fv.field(j as u32)?)
                        }
                        _ => self
                            .l
                            .no(format!("the record applied to {c}, outside its domain")),
                    },
                    CoreVal::Dynamic(..) => {
                        // the domain check dominates this lookup. Match string ranks,
                        // not the lexical positions of the record's fields
                        let key = self.operand(k, &Rep::Atom(Kind::Str))?;
                        let mut result = rep.zero(u)?;
                        for (i, (name, field)) in fs.iter().enumerate() {
                            if field != rep {
                                return self
                                    .l
                                    .no("a dynamic record lookup with differing field forms");
                            }
                            result = StagedVal::select(
                                key.clone().eq(self.field_rank(name)?)?,
                                fv.clone().field(super::rep::index(i)?)?,
                                result,
                            )?;
                        }
                        Ok(result)
                    }
                }
            }
            Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Members(..) => self
                .l
                .no("an application of a value that is no represented function"),
        }
    }

    /// The string universe's rank of a record field's name, which a key held as a string
    /// compares with
    fn field_rank(&self, name: &str) -> LR<StagedVal> {
        let rank = self
            .u()
            .values(Kind::Str)
            .iter()
            .position(|x| matches!(x.node(), Node::Str(s) if s.as_str() == name));
        match rank {
            Some(rank) => Ok(StagedVal::u32(super::rep::index(rank)?)),
            None => self.l.no("a record field without a string rank"),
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
        let fv = b.share("base", self.operand(base, rep)?)?;
        match rep {
            Rep::Fun(kind, r) => {
                if self.u().keys(*kind).is_empty() {
                    // no key can be present in an empty domain
                    return Ok(fv);
                }
                let (found, idx) = self.key_position(b, key, *kind)?;
                let idx = b.share("index", idx)?;
                let f = b.let_val("ex", fv)?;
                let present = found.and(
                    f.get()
                        .field(0)?
                        .shift_right(idx.clone())?
                        .bit_and(u64v(1))?
                        .ne(u64v(0))?,
                )?;
                let v = self.kept(b, value, r)?;
                b.if_then(present, |b| b.assign(f.place().field(1)?.index(idx)?, v))?;
                Ok(f.get())
            }
            Rep::Tuple(rs) => match key {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        let j = i as usize - 1;
                        let v = self.kept(b, value, &rs[j])?;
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
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Set(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => Ok(fv),
                },
                CoreVal::Dynamic(..) => {
                    let i = self.int(key)?;
                    let mut replacements = HashMap::new();
                    let mut parts = Vec::with_capacity(rs.len());
                    for (n, r) in rs.iter().enumerate() {
                        let v = match replacements.entry(r) {
                            Entry::Occupied(slot) => slot.into_mut(),
                            Entry::Vacant(slot) => {
                                let value = self.kept(b, value, r)?;
                                slot.insert(b.share("replacement", value)?)
                            }
                        };
                        parts.push(StagedVal::select(
                            i.clone().eq(StagedVal::i64(n as i64 + 1))?,
                            v.clone(),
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
                let inside = b.share("inside", inside)?;
                let v = self.kept(b, value, e)?;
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
            Rep::Variants(_) => self.l.no("EXCEPT on a variant record"),
            Rep::Record(fs) => match key {
                CoreVal::Static(c) => match field_index(fs, c) {
                    Some(j) => {
                        let v = self.kept(b, value, &fs[j].1)?;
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
                CoreVal::Dynamic(..) => {
                    // a key outside the domain matches no field and leaves the record as it is
                    let key = b.share("key", self.operand(key, &Rep::Atom(Kind::Str))?)?;
                    let mut replacements = HashMap::new();
                    let mut parts = Vec::with_capacity(fs.len());
                    for (i, (name, r)) in fs.iter().enumerate() {
                        let old = fv.clone().field(super::rep::index(i)?)?;
                        // every field's sort joined the new value's, so each form holds it
                        let v = match replacements.entry(r) {
                            Entry::Occupied(slot) => slot.into_mut(),
                            Entry::Vacant(slot) => {
                                let value = self.kept(b, value, r)?;
                                slot.insert(b.share("replacement", value)?)
                            }
                        };
                        let hit = key.clone().eq(self.field_rank(name)?)?;
                        parts.push(StagedVal::select(hit, v.clone(), old)?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
            },
            Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Members(..) => {
                self.l
                    .no("EXCEPT on a value that is no represented function")
            }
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
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..) => self
                .l
                .no("a sequence operation on a value that is no represented sequence"),
        }
    }

    /// `Tail(s)` of a sequence in the form `rep`
    fn tail(&self, b: &mut BlockBuilder<'_, '_>, s: StagedVal, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let Rep::Seq(e, cap) = rep else {
            return bug("a sequence form that is no sequence");
        };
        let s = b.let_val("tail_of", s)?;
        let n = b.share("len", s.get().field(0)?)?;
        let mut parts = Vec::with_capacity(*cap as usize);
        for j in 0..u64::from(*cap) {
            parts.push(if j + 1 < u64::from(*cap) {
                s.get().field(1)?.index(u64v(j + 1))?
            } else {
                e.zero(u)?
            });
        }
        // the check before it rules out the empty sequence, and the length never
        // wraps whatever it proved
        let len = StagedVal::select(n.clone().eq(u64v(0))?, u64v(0), n.wrapping_sub(u64v(1))?)?;
        Ok(StagedVal::tuple(vec![
            len,
            StagedVal::array(e.ty(u), parts)?,
        ]))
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
        let Rep::Seq(e, _) = rep else {
            return self.l.no("Append in another form");
        };
        let (s, v) = (self.operand(x, rep)?, self.operand(y, e)?);
        self.append_to(b, s, v, rep)
    }

    fn append_to(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: StagedVal,
        v: StagedVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(_, cap) = rep else {
            return bug("a sequence form that is no sequence");
        };
        let s = b.let_val("app", s)?;
        let n = b.share("len", s.get().field(0)?)?;
        self.guard_fail(b, n.clone().lt(u64v(u64::from(*cap)))?, None)?;
        let v = b.share("element", v)?;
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
        let m = b.share("len", m)?;
        let total = b.share("total", m.clone().wrapping_add(n)?)?;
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

/// Whether `c` is the empty sequence or set
fn empty(c: &CanonValue) -> bool {
    matches!(c.node(), Node::Seq(xs) | Node::Set(xs) if xs.is_empty())
}

/// The position of the field a static string names among `fs`
fn field_index(fs: &[(String, Rep)], c: &CanonValue) -> Option<usize> {
    match c.node() {
        Node::Str(s) => fs.iter().position(|(n, _)| n == s.as_str()),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    }
}

/// TLC's order on two bitmasks over one canonically sorted universe: smaller cardinality first,
/// then the mask holding the smallest differing member
fn bitmask_less(x: StagedVal, y: StagedVal) -> LR<StagedVal> {
    let a = TypedVal::<u64>::from_val(x.clone())?
        .count_ones()
        .into_val();
    let c = TypedVal::<u64>::from_val(y.clone())?
        .count_ones()
        .into_val();
    let diff = x.clone().bit_xor(y)?;
    let first = diff.clone().bit_and(u64v(0).wrapping_sub(diff)?)?;
    Ok(StagedVal::select(
        a.clone().eq(c.clone())?,
        x.bit_and(first)?.ne(u64v(0))?,
        a.lt(c)?,
    )?)
}

/// Whether a value held as `held` takes the form `rep` only once a check passes: a function
/// on integers is a sequence only when they are `1..n`, at any depth of tuples and records
fn checked_form(held: &Rep, rep: &Rep) -> bool {
    match (held, rep) {
        (Rep::Fun(Keys::Scalar(Kind::Int), r), Rep::Seq(e, _)) => r == e,
        (Rep::Tuple(rs), Rep::Tuple(to)) if rs.len() == to.len() => {
            rs.iter().zip(to).any(|(r, to)| checked_form(r, to))
        }
        (Rep::Record(rs), Rep::Record(to)) if same_names(rs, to) => {
            let mut pairs = rs.iter().zip(to);
            pairs.any(|((_, r), (_, to))| checked_form(r, to))
        }
        _ => false,
    }
}

/// Whether two record forms have the same fields in the same places
fn same_names<N: PartialEq>(x: &[(N, Rep)], y: &[(N, Rep)]) -> bool {
    x.len() == y.len() && x.iter().zip(y).all(|((m, _), (n, _))| m == n)
}
