//! Lowering the verified Core regions into LIR, once per function that walks them
//!
//! `successors` walks Next's slots once, front to back, calling the search's sink at every
//! event: a kept successor, a pruned one, and a stop. Every stop returns from the function
//! with the count so far, so a fault in any slot ends the expansion and no later slot runs.
//! The slots are lowered again for the walk `build` and `fault` read the end of, which the
//! trace walks replay in order. A repeated family past the packed limit returns the
//! fork sentinel with a finished cursor. Otherwise each kept or pruned successor
//! has an ordinal in walk order, and a call with cursor `c` returns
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

mod access;
mod action;
mod binary;
mod coerce;
mod construct;
mod effect;
mod fail;
mod graph;
mod iterate;
mod product;
mod recast_entries;
mod sets;
mod unary;
mod varying;

use crate::pipeline::DeclineRule;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use access::leading_conjunct;
use action::Then;
use coerce::Conversion;
use iterate::Witnesses;
use warpspec_abi::FaultKind;
use warpspec_lir::build::{BlockBuilder, BuildResult, ModuleBuilder, StagedLocal, StagedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::codec::Codecs;
use super::edge::{EdgeStates, Side};
use super::live::Edit;
use super::mask::UniverseId;
use super::parts::{Part, Parts, Vars};
use super::regions::Regions;
use super::rep::{Keys, Rep, Universes};
use super::state::Field;
use super::stop::{LR, Stop, bug, carry};
use super::symmetry;
use crate::pipeline::control::Polling;
use crate::pipeline::core_ir::{
    Block, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, End, EntryKeys, FaultSite, FaultSiteId,
    FoldPlan, FoldSource, Growth, SetSource, Stmt, TempId,
};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::{CanonMode, Group};
use crate::pipeline::types::{DeclineReason, Sort};

pub use action::{Cursor, Role, SinkWalk};
pub(super) use action::{Delivery, Measurement, Meter};
pub use effect::write_text;
pub use fail::{FAULT_SHIFT, PRUNED_PROPERTIES, PrunedChecks, stopped};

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
    /// Which of its permutations `canon` walks
    pub symmetry_mode: Option<&'m CanonMode>,
    /// The temporaries read only as the set of a membership test
    pub tested: &'m HashSet<TempId>,
    /// The temporaries that are a state variable or an update of one
    pub parts: &'m Parts,
    /// The functions that read and write a state's large parts
    pub codecs: &'m Codecs,
    /// The statements with a function of their own
    pub regions: &'m Regions,
    /// The words of a state
    pub words: u64,
    /// The bits of each of them that a variable has
    pub used: &'m [u64],
    /// Whether the caller still wants the module, asked as the walk emits
    pub control: Polling<'m>,
}

/// A temporary as the walk reads it
#[derive(Clone)]
pub(super) struct Held {
    pub(super) rep: Rep,
    pub(super) value: HeldValue,
}

#[derive(Clone)]
pub(super) enum HeldValue {
    Local(StagedLocal),
    /// The member of a listed universe at a position, whose parts the universe's tables give
    /// where they are used, so a quantifier reads only the fields its body does
    Member {
        universe: UniverseId,
        at: StagedLocal,
        whole: StagedVal,
    },
}

impl Held {
    pub(super) fn get(&self) -> StagedVal {
        match &self.value {
            HeldValue::Local(l) => l.get(),
            HeldValue::Member { whole, .. } => whole.clone(),
        }
    }
}

/// A bound's domain as its loop reads it
enum Walked {
    /// A set in its register form
    Set(Rep, StagedLocal),
    /// The members of a set held whole, as the arena's slice of them
    Whole(StagedLocal),
    /// Every member of a known set no register holds
    Table(UniverseId),
    /// The integers from `lo` through `hi`
    Interval { lo: StagedLocal, hi: StagedLocal },
}

/// The accumulator of a quantifier and the value that lets its loops go on
#[derive(Clone, Copy)]
struct Undecided<'a> {
    acc: &'a StagedLocal,
    open: bool,
}

/// How far a loop over the contexts of a plan goes, and which way
#[derive(Clone, Copy)]
enum Course<'a> {
    /// Every context in order
    Whole,
    /// In order until the quantifier is decided
    Until(Undecided<'a>),
    /// Every context, from the last to the first
    Backward,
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

impl<'m> Lowering<'m> {
    /// Defines the constants and functions the walks use in `out`
    pub fn declare(&self, out: &mut ModuleBuilder) -> LR<()> {
        if self.codecs.shared() {
            self.u.compared.declare(out, self)?;
        }
        self.u.declare(out)?;
        self.codecs.declare(out, self.vars())?;
        self.regions.declare(out, self, self.codecs.prefix())
    }

    /// How each state variable is packed and read
    fn vars(&self) -> Vars<'m> {
        Vars {
            fields: self.fields,
            reps: self.var_reps,
            u: self.u,
            used: self.used,
        }
    }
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

    /// Declines a construct the walk cannot lower
    pub fn no<T>(&self, rule: DeclineRule, why: impl Into<String>) -> LR<T> {
        Err(Stop::Decline(rule.with_detail(why)))
    }

    /// Declines an effect the walk cannot do as TLC does
    pub fn no_effect<T>(&self, why: impl Into<String>) -> LR<T> {
        Err(Stop::Decline(DeclineReason::UnsupportedEffect {
            op: None,
            why: why.into(),
        }))
    }
}

/// One walk's view of the function it lowers into
#[derive(Clone)]
pub struct Ctx<'m> {
    pub l: &'m Lowering<'m>,
    pub role: Role,
    /// The states it reads, and the successor it makes
    pub(super) states: EdgeStates,
    /// Whether the walk is past the point its successor was generated (its constraints and
    /// VIEW), where a TLC error stops at the generated site rather than Next's
    generated: bool,
    /// What the innermost region of witnesses being walked has found
    found: Option<Witnesses>,
    pub(super) temps: HashMap<TempId, Held>,
    /// The function or sequence each unlisted domain is of, which its membership tests read
    /// instead of a list of its keys
    pub(super) domains: HashMap<TempId, CoreVal>,
    /// The members each set written out has, which a set of bits takes one by one
    listed: HashMap<TempId, Rc<[CoreVal]>>,
}

pub(super) fn u64v(v: u64) -> StagedVal {
    StagedVal::u64(v)
}

/// How the function of a shared statement ends without a value
#[derive(Clone, Debug)]
pub(super) struct Ending {
    /// The faults it ends with
    pub raised: Rc<RefCell<Vec<FaultKind>>>,
    /// What it answers beside the fault's code
    pub none: StagedLocal,
}

impl<'m> Ctx<'m> {
    pub fn new(l: &'m Lowering<'m>, role: Role, s: StagedLocal, t: Option<StagedLocal>) -> Self {
        Self::over(l, role, EdgeStates::new(s, t))
    }

    /// The walk of a shared statement in its own function, given only `states`
    pub(super) fn region(l: &'m Lowering<'m>, ending: Ending, states: EdgeStates) -> Self {
        Self::over(l, Role::Region(ending), states)
    }

    fn over(l: &'m Lowering<'m>, role: Role, states: EdgeStates) -> Self {
        Ctx {
            l,
            role,
            states,
            generated: false,
            found: None,
            temps: HashMap::new(),
            domains: HashMap::new(),
            listed: HashMap::new(),
        }
    }

    pub(super) fn successor(
        l: &'m Lowering<'m>,
        s: StagedLocal,
        t: StagedLocal,
        delivery: Delivery,
    ) -> Self {
        Self::new(l, Role::Slot(delivery), s, Some(t))
    }

    fn delivery(&self) -> LR<(&Delivery, &StagedLocal)> {
        let (Role::Slot(delivery), Some(t)) = (&self.role, self.states.at(Side::Next)) else {
            return bug("a successor outside a slot walk");
        };
        Ok((delivery, t))
    }

    /// The state the walk is on
    fn state(&self) -> LR<&StagedLocal> {
        self.states.read(Side::Current)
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
        self.l.control.tick()?;
        if self.unchanged(b, s)? || self.shared(b, s)? {
            return Ok(());
        }
        self.in_place(b, s)
    }

    /// Lowers `s` as one comparison of the packed words where all it asks is that they stay
    fn unchanged(&mut self, b: &mut BlockBuilder<'_, '_>, s: &Stmt) -> LR<bool> {
        if let Stmt::If {
            cond,
            join,
            then,
            els,
            ..
        } = s
            && super::parts::is_false(els)
            && let Some((first, bits)) = self.l.parts.unchanged(self.l.vars(), then)
        {
            let same = bits.emit(b, &self.states, self.l.used)?;
            let mut same = self.boolean(cond)?.and(same)?;
            if let Some(first) = first {
                same = same.and(self.boolean(first)?)?;
            }
            let value = b.let_val("unchanged", same)?;
            self.bind(*join, value, Rep::Bool)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// Lowers `s` here, though the statements inside it may have functions
    pub(super) fn in_place(&mut self, b: &mut BlockBuilder<'_, '_>, s: &Stmt) -> LR<()> {
        match s {
            Stmt::Let { dst, sort, def } => self.definition(b, *dst, sort, def),
            Stmt::Check { cond, site } => self.require(b, cond, *site),
            Stmt::Effect { effect, site } => self.effect(b, effect, site),
            Stmt::Witness { dst, search } => self.witness(b, *dst, search),
            Stmt::If {
                cond,
                join,
                sort,
                then,
                els,
            } => match self.l.parts.edits.get(join) {
                Some(edit) => self.edited_entry(b, cond, *join, edit, [then, els]),
                None => self.conditional(b, cond, *join, sort, [then, els]),
            },
            Stmt::Fold { acc, plan, body } => self.fold(b, *acc, plan, body),
        }
    }

    fn definition(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        dst: TempId,
        sort: &Sort,
        def: &Def,
    ) -> LR<()> {
        if let Some(col) = self.l.parts.column(dst) {
            let Rep::Fun(_, rep) = Rep::of(sort, self.u())? else {
                return bug("a projected row without a column type");
            };
            let cell = match def {
                Def::Expr(CoreExpr::Binary(CoreBinOp::Apply, f, k)) => {
                    self.selected_read(b, f, k, &rep, Some(col))?
                }
                Def::Expr(CoreExpr::Except { value, .. }) => self.operand_in(b, value, &rep)?,
                Def::Expr(_) | Def::ReadRegister { .. } => {
                    return bug("an unknown projected row");
                }
            };
            return self.bind(dst, b.let_val("cell", cell)?, *rep);
        }
        if let Def::Expr(CoreExpr::Unary(CoreUnOp::Domain, f)) = def
            && self.l.tested.contains(&dst)
            && self.tests_keys(f)?
        {
            self.domains.insert(dst, f.clone());
            return Ok(());
        }
        let member = match def {
            Def::Expr(CoreExpr::Val(v)) => self.member_of(v),
            Def::Expr(CoreExpr::First(set)) => self.first(b, set)?,
            Def::Expr(_) | Def::ReadRegister { .. } => None,
        };
        if self.l.parts.stays_packed(dst) {
            return Ok(());
        }
        if let Some((universe, at)) = member {
            return self.bind_member(b, dst, universe, at);
        }
        let rep = Rep::of(sort, self.u())?;
        let v = match def {
            Def::Expr(e) => self.expr(b, dst, e, &rep)?,
            Def::ReadRegister { key, site } => self.read_register(b, key, site, &rep)?,
        };
        let local = b.let_val(&format!("v{}", dst.0), v)?;
        if let Def::Expr(CoreExpr::Set(set)) = def
            && let (SetSource::Listed(xs), Rep::Members(..)) = (&set.source, &rep)
        {
            self.listed.insert(dst, xs.clone().into());
        }
        self.bind(dst, local, rep)
    }

    fn require(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        cond: &CoreVal,
        site: FaultSiteId,
    ) -> LR<()> {
        let c = self.boolean(cond)?;
        self.guard_fail(b, c, Some(site))
    }

    /// An `If` that yields one entry of a sequence, replaced where `cond` holds
    fn edited_entry(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        cond: &CoreVal,
        join: TempId,
        edit: &Edit,
        [then, els]: [&Block; 2],
    ) -> LR<()> {
        let Some(entry) = self.l.vars().entry(&edit.entry) else {
            return bug("missing guarded sequence entry");
        };
        let old = entry
            .field
            .read(b, &self.state()?.get(), entry.rep, self.u())?;
        let scalar = b.let_val("replacement", old)?;
        let mut yes = self.clone();
        let mut no = self.clone();
        carry(|k| {
            b.if_else(
                k.hold(self.boolean(cond))?,
                |b| {
                    k.hold(yes.stmts(b, &then.stmts))?;
                    let v = k.hold(yes.operand_in(b, &edit.value, entry.rep))?;
                    b.assign_local(&scalar, v)
                },
                |b| k.hold(no.stmts(b, &els.stmts)),
            )
        })?;
        self.bind(join, scalar, entry.rep.clone())
    }

    fn conditional(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        cond: &CoreVal,
        join: TempId,
        sort: &Sort,
        [then, els]: [&Block; 2],
    ) -> LR<()> {
        let rep = Rep::of(sort, self.u())?;
        let c = self.boolean(cond)?;
        // LIR declares a local with a value; every path past the `If` went through an
        // arm that assigned it, as one that raises leaves the function
        let local = b.let_val(&format!("v{}", join.0), rep.zero(self.u())?)?;
        let assign = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>, v: &CoreVal| {
            let x = cx.operand_in(b, v, &rep)?;
            Ok(b.assign_local(&local, x)?)
        };
        self.branch(b, c, [then, els], &assign)?;
        self.bind(join, local, rep)
    }

    fn fold(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        acc: TempId,
        plan: &FoldPlan,
        body: &Block,
    ) -> LR<()> {
        let (rep, seed) = match plan {
            FoldPlan::Quantifier { forall, .. } => (Rep::Bool, StagedVal::bool(*forall)),
            FoldPlan::Value { sort, seed, .. } => {
                let rep = Rep::of(sort, self.u())?;
                let init = self.operand_in(b, seed, &rep)?;
                (rep, init)
            }
            FoldPlan::Entries { at, keys, .. } => {
                let rep = Rep::of(&plan.sort(), self.u())?;
                return self.entries(b, acc, (*at, keys), body, rep);
            }
        };
        let local = b.let_val(&format!("v{}", acc.0), seed)?;
        self.bind(acc, local.clone(), rep.clone())?;
        match plan {
            FoldPlan::Quantifier { forall, plan } => {
                let until = Undecided {
                    acc: &local,
                    open: *forall,
                };
                let step = |cx: &mut Ctx<'m>, b: &mut BlockBuilder<'_, '_>| {
                    let open = local.get().eq(StagedVal::bool(*forall))?;
                    carry(|k| b.if_then(open, |b| k.hold(cx.fold_step(b, body, &local, &rep))))
                };
                if !forall
                    && let Some(domain) = self.tagged_domain(b, plan, leading_conjunct(body))?
                {
                    self.nest(b, &[domain], Course::Until(until), &step)
                } else {
                    self.plan(b, &plan.bounds, Course::Until(until), &step)
                }
            }
            FoldPlan::Value { source, .. } => match source {
                FoldSource::Members(plan) => {
                    if let Some(step) = self.grown(acc, body, &rep)? {
                        let before = &body.stmts[..body.stmts.len() - 1];
                        return self.plan(b, &plan.bounds, Course::Whole, &|cx, b| {
                            let mut cx = cx.clone();
                            cx.stmts(b, before)?;
                            match step {
                                Growth::Append(x) => cx.push(b, &local, x, &rep),
                                Growth::Put { key, value } => {
                                    cx.put_into(b, &local, key, value, &rep)
                                }
                            }
                        });
                    }
                    self.plan(b, &plan.bounds, Course::Whole, &|cx, b| {
                        cx.fold_step(b, body, &local, &rep)
                    })
                }
                FoldSource::Backward(plan) => {
                    self.plan(b, &plan.bounds, Course::Backward, &|cx, b| {
                        cx.fold_step(b, body, &local, &rep)
                    })
                }
                FoldSource::Copies { count, invalid } => {
                    let n = self.int(count)?;
                    self.guard_fail(b, n.clone().gt(StagedVal::i64(0))?, Some(*invalid))?;
                    carry(|k| {
                        b.for_range_val("copy", u64v(0), n.cast(Int::U64)?, |b, _| {
                            k.hold(self.fold_step(b, body, &local, &rep))
                        })
                    })
                }
                FoldSource::While { most } => {
                    let rounds = b.let_val("rounds", u64v(0))?;
                    let under = rounds.get().lt(u64v(u64::from(*most)))?;
                    let again = local.get().field(0)?.and(under)?;
                    carry(|k| {
                        b.while_loop(again, |b| {
                            b.assign_local(&rounds, rounds.get().wrapping_add(u64v(1))?)?;
                            k.hold(self.fold_step(b, body, &local, &rep))
                        })
                    })
                }
            },
            FoldPlan::Entries { .. } => bug("entries lowered as an accumulator"),
        }
    }

    /// What each turn adds to the accumulator `acc` of form `rep`, where nothing but the next turn
    /// reads the old one, so the loop can add to it where it is instead of to a copy
    fn grown<'b>(&self, acc: TempId, body: &'b Block, rep: &Rep) -> LR<Option<Growth<'b>>> {
        let Some((dst, sort, step)) = body.growth_of(acc) else {
            return Ok(None);
        };
        let whole = self.l.parts.column(dst).is_none() && !self.l.parts.stays_packed(dst);
        let listed = match rep {
            Rep::Seq(_, spec) => spec.pack.is_none(),
            Rep::Fun(..) | Rep::Graph(..) => true,
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_) => false,
        };
        Ok((whole && listed && Rep::of(sort, self.u())? == *rep).then_some(step))
    }

    /// Binds `acc` to the entries `body` yields where `at` is each of `keys`, each written in
    /// its place
    fn entries(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        acc: TempId,
        (at, keys): (TempId, &EntryKeys),
        body: &Block,
        rep: Rep,
    ) -> LR<()> {
        let len = match keys {
            EntryKeys::Positions(len) => *len,
            EntryKeys::Listed(keys) => return self.entries_at(b, acc, (at, keys), body, rep),
        };
        let Rep::Seq(elem, spec) = &rep else {
            return bug("entries of no sequence");
        };
        if spec.cap < len {
            return bug("entries past the room of their sequence");
        }
        let pack = spec.pack.map(|id| self.u().seq_pack(id));
        let local = b.let_val(&format!("v{}", acc.0), rep.zero(self.u())?)?;
        carry(|k| {
            b.for_range_val("entry", u64v(0), u64v(u64::from(len)), |b, i| {
                let mut x = self.clone();
                let position = i.clone().wrapping_add(u64v(1))?.cast(Int::I64)?;
                let position = b.let_val(&format!("v{}", at.0), position)?;
                k.hold(x.bind(at, position, Rep::Int))?;
                k.hold(x.block_then(b, body, &|cx, b, v| {
                    let v = cx.operand_in(b, v, elem)?;
                    match pack {
                        Some(pack) => {
                            let fits =
                                &|b: &mut BlockBuilder<'_, '_>, ok| cx.guard_fail(b, ok, None);
                            let longer = pack.append(b, &local.get(), &v, fits)?;
                            b.assign_local(&local, longer)?;
                        }
                        None => b.assign(local.place().field(1)?.index(i.clone())?, v)?,
                    }
                    Ok(())
                }))
            })
        })?;
        if pack.is_none() {
            b.assign(local.place().field(0)?, u64v(u64::from(len)))?;
        }
        self.bind(acc, local, rep)
    }

    /// [`Self::entries`] of a function on the listed `keys`
    fn entries_at(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        acc: TempId,
        (at, keys): (TempId, &[CanonValue]),
        body: &Block,
        rep: Rep,
    ) -> LR<()> {
        let Rep::Fun(kind, range) = &rep else {
            return bug("entries at keys of no represented function");
        };
        // the register and the list have the keys in one order
        let mut slots = self.u().keys(*kind).iter().zip(0u64..);
        let Some(slots) = (keys.iter())
            .map(|key| slots.find_map(|(x, slot)| (x == key).then_some(slot)))
            .collect::<Option<Vec<u64>>>()
        else {
            return bug("an entry of a function whose registers have no slot for its key");
        };
        let ints: Option<Vec<u64>> = (keys.iter())
            .map(|key| match key.node() {
                Node::Int(i) => Some(i64::from(i).cast_unsigned()),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_)
                | Node::Unsorted(_) => None,
            })
            .collect();
        let slot_of = Column::of(b, "slots", &slots)?;
        let key_of = match &ints {
            Some(ints) => Some(Column::of(b, "keys", ints)?),
            None => None,
        };
        let key_rep = match (&key_of, kind) {
            (Some(_), _) => Rep::Int,
            (None, Keys::Scalar(kind)) => Rep::Atom(*kind),
            (None, Keys::Compound(_)) => return bug("entries at compound keys"),
        };
        let local = b.let_val(&format!("v{}", acc.0), rep.zero(self.u())?)?;
        carry(|k| {
            b.for_range_val("entry", u64v(0), u64v(keys.len() as u64), |b, i| {
                let mut x = self.clone();
                let slot = b.let_val("slot", slot_of.at(i.clone())?)?;
                let key = match &key_of {
                    Some(key_of) => key_of.at(i)?.cast(Int::I64)?,
                    // a model value's register is its place among the keys
                    None => slot.get().cast(Int::U32)?,
                };
                let key = b.let_val(&format!("v{}", at.0), key)?;
                k.hold(x.bind(at, key, key_rep.clone()))?;
                k.hold(x.block_then(b, body, &|cx, b, v| {
                    let v = cx.operand_in(b, v, range)?;
                    cx.put_at(b, &local, *kind, &slot.get(), v)
                }))
            })
        })?;
        self.bind(acc, local, rep)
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
            let x = cx.operand_in(b, v, rep)?;
            Ok(b.assign_local(local, x)?)
        })
    }

    /// Records the local holding temporary `dst`, which no statement bound before
    pub(super) fn bind(&mut self, dst: TempId, local: StagedLocal, rep: Rep) -> LR<()> {
        let value = HeldValue::Local(local);
        self.hold(dst, Held { rep, value })
    }

    /// Records that `dst` is the member at `at` of `universe`
    fn bind_member(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        dst: TempId,
        universe: UniverseId,
        at: StagedVal,
    ) -> LR<()> {
        let at = b.let_val(&format!("v{}", dst.0), at)?;
        let listed = self.u().universe(universe);
        let whole = listed.member(b, &at.get(), self.u())?;
        let rep = listed.rep().clone();
        let value = HeldValue::Member {
            universe,
            at,
            whole,
        };
        self.hold(dst, Held { rep, value })
    }

    fn hold(&mut self, dst: TempId, held: Held) -> LR<()> {
        match self.temps.insert(dst, held) {
            None => Ok(()),
            Some(_) => bug(format!("temporary {} bound twice", dst.0)),
        }
    }

    /// The universe `v` is a member of and its position there, where the walk knows them
    fn member_of(&self, v: &CoreVal) -> Option<(UniverseId, StagedVal)> {
        let CoreVal::Dynamic(t, _) = v else {
            return None;
        };
        match &self.temps.get(t)?.value {
            HeldValue::Member { universe, at, .. } => Some((*universe, at.get())),
            HeldValue::Local(_) => None,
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
                self.branch(b, c, [yes, no], then)
            }
        }
    }

    /// Lowers the block `cond` chooses, each in a context of its own
    fn branch(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        cond: StagedVal,
        [yes, no]: [&Block; 2],
        then: Then<'_, 'm>,
    ) -> LR<()> {
        carry(|k| {
            b.if_else(
                cond,
                |b| k.hold(self.fork().block_then(b, yes, then)),
                |b| k.hold(self.fork().block_then(b, no, then)),
            )
        })
    }

    /// A context for one arm, kept off the stack as arms nest as deep as the model unfolds
    fn fork(&self) -> Box<Self> {
        Box::new(self.clone())
    }

    // operands and expressions

    /// The register form of an operand
    fn rep_of(&self, v: &CoreVal) -> LR<Rep> {
        match v {
            CoreVal::Dynamic(t, _) => match self.temps.get(t) {
                Some(held) => Ok(held.rep.clone()),
                None if let Some((place, _)) = self.l.parts.def(*t).and_then(Part::read)
                    && let Some(entry) = self.l.vars().entry(place) =>
                {
                    Ok(entry.rep.clone())
                }
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => Ok(Rep::of(&sorts::of_value(c), self.u())?),
        }
    }

    /// `v` in the register form `rep`, allowing coercions that emit loop or arena statements
    pub(super) fn operand_in(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        self.read_as(&mut Conversion::Block(b), v, rep)
    }

    fn operand(&self, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        self.read_as(&mut Conversion::Pure, v, rep)
    }

    fn read_as(&self, mode: &mut Conversion<'_, '_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        match v {
            CoreVal::Dynamic(t, sort) => match self.temps.get(t) {
                Some(l) => self.coerce(mode, l.get(), &l.rep, sort, rep),
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => match rep.konst(c, self.u())? {
                Some(x) => Ok(x),
                None => self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    format!("the constant {c} in its use's form"),
                ),
            },
        }
    }

    fn int(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Int)
    }

    pub(super) fn boolean(&self, v: &CoreVal) -> LR<StagedVal> {
        self.operand(v, &Rep::Bool)
    }

    /// The value of `e` in the register form `rep`
    fn expr(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        dst: TempId,
        e: &CoreExpr,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        match e {
            CoreExpr::Val(v) => self.operand_in(b, v, rep),
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => {
                let Some((place, side)) = self.l.parts.def(dst).and_then(Part::read) else {
                    return bug("missing variable read");
                };
                let state = self.states.read(side)?;
                let Some(part) = self.l.vars().entry(place) else {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a read of an unknown variable",
                    );
                };
                if part.rep != rep {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a variable read in another form than its layout's",
                    );
                }
                self.l.codecs.read(b, state, place, &part, u)
            }
            CoreExpr::Unary(op, v) => self.unary(b, *op, v, rep),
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
                self.operand_in(b, then_val, rep)?,
                self.operand_in(b, else_val, rep)?,
            )?),
            CoreExpr::Set(s) => self.set(b, s, rep),
            CoreExpr::First(domain) => self.first_member(b, domain, rep),
            CoreExpr::MakeSeq(vs) => self.make_seq(b, vs, rep),
            CoreExpr::MakeRecord(fs) => self.make_record(b, fs, rep),
            CoreExpr::Except { base, key, value } => self.except(b, base, key, value, rep),
            CoreExpr::Insert { base, key, value } => {
                self.put(b, base, &CoreVal::Static(key.clone()), value, rep)
            }
            CoreExpr::Put {
                base, key, value, ..
            } => self.put(b, base, key, value, rep),
            CoreExpr::Convert { value, site } => self.convert(b, value, rep, *site),
            CoreExpr::Arena {
                op,
                held,
                args,
                site,
            } => self.on_arena(b, (*op, *held), args, *site),
        }
    }
}

/// The sort of the records of form `row` among the values of `sort`
fn row_sort(sort: &Sort, row: &Rep) -> Sort {
    let Rep::Record(fields) = row else {
        return Sort::Dynamic;
    };
    sorts::rows(sort)
        .iter()
        .find(|named| named.keys().eq(fields.iter().map(|(n, _)| n)))
        .map_or(Sort::Dynamic, |named| Sort::Record(named.clone()))
}

/// One number for each entry of a loop, read by the place of the entry
enum Column {
    /// Each one more than the last
    From(u64),
    Listed(StagedLocal),
}

impl Column {
    fn of(b: &mut BlockBuilder<'_, '_>, name: &str, xs: &[u64]) -> LR<Self> {
        let first = xs.first().copied().unwrap_or_default();
        if (0..).zip(xs).all(|(i, &x)| x == first.wrapping_add(i)) {
            return Ok(Self::From(first));
        }
        let xs = xs.iter().copied().map(u64v).collect();
        let xs = StagedVal::array(Ty::Int(Int::U64), xs)?;
        Ok(Self::Listed(b.let_val(name, xs)?))
    }

    fn at(&self, i: StagedVal) -> BuildResult<StagedVal> {
        match self {
            Self::From(first) => i.wrapping_add(u64v(*first)),
            Self::Listed(xs) => xs.get().index(i),
        }
    }
}
