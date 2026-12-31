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

use std::cell::{Cell, RefCell};
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::build::abi::{pack_build, saturating_add_u32};
use warpspec_lir::build::state::read;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedLocal, StagedVal, TypedLocal,
    TypedVal,
};
use warpspec_lir::ir::{ArenaFn, Int, Pass, Ty};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node, Tree};

use crate::pipeline::types::Sort;

mod effect;
mod varying;

pub use effect::write_text;

use super::codec::Codecs;
use super::compare::{PackedTuple, eq};
use super::live::Edit;
use super::mask::{self, Bits, UniverseId};
use super::parts::{Part, Parts, Vars};
use super::regions::Regions;
use super::rep::{Keys, Kind, Rep, SetRep, Universes, ints, meet_rep};
use super::state::{Field, expand_mask, scalar_rep};
use super::stop::{LR, Stop, bug, carry};
use super::{symmetry, words_ty};
use crate::pipeline::control::Polling;
use crate::pipeline::core_ir::emission::{Emission, Factor, Storage};
use crate::pipeline::core_ir::{
    Action, Block, Bound, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End,
    FaultSite, FaultSiteId, FoldPlan, FoldSource, Generated, IterPlan, Judge, MANY, Seek, SetOp,
    SetSource, Stmt, TempId, WitnessPlan,
};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::DeclineReason;

/// Canonical integer sets are strictly ordered. Only a gapless axis permits
/// direct indexing, and its inclusive width can reach 2^64
pub(super) fn dense_axis(values: &[i64]) -> Option<(i64, i64)> {
    let (&lo, &hi) = (values.first()?, values.last()?);
    (u128::from(hi.abs_diff(lo)) + 1 == values.len() as u128).then_some((lo, hi))
}

/// A false first test must short-circuit every subsequent statement and yield false
fn leading_conjunct(body: &Block) -> Option<(&[Stmt], TempId)> {
    let [_, test, rest @ ..] = body.stmts.as_slice() else {
        return None;
    };
    let Stmt::Let { dst, .. } = test else {
        return None;
    };
    let mut result = *dst;
    for stmt in rest {
        let Stmt::If {
            cond: CoreVal::Dynamic(t, Sort::Bool),
            join,
            els,
            ..
        } = stmt
        else {
            return None;
        };
        if *t != result || !super::parts::is_false(els) {
            return None;
        }
        result = *join;
    }
    matches!(&body.end, End::Yield(CoreVal::Dynamic(t, Sort::Bool)) if *t == result)
        .then_some((&body.stmts[..2], *dst))
}

/// The packed result of a build that made one successor with `outcome`
pub fn one(outcome: u32) -> u32 {
    (1 << warpspec_abi::COUNT_SHIFT) | outcome
}

/// Where a slot walk's result holds the code of the fault that ended it, above its outcome
pub const FAULT_SHIFT: u64 = 32;

/// The result of a slot walk the fault of `code` ended
pub fn stopped(code: u32) -> StagedVal {
    u64v(u64::from(one(warpspec_abi::OVERFLOW)) | u64::from(code) << FAULT_SHIFT)
}

/// The most members a set computed at run time may have for its subsets to be listed
const POWER_ROOM: u32 = 12;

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
    /// The temporaries that are a state variable or an update of one
    pub parts: &'m Parts,
    /// The functions that read and write a state's large parts
    pub codecs: &'m Codecs,
    /// The statements with a function of their own
    pub regions: &'m Regions,
    /// The words of a state
    pub words: u64,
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
            words: self.words as usize,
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
#[derive(Clone, Debug)]
pub enum Role {
    /// `successors`: each event calls the sink, and every stop returns the count so far
    Search,
    /// A pure row measured before the first ordered build can restart it
    Measure,
    /// The walk of `build` and `fault`: a stop leaves its site in `t[0]` and answers an
    /// overflow beside its fault code
    Build,
    /// Outlined walk of `build` and `fault` taking state and cursor by value and returning
    /// `(ended, t, it)` so call-mode optimization keeps the walk outlined
    BuildValue,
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
#[derive(Clone)]
pub struct Cursor {
    pub it: StagedLocal,
    pub want: StagedLocal,
    pub at: StagedLocal,
    /// When set, `fail_kind` and `incomplete` overwrite `t[0]` with the error-site marker only
    /// when true so `fault` keeps `t` intact as the failed concrete successor
    pub mark_site: Option<StagedLocal>,
}

/// What a `successors` walk keeps across every slot: the successors generated so far, which
/// every stop returns
#[derive(Clone)]
pub struct SinkWalk {
    pub count: TypedLocal<u32>,
    /// The checks TLC makes on a pruned successor, none where the module leaves them out
    pub pruned: Option<PrunedChecks>,
    /// Whether to return the row's progress to the enclosing search
    pub chunked: bool,
}

impl SinkWalk {
    pub(super) fn chunk_result(&self, stopped: bool, meter: Option<&Meter>) -> StagedVal {
        let mut fields = vec![self.count.get().into_val(), StagedVal::bool(stopped)];
        if let Some(meter) = meter {
            fields.push(meter.used.get().into_val());
        }
        StagedVal::tuple(fields)
    }
}

/// A row's retained words, shared across all alternatives of its walk
#[derive(Clone)]
pub(super) struct Meter {
    storage: Storage,
    pub(super) used: TypedLocal<u64>,
}

impl Meter {
    pub(super) fn new(b: &mut BlockBuilder<'_, '_>, storage: Storage) -> BuildResult<Self> {
        Ok(Self {
            storage,
            used: b.let_typed("retained", TypedVal::lit(0u64))?,
        })
    }

    pub(super) fn resume(storage: Storage, used: TypedLocal<u64>) -> Self {
        Self { storage, used }
    }

    /// What measuring part of a row answers
    pub(super) fn measured_ty() -> Ty {
        Ty::Tuple(vec![Ty::Bool, Ty::Bool, Ty::Int(Int::U64)])
    }

    /// Whether the row has `ended`, whether it `fits` so far and the words it retains
    pub(super) fn measured(&self, ended: bool, fits: bool) -> StagedVal {
        StagedVal::tuple(vec![
            StagedVal::bool(ended),
            StagedVal::bool(fits),
            self.used.get().into_val(),
        ])
    }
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

/// A continuation of a value block: what the walk does with the value a block yields, where
/// it yields it
type Then<'k, 'm> = &'k dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>, &CoreVal) -> LR<()>;

/// The witnesses a walk has found
#[derive(Clone)]
enum Witnesses {
    /// Whether it found one, past which TLC looks no further
    Any(TypedLocal<bool>),
    /// How many, up to [`MANY`]
    Count(StagedLocal),
}

/// One walk's view of the function it lowers into
#[derive(Clone)]
pub struct Ctx<'m> {
    pub l: &'m Lowering<'m>,
    pub role: Role,
    /// Absent from a shared statement that reads none of it
    pub s: Option<StagedLocal>,
    pub t: Option<StagedLocal>,
    pub cursor: Option<Cursor>,
    pub sink: Option<SinkWalk>,
    pub(super) meter: Option<Meter>,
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
    pub fn new(
        l: &'m Lowering<'m>,
        role: Role,
        s: impl Into<Option<StagedLocal>>,
        t: Option<StagedLocal>,
        cursor: Option<Cursor>,
    ) -> Self {
        Ctx {
            l,
            role,
            s: s.into(),
            t,
            cursor,
            sink: None,
            meter: None,
            generated: false,
            found: None,
            temps: HashMap::new(),
            domains: HashMap::new(),
            listed: HashMap::new(),
        }
    }

    /// A `successors` walk into the successor `t`
    pub fn search(l: &'m Lowering<'m>, s: StagedLocal, t: StagedLocal, sink: SinkWalk) -> Self {
        let mut cx = Ctx::new(l, Role::Search, s, Some(t), None);
        cx.sink = Some(sink);
        cx
    }

    /// The state the walk is on
    fn state(&self) -> LR<&StagedLocal> {
        match &self.s {
            Some(s) => Ok(s),
            None => bug("a shared statement reads a state it is not given"),
        }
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
            && let Some(same) = bits.emit(
                b,
                &self.state()?.get(),
                self.t.as_ref().map(StagedLocal::get).as_ref(),
                self.l.words,
            )?
        {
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
            Def::Expr(e) => self.expr(b, e, &rep)?,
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

    fn witness(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        dst: TempId,
        search: &WitnessPlan,
    ) -> LR<()> {
        let name = format!("v{}", dst.0);
        let found = match search.seek {
            Seek::Any => Witnesses::Any(b.let_typed(&name, TypedVal::lit(false))?),
            Seek::Count => Witnesses::Count(b.let_val(&name, StagedVal::i64(0))?),
        };
        let mut cx = self.clone();
        cx.found = Some(found.clone());
        carry(|k| b.block(|b| k.hold(cx.action(b, &search.body))))?;
        let (found, rep) = match &found {
            Witnesses::Any(found) => (found.get().into_val(), Rep::Bool),
            Witnesses::Count(n) => (n.get(), Rep::Int),
        };
        let local = b.let_val("witness", found)?;
        self.bind(dst, local, rep)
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
        let Some(entry) = self.l.vars().entry(edit.var, &edit.key) else {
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
                    self.nest(b, &[domain], Some(until), &step)
                } else {
                    self.plan(b, &plan.bounds, Some(until), &step)
                }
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

    /// The first member of a set held as bits over a listed universe
    fn first(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        set: &CoreVal,
    ) -> LR<Option<(UniverseId, StagedVal)>> {
        let rep = self.rep_of(set)?;
        let Rep::Mask(id) = rep else {
            return Ok(None);
        };
        let x = b.share("set", self.operand(set, &rep)?)?;
        let Some(bits) = Bits::of(&rep, &x, self.u())? else {
            return bug("a mask without words");
        };
        // the check before it rules out the empty set
        Ok(Some((id, bits.first()?)))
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
                    if rep == Rep::Handle {
                        let set = self.operand(set, &Rep::Handle)?;
                        let xs = self.arena(b, ArenaFn::Members, vec![set], None)?;
                        Walked::Whole(b.let_val("dom", xs)?)
                    } else {
                        let domain = self.operand(set, &rep)?;
                        Walked::Set(rep, b.let_val("dom", domain)?)
                    }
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
            Walked::Whole(xs) => {
                let x = self.clone();
                return self.each_at(b, xs.get(), &|b, _, member| {
                    let mut x = x.clone();
                    let local = b.let_val(&format!("v{}", elem.0), member)?;
                    x.bind(*elem, local, Rep::Handle)?;
                    x.nest(b, inner, until, body)
                });
            }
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
        let value = mask.get();
        let Some(bits) = Bits::of(set, &value, self.u())? else {
            return bug("loop without a set domain");
        };
        let go = match until {
            Some(Undecided { acc, open }) => Some(acc.get().eq(StagedVal::bool(open))?),
            None => None,
        };
        let x = self.clone();
        carry(|held| {
            mask::each(b, &bits, go.as_ref(), &value, &mut |b, at| {
                let mut x = x.clone();
                match set.as_set() {
                    Some(SetRep::Mask(id)) => held.hold(x.bind_member(b, *elem, id, at))?,
                    Some(SetRep::Bits(k)) => {
                        let local = b.let_val(&format!("v{}", elem.0), x.member(k, &at)?)?;
                        held.hold(x.bind(*elem, local, scalar_rep(k)))?;
                    }
                    Some(SetRep::Members(_)) | None => {
                        return held.hold(bug("a set of bits without a universe"));
                    }
                }
                held.hold(x.nest(b, inner, until, body))
            })
        })
    }

    /// The member at universe position `i` of kind `k`, in register form
    fn member(&self, k: Kind, i: &StagedVal) -> BuildResult<StagedVal> {
        match k {
            Kind::Bool => i.clone().ne(u64v(0)),
            Kind::Str | Kind::Model | Kind::Symbol => i.clone().cast(Int::U32),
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
        body: &Emission<'_>,
    ) -> LR<()> {
        match prefix.split_first() {
            None => self.slot_body(b, body),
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

    /// A pure rectangular loop with one build per context can resume at its
    /// ordinal. Earlier checks passed on the calls that advanced the cursor.
    /// A guard, nested choice or skipped build would invalidate that mapping
    pub(super) fn seek_product(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        slot: &Emission<'_>,
    ) -> LR<bool> {
        let Emission::Walk(Action::ForEach {
            plan: crate::pipeline::core_ir::LoopPlan::Enumerate(plan),
            body,
        }) = slot
        else {
            return Ok(false);
        };
        let mut end = body.as_ref();
        while let Action::Do(_, rest) = end {
            end = rest;
        }
        if !matches!(end, Action::Generate(Generated::Complete { .. })) {
            return Ok(false);
        }
        let mut axes = Vec::new();
        for bound in &plan.bounds {
            if bound.sort != Sort::Int {
                return Ok(false);
            }
            let (lo, hi) = match &bound.domain {
                Domain::Interval { lo, hi } => (self.int(lo)?, self.int(hi)?),
                Domain::Set(CoreVal::Static(set)) => {
                    let Node::Set(xs) = set.node() else {
                        return Ok(false);
                    };
                    let values = ints(xs);
                    if values.len() != xs.len() {
                        return Ok(false);
                    }
                    let Some((lo, hi)) = dense_axis(&values) else {
                        return Ok(false);
                    };
                    (StagedVal::i64(lo), StagedVal::i64(hi))
                }
                Domain::Set(CoreVal::Dynamic(..)) => return Ok(false),
            };
            axes.push((bound.elem, lo, hi));
        }
        let Some(cursor) = self.cursor.clone() else {
            return bug("a product ordinal outside a build");
        };
        let mut present = StagedVal::bool(true);
        let mut ordinal = cursor.want.get();
        // the first bound varies fastest. Dividing one axis at a time never
        // forms the product, even when it would overflow the cursor
        for (elem, lo, hi) in axes {
            present = present.and(lo.clone().le(hi.clone())?)?;
            let width = hi
                .wrapping_sub(lo.clone())?
                .cast(Int::U64)?
                .wrapping_add(u64v(1))?;
            // a nonempty interval of width zero spans all 2^64 integers
            let full = width.clone().eq(u64v(0))?;
            let divisor = StagedVal::select(full.clone(), u64v(1), width)?;
            let digit = StagedVal::select(
                full.clone(),
                ordinal.clone(),
                ordinal.clone().rem_trunc(divisor.clone())?,
            )?;
            let value = b.let_val("member", lo.wrapping_add(digit.cast(Int::I64)?)?)?;
            self.bind(elem, value, Rep::Int)?;
            ordinal = b
                .let_val(
                    "ordinal",
                    StagedVal::select(full, u64v(0), ordinal.div_trunc(divisor)?)?,
                )?
                .get();
        }
        b.assign_local(&cursor.at, cursor.want.get())?;
        let here = present.and(ordinal.eq(u64v(0))?)?;
        carry(|k| b.if_then(here, |b| k.hold(self.action(b, body))))?;
        Ok(true)
    }

    /// Count each axis once instead of walking a product from its start for every copy
    pub(super) fn slot_body(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        body: &Emission<'_>,
    ) -> LR<()> {
        let repeat = match body {
            Emission::Walk(action) => return self.action(b, action),
            Emission::Packed(repeat) => repeat,
        };
        for read in &repeat.reads {
            self.stmt(b, read)?;
        }
        let cap = TypedVal::lit(u64::from(warpspec_abi::MULT_MAX) + 1);
        let mut copies = TypedVal::lit(u64::from(repeat.copies));
        for &Factor { bound, stmt, cond } in &repeat.factors {
            let count = b.let_typed("matches", TypedVal::lit(0u64))?;
            self.plan(b, std::slice::from_ref(bound), None, &|cx, b| {
                cx.stmt(b, stmt)?;
                let yes = TypedVal::<bool>::from_val(cx.boolean(cond)?)?;
                b.assign_typed(
                    &count,
                    count
                        .get()
                        .wrapping_add(yes.select(TypedVal::lit(1u64), TypedVal::lit(0u64))),
                )?;
                Ok(())
            })?;
            // at most 2^30 times a u32. a later empty factor still makes zero
            let product = b.let_typed("product", copies.wrapping_mul(count.get()))?;
            copies = product
                .get()
                .gt(cap.clone())
                .select(cap.clone(), product.get());
        }
        let copies = b.let_typed("copies", copies)?;
        let wide = copies.get().eq(cap);
        if let Some(cursor) = &self.cursor {
            // a build must name a single ordinal so a random draw proves its whole prefix
            let current = TypedVal::<u64>::from_val(cursor.want.get())?;
            let it = cursor.it.clone();
            return carry(|k| {
                b.if_then(current.clone().lt(copies.get()).into_val(), |b| {
                    let next = current.wrapping_add(TypedVal::lit(1u64));
                    k.hold(self.charge(b, true, next.clone()))?;
                    let more = next.clone().lt(copies.get()).and(!wide.clone());
                    b.assign(
                        it.place().index(u64v(0))?,
                        more.select(next, TypedVal::lit(0u64)).into_val(),
                    )?;
                    k.hold(self.complete(b, repeat.state))?;
                    let count = wide.select(
                        TypedVal::lit(warpspec_abi::MULT_MAX + 1),
                        TypedVal::lit(1u32),
                    );
                    let packed = pack_build(b, TypedVal::lit(warpspec_abi::BUILT), count)?;
                    k.hold(self.ret_build(b, packed.cast::<u64>().into_val()))
                })
            });
        }
        // a buffered search checks invariants only after generation. deliver the first
        // candidate before the fork stop, without materializing the rest of a wide family
        let end = wide.clone().select(TypedVal::lit(1u64), copies.get());
        // all copies are kept. Reserve the family before allocating its first state
        self.charge(b, true, end.clone())?;
        if matches!(self.role, Role::Measure) {
            return carry(|k| b.if_then(wide.into_val(), |b| k.hold(self.stop_measuring(b, true))));
        }
        carry(|k| {
            b.for_range("copy", TypedVal::lit(0u64), end, |b, _| {
                k.hold(self.complete(b, repeat.state))?;
                k.hold(self.emit_charged(b, warpspec_abi::BUILT))
            })?;
            b.if_then(wide.into_val(), |b| {
                k.hold(self.fail_kind(b, FaultKind::EncodingLimit))
            })
        })
    }

    /// Restrict a loop only when its first operation is a total string projection and
    /// an unequal tag contributes nothing. Keep bit positions and the entire body so
    /// later checks, witnesses and uses of both temporaries stay in order
    fn tagged_domain(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        plan: &IterPlan,
        guard: Option<(&[Stmt], TempId)>,
    ) -> LR<Option<(TempId, Walked)>> {
        let Some((stmts, guard)) = guard else {
            return Ok(None);
        };
        let [
            Bound {
                elem,
                domain: Domain::Set(set),
                ..
            },
        ] = plan.bounds.as_slice()
        else {
            return Ok(None);
        };

        let [
            Stmt::Let {
                dst: field,
                sort: Sort::Str,
                def:
                    Def::Expr(CoreExpr::Binary(
                        CoreBinOp::Apply,
                        CoreVal::Dynamic(row, _),
                        CoreVal::Static(key),
                    )),
            },
            Stmt::Let {
                dst: test,
                sort: Sort::Bool,
                def:
                    Def::Expr(CoreExpr::Binary(
                        CoreBinOp::Eq,
                        CoreVal::Dynamic(tag, Sort::Str),
                        CoreVal::Static(value),
                    )),
            },
        ] = stmts
        else {
            return Ok(None);
        };
        if row != elem || field != tag || *test != guard {
            return Ok(None);
        }
        let (Node::Str(name), Node::Str(want)) = (key.node(), value.node()) else {
            return Ok(None);
        };
        let rep = self.rep_of(set)?;
        let Rep::Mask(id) = rep else { return Ok(None) };
        let rows = self.u().universe(id).values();
        let mut hits = Vec::new();
        for (i, member) in rows.iter().enumerate() {
            let Node::Rec(fields) = member.node() else {
                return Ok(None);
            };
            let Some((_, v)) = fields.iter().find(|(n, _)| n == name) else {
                return Ok(None);
            };
            let Node::Str(actual) = v.node() else {
                return Ok(None);
            };
            if actual == want {
                hits.push(i);
            }
        }
        let domain = b.share("domain", self.operand(set, &rep)?)?;
        let selected = mask::positions(hits.into_iter(), mask::words(rows.len()))
            .into_iter()
            .enumerate()
            .map(|(i, bits)| domain.clone().index(u64v(i as u64))?.bit_and(u64v(bits)))
            .collect::<BuildResult<_>>()?;
        let mask = b.let_val("candidates", StagedVal::array(Ty::Int(Int::U64), selected)?)?;
        Ok(Some((*elem, Walked::Set(rep, mask))))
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
                    Some(domain) => self.nest(b, &[domain], None, &step),
                    None => self.plan(b, &plan.bounds, None, &step),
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
            Action::Generate(Generated::Intermediate) => match self.role {
                Role::Search => self.count_generated(b),
                Role::Build | Role::BuildValue => self.emit_charged(b, warpspec_abi::DISABLED),
                Role::Measure => Ok(()),
                Role::Fault
                | Role::LiveAtom(_)
                | Role::InitialView
                | Role::Check(_)
                | Role::Atom(_)
                | Role::Fingerprint
                | Role::Region(_) => bug("intermediate outside a successor walk"),
            },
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
        let Some(Witnesses::Any(found)) = &self.found else {
            return body(b);
        };
        let open = found.get().into_val().logical_not()?;
        carry(|k| b.if_then(open, |b| k.hold(body(b))))
    }

    /// Stores the complete successor `state` in `t`, each value checked to fit its layout, and
    /// counts it as generated
    fn complete(&mut self, b: &mut BlockBuilder<'_, '_>, state: &[CoreVal]) -> LR<()> {
        let Some(t) = self.t.clone() else {
            return bug("a successor outside a slot walk");
        };
        if state.len() != self.l.fields.len() {
            return bug("a successor of another number of variables than the layout's");
        }
        for (i, ((v, field), rep)) in state
            .iter()
            .zip(self.l.fields)
            .zip(self.l.var_reps)
            .enumerate()
        {
            let var = VarId::from_index(i);
            match v {
                CoreVal::Dynamic(id, _) if self.updated(b, &t, *id, i)? => continue,
                CoreVal::Static(c) => {
                    if let Some(words) = self.l.vars().packed(var, c) {
                        for w in words {
                            w.store(b, &t, self.l.words)?;
                        }
                        continue;
                    }
                }
                CoreVal::Dynamic(..) => {}
            }
            self.assign(b, &t, (var, None), (field, rep), v)?;
        }
        self.count_generated(b)?;
        self.generated = true;
        Ok(())
    }

    /// Checks that `v` fits the part `at` of the successor `t` and stores it there
    fn assign(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        at: (VarId, Option<&CanonValue>),
        part: (&Field, &Rep),
        v: &CoreVal,
    ) -> LR<()> {
        let val = self.operand_in(b, v, part.1)?;
        let x = b.let_val(&format!("x{}", at.0.index()), val)?;
        let misfit = |b: &mut BlockBuilder<'_, '_>, fits: StagedVal| self.guard_fail(b, fits, None);
        (self.l.codecs).store(b, (t, &x), at, part, self.u(), &misfit)
    }

    /// Visit just the selected packed slot. An absent key selects none; the Core check
    /// before an application rules that out, while EXCEPT then leaves the base alone
    fn selected(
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

    /// Writes variable `i` of the successor `t` where the temporary `v` is that variable as it
    /// was, whose bits need no check, or with some entries replaced, which alone are checked
    fn updated(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        v: TempId,
        i: usize,
    ) -> LR<bool> {
        match self.l.parts.def(v) {
            Some(Part::Read { var, next: false }) if var.index() == i => {
                self.l.fields[i].copy(b, &t.place(), &self.state()?.get())?;
                Ok(true)
            }
            Some(Part::Update {
                var,
                base,
                key,
                value,
            }) if var.index() == i => {
                if let Some((keys, _)) = self.l.vars().fixed(*var, key) {
                    // every preceding update in this chain replaced this same entry. Its
                    // RHS ran at the original statement, but only the final value must fit
                    self.l.fields[i].copy(b, &t.place(), &self.state()?.get())?;
                    self.selected(b, key, keys, |b, k| {
                        let Some(entry) = self.l.vars().entry(*var, k) else {
                            return bug("missing fixed entry");
                        };
                        if let CoreVal::Dynamic(id, _) = value
                            && let Some(col) = self.l.parts.column(*id)
                        {
                            let Some(cell) = entry.field.entry(entry.rep, col) else {
                                return bug("missing fixed column");
                            };
                            let x = self.operand_in(b, value, cell.rep)?;
                            let fits = cell.field.fits(b, &x, cell.rep, self.u())?;
                            self.guard_fail(b, fits, None)?;
                            return cell.field.store(b, &t.place(), x, cell.rep, self.u());
                        }
                        self.assign(b, t, (*var, Some(k)), (entry.field, entry.rep), value)
                    })?;
                    return Ok(true);
                }
                let CoreVal::Static(key) = key else {
                    return bug("a dynamic update without its fixed domain");
                };
                let Some(entry) = self.l.vars().entry(*var, key) else {
                    return bug("an update of an entry its variable does not pack");
                };
                if !self.updated(b, t, *base, i)? {
                    return bug("an update of another variable");
                }
                let assign = |b: &mut BlockBuilder<'_, '_>| {
                    self.assign(b, t, (*var, Some(key)), (entry.field, entry.rep), value)
                };
                match entry.held(&t.get())? {
                    // a key outside the domain leaves the function as it is
                    Some(held) => carry(|k| b.if_then(held, |b| k.hold(assign(b))))?,
                    None => assign(b)?,
                }
                Ok(true)
            }
            Some(Part::Read { .. } | Part::Update { .. }) | None => Ok(false),
        }
    }

    /// The constraints on a generated successor
    fn judge(&mut self, b: &mut BlockBuilder<'_, '_>, j: &Judge) -> LR<()> {
        match j {
            Judge::Constraint { .. } => bug("initial constraint in a successor walk"),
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

    /// Ends the measured row, whose later candidates the search never reaches where it `fits`
    fn stop_measuring(&self, b: &mut BlockBuilder<'_, '_>, fits: bool) -> LR<()> {
        let Some(meter) = &self.meter else {
            return bug("a measured row without a meter");
        };
        Ok(b.ret(meter.measured(true, fits))?)
    }

    pub(super) fn batch_stop(&self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        if matches!(self.role, Role::Measure) {
            return self.stop_measuring(b, false);
        }
        self.fail_kind(
            b,
            FaultKind::new(
                FaultCause::Trap(warpspec_abi::TrapReason::Capacity),
                FaultStage::Next,
            ),
        )
    }

    fn charge(&self, b: &mut BlockBuilder<'_, '_>, kept: bool, copies: TypedVal<u64>) -> LR<()> {
        let Some(meter) = &self.meter else {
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
        if !matches!(self.role, Role::Search) {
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
        if sink.chunked {
            Ok(b.ret(sink.chunk_result(true, self.meter.as_ref()))?)
        } else {
            Ok(b.ret(sink.count.get().into_val())?)
        }
    }

    /// An emission: the build returns here when the cursor names it, and the search hands
    /// the successor to its sink
    fn emission(&self, b: &mut BlockBuilder<'_, '_>, outcome: u32) -> LR<()> {
        self.charge(b, outcome == warpspec_abi::BUILT, TypedVal::lit(1u64))?;
        self.emit_charged(b, outcome)
    }

    fn emit_charged(&self, b: &mut BlockBuilder<'_, '_>, outcome: u32) -> LR<()> {
        // TLC fingerprints a successor the constraints keep, evaluating its VIEW there
        let keyed = outcome == warpspec_abi::BUILT;
        match self.role {
            Role::Measure => Ok(()),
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
                let code = checks.code(b, self.state()?, t)?;
                carry(|k| {
                    b.if_then(code.clone().ne(StagedVal::u32(0))?, |b| {
                        b.sink_pruned(code)?;
                        k.hold(self.leave_search(b))
                    })
                })
            }
            Role::Build | Role::BuildValue => {
                let Some(c) = &self.cursor else {
                    return bug("a successor outside a slot walk");
                };
                let it = c.it.clone();
                let here = c.at.get().eq(c.want.get())?;
                carry(|k| {
                    b.if_then(here, |b| {
                        if keyed {
                            k.hold(self.view_checks(b))?;
                        }
                        b.assign(
                            it.place().index(u64v(0))?,
                            c.at.get().wrapping_add(u64v(1))?,
                        )?;
                        k.hold(self.ret_build(b, u64v(one(outcome).into())))
                    })
                })?;
                Ok(b.assign_local(&c.at, c.at.get().wrapping_add(u64v(1))?)?)
            }
            Role::Fault
            | Role::LiveAtom(_)
            | Role::InitialView
            | Role::Check(_)
            | Role::Atom(_)
            | Role::Fingerprint
            | Role::Region(_) => bug("a successor outside a slot walk"),
        }
    }

    /// Returns from a slot walk, packing `(ended, t, it)` when the walk is outlined by value
    fn ret_build(&self, b: &mut BlockBuilder<'_, '_>, ended: StagedVal) -> LR<()> {
        match self.role {
            Role::Build => Ok(b.ret(ended)?),
            Role::BuildValue => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                Ok(b.ret(StagedVal::tuple(vec![ended, t.get(), c.it.get()]))?)
            }
            Role::Measure
            | Role::Search
            | Role::Fault
            | Role::LiveAtom(_)
            | Role::InitialView
            | Role::Region(_)
            | Role::Fingerprint
            | Role::Atom(_)
            | Role::Check(_) => bug("a build return outside a slot walk"),
        }
    }

    /// A successor that leaves a variable unassigned, which TLC counts as generated and then
    /// stops on with its error
    fn incomplete(&mut self, b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        match self.role {
            Role::Measure => self.stop_measuring(b, true),
            Role::Search => {
                self.count_generated(b)?;
                b.sink_overflow()?;
                self.leave_search(b)
            }
            Role::Build | Role::BuildValue => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                match &c.mark_site {
                    Some(mark) => b.if_then(mark.get(), |b| {
                        b.assign(
                            t.place().index(u64v(0))?,
                            u64v(warpspec_abi::INCOMPLETE_SITE),
                        )
                    })?,
                    None => b.assign(
                        t.place().index(u64v(0))?,
                        u64v(warpspec_abi::INCOMPLETE_SITE),
                    )?,
                }
                b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                // the host reads an incomplete successor from its site, as an encoding check
                // whose error is TLC's
                self.ret_build(b, stopped(warpspec_abi::FAULT_OVERFLOW))
            }
            Role::Fault
            | Role::LiveAtom(_)
            | Role::InitialView
            | Role::Check(_)
            | Role::Atom(_)
            | Role::Fingerprint
            | Role::Region(_) => bug("a successor outside a slot walk"),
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
                cx.s = Some(self.l.keyed(b, t.clone())?);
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
        self.fail_kind(b, kind)
    }

    /// Stops the walk with `kind`
    fn fail_kind(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind) -> LR<()> {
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

    fn fail_at(&self, b: &mut BlockBuilder<'_, '_>, kind: FaultKind, at: u64) -> LR<()> {
        match &self.role {
            // leave faults to the real walk, in order with earlier candidates
            Role::Measure => self.stop_measuring(b, true),
            // a successor generated before the stop was counted where it was generated
            Role::Search => {
                b.sink_overflow()?;
                self.leave_search(b)
            }
            Role::Build | Role::BuildValue => {
                let (Some(t), Some(c)) = (&self.t, &self.cursor) else {
                    return bug("a build without a successor");
                };
                match &c.mark_site {
                    Some(mark) => b.if_then(mark.get(), |b| {
                        b.assign(t.place().index(u64v(0))?, u64v(at))
                    })?,
                    None => b.assign(t.place().index(u64v(0))?, u64v(at))?,
                }
                b.assign(c.it.place().index(u64v(0))?, u64v(0))?;
                self.ret_build(b, stopped(kind.to_code()))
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
    pub(super) fn fail_code(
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
        if !matches!(self.role, Role::Search | Role::Atom(_)) {
            for kind in others {
                let hit = code.clone().eq(StagedVal::u32(kind.to_code()))?;
                carry(|held| b.if_then(hit, |b| held.hold(self.fail_kind(b, *kind))))?;
            }
        }
        self.fail_kind(b, *last)
    }

    // operands and expressions

    /// The register form of an operand
    fn rep_of(&self, v: &CoreVal) -> LR<Rep> {
        match v {
            CoreVal::Dynamic(t, _) => match self.temps.get(t) {
                Some(held) => Ok(held.rep.clone()),
                None if let Some(Part::Read { var, .. }) = self.l.parts.def(*t) => {
                    Ok(self.l.var_reps[var.index()].clone())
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
        match v {
            CoreVal::Dynamic(t, sort) => match self.temps.get(t) {
                Some(l) => self.coerce_in(b, l.get(), &l.rep, sort, rep),
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => match rep.konst(c, self.u())? {
                Some(x) => Ok(x),
                None => self.l.no(format!("the constant {c} in its use's form")),
            },
        }
    }

    /// Converts a register value `val` of form `from` (and sort `sort`) into `rep`, emitting
    /// statements into `b` for loop-based or handle-based conversions
    fn coerce_in(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        val: StagedVal,
        from: &Rep,
        sort: &Sort,
        rep: &Rep,
    ) -> LR<StagedVal> {
        if from == rep {
            return Ok(val);
        }
        if *sort == Sort::Bottom {
            return Ok(rep.zero(self.u())?);
        }
        let u = self.u();
        match (from, rep) {
            (_, Rep::Handle) => self.interned(b, from, val),
            (Rep::Handle, _) => self.typed(b, val, rep, None),
            (Rep::Members(..), Rep::Set(_) | Rep::Mask(_) | Rep::Members(..)) if matches!(sort, Sort::Set(e) if **e == Sort::Bottom) => {
                Ok(rep.zero(u)?)
            }
            (Rep::Seq(..), Rep::Seq(..) | Rep::Fun(..)) if matches!(sort, Sort::Seq(e) if **e == Sort::Bottom) => {
                Ok(rep.zero(u)?)
            }
            (Rep::Mask(src), Rep::Mask(dst)) => {
                let (bits, inside) = self.remap(b, val, *src, *dst)?;
                if let Some(inside) = inside {
                    self.guard_fail(b, inside, None)?;
                }
                Ok(bits)
            }
            (Rep::Mask(_), Rep::Members(..)) | (Rep::Members(..), Rep::Mask(_)) => {
                let Sort::Set(elem) = sort else {
                    return bug("a set conversion without a member sort");
                };
                let src = b.share("set_src", val)?;
                let out = b.let_val("set_dst", rep.zero(u)?)?;
                let source = self.elem_rep(from)?;
                let target = self.elem_rep(rep)?;
                self.each_value(b, from, &src, &|b, item| {
                    let item = self.coerce_in(b, item, &source, elem, &target)?;
                    self.collect_value(b, &out, rep, &target, item)
                })?;
                Ok(out.get())
            }
            (Rep::Fun(k, fr), Rep::Fun(l, tr)) if k == l => {
                let range = if let Sort::Function { range, .. } = sort {
                    range.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let src = b.share("fun_src", val)?;
                let keys = src.clone().field(0)?;
                let out = b.let_val("fun_dst", rep.zero(u)?)?;
                b.assign(out.place().field(0)?, keys.clone())?;
                carry(|held| {
                    b.for_range_val("key", u64v(0), u64v(u.keys(*k).len() as u64), |b, i| {
                        let present = keys.shift_right(i.clone())?.bit_and(u64v(1))?.ne(u64v(0))?;
                        b.if_then(present, |b| {
                            let item = src.field(1)?.index(i.clone())?;
                            let converted = held.hold(self.coerce_in(b, item, fr, range, tr))?;
                            b.assign(out.place().field(1)?.index(i)?, converted)
                        })
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Members(fr, fcap), Rep::Members(tr, tcap)) => {
                let src = b.share("set_src", val)?;
                let len = b.share("len", src.clone().field(0)?)?;
                if *fcap > *tcap {
                    self.guard_fail(b, len.clone().le(u64v(u64::from(*tcap)))?, None)?;
                }
                let esort = if let Sort::Set(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let out = b.let_val("set_dst", rep.zero(u)?)?;
                b.assign(out.place().field(0)?, len.clone())?;
                carry(|held| {
                    b.for_range_val("i", u64v(0), len, |b, i| {
                        let item = src.clone().field(1)?.index(i.clone())?;
                        let item = held.hold(self.coerce_in(b, item, fr, esort, tr))?;
                        b.assign(out.place().field(1)?.index(i)?, item)
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Seq(te, tspec)) => {
                let src = b.share("seq_src", val)?;
                let len = match fspec.pack {
                    Some(fid) => b.share("len", u.seq_pack(fid).len(&src)?)?,
                    None => b.share("len", src.clone().field(0)?)?,
                };
                if fspec.cap > tspec.cap {
                    self.guard_fail(b, len.clone().le(u64v(u64::from(tspec.cap)))?, None)?;
                }
                if fspec.cap == 0 || tspec.cap == 0 {
                    self.guard_fail(b, len.eq(u64v(0))?, None)?;
                    return Ok(rep.zero(u)?);
                }
                let esort = if let Sort::Seq(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let out = b.let_val("seq_dst", rep.zero(u)?)?;
                if let Some(tid) = tspec.pack {
                    let tpack = u.seq_pack(tid);
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &src, i.clone())?,
                                None => src.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.coerce_in(b, item, fe, esort, te))?;
                            if !tpack.elem.always_fits() {
                                let ok = tpack.elem.fits(&item)?;
                                held.hold(self.guard_fail(b, ok, None))?;
                            }
                            let code = tpack.elem.encode(&item)?;
                            let updated = tpack.push_raw(b, &out.get(), &i, code)?;
                            b.assign_local(&out, updated)
                        })
                    })?;
                } else {
                    b.assign(out.place().field(0)?, len.clone())?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &src, i.clone())?,
                                None => src.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.coerce_in(b, item, fe, esort, te))?;
                            b.assign(out.place().field(1)?.index(i)?, item)
                        })
                    })?;
                }
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Tuple(ts)) if ts.len() <= fspec.cap as usize => {
                let src = b.share("seq_src", val)?;
                let len = match fspec.pack {
                    Some(fid) => u.seq_pack(fid).len(&src)?,
                    None => src.clone().field(0)?,
                };
                self.guard_fail(b, len.eq(u64v(ts.len() as u64))?, None)?;
                let esort = if let Sort::Seq(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let mut parts = Vec::with_capacity(ts.len());
                for (i, tr) in ts.iter().enumerate() {
                    let item = match fspec.pack {
                        Some(fid) => u.seq_pack(fid).get_const(b, &src, i)?,
                        None => src.clone().field(1)?.index(u64v(i as u64))?,
                    };
                    parts.push(self.coerce_in(b, item, fe, esort, tr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Record(fs), Rep::Record(gs))
                if fs.len() == gs.len() && fs.iter().zip(gs).all(|((a, _), (b, _))| a == b) =>
            {
                let field_sorts = sorts::rows(sort)
                    .iter()
                    .find(|row| row.keys().eq(fs.iter().map(|(name, _)| name)));
                let mut parts = Vec::with_capacity(fs.len());
                for (i, ((name, fr), (_, gr))) in fs.iter().zip(gs).enumerate() {
                    let fsort = field_sorts
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce_in(b, val.clone().field(i as u32)?, fr, fsort, gr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Tuple(rs), Rep::Tuple(ts)) if rs.len() == ts.len() => {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, (fr, tr)) in rs.iter().zip(ts).enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce_in(b, val.clone().field(i as u32)?, fr, esort, tr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Record(fs), Rep::Variants(rows)) => {
                if let Some(i) = rows.iter().position(|row| row == from) {
                    return Ok(Rep::variant(rows, i, val, u)?);
                }
                let Some(i) = rows.iter().position(|row| {
                    matches!(row, Rep::Record(gs) if fs.len() == gs.len() && fs.iter().zip(gs).all(|((a, _), (b, _))| a == b))
                }) else {
                    return self.l.no("unknown record shape");
                };
                let coerced = self.coerce_in(b, val, from, sort, &rows[i])?;
                Ok(Rep::variant(rows, i, coerced, u)?)
            }
            // a value of a form the target has no place for is one the state cannot hold
            (Rep::Variants(rows), Rep::Variants(_) | Rep::Record(_)) => {
                let targets = rep.forms();
                let src = b.share("variant", val)?;
                let out = b.let_val("converted", rep.zero(u)?)?;
                for (i, row) in rows.iter().enumerate() {
                    let tag = StagedVal::u32(super::rep::index(i)?);
                    let active = src.clone().field(0)?.eq(tag)?;
                    if !targets.iter().any(|target| target.same_fields(row)) {
                        carry(|held| b.if_then(active, |b| held.hold(self.fail(b, None))))?;
                        continue;
                    }
                    let value = src.clone().field(super::rep::index(i + 1)?)?;
                    carry(|held| {
                        b.if_then(active, |b| {
                            let item = held.hold(self.coerce_in(b, value, row, sort, rep))?;
                            b.assign_local(&out, item)
                        })
                    })?;
                }
                Ok(out.get())
            }
            (Rep::Tuple(rs), Rep::Seq(e, spec)) if rs.len() <= spec.cap as usize => {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce_in(b, val.clone().field(i as u32)?, r, esort, e)?);
                }
                match spec.pack {
                    Some(id) => u
                        .seq_pack(id)
                        .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None)),
                    None => Ok(Rep::seq(e, spec.cap, parts, u)?),
                }
            }
            (Rep::Tuple(rs), Rep::Fun(k @ Keys::Scalar(Kind::Int), e)) => {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce_in(b, val.clone().field(i as u32)?, r, esort, e)?);
                }
                let keys = (1i32..).take(rs.len()).map(|i| Some(self.l.tree.int(i)));
                self.graph_vals(parts, keys, *k, e)
            }
            (Rep::Record(fs), Rep::Fun(k @ Keys::Scalar(Kind::Str), e)) => {
                let field_sorts = if let Sort::Record(map) = sort {
                    Some(map)
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(fs.len());
                for (i, (name, r)) in fs.iter().enumerate() {
                    let fsort = field_sorts
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce_in(b, val.clone().field(i as u32)?, r, fsort, e)?);
                }
                let names = self.l.tree.names();
                let keys = fs.iter().map(|(n, _)| self.l.tree.str(names.get(n)?).ok());
                self.graph_vals(parts, keys, *k, e)
            }
            _ => self.coerce(val, from, sort, rep),
        }
    }

    /// `v` in the register form `rep`; a tuple of one element form is the sequence it is
    fn operand(&self, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        match v {
            CoreVal::Dynamic(t, sort) => match self.temps.get(t) {
                Some(l) => self.coerce(l.get(), &l.rep, sort, rep),
                None => bug("a temporary read before it is bound"),
            },
            CoreVal::Static(c) => match rep.konst(c, self.u())? {
                Some(x) => Ok(x),
                None => self.l.no(format!("the constant {c} in its use's form")),
            },
        }
    }

    /// Converts a register value `val` of form `from` (and sort `sort`) into `rep`
    fn coerce(&self, val: StagedVal, from: &Rep, sort: &Sort, rep: &Rep) -> LR<StagedVal> {
        if from == rep {
            return Ok(val);
        }
        if *sort == Sort::Bottom {
            return Ok(rep.zero(self.u())?);
        }
        match (from, rep) {
            (Rep::Atom(kind), Rep::Atom(Kind::Symbol)) => {
                let models = super::rep::index(self.u().values(Kind::Model).len())?;
                match super::rep::join::symbol_offset(*kind, models) {
                    Some(0) => Ok(val),
                    Some(offset) => Ok(val.wrapping_add(StagedVal::u32(offset))?),
                    None => bug("invalid symbol conversion"),
                }
            }
            (Rep::Members(..), Rep::Set(_) | Rep::Mask(_) | Rep::Members(..)) if matches!(sort, Sort::Set(e) if **e == Sort::Bottom) => {
                Ok(rep.zero(self.u())?)
            }
            (Rep::Seq(..), Rep::Seq(..)) if matches!(sort, Sort::Seq(e) if **e == Sort::Bottom) => {
                Ok(rep.zero(self.u())?)
            }
            (Rep::Record(fs), Rep::Record(gs))
                if fs.len() == gs.len() && fs.iter().zip(gs).all(|((a, _), (b, _))| a == b) =>
            {
                let field_sorts = if let Sort::Record(map) = sort {
                    Some(map)
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(fs.len());
                for (i, ((name, fr), (_, gr))) in fs.iter().zip(gs).enumerate() {
                    let fsort = field_sorts
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(val.clone().field(i as u32)?, fr, fsort, gr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Tuple(rs), Rep::Tuple(ts)) if rs.len() == ts.len() => {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, (fr, tr)) in rs.iter().zip(ts).enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(val.clone().field(i as u32)?, fr, esort, tr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Record(fs), Rep::Variants(rows)) => {
                if let Some(i) = rows.iter().position(|row| row == from) {
                    return Ok(Rep::variant(rows, i, val, self.u())?);
                }
                let Some(i) = rows.iter().position(|row| {
                    matches!(row, Rep::Record(gs) if fs.len() == gs.len() && fs.iter().zip(gs).all(|((a, _), (b, _))| a == b))
                }) else {
                    return self.l.no("unknown record shape");
                };
                let coerced = self.coerce(val, from, sort, &rows[i])?;
                Ok(Rep::variant(rows, i, coerced, self.u())?)
            }
            (Rep::Tuple(rs), Rep::Seq(e, spec))
                if rs.len() <= spec.cap as usize
                    && spec
                        .pack
                        .is_none_or(|id| self.u().seq_pack(id).elem.always_fits()) =>
            {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(val.clone().field(i as u32)?, r, esort, e)?);
                }
                match spec.pack {
                    Some(id) => Ok(self.u().seq_pack(id).pack_elems_pure(&parts)?),
                    None => Ok(Rep::seq(e, spec.cap, parts, self.u())?),
                }
            }
            // a tuple or record is the function on its positions or names, which a
            // function whose domain changes may be
            (Rep::Tuple(rs), Rep::Fun(k @ Keys::Scalar(Kind::Int), e)) => {
                let elem_sorts = if let Sort::Tuple(xs) = sort {
                    Some(xs.as_slice())
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let esort = elem_sorts
                        .and_then(|xs| xs.get(i))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(val.clone().field(i as u32)?, r, esort, e)?);
                }
                let keys = (1i32..).take(rs.len()).map(|i| Some(self.l.tree.int(i)));
                self.graph_vals(parts, keys, *k, e)
            }
            (Rep::Record(fs), Rep::Fun(k @ Keys::Scalar(Kind::Str), e)) => {
                let field_sorts = if let Sort::Record(map) = sort {
                    Some(map)
                } else {
                    None
                };
                let mut parts = Vec::with_capacity(fs.len());
                for (i, (name, r)) in fs.iter().enumerate() {
                    let fsort = field_sorts
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(val.clone().field(i as u32)?, r, fsort, e)?);
                }
                let names = self.l.tree.names();
                let keys = fs.iter().map(|(n, _)| self.l.tree.str(names.get(n)?).ok());
                self.graph_vals(parts, keys, *k, e)
            }
            _ => self
                .l
                .no(format!("a value held as {from:?} used as {rep:?}")),
        }
    }

    /// The function form over `k` of `parts`, which are the values at `keys`
    fn graph_vals(
        &self,
        parts: Vec<StagedVal>,
        keys: impl Iterator<Item = Option<CanonValue>>,
        k: Keys,
        range: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let mut mask = 0u64;
        let mut vals = vec![None; u.keys(k).len()];
        for (part, key) in parts.into_iter().zip(keys) {
            let Some(j) = key.and_then(|key| u.key_index(k, &key)) else {
                return self
                    .l
                    .no("a function on a key no function the model holds has");
            };
            mask |= 1 << j;
            vals[j] = Some(part);
        }
        let mut vals = vals
            .into_iter()
            .map(|v| v.map_or_else(|| range.zero(u), Ok))
            .collect::<BuildResult<Vec<_>>>()?;
        if vals.is_empty() {
            vals.push(range.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            u64v(mask),
            StagedVal::array(range.ty(u), vals)?,
        ]))
    }

    fn pair_rep(&self, a: &CoreVal, b: &CoreVal) -> LR<Rep> {
        let left = self.rep_of(a)?;
        let right = self.rep_of(b)?;
        let fits = |set: &CoreVal, mask: &Rep| -> LR<bool> {
            Ok(match set {
                CoreVal::Static(c) => mask.konst(c, self.u())?.is_some(),
                CoreVal::Dynamic(_, sort) => matches!(sort, Sort::Set(e) if **e == Sort::Bottom),
            })
        };
        match (&left, &right) {
            (Rep::Mask(_), Rep::Members(..)) if fits(b, &left)? => Ok(left),
            (Rep::Members(..), Rep::Mask(_)) if fits(a, &right)? => Ok(right),
            _ => self.common_rep((&sorts::of(a), left), (&sorts::of(b), right)),
        }
    }

    /// A register form that holds both values. One of no sort, such as a member of the empty
    /// sequence, never exists, so its padding takes the form of the other
    fn common_rep(&self, (a, left): (&Sort, Rep), (b, right): (&Sort, Rep)) -> LR<Rep> {
        match (a, b) {
            (Sort::Bottom, _) => Ok(right),
            (_, Sort::Bottom) => Ok(left),
            _ => meet_rep(self.u(), self.l.tree, left, right),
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
            (Kind::Str | Kind::Model | Kind::Symbol, Rep::Atom(j)) if *j == k => {
                Ok((StagedVal::bool(true), v.cast(Int::U64)?))
            }
            (Kind::Model | Kind::Str, Rep::Atom(Kind::Symbol)) => {
                // a symbol of the other kind is absent even when the names match
                let at = v.cast(Int::U64)?;
                let first_string = u64v(self.u().values(Kind::Model).len() as u64);
                let (found, rank) = if k == Kind::Model {
                    (at.clone().lt(first_string)?, at)
                } else {
                    (
                        at.clone().ge(first_string.clone())?,
                        at.wrapping_sub(first_string)?,
                    )
                };
                Ok((found.clone(), StagedVal::select(found, rank, u64v(0))?))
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
        Ok(self.rep_of(f)?.tests_keys())
    }

    /// The sequence domain needs only its length, even when no element is read
    fn sequence_len(&self, f: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        if let Some(Part::Read { var, next }) = self.l.parts.part(f)
            && let Field::Seq { len, .. } = &self.l.fields[var.index()]
        {
            let state = match (next, &self.t) {
                (true, Some(t)) => t,
                (true, None) => return bug("a primed length outside an edge"),
                (false, _) => self.state()?,
            };
            return Ok(match len {
                Some(leaf) => read(state.get(), *leaf)?,
                None => u64v(0),
            });
        }
        let val = self.operand(f, rep)?;
        if let Rep::Seq(_, spec) = rep
            && let Some(id) = spec.pack
        {
            return Ok(self.u().seq_pack(id).len(&val)?);
        }
        Ok(val.field(0)?)
    }

    /// Whether `x` is a key of `f`, which [`Self::tests_keys`] allowed
    fn has_key(&self, b: &mut BlockBuilder<'_, '_>, f: &CoreVal, x: &CoreVal) -> LR<StagedVal> {
        let rep = self.rep_of(f)?;
        if let Rep::Variants(rows) = &rep {
            return self.has_field(b, f, rows, x);
        }
        if let Rep::Seq(..) = rep {
            let i = self.int(x)?;
            let len = self.sequence_len(f, &rep)?.cast(Int::I64)?;
            return Ok(i.clone().ge(StagedVal::i64(1))?.and(i.le(len)?)?);
        }
        if let Rep::Tuple(xs) = &rep {
            let i = self.int(x)?;
            return Ok(i
                .clone()
                .ge(StagedVal::i64(1))?
                .and(i.le(StagedVal::i64(xs.len() as i64))?)?);
        }
        let Rep::Fun(keys, _) = rep else {
            return bug("the keys of a value that is no represented function");
        };
        let held = self.operand(f, &rep)?.field(0)?;
        let (found, at) = self.key_position(b, x, keys)?;
        Ok(found.and(held.shift_right(at)?.bit_and(u64v(1))?.ne(u64v(0))?)?)
    }

    /// Whether the variant record `f` of forms `rows` has the field `x` names
    fn has_field(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        rows: &[Rep],
        x: &CoreVal,
    ) -> LR<StagedVal> {
        // the alternatives each name is a field of
        let mut names: BTreeMap<&str, u64> = BTreeMap::new();
        for (tag, row) in rows.iter().enumerate() {
            let Rep::Record(fields) = row else {
                return bug("a variant that is no record");
            };
            if tag >= 64 {
                return self.l.no("a record of more than 64 alternatives");
            }
            for (name, _) in fields {
                *names.entry(name).or_default() |= 1 << tag;
            }
        }
        let tag = match self.member_of(f) {
            Some((id, at)) => self.u().universe(id).tag(b, &at)?,
            None => self.operand(f, &Rep::Variants(rows.to_vec()))?.field(0)?,
        };
        let tag = b.share("tag", tag.cast(Int::U64)?)?;
        let held = |tags: u64| match tags.count_ones() as usize == rows.len() {
            true => Ok(StagedVal::bool(true)),
            false => u64v(tags)
                .shift_right(tag.clone())?
                .bit_and(u64v(1))?
                .ne(u64v(0)),
        };
        if let CoreVal::Static(c) = x {
            let tags = match c.node() {
                Node::Str(s) => names.get(s.as_str()).copied(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            };
            return Ok(tags.map_or(Ok(StagedVal::bool(false)), held)?);
        }
        let key = b.share("key", self.operand(x, &Rep::Atom(Kind::Str))?)?;
        let mut any = StagedVal::bool(false);
        for (name, tags) in names {
            let hit = key.clone().eq(self.field_rank(name)?)?.and(held(tags)?)?;
            any = b.share("held", any.or(hit)?)?;
        }
        Ok(any)
    }

    /// The value of `e` in the register form `rep`
    fn expr(&self, b: &mut BlockBuilder<'_, '_>, e: &CoreExpr, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        match e {
            CoreExpr::Val(v) => self.operand_in(b, v, rep),
            CoreExpr::ReadVar(x) | CoreExpr::ReadPrime(x) => {
                let state = match (e, &self.t) {
                    (CoreExpr::ReadPrime(_), Some(t)) => t,
                    // the verifier allows a primed read only over an edge, whose end is `t`
                    (CoreExpr::ReadPrime(_), None) => {
                        return bug("a primed read outside an edge");
                    }
                    _ => self.state()?,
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
                self.l.codecs.read(b, state, (*x, None), (f, r), u)
            }
            CoreExpr::Unary(op, v) => match op {
                CoreUnOp::Not => Ok(self.boolean(v)?.logical_not()?),
                CoreUnOp::Neg => Ok(self.int(v)?.wrapping_neg()?),
                CoreUnOp::BitNot => {
                    let x = TypedVal::<i64>::from_val(self.int(v)?)?.cast::<i32>();
                    let distance = x.clone().leading_zeros().wrapping_sub(TypedVal::lit(1));
                    let mask = TypedVal::lit(i32::MAX).wrapping_shr(distance);
                    Ok((!x & mask).cast::<i64>().into_val())
                }
                CoreUnOp::Card => {
                    let r = self.rep_of(v)?;
                    if matches!(r, Rep::Members(..)) {
                        return Ok(self.operand(v, &r)?.field(0)?.cast(Int::I64)?);
                    }
                    let x = b.share("set", self.operand(v, &r)?)?;
                    match Bits::of(&r, &x, u)? {
                        Some(bits) => Ok(bits.count()?),
                        None => self
                            .l
                            .no("Cardinality of a value that is no represented set"),
                    }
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
                            (Rep::Mask(id), _) => {
                                let listed = u.universe(*id);
                                let mut pairs = Vec::new();
                                for (i, key) in u.keys(k).iter().enumerate() {
                                    let Some(at) = listed.position(key) else {
                                        return bug("a function key outside its sort's universe");
                                    };
                                    pairs.push((i, at));
                                }
                                let mask = b.share("keys", mask)?;
                                let count = mask::words(listed.len());
                                let words = mask::moved(&[mask], pairs.into_iter(), count)?;
                                Ok(StagedVal::array(Ty::Int(Int::U64), words)?)
                            }
                            (_, Keys::Scalar(_)) => Ok(mask),
                            (_, Keys::Compound(_)) => bug("a set of compound keys as a mask"),
                        }
                    }
                    ref r @ Rep::Seq(_, spec) => {
                        let cap = spec.cap;
                        let n = b.share("len", self.sequence_len(v, r)?)?;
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
                        // the word and bit each index has in a set of the form asked for
                        let place = |i: CanonValue| match rep.as_set() {
                            Some(SetRep::Mask(id)) => {
                                let at = u.universe(id).position(&i)?;
                                Some((at / 64, at % 64))
                            }
                            Some(SetRep::Bits(_)) => u.index(&i).map(|at| (0, at)),
                            Some(SetRep::Members(_)) | None => None,
                        };
                        let count = match rep.as_set() {
                            Some(SetRep::Mask(id)) => mask::words(u.universe(id).len()),
                            Some(SetRep::Bits(_) | SetRep::Members(_)) | None => 1,
                        };
                        let mut words = vec![u64v(0); count];
                        for j in 1..=u64::from(cap) {
                            let Some((word, bit)) = i32::try_from(j)
                                .ok()
                                .and_then(|j| place(self.l.tree.int(j)))
                            else {
                                return self.l.no("DOMAIN of a sequence past the integers held");
                            };
                            let held =
                                StagedVal::select(u64v(j).le(n.clone())?, u64v(1 << bit), u64v(0))?;
                            words[word] = words[word].clone().bit_or(held)?;
                        }
                        match (rep, words.pop()) {
                            (Rep::Set(_), Some(word)) => Ok(word),
                            (_, last) => {
                                words.extend(last);
                                Ok(StagedVal::array(Ty::Int(Int::U64), words)?)
                            }
                        }
                    }
                    Rep::Handle
                    | Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Mask(_)
                    | Rep::Members(..)
                    | Rep::Tuple(_)
                    | Rep::Record(_) => self
                        .l
                        .no("DOMAIN of a value that is no represented function"),
                },
                CoreUnOp::Len => match self.rep_of(v)? {
                    Rep::Tuple(xs) => Ok(StagedVal::i64(xs.len() as i64)),
                    r @ Rep::Seq(..) => Ok(self.sequence_len(v, &r)?.cast(Int::I64)?),
                    Rep::Handle
                    | Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Mask(_)
                    | Rep::Members(..)
                    | Rep::Record(_)
                    | Rep::Variants(_)
                    | Rep::Fun(..) => self.l.no("Len of a value that is no represented sequence"),
                },
                CoreUnOp::Head => {
                    let vrep = self.rep_of(v)?;
                    match &vrep {
                        Rep::Tuple(rs) => {
                            if rs.is_empty() {
                                return self.l.no("Head of an empty tuple");
                            }
                            let tv = self.operand_in(b, v, &vrep)?;
                            let first = tv.field(0)?;
                            let vsort = sorts::of(v);
                            let first_sort = if let Sort::Tuple(ts) = &vsort
                                && let Some(slot) = ts.first()
                            {
                                slot.clone()
                            } else {
                                sorts::apply(&vsort)
                            };
                            self.coerce_in(b, first, &rs[0], &first_sort, rep)
                        }
                        Rep::Seq(e, spec) => {
                            if spec.cap == 0 {
                                return self.no_part(b, rep);
                            }
                            // the check before it rules out the empty sequence
                            let sv = self.operand_in(b, v, &vrep)?;
                            let head = match spec.pack {
                                Some(id) => u.seq_pack(id).head(b, &sv)?,
                                None => sv.field(1)?.index(u64v(0))?,
                            };
                            self.coerce_in(b, head, e, &sorts::apply(&sorts::of(v)), rep)
                        }
                        Rep::Handle
                        | Rep::Bool
                        | Rep::Int
                        | Rep::Atom(_)
                        | Rep::Set(_)
                        | Rep::Mask(_)
                        | Rep::Members(..)
                        | Rep::Record(_)
                        | Rep::Variants(_)
                        | Rep::Fun(..) => {
                            self.l.no("Head of a value that is no represented sequence")
                        }
                    }
                }
                CoreUnOp::Tail => {
                    let vrep = self.rep_of(v)?;
                    match &vrep {
                        Rep::Tuple(rs) => {
                            if rs.is_empty() {
                                return self.l.no("Tail of an empty tuple");
                            }
                            let tup = self.operand_in(b, v, &vrep)?;
                            let tv = b.share("tup", tup)?;
                            let vsort = sorts::of(v);
                            let slot_sort = |j: usize| -> Sort {
                                if let Sort::Tuple(ts) = &vsort
                                    && let Some(slot) = ts.get(j)
                                {
                                    slot.clone()
                                } else {
                                    sorts::apply(&vsort)
                                }
                            };
                            match rep {
                                Rep::Seq(e, spec) => {
                                    if rs.len() - 1 > spec.cap as usize {
                                        return self
                                            .l
                                            .no("Tail of a tuple longer than its target sequence");
                                    }
                                    let mut parts = Vec::with_capacity(rs.len() - 1);
                                    for (j, r) in rs.iter().enumerate().skip(1) {
                                        let part = tv.clone().field(super::rep::index(j)?)?;
                                        parts.push(self.coerce_in(b, part, r, &slot_sort(j), e)?);
                                    }
                                    match spec.pack {
                                        Some(id) => {
                                            u.seq_pack(id).pack_elems(b, &parts, &|b, ok| {
                                                self.guard_fail(b, ok, None)
                                            })
                                        }
                                        None => Ok(Rep::seq(e, spec.cap, parts, u)?),
                                    }
                                }
                                Rep::Tuple(out_rs) if out_rs.len() == rs.len() - 1 => {
                                    let mut parts = Vec::with_capacity(out_rs.len());
                                    for (j, (r, out_r)) in rs.iter().skip(1).zip(out_rs).enumerate()
                                    {
                                        let part = tv.clone().field(super::rep::index(j + 1)?)?;
                                        parts.push(self.coerce_in(
                                            b,
                                            part,
                                            r,
                                            &slot_sort(j + 1),
                                            out_r,
                                        )?);
                                    }
                                    Ok(StagedVal::tuple(parts))
                                }
                                Rep::Handle
                                | Rep::Bool
                                | Rep::Int
                                | Rep::Atom(_)
                                | Rep::Set(_)
                                | Rep::Mask(_)
                                | Rep::Members(..)
                                | Rep::Tuple(_)
                                | Rep::Record(_)
                                | Rep::Variants(_)
                                | Rep::Fun(..) => self.l.no("Tail in another form"),
                            }
                        }
                        Rep::Seq(e, spec) => {
                            if spec.cap == 0 {
                                return self.no_part(b, rep);
                            }
                            let sv = self.operand_in(b, v, &vrep)?;
                            let tailed = if let Some(id) = spec.pack {
                                u.seq_pack(id).tail(b, &sv)?
                            } else {
                                let s = b.let_val("tail", sv)?;
                                let n = b.share("len", s.get().field(0)?)?;
                                // the check before it rules out the empty sequence, and the length
                                // never wraps whatever it proved
                                b.if_then(n.clone().gt(u64v(0))?, |b| {
                                    let last = b.share("last", n.wrapping_sub(u64v(1))?)?;
                                    b.for_range_val("i", u64v(0), last.clone(), |b, i| {
                                        let val = (s.get().field(1)?)
                                            .index(i.clone().wrapping_add(u64v(1))?)?;
                                        b.assign(s.place().field(1)?.index(i)?, val)
                                    })?;
                                    b.assign(s.place().field(1)?.index(last.clone())?, e.zero(u)?)?;
                                    b.assign(s.place().field(0)?, last)
                                })?;
                                s.get()
                            };
                            self.coerce_in(b, tailed, &vrep, &sorts::of(v), rep)
                        }
                        Rep::Handle
                        | Rep::Bool
                        | Rep::Int
                        | Rep::Atom(_)
                        | Rep::Set(_)
                        | Rep::Mask(_)
                        | Rep::Members(..)
                        | Rep::Record(_)
                        | Rep::Variants(_)
                        | Rep::Fun(..) => {
                            self.l.no("Tail of a value that is no represented sequence")
                        }
                    }
                }
            },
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
            CoreExpr::Set(s) => self.set(b, &s.source, rep),
            CoreExpr::First(domain) => {
                let r = self.rep_of(domain)?;
                if let Rep::Set(k) = r {
                    let x = b.share("set", self.operand(domain, &r)?)?;
                    let Some(bits) = Bits::of(&r, &x, u)? else {
                        return bug("a set of bits without words");
                    };
                    let at = b.share("at", bits.first()?)?;
                    return Ok(self.member(k, &at)?);
                }
                if let Rep::Mask(id) = r {
                    let x = b.share("set", self.operand(domain, &r)?)?;
                    let Some(bits) = Bits::of(&r, &x, u)? else {
                        return bug("a set of bits without words");
                    };
                    let at = b.share("at", bits.first()?)?;
                    let listed = u.universe(id);
                    if listed.rep() != rep {
                        return self.l.no("CHOOSE member in another form than its universe");
                    }
                    return Ok(listed.member(b, &at, u)?);
                }
                let Rep::Members(e, _) = &r else {
                    return self.l.no("CHOOSE over an unplaced set");
                };
                if **e != *rep {
                    return self.l.no("CHOOSE member in another form than its set");
                }
                // the check before it rules out the empty set
                Ok(self.operand(domain, &r)?.field(1)?.index(u64v(0))?)
            }
            CoreExpr::MakeSeq(vs) => match rep {
                Rep::Tuple(rs) if rs.len() == vs.len() => Ok(StagedVal::tuple(
                    vs.iter()
                        .zip(rs)
                        .map(|(v, r)| self.operand_in(b, v, r))
                        .collect::<LR<_>>()?,
                )),
                Rep::Seq(e, spec) if vs.len() <= spec.cap as usize => {
                    let parts: Vec<_> = vs
                        .iter()
                        .map(|v| self.operand_in(b, v, e))
                        .collect::<LR<_>>()?;
                    match spec.pack {
                        Some(id) => u
                            .seq_pack(id)
                            .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None)),
                        None => Ok(Rep::seq(e, spec.cap, parts, u)?),
                    }
                }
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Mask(_)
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
                        parts.push(self.operand_in(b, v, r)?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
                Rep::Handle
                | Rep::Bool
                | Rep::Int
                | Rep::Atom(_)
                | Rep::Set(_)
                | Rep::Mask(_)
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
                let base_val = self.operand_in(b, base, rep)?;
                let f = b.let_val("put", base_val)?;
                let keys = f.get().field(0)?.bit_or(u64v(1 << j))?;
                let val = self.operand_in(b, value, r)?;
                b.assign(f.place().field(1)?.index(u64v(j))?, val)?;
                b.assign(f.place().field(0)?, keys)?;
                Ok(f.get())
            }
            CoreExpr::Convert { value, site } => self.convert(b, value, rep, *site),
            CoreExpr::Arena { op, args, site } => self.on_arena(b, *op, args, *site),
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
        carry(|held| {
            b.for_range_val("i", u64v(0), src.clone().field(0)?, |b, i| {
                let item = src.field(1)?.index(i)?;
                held.hold(self.insert(b, out, rep, item))
            })
        })
    }

    /// Whether some member of the universe of the bit sets of form `set` equals `x`, none where
    /// every value of its form does, and its position
    fn place(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let id = match set.as_set() {
            Some(SetRep::Bits(k)) => {
                let (found, at) = self.position(b, x, k)?;
                // a mixed symbol may name an atom outside this kind
                let sure = matches!(x, CoreVal::Dynamic(_, sort) if Kind::of(sort) == Some(k));
                return Ok(((!sure).then_some(found), at));
            }
            Some(SetRep::Mask(id)) => id,
            Some(SetRep::Members(_)) | None => return bug("a place in a set without bits"),
        };
        if let CoreVal::Static(c) = x {
            return Ok(match self.u().universe(id).position(c) {
                Some(at) => (None, u64v(at as u64)),
                None => (Some(StagedVal::bool(false)), u64v(0)),
            });
        }
        if let Some((held, at)) = self.member_of(x)
            && held == id
        {
            return Ok((None, at));
        }
        let rep = self.rep_of(x)?;
        self.place_form(b, id, &rep, &sorts::of(x), self.operand(x, &rep)?, set)
    }

    /// [`Self::place`] in the universe `id` for the value `x` of form `rep`, taken first to
    /// the form the universe holds such a value in
    fn place_form(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        id: UniverseId,
        rep: &Rep,
        sort: &Sort,
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let listed = self.u().universe(id).rep();
        if rep == listed {
            return self.place_value(b, rep, x, set);
        }
        let target = match (listed, rep) {
            (Rep::Variants(_) | Rep::Record(_), Rep::Variants(rows)) => {
                return self.place_variant(b, id, (rows, sort), x, set);
            }
            (Rep::Variants(rows), _) => rows.iter().find(|row| row.same_fields(rep)),
            _ => Some(listed),
        };
        if let Some(target) = target
            && rep != target
            && let Ok(coerced) = self.coerce(x.clone(), rep, sort, target)
        {
            return self.place_value(b, target, coerced, set);
        }
        self.place_value(b, rep, x, set)
    }

    /// [`Self::place_form`] for a record of any of the forms `rows`. A universe that holds no
    /// record on the fields of one has no place for it
    fn place_variant(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        id: UniverseId,
        (rows, sort): (&[Rep], &Sort),
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let x = b.share("sought", x)?;
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        let held = self.u().universe(id).rep().forms();
        for (i, row) in rows.iter().enumerate() {
            if !held.iter().any(|h| h.same_fields(row)) {
                continue;
            }
            let tag = StagedVal::u32(super::rep::index(i)?);
            let active = x.clone().field(0)?.eq(tag)?;
            let payload = x.clone().field(super::rep::index(i + 1)?)?;
            carry(|held| {
                b.if_then(active, |b| {
                    let (hit, place) =
                        held.hold(self.place_form(b, id, row, &row_sort(sort, row), payload, set))?;
                    b.assign_local(&found, hit.unwrap_or_else(|| StagedVal::bool(true)))?;
                    b.assign_local(&at, place)
                })
            })?;
        }
        Ok((Some(found.get()), at.get()))
    }

    /// [`Self::place`] for the register value `x` of form `rep`
    fn place_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        match set.as_set() {
            Some(SetRep::Bits(_)) => Ok((None, x.cast(Int::U64)?)),
            Some(SetRep::Mask(id)) => match self.u().universe(id).find(b, rep, x, self.u())? {
                Some((found, at)) => Ok((Some(found), at)),
                None => self
                    .l
                    .no("a set member of another form than its universe's"),
            },
            Some(SetRep::Members(_)) | None => bug("a place in a set without bits"),
        }
    }

    /// Adds the member at a place to the bits of `out`, stopping the run where it has none
    fn add(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        (found, at): (Option<StagedVal>, StagedVal),
    ) -> LR<()> {
        if let Some(found) = found {
            self.guard_fail(b, found, None)?;
        }
        Ok(mask::add(b, rep, out, &at)?)
    }

    /// A change of member sort can give the same value a different bit position.
    fn remap(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        value: StagedVal,
        src: UniverseId,
        dst: UniverseId,
    ) -> LR<(StagedVal, Option<StagedVal>)> {
        let u = self.u();
        let source = u.universe(src);
        let target = u.universe(dst);
        let value = b.share("bits", value)?;
        let Some(bits) = Bits::of(&Rep::Mask(src), &value, u)? else {
            return bug("a mask without words");
        };
        let mut pairs = Vec::with_capacity(source.len().min(target.len()));
        super::rep::join::ranks(source.values(), target.values(), |i, j| pairs.push((i, j)));
        let inside = if pairs.len() == source.len() {
            None
        } else {
            let allowed = mask::positions(pairs.iter().map(|&(i, _)| i), bits.words().len());
            let mut fits = StagedVal::bool(true);
            for (word, keep) in bits.words().iter().zip(allowed) {
                fits = fits.and(word.clone().bit_and(u64v(!keep))?.eq(u64v(0))?)?;
            }
            Some(fits)
        };
        let words = mask::moved(bits.words(), pairs.into_iter(), mask::words(target.len()))?;
        Ok((StagedVal::array(Ty::Int(Int::U64), words)?, inside))
    }

    /// The set `v` in the form `rep` of bits, and whether every member of it has one, none
    /// where that is certain
    fn set_bits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        rep: &Rep,
    ) -> LR<(StagedVal, Option<StagedVal>)> {
        let held = self.rep_of(v)?;
        if matches!(v, CoreVal::Dynamic(_, Sort::Set(e)) if **e == Sort::Bottom) {
            return Ok((rep.zero(self.u())?, None));
        }
        if let (Rep::Mask(src), Rep::Mask(dst)) = (&held, rep)
            && src != dst
        {
            return self.remap(b, self.operand(v, &held)?, *src, *dst);
        }
        let (CoreVal::Dynamic(t, sort), Rep::Members(elem, _), Rep::Mask(id)) = (v, &held, rep)
        else {
            return Ok((b.share("bits", self.operand(v, rep)?)?, None));
        };
        let out = b.let_val("bits", rep.zero(self.u())?)?;
        let inside = b.let_val("inside", StagedVal::bool(true))?;
        let add = |b: &mut BlockBuilder<'_, '_>, (found, at): (Option<StagedVal>, StagedVal)| {
            let Some(found) = found else {
                return Ok(mask::add(b, rep, &out, &at)?);
            };
            Ok(b.if_else(
                found,
                |b| mask::add(b, rep, &out, &at),
                |b| b.assign_local(&inside, StagedVal::bool(false)),
            )?)
        };
        match self.listed.get(t) {
            Some(xs) => {
                for x in xs.iter() {
                    let at = self.place(b, x, rep)?;
                    add(b, at)?;
                }
            }
            None => self.each_value(b, &held, &self.operand(v, &held)?, &|b, x| {
                let at = self.place_form(b, *id, elem, &sorts::elem(sort), x, rep)?;
                add(b, at)
            })?,
        }
        Ok((out.get(), Some(inside.get())))
    }

    /// Puts the value of `x` in the set `out`
    fn collect(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        x: &CoreVal,
    ) -> LR<()> {
        match rep {
            Rep::Members(e, _) => {
                let item = self.operand_in(b, x, e)?;
                return self.insert(b, out, rep, item);
            }
            // a set held whole is gathered in the buffer `out` names
            Rep::Handle => {
                let x = self.operand_in(b, x, rep)?;
                return Ok(b.arena_stmt(ArenaFn::VecPush, vec![out.get(), x])?);
            }
            Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Seq(..) => {}
        }
        let at = self.place(b, x, rep)?;
        self.add(b, out, rep, at)
    }

    /// Puts the register value `x` of form `elem` in the set `out`
    fn collect_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        elem: &Rep,
        x: StagedVal,
    ) -> LR<()> {
        if let Rep::Members(..) = rep {
            return self.insert(b, out, rep, x);
        }
        let at = self.place_value(b, elem, x, rep)?;
        self.add(b, out, rep, at)
    }

    /// The form of a member of a set of form `rep`
    fn elem_rep(&self, rep: &Rep) -> LR<Rep> {
        match rep.as_set() {
            Some(SetRep::Members(e)) => Ok(e.clone()),
            Some(SetRep::Bits(k)) => Ok(scalar_rep(k)),
            Some(SetRep::Mask(id)) => Ok(self.u().universe(id).rep().clone()),
            None => bug("a member of a value that is no represented set"),
        }
    }

    /// Runs `body` on each member of the set `x` of form `rep`, in order
    fn each_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: &StagedVal,
        body: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<()> {
        let u = self.u();
        if let Rep::Members(..) = rep {
            return carry(|held| {
                b.for_range_val("i", u64v(0), x.clone().field(0)?, |b, i| {
                    held.hold(body(b, x.clone().field(1)?.index(i)?))
                })
            });
        }
        let Some(bits) = Bits::of(rep, x, u)? else {
            return bug("the members of a value that is no represented set");
        };
        carry(|held| {
            mask::each(b, &bits, None, x, &mut |b, at| {
                let member = match rep.as_set() {
                    Some(SetRep::Mask(id)) => u.universe(id).member(b, &at, u)?,
                    Some(SetRep::Bits(k)) => self.member(k, &at)?,
                    Some(SetRep::Members(_)) | None => {
                        return held.hold(bug("a set of bits without a universe"));
                    }
                };
                held.hold(body(b, member))
            })
        })
    }

    fn set(&self, b: &mut BlockBuilder<'_, '_>, source: &SetSource, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        if *rep == Rep::Handle {
            let out = self.buffer(b)?;
            match source {
                SetSource::Listed(xs) => {
                    xs.iter().try_for_each(|x| self.collect(b, &out, rep, x))?
                }
                SetSource::Comprehension { kind, plan, body } => {
                    self.comprehend(b, (*kind, plan, body), &out, rep)?;
                }
                SetSource::Image { base, graph } => self.images(b, (base, graph), &out, rep)?,
                SetSource::Combine(..) | SetSource::Flatten(_) | SetSource::Power(_) => {
                    return bug("an operation on sets held whole outside the arena");
                }
            }
            return self.arena(b, ArenaFn::SetOfVec, vec![out.get()], None);
        }
        let elem = self.elem_rep(rep)?;
        if let SetSource::Combine(op, x, y) = source
            && !matches!(rep, Rep::Members(..))
        {
            let (left, left_in) = self.set_bits(b, x, rep)?;
            if let (Some(inside), SetOp::Union | SetOp::Difference) = (&left_in, op) {
                self.guard_fail(b, inside.clone(), None)?;
            }
            let (right, right_in) = self.set_bits(b, y, rep)?;
            if let (Some(inside), SetOp::Union) = (&right_in, op) {
                self.guard_fail(b, inside.clone(), None)?;
            }
            if let (Some(a), Some(c), SetOp::Intersect) = (left_in, right_in, op) {
                let inside = a.or(c)?;
                self.guard_fail(b, inside, None)?;
            }
            let (Some(left), Some(right)) = (Bits::of(rep, &left, u)?, Bits::of(rep, &right, u)?)
            else {
                return bug("a set of bits without words");
            };
            let joined = left.zip(right, |x, y| match op {
                SetOp::Union => x.bit_or(y),
                SetOp::Intersect => x.bit_and(y),
                SetOp::Difference => x.bit_and(y.bit_not()?),
            })?;
            return Ok(joined.held()?);
        }
        if let SetSource::Image { base, graph } = source
            && let Some(moved) = self.moved_image(b, base, graph, rep)?
        {
            return Ok(moved);
        }
        let e = &elem;
        let out = b.let_val("set", rep.zero(u)?)?;
        match source {
            SetSource::Image { base, graph } => self.images(b, (base, graph), &out, rep)?,
            SetSource::Listed(xs) => {
                for x in xs {
                    self.collect(b, &out, rep, x)?;
                }
            }
            SetSource::Combine(op, x, y) => {
                let lv = self.operand_in(b, x, rep)?;
                let left = b.let_val("left", lv)?;
                let rv = self.operand_in(b, y, rep)?;
                let right = b.let_val("right", rv)?;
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
                if self.elem_rep(&r)? != *rep {
                    return self.l.no("a union of sets of another form than its own");
                }
                let family = b.let_val("sets", self.operand(v, &r)?)?;
                self.each_value(b, &r, &family.get(), &|b, set| {
                    if let Rep::Members(..) = rep {
                        return self.extend(b, &out, rep, set);
                    }
                    let set = b.share("part", set)?;
                    let sofar = out.get();
                    let (Some(x), Some(y)) = (Bits::of(rep, &sofar, u)?, Bits::of(rep, &set, u)?)
                    else {
                        return bug("a set of bits without words");
                    };
                    let joined = x.zip(y, |x, y| x.bit_or(y))?.held()?;
                    Ok(b.assign_local(&out, joined)?)
                })?;
            }
            SetSource::Power(v) => {
                // each subset is a mask over the base's members, listed first
                let base = b.let_val("base", self.operand(v, e)?)?;
                let r = self.elem_rep(e)?;
                let cap = u64::from(POWER_ROOM);
                let listed = b.let_val("listed", StagedVal::fill(r.zero(u)?, cap))?;
                let n = b.let_val("n", u64v(0))?;
                self.each_value(b, e, &base.get(), &|b, x| {
                    self.guard_fail(b, n.get().lt(u64v(cap))?, None)?;
                    b.assign(listed.place().index(n.get())?, x)?;
                    Ok(b.assign_local(&n, n.get().wrapping_add(u64v(1))?)?)
                })?;
                carry(|held| {
                    let end = u64v(1).shift_left(n.get())?;
                    b.for_range_val("mask", u64v(0), end, |b, mask| {
                        let part = b.let_val("subset", e.zero(u)?)?;
                        b.for_range_val("j", u64v(0), n.get(), |b, j| {
                            let present =
                                mask.shift_right(j.clone())?.bit_and(u64v(1))?.ne(u64v(0))?;
                            b.if_then(present, |b| {
                                let x = listed.get().index(j)?;
                                held.hold(self.collect_value(b, &part, e, &r, x))
                            })
                        })?;
                        held.hold(self.collect_value(b, &out, rep, e, part.get()))
                    })
                })?;
            }
            SetSource::Comprehension { kind, plan, body } => {
                self.comprehend(b, (*kind, plan, body), &out, rep)?;
            }
        }
        Ok(out.get())
    }

    /// The image of the bits of `base` under `graph` as the bits of a set of form `rep`, none
    /// where either set is held otherwise or a value has no bit
    fn moved_image(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        base: &CoreVal,
        graph: &[(CanonValue, CanonValue)],
        rep: &Rep,
    ) -> LR<Option<StagedVal>> {
        let u = self.u();
        let held = self.rep_of(base)?;
        let bit = |rep: &Rep, v: &CanonValue| match rep.as_set()? {
            SetRep::Bits(k) => (Kind::of_value(v) == Some(k)).then(|| u.index(v)).flatten(),
            SetRep::Mask(id) => u.universe(id).position(v),
            SetRep::Members(_) => None,
        };
        let pairs = (graph.iter())
            .map(|(x, y)| Some((bit(&held, x)?, bit(rep, y)?)))
            .collect::<Option<Vec<_>>>();
        let zero = rep.zero(u)?;
        let (Some(mut pairs), Some(into)) = (pairs, Bits::of(rep, &zero, u)?) else {
            return Ok(None);
        };
        pairs.sort_unstable();
        let value = b.share("bits", self.operand(base, &held)?)?;
        let Some(bits) = Bits::of(&held, &value, u)? else {
            return Ok(None);
        };
        let words = mask::moved(bits.words(), pairs.into_iter(), into.words().len())?;
        Ok(Some(into.replaced(words).held()?))
    }

    /// Puts what `graph` gives each member of `base` in the set `out`
    fn images(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (base, graph): (&CoreVal, &[(CanonValue, CanonValue)]),
        out: &StagedLocal,
        rep: &Rep,
    ) -> LR<()> {
        for (x, y) in graph {
            let held = self.binary(b, CoreBinOp::In, &CoreVal::Static(x.clone()), base)?;
            carry(|k| {
                b.if_then(held, |b| {
                    k.hold(self.collect(b, out, rep, &CoreVal::Static(y.clone())))
                })
            })?;
        }
        Ok(())
    }

    /// Puts every member a comprehension makes in the set `out`
    fn comprehend(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (kind, plan, body): (Collect, &IterPlan, &Block),
        out: &StagedLocal,
        rep: &Rep,
    ) -> LR<()> {
        self.clone().plan(b, &plan.bounds, None, &|cx, b| {
            cx.block_then(b, body, &|cx, b, v| match kind {
                Collect::Map => cx.collect(b, out, rep, v),
                Collect::Filter => {
                    let bound = &plan.bounds[0];
                    let x = CoreVal::Dynamic(bound.elem, bound.sort.clone());
                    let keep = cx.boolean(v)?;
                    carry(|held| b.if_then(keep, |b| held.hold(cx.collect(b, out, rep, &x))))
                }
            })
        })
    }

    /// Whether `x` and `y` are one member of a listed universe, none where the walk knows no
    /// position of both
    fn same_member(&self, x: &CoreVal, y: &CoreVal) -> LR<Option<StagedVal>> {
        Ok(match (self.member_of(x), self.member_of(y), x, y) {
            (Some((i, a)), Some((j, c)), ..) if i == j => Some(a.eq(c)?),
            (Some((i, at)), None, _, CoreVal::Static(c))
            | (None, Some((i, at)), CoreVal::Static(c), _) => {
                match self.u().universe(i).position(c) {
                    Some(p) => Some(at.eq(u64v(p as u64))?),
                    None => None,
                }
            }
            _ => None,
        })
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
                for operand in [x, y] {
                    if let CoreVal::Dynamic(id, _) = operand
                        && let Some(edit) = self.l.parts.edits.get(id)
                    {
                        let Some(entry) = self.l.vars().entry(edit.var, &edit.key) else {
                            return bug("missing compared sequence entry");
                        };
                        let value = if *id == edit.update {
                            self.operand_in(b, &edit.value, entry.rep)?
                        } else {
                            self.operand_in(b, operand, entry.rep)?
                        };
                        let s = self.state()?.get();
                        let other = match (edit.next, &self.t) {
                            (true, Some(t)) => t.get(),
                            (true, None) => return bug("an edge comparison without a successor"),
                            (false, _) => s.clone(),
                        };
                        let same = edit.equal(b, self.l.vars(), s, other, value)?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                }
                // both sides in one form, or declined: a constant with no form there is no
                // proof that the values differ
                let packed = match self.l.parts.compared(self.l.vars(), x, y) {
                    Some(c) => {
                        let t = self.t.as_ref().map(|t| t.get());
                        c.emit(b, &self.state()?.get(), t.as_ref(), self.l.words)?
                    }
                    None => None,
                };
                if let Some(same) = match packed {
                    Some(same) => Some(same),
                    None => self.same_member(x, y)?,
                } {
                    return Ok(match op == O::Eq {
                        true => same,
                        false => same.logical_not()?,
                    });
                }
                if let (Ok(rx), Ok(ry)) = (self.rep_of(x), self.rep_of(y)) {
                    let is_empty_seq = |v: &CoreVal| matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Seq(xs) if xs.is_empty()));
                    let empty_cmp = match (&rx, &ry) {
                        (Rep::Seq(_, spec), _) if is_empty_seq(y) => Some((x, &rx, *spec)),
                        (_, Rep::Seq(_, spec)) if is_empty_seq(x) => Some((y, &ry, *spec)),
                        _ => None,
                    };
                    if let Some((sv_in, srep, spec)) = empty_cmp {
                        let sv = self.operand_in(b, sv_in, srep)?;
                        let len = match spec.pack {
                            Some(id) => self.u().seq_pack(id).len(&sv)?,
                            None => sv.field(0)?,
                        };
                        let same = len.eq(u64v(0))?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                    for (seq, sr, tuple, tr) in [(x, &rx, y, &ry), (y, &ry, x, &rx)] {
                        let Some(cmp) = PackedTuple::new(sr, tr, self.u()) else {
                            continue;
                        };
                        let sv = self.operand_in(b, seq, sr)?;
                        let sv = b.share("eq_seq", sv)?;
                        let tv = self.operand_in(b, tuple, tr)?;
                        let tv = b.share("eq_tup", tv)?;
                        let same = cmp.equal(b, &sv, &tv, self.u())?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                }
                let r = self.pair_rep(x, y)?;
                let r_eq = if let Rep::Mask(_) = &r {
                    // a member outside the universe is in no set held as bits
                    let (left, x_in) = self.set_bits(b, x, &r)?;
                    let (right, y_in) = self.set_bits(b, y, &r)?;
                    let same = eq(b, &r, &left, &right, self.u())?;
                    [x_in, y_in]
                        .into_iter()
                        .flatten()
                        .try_fold(same, StagedVal::and)?
                } else {
                    let (left, right) = (self.operand_in(b, x, &r)?, self.operand_in(b, y, &r)?);
                    eq(b, &r, &left, &right, self.u())?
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
            O::Bit(op) => {
                use crate::pipeline::types::BitOp;
                let x = TypedVal::<i64>::from_val(self.int(x)?)?.cast::<u32>();
                let y = TypedVal::<i64>::from_val(self.int(y)?)?.cast::<u32>();
                let bits = match op {
                    BitOp::And => x & y,
                    BitOp::Or => x | y,
                    BitOp::Xor => x ^ y,
                    BitOp::ShiftRight => x.wrapping_shr(y),
                };
                // even a shift by a multiple of 32 must return a signed IntValue
                Ok(bits.cast::<i32>().cast::<i64>().into_val())
            }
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
                if let (Rep::Mask(id), Some((held, at))) = (&r, self.member_of(x))
                    && held == *id
                {
                    return Ok(mask::has(&r, self.operand(y, &r)?, &at)?);
                }
                if let Rep::Members(e, _) = &r {
                    let elem_sort = if let Sort::Set(es) = sorts::of(y) {
                        *es
                    } else {
                        Sort::Dynamic
                    };
                    let held = (&elem_sort, (**e).clone());
                    let cmp = self.common_rep((&sorts::of(x), self.rep_of(x)?), held)?;
                    let item = self.operand_in(b, x, &cmp)?;
                    let sv = self.operand_in(b, y, &r)?;
                    let set = b.let_val("haystack", sv)?;
                    if cmp == **e {
                        return self.contains(b, &set, &item, e);
                    }
                    let found = b.let_val("found", StagedVal::bool(false))?;
                    carry(|held| {
                        b.for_range_val("j", u64v(0), set.get().field(0)?, |b, j| {
                            let current = set.get().field(1)?.index(j)?;
                            let current =
                                held.hold(self.coerce_in(b, current, e, &elem_sort, &cmp))?;
                            let same = eq(b, &cmp, &current, &item, self.u())?;
                            b.if_then(same, |b| {
                                b.assign_local(&found, StagedVal::bool(true))?;
                                b.break_loop()
                            })
                        })
                    })?;
                    return Ok(found.get());
                }
                if !matches!(r, Rep::Set(_) | Rep::Mask(_)) {
                    return self
                        .l
                        .no("membership in a value that is no represented set");
                }
                let set = self.operand(y, &r)?;
                let (found, at) = self.place(b, x, &r)?;
                let held = mask::has(&r, set, &at)?;
                match found {
                    Some(found) => Ok(found.and(held)?),
                    None => Ok(held),
                }
            }
            O::SubsetEq => {
                let r = self.pair_rep(x, y)?;
                if let Rep::Members(e, _) = &r {
                    let lv = self.operand_in(b, x, &r)?;
                    let left = b.let_val("left", lv)?;
                    let rv = self.operand_in(b, y, &r)?;
                    let right = b.let_val("right", rv)?;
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
                let (left, inside) = self.set_bits(b, x, &r)?;
                // a member of the right side outside the universe is in no left side
                let (right, _) = self.set_bits(b, y, &r)?;
                match (
                    Bits::of(&r, &left, self.u())?,
                    Bits::of(&r, &right, self.u())?,
                ) {
                    (Some(x), Some(y)) => {
                        let within = x.zip(y, |x, y| x.bit_and(y.bit_not()?))?.none()?;
                        Ok(inside.into_iter().try_fold(within, StagedVal::and)?)
                    }
                    _ => self
                        .l
                        .no("\\subseteq of values that are no represented sets"),
                }
            }
            O::And => Ok(self.boolean(x)?.and(self.boolean(y)?)?),
            O::Or => Ok(self.boolean(x)?.or(self.boolean(y)?)?),
            O::Apply | O::Pow | O::Range | O::Append | O::Concat => {
                self.l.no(format!("{op:?} of values computed at run time"))
            }
        }
    }

    fn selected_read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        k: &CoreVal,
        rep: &Rep,
        column: Option<&CanonValue>,
    ) -> LR<StagedVal> {
        let Some(part) = self.l.parts.part(f) else {
            return bug("missing fixed source");
        };
        let (var, next) = match part {
            Part::Update { value, .. } => return self.operand_in(b, value, rep),
            Part::Read { var, next } => (*var, *next),
        };
        let Some((keys, _)) = self.l.vars().fixed(var, k) else {
            return bug("missing fixed domain");
        };
        let state = match (next, &self.t) {
            (true, Some(t)) => t,
            (true, None) => return bug("a primed read outside an edge"),
            (false, _) => self.state()?,
        };
        let x = b.let_val("selected", rep.zero(self.u())?)?;
        self.selected(b, k, keys, |b, key| {
            let Some(entry) = self.l.vars().entry(var, key) else {
                return bug("missing fixed entry");
            };
            let entry = match column {
                Some(col) => match entry.field.entry(entry.rep, col) {
                    Some(cell) => cell,
                    None => return bug("missing fixed column"),
                },
                None => entry,
            };
            let v = entry.field.read(b, &state.get(), rep, self.u())?;
            Ok(b.assign_local(&x, v)?)
        })?;
        Ok(x.get())
    }

    fn apply(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &CoreVal,
        k: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        if let CoreVal::Dynamic(id, _) = f
            && self.l.parts.column(*id).is_some()
        {
            return self.operand_in(b, f, rep);
        }
        if let Some(part) = self.l.parts.part(f)
            && let Some((_, range)) = self.l.vars().fixed(part.var(), k)
            && range == rep
            && (matches!(part, Part::Read { .. })
                || matches!(part, Part::Update { key, .. }
                if key == k && matches!(f, CoreVal::Dynamic(id, _) if self.l.parts.stays_packed(*id))))
        {
            return self.selected_read(b, f, k, rep, None);
        }
        if let (Some(Part::Read { var, next }), CoreVal::Static(key)) = (self.l.parts.part(f), k)
            && let Some(entry) = self.l.vars().entry(*var, key)
            && entry.rep == rep
        {
            let state = match (next, &self.t) {
                (true, Some(t)) => t,
                (true, None) => return bug("a primed read outside an edge"),
                (false, _) => self.state()?,
            };
            let part = (entry.field, rep);
            return self.l.codecs.read(b, state, (*var, Some(key)), part, u);
        }
        if let (Some((id, at)), CoreVal::Static(key)) = (self.member_of(f), k)
            && let Node::Str(name) = key.node()
            && let Some(x) = u.universe(id).field(b, name.as_str(), rep, &at, u)?
        {
            return Ok(x);
        }
        let fr = self.rep_of(f)?;
        let fv = b.share("base", self.operand(f, &fr)?)?;
        match &fr {
            Rep::Fun(kind, r) => {
                if **r != *rep {
                    return self.l.no("a function's value in another form");
                }
                if self.u().keys(*kind).is_empty() {
                    return self.no_part(b, rep);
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
                    let i = self.int(k)?;
                    let mut parts = Vec::with_capacity(rs.len());
                    for (j, r) in rs.iter().enumerate() {
                        let here = i.clone().eq(StagedVal::i64(j as i64 + 1))?;
                        parts.push((here, r, fv.clone().field(super::rep::index(j)?)?));
                    }
                    self.one_of(b, parts, rep)
                }
            },
            Rep::Seq(e, spec) => {
                if spec.cap == 0 {
                    return self.no_part(b, rep);
                }
                if **e != *rep {
                    return self.l.no("a sequence's element in another form");
                }
                // the check before the application rules out a position past the length, and
                // the index stays in bounds whatever the check proved
                let i = self.int(k)?;
                let inside = i
                    .clone()
                    .ge(StagedVal::i64(1))?
                    .and(i.clone().le(StagedVal::i64(i64::from(spec.cap)))?)?;
                let idx = StagedVal::select(
                    inside,
                    i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                    u64v(0),
                )?;
                match spec.pack {
                    Some(id) => Ok(self.u().seq_pack(id).get(b, &fv, idx)?),
                    None => Ok(fv.field(1)?.index(idx)?),
                }
            }
            Rep::Variants(rows) => {
                let CoreVal::Static(key) = k else {
                    return self.l.no("a variant field chosen at run time");
                };
                let mut fields = Vec::with_capacity(rows.len());
                for (tag, row) in rows.iter().enumerate() {
                    let Rep::Record(fs) = row else {
                        return bug("non-record variant");
                    };
                    if let Some(i) = field_index(fs, key) {
                        let here =
                            (fv.clone().field(0)?).eq(StagedVal::u32(super::rep::index(tag)?))?;
                        let field = fv
                            .clone()
                            .field(super::rep::index(tag + 1)?)?
                            .field(super::rep::index(i)?)?;
                        fields.push((here, &fs[i].1, field));
                    }
                }
                self.one_of(b, fields, rep)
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
                        let mut fields = Vec::with_capacity(fs.len());
                        for (i, (name, r)) in fs.iter().enumerate() {
                            let here = key.clone().eq(self.field_rank(name)?)?;
                            fields.push((here, r, fv.clone().field(super::rep::index(i)?)?));
                        }
                        self.one_of(b, fields, rep)
                    }
                }
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..) => self
                .l
                .no("an application of a value that is no represented function"),
        }
    }

    /// Reads a part of a function or sequence whose form holds none. The specializer checks
    /// the domain or the length before every such read, and that check always fails here, so
    /// this dead branch stops the walk rather than give a zero for a part that does not exist
    fn no_part(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep) -> LR<StagedVal> {
        self.fail(b, None)?;
        Ok(rep.zero(self.u())?)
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
        let base_val = self.operand_in(b, base, rep)?;
        let fv = b.share("base", base_val)?;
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
                let v = self.operand_in(b, value, r)?;
                b.if_then(present, |b| b.assign(f.place().field(1)?.index(idx)?, v))?;
                Ok(f.get())
            }
            Rep::Tuple(rs) => match key {
                CoreVal::Static(c) => match c.node() {
                    Node::Int(i) if i >= 1 && (i as usize) <= rs.len() => {
                        let j = i as usize - 1;
                        let v = self.operand_in(b, value, &rs[j])?;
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
                                let val = self.operand_in(b, value, r)?;
                                slot.insert(b.share("replacement", val)?)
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
            Rep::Seq(e, spec) => {
                // a position outside the domain leaves the sequence as it is
                let s = b.let_val("ex", fv)?;
                let i = self.int(key)?;
                if let Some(id) = spec.pack {
                    let pack = self.u().seq_pack(id);
                    let n = pack.len(&s.get())?.cast(Int::I64)?;
                    let inside = i.clone().ge(StagedVal::i64(1))?.and(i.clone().le(n)?)?;
                    let inside = b.share("inside", inside)?;
                    let v = self.operand_in(b, value, e)?;
                    let idx = StagedVal::select(
                        inside.clone(),
                        i.wrapping_sub(StagedVal::i64(1))?.cast(Int::U64)?,
                        u64v(0),
                    )?;
                    carry(|held| {
                        b.if_then(inside, |b| {
                            if !pack.elem.always_fits() {
                                let ok = pack.elem.fits(&v)?;
                                held.hold(self.guard_fail(b, ok, None))?;
                            }
                            let code = pack.elem.encode(&v)?;
                            let updated = pack.set_raw(b, &s.get(), idx, code)?;
                            b.assign_local(&s, updated)
                        })
                    })?;
                    return Ok(s.get());
                }
                let n = s.get().field(0)?.cast(Int::I64)?;
                let inside = i.clone().ge(StagedVal::i64(1))?.and(i.clone().le(n)?)?;
                let inside = b.share("inside", inside)?;
                let v = self.operand_in(b, value, e)?;
                if spec.cap > 0 {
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
                        let v = self.operand_in(b, value, &fs[j].1)?;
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
                                let val = self.operand_in(b, value, r)?;
                                slot.insert(b.share("replacement", val)?)
                            }
                        };
                        let hit = key.clone().eq(self.field_rank(name)?)?;
                        parts.push(StagedVal::select(hit, v.clone(), old)?);
                    }
                    Ok(StagedVal::tuple(parts))
                }
            },
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..) => self
                .l
                .no("EXCEPT on a value that is no represented function"),
        }
    }
}

impl Ctx<'_> {
    /// `Append(x, y)`: a sequence one longer, which stops with an encoding error past the
    /// longest a register holds
    fn append(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        y: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let Rep::Seq(e, spec) = rep else {
            return self.l.no("Append in another form");
        };
        let sv = self.operand_in(b, x, rep)?;
        if let Some(id) = spec.pack {
            let yv = self.operand_in(b, y, e)?;
            return self
                .u()
                .seq_pack(id)
                .append(b, &sv, &yv, &|b, ok| self.guard_fail(b, ok, None));
        }
        let s = b.let_val("app", sv)?;
        let n = b.share("len", s.get().field(0)?)?;
        self.guard_fail(b, n.clone().lt(u64v(u64::from(spec.cap)))?, None)?;
        if spec.cap > 0 {
            let yv = self.operand_in(b, y, e)?;
            b.assign(s.place().field(1)?.index(n.clone())?, yv)?;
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
        let Rep::Seq(_, spec) = rep else {
            return self.l.no("\\o in another form");
        };
        let lv = self.operand_in(b, x, rep)?;
        let rv = self.operand_in(b, y, rep)?;
        if let Some(id) = spec.pack {
            return self
                .u()
                .seq_pack(id)
                .concat(b, &lv, &rv, &|b, ok| self.guard_fail(b, ok, None));
        }
        let out = b.let_val("cat", lv)?;
        let right = b.let_val("cat_r", rv)?;
        let m = b.share("len", out.get().field(0)?)?;
        let n = b.share("more", right.get().field(0)?)?;
        let total = b.share("total", m.clone().wrapping_add(n.clone())?)?;
        self.guard_fail(b, total.clone().le(u64v(u64::from(spec.cap)))?, None)?;
        if spec.cap > 0 {
            b.for_range_val("i", u64v(0), n, |b, i| {
                let v = right.get().field(1)?.index(i.clone())?;
                b.assign(out.place().field(1)?.index(m.clone().wrapping_add(i)?)?, v)
            })?;
        }
        b.assign(out.place().field(0)?, total)?;
        Ok(out.get())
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

/// TLC's order on the domains of two functions over one list of keys
pub(super) fn bitmask_less(x: StagedVal, y: StagedVal, u: &Universes) -> LR<StagedVal> {
    let rep = Rep::Set(Kind::Int);
    match (Bits::of(&rep, &x, u)?, Bits::of(&rep, &y, u)?) {
        (Some(x), Some(y)) => Ok(x.less(y)?),
        _ => bug("a set of bits without words"),
    }
}
