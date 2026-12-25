//! Statements lowered once into a function of their own, called wherever the program has an
//! equal one. A large model whose walks would repeat too much code fits the limit on it this
//! way; any other is lowered in place, which its search runs faster
//!
//! Every statement but an effect or a check binds one value, so a function's parameters are
//! the states it reads and the temporaries it reads from outside. One that may stop the run
//! answers the code of the fault that ended it, or 0, beside its value

use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use warpspec_abi::FaultKind;
use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedVal};
use warpspec_lir::ir::{Pass, Ty};
use warpspec_sema::hir::VarId;

use super::parts::{Part, Parts};
use super::rep::{Kind, Rep, Universes, may_stop, rep_may_narrow};
use super::stop::{LR, Stop, bug, carry};
use super::walk::{Ctx, Ending, Held, HeldValue, Lowering, Role};
use super::words_ty;
use crate::pipeline::core_ir::{
    Action, Block, Bound, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, Domain, End,
    FaultSite, FaultSiteId, FoldPlan, FoldSource, Generated, IterPlan, Judge, SetSource, Sort,
    Stmt, TempId, each_stmt,
};

/// How many LIR nodes a call takes at least, which a function has to save at each use
const CALL: usize = 24;

/// A program's shared statements
#[derive(Default)]
pub struct Regions {
    /// Those with a function, each after every other its own body calls
    shared: Vec<Region>,
    /// The function each statement calls, by the temporary it binds, and what it passes
    calls: HashMap<TempId, (usize, Vec<TempId>)>,
}

/// One statement with a function of its own
struct Region {
    stmt: Stmt,
    params: Vec<(TempId, Param)>,
    result: Rep,
    states: States,
    /// Whether it may end without a value
    stops: bool,
    /// The faults it stops with, absent where the lowering declined its body alone
    faults: OnceCell<Option<Vec<FaultKind>>>,
}

/// The states of an edge a statement reads
#[derive(Clone, Copy, Debug, Default)]
struct States {
    current: bool,
    next: bool,
}

/// How a function takes a temporary bound outside it
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Param {
    /// The form of its value, absent where only the state's own bits are read
    held: Option<Rep>,
    /// Whether only membership tests read it
    tested: bool,
    /// The variable it is, and whether that of the next state
    reads: Option<(VarId, bool)>,
    /// For the domain of a function of this sort, which only membership tests read: the
    /// function is given in its place
    domain: Option<Sort>,
}

/// Statements with one key do the same with what they are given
#[derive(PartialEq, Eq, Hash)]
struct Key {
    stmt: Stmt,
    params: Vec<Param>,
    tested: bool,
}

impl Regions {
    /// The statements `p` repeats, each long enough that calling it is shorter
    pub fn of(
        p: &CoreProgram,
        u: &Universes,
        parts: &Parts,
        tested: &std::collections::HashSet<TempId>,
    ) -> Self {
        let mut finder = Finder {
            u,
            parts,
            tested,
            kinds: same_faults(&p.sites),
            index: HashMap::new(),
            found: Vec::new(),
            order: Vec::new(),
            calls: HashMap::new(),
            domains: HashMap::new(),
        };
        // the search and the replay of one successor each walk Next
        (p.next.iter()).for_each(|slot| finder.action(&slot.body, 2));
        (p.invariants.iter()).for_each(|inv| finder.block(&inv.body, 1));
        (p.live.iter().flat_map(|live| live.blocks())).for_each(|body| finder.block(body, 1));
        let Finder {
            mut found,
            order,
            calls,
            ..
        } = finder;
        let mut places = HashMap::new();
        let mut shared = Vec::new();
        for i in order {
            if let Some((region, 2..)) = found.get_mut(i).and_then(Option::take) {
                places.insert(i, shared.len());
                shared.push(region);
            }
        }
        let calls = (calls.into_iter())
            .filter_map(|(t, (i, args))| Some((t, (*places.get(&i)?, args))))
            .collect();
        Regions { shared, calls }
    }

    /// Defines the functions, under names starting with `prefix`
    pub fn declare(&self, out: &mut ModuleBuilder, l: &Lowering<'_>, prefix: &str) -> LR<()> {
        for (i, region) in self.shared.iter().enumerate() {
            let raised = Rc::new(RefCell::new(Vec::new()));
            let built = carry(|held| {
                let value = region.result.ty(l.u);
                let ret = match region.stops {
                    true => Ty::Tuple(vec![super::U32, value]),
                    false => value,
                };
                out.func(name(prefix, i), ret, false, |f| {
                    let mut state = |name, read| match read {
                        true => f.param(name, words_ty(l.words), Pass::Value).map(Some),
                        false => Ok(None),
                    };
                    let s = state("s", region.states.current)?;
                    let t = state("t", region.states.next)?;
                    let mut cx = Ctx::new(l, Role::Region, s, t, None);
                    for (temp, param) in &region.params {
                        let Some(rep) = &param.held else { continue };
                        let x = f.param(&format!("v{}", temp.0), rep.ty(l.u), Pass::Value)?;
                        held.hold(cx.bind(*temp, x, rep.clone()))?;
                        if let Some(sort) = &param.domain {
                            let f = CoreVal::Dynamic(*temp, sort.clone());
                            cx.domains.insert(*temp, f);
                        }
                    }
                    let mut b = f.body();
                    if region.stops {
                        let none = b.let_val("none", region.result.zero(l.u)?)?;
                        let raised = raised.clone();
                        cx.ending = Some(Ending { raised, none });
                    }
                    held.hold(cx.in_place(&mut b, &region.stmt))?;
                    let x = held.hold(cx.bound(&region.stmt, &region.result))?;
                    b.ret(match region.stops {
                        true => StagedVal::tuple(vec![StagedVal::u32(0), x]),
                        false => x,
                    })
                })
            });
            let faults = match built {
                Ok(()) => Some(raised.take()),
                // the statement may lower where the walk knows more of what it reads
                Err(Stop::Decline(_)) => None,
                Err(e) => return Err(e),
            };
            // each module of a program defines the same ones
            let _ = region.faults.set(faults);
        }
        Ok(())
    }
}

fn name(prefix: &str, i: usize) -> String {
    format!("{prefix}part_{i}")
}

impl<'m> Ctx<'m> {
    /// The value the statement `s` bound, in the form `rep`
    fn bound(&self, s: &Stmt, rep: &Rep) -> LR<StagedVal> {
        match binds(s).and_then(|(t, _)| self.temps.get(&t)) {
            Some(held) if held.rep == *rep => Ok(held.get()),
            Some(_) | None => bug("a shared statement whose value has another form"),
        }
    }

    /// Binds what `s` does by calling its function, or answers that it has none here
    pub(super) fn shared(&mut self, b: &mut BlockBuilder<'_, '_>, s: &Stmt) -> LR<bool> {
        if matches!(self.role, Role::Fingerprint | Role::InitialView) {
            return Ok(false);
        }
        let regions = self.l.regions;
        let Some((dst, _)) = binds(s) else {
            return Ok(false);
        };
        let Some((i, given)) = regions.calls.get(&dst) else {
            return Ok(false);
        };
        let region = &regions.shared[*i];
        let Some(Some(faults)) = region.faults.get() else {
            return Ok(false);
        };
        let mut args = Vec::new();
        for (read, state) in [
            (region.states.current, &self.s),
            (region.states.next, &self.t),
        ] {
            match state {
                Some(state) if read => args.push(StagedArg::local_ref(state)),
                None if read => return Ok(false),
                Some(_) | None => {}
            }
        }
        for (temp, (_, param)) in given.iter().zip(&region.params) {
            let Some(rep) = &param.held else { continue };
            let temp = match (&param.domain, self.domains.get(temp)) {
                (Some(_), Some(CoreVal::Dynamic(f, _))) => f,
                (None, None) => temp,
                _ => return Ok(false),
            };
            match self.temps.get(temp) {
                Some(Held { rep: r, value }) if r == rep => args.push(match value {
                    HeldValue::Local(x) => StagedArg::local_ref(x),
                    HeldValue::Member { whole, .. } => StagedArg::value(whole.clone()),
                }),
                Some(_) | None => return Ok(false),
            }
        }
        let name = name(self.l.codecs.prefix(), *i);
        let local = format!("v{}", dst.0);
        let out = if region.stops {
            let answer = b.call(&name, args)?;
            let answer = b.let_val("answer", answer)?;
            let code = answer.get().field(0)?;
            carry(|held| {
                b.if_then(code.clone().ne(StagedVal::u32(0))?, |b| {
                    held.hold(self.fail_code(b, &code, faults))
                })
            })?;
            b.let_val(&local, answer.get().field(1)?)?
        } else {
            let x = b.call(&name, args)?;
            b.let_val(&local, x)?
        };
        self.bind(dst, out, region.result.clone())?;
        Ok(true)
    }
}

/// Whether `s` builds a set, whose every member is checked for room, even where the program
/// proves there is some
fn builds_set(s: &Stmt) -> bool {
    let mut found = false;
    each_stmt(std::slice::from_ref(s), &mut |s| {
        found |= matches!(
            s,
            Stmt::Let {
                def: Def::Expr(CoreExpr::Set(_)),
                ..
            }
        );
    });
    found
}

/// The value `s` binds for the statements after it
fn binds(s: &Stmt) -> Option<(TempId, Sort)> {
    match s {
        Stmt::Let { dst, sort, .. } => Some((*dst, sort.clone())),
        Stmt::If { join, sort, .. } => Some((*join, sort.clone())),
        Stmt::Fold { acc, plan, .. } => Some((
            *acc,
            match plan {
                FoldPlan::Quantifier { .. } => Sort::Bool,
                FoldPlan::Value { sort, .. } => sort.clone(),
            },
        )),
        Stmt::Witness { dst, seek, .. } => Some((*dst, seek.sort())),
        Stmt::Check { .. } | Stmt::Effect { .. } => None,
    }
}

/// The first site that stops the run as each one does
fn same_faults(sites: &[FaultSite]) -> Vec<FaultSiteId> {
    let mut firsts: Vec<(FaultKind, FaultSiteId)> = Vec::new();
    let first = |site: &FaultSite| {
        let kind = site.fault();
        match firsts.iter().find(|(k, _)| *k == kind) {
            Some((_, id)) => *id,
            None => {
                firsts.push((kind, site.id));
                site.id
            }
        }
    };
    sites.iter().map(first).collect()
}

struct Finder<'p> {
    u: &'p Universes,
    parts: &'p Parts,
    tested: &'p std::collections::HashSet<TempId>,
    kinds: Vec<FaultSiteId>,
    index: HashMap<Key, usize>,
    found: Vec<Option<(Region, u32)>>,
    /// The regions, each after those inside it
    order: Vec<usize>,
    calls: HashMap<TempId, (usize, Vec<TempId>)>,
    /// The sort of the function each domain never listed is of
    domains: HashMap<TempId, Sort>,
}

impl Finder<'_> {
    /// Finds the statements of code the module holds `copies` times
    fn stmts(&mut self, stmts: &[Stmt], copies: u32) {
        for s in stmts {
            if let Stmt::Let {
                dst,
                def: Def::Expr(CoreExpr::Unary(CoreUnOp::Domain, CoreVal::Dynamic(_, sort))),
                ..
            } = s
                && self.tested.contains(dst)
                && Rep::of(sort, self.u).is_ok_and(|rep| rep.tests_keys())
            {
                self.domains.insert(*dst, sort.clone());
                continue;
            }
            let Some((dst, key, region)) = self.region(s) else {
                self.inside(s, copies);
                continue;
            };
            let given = region.params.iter().map(|(t, _)| *t).collect();
            let i = match self.index.get(&key) {
                Some(i) => *i,
                None => {
                    let i = self.found.len();
                    self.index.insert(key, i);
                    self.found.push(Some((region, 0)));
                    self.inside(s, 1);
                    self.order.push(i);
                    i
                }
            };
            if let Some(Some((_, uses))) = self.found.get_mut(i) {
                *uses = uses.saturating_add(copies);
            }
            self.calls.insert(dst, (i, given));
        }
    }

    fn inside(&mut self, s: &Stmt, copies: u32) {
        match s {
            Stmt::Let {
                def: Def::Expr(CoreExpr::Set(set)),
                ..
            } => {
                if let SetSource::Comprehension { body, .. } = &set.source {
                    self.block(body, copies);
                }
            }
            Stmt::If { then, els, .. } => {
                self.block(then, copies);
                self.block(els, copies);
            }
            Stmt::Fold { body, .. } => self.block(body, copies),
            Stmt::Witness { search, .. } => self.action(search, copies),
            Stmt::Let { .. } | Stmt::Check { .. } | Stmt::Effect { .. } => {}
        }
    }

    fn block(&mut self, b: &Block, copies: u32) {
        self.stmts(&b.stmts, copies);
        if let End::If { then, els, .. } = &b.end {
            self.block(then, copies);
            self.block(els, copies);
        }
    }

    fn action(&mut self, a: &Action, copies: u32) {
        match a {
            Action::Disabled
            | Action::Raise(_)
            | Action::Found
            | Action::Generate(Generated::Incomplete { .. }) => {}
            Action::Do(stmts, rest) => {
                self.stmts(stmts, copies);
                self.action(rest, copies);
            }
            Action::Choose(xs) => xs.iter().for_each(|x| self.action(x, copies)),
            Action::If { then, els, .. } => {
                self.action(then, copies);
                self.action(els, copies);
            }
            Action::ForEach { body, .. } => self.action(body, copies),
            Action::Generate(Generated::Complete { judge, .. }) => self.judge(judge, copies),
        }
    }

    fn judge(&mut self, j: &Judge, copies: u32) {
        match j {
            Judge::Keep | Judge::Prune | Judge::Raise(_) => {}
            Judge::Do(stmts, rest) => {
                self.stmts(stmts, copies);
                self.judge(rest, copies);
            }
            Judge::If { then, els, .. } => {
                self.judge(then, copies);
                self.judge(els, copies);
            }
        }
    }

    /// `s` as a function of its own, where it may have one and is long enough to
    fn region(&self, s: &Stmt) -> Option<(TempId, Key, Region)> {
        let (dst, sort) = binds(s)?;
        let known = matches!(
            s,
            Stmt::Let {
                def: Def::Expr(CoreExpr::Val(_) | CoreExpr::First(_)),
                ..
            }
        );
        // a member of a listed universe is read where it is used
        if known || self.parts.stays_packed(dst) {
            return None;
        }
        let size = Size { parts: self.parts }.stmt(s)?;
        if size < CALL {
            return None;
        }
        let mut names = Names {
            kinds: &self.kinds,
            ids: HashMap::new(),
            free: Vec::new(),
            states: States::default(),
        };
        let mut stmt = s.clone();
        names.stmt(&mut stmt);
        let mut states = names.states;
        let mut params = Vec::with_capacity(names.free.len());
        for (t, sort) in names.free {
            let reads = match self.parts.def(t) {
                Some(Part::Read { var, next }) => Some((*var, *next)),
                Some(Part::Update { .. }) | None => None,
            };
            let domain = self.domains.get(&t).cloned();
            let sort = domain.clone().unwrap_or(sort);
            let packed = self.parts.stays_packed(t);
            if packed && reads.is_none() {
                return None;
            }
            // what stays packed is read from the state where it is used
            if let Some((_, next)) = reads {
                states.next |= next;
                states.current |= !next;
            }
            let held = match packed {
                true => None,
                false => Some(Rep::of(&sort, self.u).ok()?),
            };
            let tested = self.tested.contains(&t);
            params.push((
                t,
                Param {
                    held,
                    tested,
                    reads,
                    domain,
                },
            ));
        }
        if size < CALL + 4 * params.len() {
            return None;
        }
        let key = Key {
            stmt,
            params: params.iter().map(|(_, p)| p.clone()).collect(),
            tested: self.tested.contains(&dst),
        };
        let alone = Block {
            stmts: vec![s.clone()],
            end: End::Yield(CoreVal::Dynamic(dst, sort.clone())),
        };
        let result = Rep::of(&sort, self.u).ok()?;
        let narrows = rep_may_narrow(&result)
            || params
                .iter()
                .any(|(_, p)| p.held.as_ref().is_some_and(rep_may_narrow));
        let region = Region {
            stmt: s.clone(),
            params,
            result,
            states,
            stops: may_stop(&alone, self.u) || builds_set(s) || narrows,
            faults: OnceCell::new(),
        };
        Some((dst, key, region))
    }
}

/// Renames the temporaries of a statement by the order it meets them, and each fault site to
/// the first that stops the run the same way
struct Names<'p> {
    kinds: &'p [FaultSiteId],
    ids: HashMap<TempId, TempId>,
    /// Those bound outside the statement, in that order
    free: Vec<(TempId, Sort)>,
    states: States,
}

impl Names<'_> {
    fn bind(&mut self, t: &mut TempId) {
        let next = TempId(u32::try_from(self.ids.len()).unwrap_or(u32::MAX));
        *t = *self.ids.entry(*t).or_insert(next);
    }

    fn val(&mut self, v: &mut CoreVal) {
        if let CoreVal::Dynamic(t, sort) = v {
            if !self.ids.contains_key(t) {
                self.free.push((*t, sort.clone()));
            }
            self.bind(t);
        }
    }

    fn site(&self, site: &mut FaultSiteId) {
        if let Some(first) = self.kinds.get(site.0 as usize) {
            *site = *first;
        }
    }

    fn stmts(&mut self, stmts: &mut [Stmt]) {
        stmts.iter_mut().for_each(|s| self.stmt(s));
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Let { dst, def, .. } => {
                if let Def::Expr(e) = def {
                    self.expr(e);
                }
                self.bind(dst);
            }
            Stmt::Check { cond, site } => {
                self.val(cond);
                self.site(site);
            }
            // a statement with an effect inside is no region
            Stmt::Effect { .. } => {}
            Stmt::If {
                cond,
                join,
                then,
                els,
                ..
            } => {
                self.val(cond);
                self.block(then);
                self.block(els);
                self.bind(join);
            }
            Stmt::Fold { acc, plan, body } => {
                match plan {
                    FoldPlan::Quantifier { plan, .. } => {
                        self.plan(plan);
                        self.bind(acc);
                    }
                    FoldPlan::Value { seed, source, .. } => {
                        self.val(seed);
                        self.bind(acc);
                        match source {
                            FoldSource::Members(plan) => self.plan(plan),
                            FoldSource::Copies { count, invalid } => {
                                self.val(count);
                                self.site(invalid);
                            }
                        }
                    }
                }
                self.block(body);
            }
            Stmt::Witness { dst, search, .. } => {
                self.action(search);
                self.bind(dst);
            }
        }
    }

    fn plan(&mut self, plan: &mut IterPlan) {
        for Bound { domain, .. } in &mut plan.bounds {
            match domain {
                Domain::Set(set) => self.val(set),
                Domain::Interval { lo, hi } => {
                    self.val(lo);
                    self.val(hi);
                }
            }
        }
        plan.bounds.iter_mut().for_each(|b| self.bind(&mut b.elem));
    }

    fn block(&mut self, b: &mut Block) {
        self.stmts(&mut b.stmts);
        match &mut b.end {
            End::Yield(v) => self.val(v),
            End::Raise(site) => self.site(site),
            End::If { cond, then, els } => {
                self.val(cond);
                self.block(then);
                self.block(els);
            }
        }
    }

    fn action(&mut self, a: &mut Action) {
        match a {
            Action::Disabled | Action::Found | Action::Generate(_) => {}
            Action::Raise(site) => self.site(site),
            Action::Do(stmts, rest) => {
                self.stmts(stmts);
                self.action(rest);
            }
            Action::Choose(xs) => xs.iter_mut().for_each(|x| self.action(x)),
            Action::If { cond, then, els } => {
                self.val(cond);
                self.action(then);
                self.action(els);
            }
            Action::ForEach { plan, body } => {
                self.plan(plan);
                self.action(body);
            }
        }
    }

    fn expr(&mut self, e: &mut CoreExpr) {
        match e {
            CoreExpr::Val(v) | CoreExpr::Unary(_, v) | CoreExpr::First(v) => self.val(v),
            CoreExpr::ReadVar(_) => self.states.current = true,
            CoreExpr::ReadPrime(_) => self.states.next = true,
            CoreExpr::Binary(_, x, y) => {
                self.val(x);
                self.val(y);
            }
            CoreExpr::Select {
                cond,
                then_val,
                else_val,
            } => {
                self.val(cond);
                self.val(then_val);
                self.val(else_val);
            }
            CoreExpr::Set(set) => match &mut set.source {
                SetSource::Listed(xs) => xs.iter_mut().for_each(|x| self.val(x)),
                SetSource::Combine(_, x, y) => {
                    self.val(x);
                    self.val(y);
                }
                SetSource::Flatten(x) | SetSource::Power(x) => self.val(x),
                SetSource::Comprehension { plan, body, .. } => {
                    self.plan(plan);
                    self.block(body);
                }
            },
            CoreExpr::MakeSeq(xs) => xs.iter_mut().for_each(|x| self.val(x)),
            CoreExpr::MakeRecord(fs) => fs.iter_mut().for_each(|(_, x)| self.val(x)),
            CoreExpr::Except { base, key, value } => {
                self.val(base);
                self.val(key);
                self.val(value);
            }
            CoreExpr::Insert { base, value, .. } => {
                self.val(base);
                self.val(value);
            }
            CoreExpr::Convert { value, site } => {
                self.val(value);
                self.site(site);
            }
            CoreExpr::Arena { args, site, .. } => {
                args.iter_mut().for_each(|x| self.val(x));
                self.site(site);
            }
        }
    }
}

/// About how many LIR nodes a statement lowers to, or none where it has an effect, which
/// belongs to the walk it runs in
struct Size<'p> {
    parts: &'p Parts,
}

impl Size<'_> {
    fn stmts(&self, stmts: &[Stmt]) -> Option<usize> {
        stmts
            .iter()
            .try_fold(0usize, |n, s| Some(n + self.stmt(s)?))
    }

    fn block(&self, b: &Block) -> Option<usize> {
        let end = match &b.end {
            End::Yield(_) | End::Raise(_) => 2,
            End::If { then, els, .. } => 2 + self.block(then)? + self.block(els)?,
        };
        Some(self.stmts(&b.stmts)? + end)
    }

    fn action(&self, a: &Action) -> Option<usize> {
        Some(match a {
            Action::Disabled | Action::Raise(_) | Action::Found => 3,
            Action::Do(stmts, rest) => self.stmts(stmts)? + self.action(rest)?,
            Action::Choose(xs) => xs
                .iter()
                .try_fold(0usize, |n, x| Some(n + self.action(x)?))?,
            Action::If { then, els, .. } => 3 + self.action(then)? + self.action(els)?,
            Action::ForEach { body, .. } => 15 + self.action(body)?,
            Action::Generate(_) => return None,
        })
    }

    fn stmt(&self, s: &Stmt) -> Option<usize> {
        Some(match s {
            Stmt::Let {
                dst,
                def: Def::Expr(_),
                ..
            } if self.parts.stays_packed(*dst) => 0,
            Stmt::Let {
                sort,
                def: Def::Expr(e),
                ..
            } => self.expr(e, sort)?,
            Stmt::Let {
                def: Def::ReadRegister { .. },
                ..
            }
            | Stmt::Effect { .. } => return None,
            Stmt::Check { .. } => 6,
            Stmt::If { then, els, .. } => 6 + self.block(then)? + self.block(els)?,
            Stmt::Fold { body, .. } => 15 + self.block(body)?,
            Stmt::Witness { search, .. } => 6 + self.action(search)?,
        })
    }

    fn expr(&self, e: &CoreExpr, sort: &Sort) -> Option<usize> {
        let of = |v: &CoreVal| match v {
            CoreVal::Static(_) => 1,
            CoreVal::Dynamic(_, sort) => leaves(sort),
        };
        Some(match e {
            CoreExpr::Val(_) | CoreExpr::Select { .. } => 4,
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => 4 * leaves(sort),
            CoreExpr::Unary(_, x) => 6 + 2 * of(x),
            CoreExpr::Binary(op, x, y) => match op {
                CoreBinOp::Eq | CoreBinOp::Ne => 4 + 4 * of(x).max(of(y)).min(8),
                CoreBinOp::In | CoreBinOp::SubsetEq => 8 + 4 * of(x).min(8) + scanned(y, x),
                CoreBinOp::Apply => 6 + scanned(x, y),
                CoreBinOp::Append | CoreBinOp::Concat => 24 + 4 * of(y),
                CoreBinOp::Lt
                | CoreBinOp::Le
                | CoreBinOp::Gt
                | CoreBinOp::Ge
                | CoreBinOp::Add
                | CoreBinOp::Sub
                | CoreBinOp::Mul
                | CoreBinOp::Div
                | CoreBinOp::Mod
                | CoreBinOp::And
                | CoreBinOp::Or => 6,
                CoreBinOp::Pow | CoreBinOp::Range => 16,
            },
            CoreExpr::First(x) => 8 + of(x),
            CoreExpr::Set(set) => match &set.source {
                SetSource::Listed(xs) => {
                    8 + xs.iter().map(|x| 16 + 8 * of(x).min(8)).sum::<usize>()
                }
                SetSource::Combine(_, x, _) => 16 + 8 * of(x).min(8),
                SetSource::Flatten(_) | SetSource::Power(_) => 40,
                SetSource::Comprehension { body, .. } => {
                    40 + 4 * leaves(sort).min(8) + self.block(body)?
                }
            },
            CoreExpr::MakeSeq(xs) => 2 + xs.len(),
            CoreExpr::MakeRecord(fs) => 2 + fs.len(),
            CoreExpr::Except { base, key, .. } => 6 + 3 * of(base) + scanned(base, key),
            CoreExpr::Insert { base, .. } => 8 + 3 * of(base),
            CoreExpr::Convert { value, .. } => 6 + 12 * of(value).max(leaves(sort)),
            CoreExpr::Arena { .. } => 10,
        })
    }
}

/// About how many LIR nodes finding `key` among the compound keys or members of `within` takes,
/// each of which it may be compared with in turn
fn scanned(within: &CoreVal, key: &CoreVal) -> usize {
    let compound = matches!(key, CoreVal::Dynamic(_, sort) if Kind::of(sort).is_none());
    let looked_up = match within {
        CoreVal::Dynamic(_, sort) => matches!(sort, Sort::Function { .. }),
        CoreVal::Static(_) => true,
    };
    if compound && looked_up { 64 } else { 0 }
}

/// How many values a register form of `sort` reads or writes apart, a collection's entries in
/// one loop
fn leaves(sort: &Sort) -> usize {
    match sort {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Dynamic => 1,
        Sort::Set(e) | Sort::Seq(e) => 4 + leaves(e),
        Sort::Tuple(xs) => xs.iter().map(leaves).sum(),
        Sort::Record(fs) => fs.values().map(leaves).sum(),
        Sort::Variants(rows) => {
            1 + rows
                .iter()
                .flat_map(|r| r.values())
                .map(leaves)
                .sum::<usize>()
        }
        Sort::Function { range, .. } => 4 + leaves(range),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::types::{FaultSite, FaultSiteId, SiteCause, TrapReason};
    use warpspec_abi::FaultStage;

    #[test]
    fn same_faults_preserves_distinct_trap_reasons_and_stages() {
        let site = |id, reason, stage| FaultSite {
            id: FaultSiteId(id),
            cause: SiteCause::Trap { reason, stage },
            label: format!("trap-{id}"),
            expr: None,
        };
        let sites = vec![
            site(0, TrapReason::Unsupported, FaultStage::Next),
            site(1, TrapReason::SetOrder, FaultStage::Next),
            site(2, TrapReason::Capacity, FaultStage::Next),
            site(3, TrapReason::SetOrder, FaultStage::Next),
            site(4, TrapReason::SetOrder, FaultStage::Constraint),
            site(5, TrapReason::MixedKinds, FaultStage::Next),
        ];
        assert_eq!(
            same_faults(&sites),
            vec![
                FaultSiteId(0),
                FaultSiteId(1),
                FaultSiteId(2),
                FaultSiteId(1),
                FaultSiteId(4),
                FaultSiteId(5),
            ]
        );
    }
}
