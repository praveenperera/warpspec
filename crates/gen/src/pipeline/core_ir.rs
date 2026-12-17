//! ANF Core IR builder and exact structural CSE helpers
//!
//! [`CoreBuilder`] is the one way the specializer writes a [`CoreModel`]'s statements. It keeps
//! a stack of scopes, one per structured block it is filling (`If`, `Fork` and `Loop`
//! branches, thunk bodies, guards), and hands out fresh [`TempId`]s, [`FaultSiteId`]s and
//! [`ThunkId`]s.
//!
//! Common subexpression elimination is exact and never moves code: a pure node is reused only
//! when an equal node, compared structurally over `(CoreExpr, Sort)`, was already bound in the
//! current scope or one enclosing it, so the earlier binding dominates the use. A binding made
//! inside a branch is forgotten when the branch closes, so nothing is ever hoisted past a
//! `Check`, `Effect`, `If`, `Fork` or `Loop`. Only proven-total nodes ([`is_total`]) take part:
//! a node that can fault, reads the successor under construction, or calls the arena is bound
//! afresh at every use. Hashes only speed up the lookup; equality decides it
//!
//! A temporary is bound once, except a mutable scalar accumulator ([`CoreBuilder::declare_mut`]),
//! which a later `Let` of the same id assigns, as a quantifier over a set only known at run time
//! folds its members into one Boolean. No node that reads an accumulator is ever shared
//!
//! A conditional value's arm is an `If` with no else branch on the arm's path condition. Its
//! bindings stay readable after the `If`, by the `Select` on the same condition that joins the
//! arms and by nothing else: where the arm was not taken they hold an unspecified value of
//! their sort, which that `Select` never picks

use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};

use warpspec_abi::FaultKind;
use warpspec_sema::hir::ExprId;

use super::types::{
    CoreBinOp, CoreEffect, CoreExpr, CoreModel, CoreSlot, CoreStmt, CoreUnOp, CoreVal, FaultSite,
    FaultSiteId, Sort, TempId, ThunkId,
};

/// Whether `expr` is a proven-total pure node: evaluating it twice in the same scope gives the
/// same value and can never raise a fault, so an equal node bound earlier may stand for it
///
/// Partial operations (`\div`, `%`, `^`, function application, `Head`, `Tail`) are guarded by
/// explicit `Check`s the specializer orders before them, but they stay out of CSE so a reuse can
/// never depend on which check dominated which binding. Primed reads see the successor as it is
/// being built and arena operations may fail, so neither is ever shared
pub fn is_total(expr: &CoreExpr) -> bool {
    match expr {
        CoreExpr::Val(_) | CoreExpr::ReadVar(_) => true,
        CoreExpr::ReadPrime(_) | CoreExpr::InternOp { .. } => false,
        CoreExpr::Unary(op, _) => match op {
            CoreUnOp::Not
            | CoreUnOp::Neg
            | CoreUnOp::Card
            | CoreUnOp::Domain
            | CoreUnOp::Union
            | CoreUnOp::Subset
            | CoreUnOp::Len => true,
            CoreUnOp::Head | CoreUnOp::Tail => false,
        },
        CoreExpr::Binary(op, _, _) => match op {
            CoreBinOp::Div | CoreBinOp::Mod | CoreBinOp::Pow | CoreBinOp::Apply => false,
            CoreBinOp::Eq
            | CoreBinOp::Ne
            | CoreBinOp::Lt
            | CoreBinOp::Le
            | CoreBinOp::Gt
            | CoreBinOp::Ge
            | CoreBinOp::Add
            | CoreBinOp::Sub
            | CoreBinOp::Mul
            | CoreBinOp::Range
            | CoreBinOp::In
            | CoreBinOp::SubsetEq
            | CoreBinOp::SetUnion
            | CoreBinOp::SetIntersect
            | CoreBinOp::SetDiff
            | CoreBinOp::Append
            | CoreBinOp::Concat
            | CoreBinOp::And
            | CoreBinOp::Or => true,
        },
        CoreExpr::Select { .. }
        | CoreExpr::MakeSet(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. } => true,
    }
}

/// A structural digest of `(expr, sort)`, used only to find candidate entries; two keys with
/// one digest are still compared for equality
fn digest(expr: &CoreExpr, sort: &Sort) -> u64 {
    let mut h = DefaultHasher::new();
    hash_expr(expr, &mut h);
    hash_sort(sort, &mut h);
    h.finish()
}

fn hash_val(v: &CoreVal, h: &mut DefaultHasher) {
    match v {
        CoreVal::Static(c) => {
            0u8.hash(h);
            c.hash(h);
        }
        CoreVal::Dynamic(t, s) => {
            1u8.hash(h);
            t.hash(h);
            hash_sort(s, h);
        }
    }
}

fn hash_sort(s: &Sort, h: &mut DefaultHasher) {
    std::mem::discriminant(s).hash(h);
    match s {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Dynamic => {}
        Sort::Set(e) | Sort::Seq(e) => hash_sort(e, h),
        Sort::Tuple(es) => es.iter().for_each(|e| hash_sort(e, h)),
        Sort::Record(fs) => fs.iter().for_each(|(n, e)| {
            n.hash(h);
            hash_sort(e, h);
        }),
        Sort::Function { dom, range } => {
            hash_sort(dom, h);
            hash_sort(range, h);
        }
    }
}

fn hash_expr(e: &CoreExpr, h: &mut DefaultHasher) {
    std::mem::discriminant(e).hash(h);
    match e {
        CoreExpr::Val(v) => hash_val(v, h),
        CoreExpr::ReadVar(v) | CoreExpr::ReadPrime(v) => v.hash(h),
        CoreExpr::Unary(op, a) => {
            op.hash(h);
            hash_val(a, h);
        }
        CoreExpr::Binary(op, a, b) => {
            op.hash(h);
            hash_val(a, h);
            hash_val(b, h);
        }
        CoreExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            hash_val(cond, h);
            hash_val(then_val, h);
            hash_val(else_val, h);
        }
        CoreExpr::MakeSet(xs) | CoreExpr::MakeSeq(xs) => xs.iter().for_each(|x| hash_val(x, h)),
        CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(n, x)| {
            n.hash(h);
            hash_val(x, h);
        }),
        CoreExpr::Except { base, key, value } => {
            hash_val(base, h);
            hash_val(key, h);
            hash_val(value, h);
        }
        CoreExpr::InternOp { op, args } => {
            op.hash(h);
            args.iter().for_each(|x| hash_val(x, h));
        }
    }
}

/// The pure bindings one scope made, keyed by structural digest with exact equality
#[derive(Default)]
struct CseTable {
    entries: HashMap<u64, Vec<(CoreExpr, Sort, TempId)>>,
}

impl CseTable {
    fn find(&self, key: u64, expr: &CoreExpr, sort: &Sort) -> Option<TempId> {
        self.entries
            .get(&key)?
            .iter()
            .find(|(e, s, _)| e == expr && s == sort)
            .map(|(_, _, t)| *t)
    }

    fn insert(&mut self, key: u64, expr: CoreExpr, sort: Sort, t: TempId) {
        self.entries.entry(key).or_default().push((expr, sort, t));
    }
}

/// One block the builder is filling, with the pure bindings it made
#[derive(Default)]
struct Scope {
    stmts: Vec<CoreStmt>,
    cse: CseTable,
}

/// Writes ordered ANF statements into nested scopes, with exact structural CSE over the
/// scopes that dominate the current point
pub struct CoreBuilder {
    next_temp: u32,
    mutable: HashSet<TempId>,
    next_thunk: u32,
    sites: Vec<FaultSite>,
    scopes: Vec<Scope>,
}

impl Default for CoreBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl CoreBuilder {
    /// A builder with one open root scope and no temporaries
    pub fn new() -> Self {
        CoreBuilder {
            next_temp: 0,
            mutable: HashSet::new(),
            next_thunk: 0,
            sites: Vec::new(),
            scopes: vec![Scope::default()],
        }
    }

    /// A temporary no statement has bound yet
    pub fn fresh_temp(&mut self) -> TempId {
        let t = TempId(self.next_temp);
        self.next_temp += 1;
        t
    }

    /// A thunk cell no statement has defined yet
    pub fn fresh_thunk(&mut self) -> ThunkId {
        let t = ThunkId(self.next_thunk);
        self.next_thunk += 1;
        t
    }

    /// Records a fault site and gives its id
    pub fn site(
        &mut self,
        fault: FaultKind,
        label: impl Into<String>,
        expr: Option<ExprId>,
    ) -> FaultSiteId {
        let id =
            FaultSiteId(u32::try_from(self.sites.len()).expect("fewer than u32::MAX fault sites"));
        self.sites.push(FaultSite {
            id,
            fault,
            label: label.into(),
            expr,
        });
        id
    }

    /// The fault sites recorded so far
    pub fn sites(&self) -> &[FaultSite] {
        &self.sites
    }

    fn top(&mut self) -> &mut Scope {
        self.scopes.last_mut().expect("the root scope stays open")
    }

    /// Appends `stmt` to the innermost open scope
    pub fn push(&mut self, stmt: CoreStmt) {
        self.top().stmts.push(stmt);
    }

    /// Binds `expr` of `sort` to a temporary, reusing a dominating binding of an equal
    /// proven-total node; a [`CoreExpr::Val`] is returned as its operand with no binding
    pub fn bind(&mut self, expr: CoreExpr, sort: Sort) -> CoreVal {
        if let CoreExpr::Val(v) = expr {
            return v;
        }
        if !is_total(&expr) || self.reads_mutable(&expr) {
            let dst = self.fresh_temp();
            self.push(CoreStmt::Let {
                dst,
                sort: sort.clone(),
                expr,
            });
            return CoreVal::Dynamic(dst, sort);
        }
        let key = digest(&expr, &sort);
        if let Some(t) = self
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.cse.find(key, &expr, &sort))
        {
            return CoreVal::Dynamic(t, sort);
        }
        let dst = self.fresh_temp();
        self.push(CoreStmt::Let {
            dst,
            sort: sort.clone(),
            expr: expr.clone(),
        });
        self.top().cse.insert(key, expr, sort.clone(), dst);
        CoreVal::Dynamic(dst, sort)
    }

    /// Whether `expr` reads a mutable accumulator, whose value a later assignment changes
    fn reads_mutable(&self, expr: &CoreExpr) -> bool {
        let mut hit = false;
        each_operand(expr, &mut |v| {
            if let CoreVal::Dynamic(t, _) = v {
                hit |= self.mutable.contains(t);
            }
        });
        hit
    }

    /// Declares a mutable accumulator of scalar `sort` holding `init`; [`CoreBuilder::assign`]
    /// changes it. Only `Bool` and `Int` accumulators exist, so its representation never
    /// depends on what is assigned to it
    ///
    /// # Panics
    ///
    /// Panics on a non-scalar sort, which is a specializer bug
    pub fn declare_mut(&mut self, sort: Sort, init: CoreVal) -> TempId {
        assert!(
            matches!(sort, Sort::Bool | Sort::Int),
            "a mutable accumulator is a scalar"
        );
        let dst = self.fresh_temp();
        self.mutable.insert(dst);
        self.push(CoreStmt::Let {
            dst,
            sort,
            expr: CoreExpr::Val(init),
        });
        dst
    }

    /// Assigns `expr` to the mutable accumulator `dst`
    ///
    /// # Panics
    ///
    /// Panics when `dst` was not declared mutable
    pub fn assign(&mut self, dst: TempId, sort: Sort, expr: CoreExpr) {
        assert!(
            self.mutable.contains(&dst),
            "assigning an immutable temporary"
        );
        self.push(CoreStmt::Let { dst, sort, expr });
    }

    /// Appends an ordered check that stops at `site` when `cond` is false
    pub fn check(&mut self, cond: CoreVal, site: FaultSiteId) {
        self.push(CoreStmt::Check { cond, site });
    }

    /// Appends an ordered effect
    pub fn effect(&mut self, effect: CoreEffect) {
        self.push(CoreStmt::Effect(effect));
    }

    /// Opens a nested scope: what it binds is visible inside it only
    pub fn open(&mut self) {
        self.scopes.push(Scope::default());
    }

    /// Closes the innermost nested scope and gives its statements
    ///
    /// # Panics
    ///
    /// Panics when only the root scope is open, which is a builder misuse
    pub fn close(&mut self) -> Vec<CoreStmt> {
        assert!(self.scopes.len() > 1, "closing the root scope");
        self.scopes.pop().expect("a nested scope").stmts
    }

    /// Runs `f` in a nested scope and gives the statements it wrote with its result
    pub fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<CoreStmt>, T) {
        self.open();
        let r = f(self);
        (self.close(), r)
    }

    /// The statements of the root scope, which the builder hands over and starts afresh
    pub fn take_root(&mut self) -> Vec<CoreStmt> {
        assert_eq!(
            self.scopes.len(),
            1,
            "taking the root with nested scopes open"
        );
        std::mem::take(&mut self.scopes[0]).stmts
    }

    /// Finishes a model from its parts, with the fault sites and temporaries this builder made
    pub fn finish(self, parts: CoreParts) -> CoreModel {
        CoreModel {
            init: parts.init,
            slots: parts.slots,
            invariants: parts.invariants,
            constraints: parts.constraints,
            action_constraints: parts.action_constraints,
            view: parts.view,
            fault_sites: self.sites,
            next_temp: self.next_temp,
        }
    }
}

/// What a [`CoreModel`] holds apart from the fault sites and temporaries its builder made
#[derive(Default)]
pub struct CoreParts {
    pub init: Vec<CoreStmt>,
    pub slots: Vec<CoreSlot>,
    pub invariants: Vec<(String, Vec<CoreStmt>, CoreVal)>,
    pub constraints: Vec<(Vec<CoreStmt>, CoreVal)>,
    pub action_constraints: Vec<(Vec<CoreStmt>, CoreVal)>,
    pub view: Option<(Vec<CoreStmt>, Vec<CoreVal>)>,
}

/// Calls `f` on each operand of `expr`, in order
pub fn each_operand<'a>(expr: &'a CoreExpr, f: &mut dyn FnMut(&'a CoreVal)) {
    match expr {
        CoreExpr::Val(v) | CoreExpr::Unary(_, v) => f(v),
        CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => {}
        CoreExpr::Binary(_, a, b) => {
            f(a);
            f(b);
        }
        CoreExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            f(cond);
            f(then_val);
            f(else_val);
        }
        CoreExpr::MakeSet(xs) | CoreExpr::MakeSeq(xs) => xs.iter().for_each(f),
        CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(_, v)| f(v)),
        CoreExpr::Except { base, key, value } => {
            f(base);
            f(key);
            f(value);
        }
        CoreExpr::InternOp { args, .. } => args.iter().for_each(f),
    }
}

/// Calls `f` on each statement of `stmts`, nested blocks included, in order
pub fn walk_stmts<'a>(stmts: &'a [CoreStmt], f: &mut dyn FnMut(&'a CoreStmt)) {
    for s in stmts {
        f(s);
        match s {
            CoreStmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk_stmts(then_branch, f);
                walk_stmts(else_branch, f);
            }
            CoreStmt::Fork { branches } => branches.iter().for_each(|b| walk_stmts(b, f)),
            CoreStmt::Loop { body, .. } | CoreStmt::Thunk { body, .. } => walk_stmts(body, f),
            CoreStmt::Let { .. }
            | CoreStmt::Check { .. }
            | CoreStmt::Effect(_)
            | CoreStmt::Force { .. }
            | CoreStmt::AssignVar { .. }
            | CoreStmt::Prune { .. }
            | CoreStmt::Emit { .. } => {}
        }
    }
}

/// Every statement of the model: Init, the slots' guards and bodies, invariants, both kinds of
/// constraint and the VIEW
pub fn walk_model<'a>(m: &'a CoreModel, f: &mut dyn FnMut(&'a CoreStmt)) {
    walk_stmts(&m.init, f);
    for s in &m.slots {
        walk_stmts(&s.guard, f);
        walk_stmts(&s.body, f);
    }
    for (_, stmts, _) in &m.invariants {
        walk_stmts(stmts, f);
    }
    for (stmts, _) in m.constraints.iter().chain(&m.action_constraints) {
        walk_stmts(stmts, f);
    }
    if let Some((stmts, _)) = &m.view {
        walk_stmts(stmts, f);
    }
}

/// Whether the model calls the checker's runtime as the search runs: an effect anywhere past
/// Init, or a print in Init, which the run replays where TLC printed it. Init's register
/// writes alone need none, as nothing the search evaluates reads them back
pub fn needs_runtime(m: &CoreModel) -> bool {
    let mut found = false;
    let mut effect = |s: &CoreStmt| found |= matches!(s, CoreStmt::Effect(_));
    for s in &m.slots {
        walk_stmts(&s.guard, &mut effect);
        walk_stmts(&s.body, &mut effect);
    }
    for (_, stmts, _) in &m.invariants {
        walk_stmts(stmts, &mut effect);
    }
    for (stmts, _) in m.constraints.iter().chain(&m.action_constraints) {
        walk_stmts(stmts, &mut effect);
    }
    if let Some((stmts, _)) = &m.view {
        walk_stmts(stmts, &mut effect);
    }
    walk_stmts(&m.init, &mut |s| {
        found |= matches!(
            s,
            CoreStmt::Effect(CoreEffect::Print { .. } | CoreEffect::PrintT { .. })
        );
    });
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_sema::hir::VarId;

    fn x() -> CoreVal {
        CoreVal::Dynamic(TempId(100), Sort::Int)
    }

    /// An equal total node bound twice in one scope is bound once
    #[test]
    fn equal_total_nodes_share_one_binding() {
        let mut b = CoreBuilder::new();
        let a = b.bind(CoreExpr::Binary(CoreBinOp::Add, x(), x()), Sort::Int);
        let c = b.bind(CoreExpr::Binary(CoreBinOp::Add, x(), x()), Sort::Int);
        assert_eq!(a, c);
        assert_eq!(b.take_root().len(), 1);
    }

    /// The same node with a different sort is a different key
    #[test]
    fn sort_is_part_of_the_key() {
        let mut b = CoreBuilder::new();
        let a = b.bind(CoreExpr::ReadVar(VarId::from_index(0)), Sort::Int);
        let c = b.bind(CoreExpr::ReadVar(VarId::from_index(0)), Sort::Bool);
        assert_ne!(a, c);
    }

    /// A binding made in a branch is not reused after the branch closes, while one made
    /// before the branch is reused inside it
    #[test]
    fn branch_bindings_never_escape() {
        let mut b = CoreBuilder::new();
        let outer = b.bind(CoreExpr::Unary(CoreUnOp::Neg, x()), Sort::Int);
        let (stmts, inner) = b.scoped(|b| {
            let reused = b.bind(CoreExpr::Unary(CoreUnOp::Neg, x()), Sort::Int);
            let local = b.bind(CoreExpr::Binary(CoreBinOp::Mul, x(), x()), Sort::Int);
            (reused, local)
        });
        assert_eq!(inner.0, outer);
        assert_eq!(stmts.len(), 1, "only the new node binds in the branch");
        let again = b.bind(CoreExpr::Binary(CoreBinOp::Mul, x(), x()), Sort::Int);
        assert_ne!(
            again, inner.1,
            "a branch binding does not dominate the join"
        );
    }

    /// Partial nodes and primed reads are bound at every use
    #[test]
    fn partial_and_primed_nodes_are_never_shared() {
        let mut b = CoreBuilder::new();
        let div = || CoreExpr::Binary(CoreBinOp::Div, x(), x());
        assert_ne!(b.bind(div(), Sort::Int), b.bind(div(), Sort::Int));
        let prime = || CoreExpr::ReadPrime(VarId::from_index(0));
        assert_ne!(b.bind(prime(), Sort::Int), b.bind(prime(), Sort::Int));
        assert_eq!(b.take_root().len(), 4);
    }

    /// A node reading an accumulator is bound afresh after each assignment to it
    #[test]
    fn accumulator_reads_are_never_shared() {
        let mut b = CoreBuilder::new();
        let acc = b.declare_mut(Sort::Bool, CoreVal::Dynamic(TempId(7), Sort::Bool));
        let read = || CoreExpr::Unary(CoreUnOp::Not, CoreVal::Dynamic(acc, Sort::Bool));
        let first = b.bind(read(), Sort::Bool);
        b.assign(acc, Sort::Bool, CoreExpr::Val(first.clone()));
        assert_ne!(b.bind(read(), Sort::Bool), first);
    }
}
