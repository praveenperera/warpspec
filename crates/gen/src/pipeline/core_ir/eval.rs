//! Region code run on known values: what Init's walk and the rows of a set the compiler lists
//! have for an answer before any code is written
//!
//! A statement is pure past its checks, so a walk of it gives what a run would. Integers are as
//! wide as a run's registers, since a check of a result's width follows the operation that gives
//! it. What only a run has (the state, a register, the arena) leaves the walk without an answer

use std::ops::ControlFlow;

use warpspec_value::canon::{CanonValue, Node, OpError, Reader, Tree, ops};
use warpspec_value::integer::floor_quotient;

use super::{
    Block, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, Effect, End, EntryKeys,
    FaultSiteId, FoldPlan, FoldSource, IterPlan, SetOp, SetSource, Sort, Stmt, TempId,
};

/// A value as a register holds it
#[derive(Clone, Debug)]
enum Held {
    Bool(bool),
    Int(i64),
    Whole(CanonValue),
}

/// Why a walk has no value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    /// The run stops at this site here
    Fails(FaultSiteId),
    /// Only a run knows
    Unknown,
}

type E<T> = Result<T, Stop>;

/// Runs an effect the walk meets, whose operands the evaluator has
type OnEffect<'f, 't> = &'f mut dyn FnMut(&Evaluator<'t>, &Effect) -> E<()>;

/// A walk's temporaries
pub(crate) struct Evaluator<'t> {
    tree: &'t Tree,
    /// The first temporary the walk may bind; an earlier one is known only to a run
    base: u32,
    temps: Vec<Option<Held>>,
}

fn known(r: Result<CanonValue, OpError>) -> E<Held> {
    r.map(Held::from).map_err(|_| Stop::Unknown)
}

impl From<CanonValue> for Held {
    fn from(v: CanonValue) -> Self {
        match v.node() {
            Node::Bool(b) => Self::Bool(b),
            Node::Int(i) => Self::Int(i.into()),
            Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Unsorted(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Self::Whole(v),
        }
    }
}

impl<'t> Evaluator<'t> {
    /// A walk that binds the temporaries from `base` on
    pub(crate) fn new(tree: &'t Tree, base: TempId) -> Self {
        Self {
            tree,
            base: base.0,
            temps: Vec::new(),
        }
    }

    /// Gives `t` the value `v`
    pub(crate) fn bind(&mut self, t: TempId, v: CanonValue) {
        self.set(t, v.into());
    }

    fn set(&mut self, t: TempId, v: Held) {
        let Some(at) = t.0.checked_sub(self.base).map(|i| i as usize) else {
            return;
        };
        if at >= self.temps.len() {
            self.temps.resize(at + 1, None);
        }
        self.temps[at] = Some(v);
    }

    fn held(&self, v: &CoreVal) -> E<Held> {
        match v {
            CoreVal::Static(v) => Ok(v.clone().into()),
            CoreVal::Dynamic(t, _) => (t.0.checked_sub(self.base))
                .and_then(|i| self.temps.get(i as usize)?.clone())
                .ok_or(Stop::Unknown),
        }
    }

    /// The value of `v`, whole
    pub(crate) fn value(&self, v: &CoreVal) -> E<CanonValue> {
        if let CoreVal::Static(v) = v {
            return Ok(v.clone());
        }
        match self.held(v)? {
            Held::Bool(b) => Ok(self.tree.bool(b)),
            Held::Int(i) => i32::try_from(i)
                .map(|i| self.tree.int(i))
                .map_err(|_| Stop::Unknown),
            Held::Whole(v) => Ok(v),
        }
    }

    pub(crate) fn truth(&self, v: &CoreVal) -> E<bool> {
        match self.held(v)? {
            Held::Bool(b) => Ok(b),
            Held::Int(_) | Held::Whole(_) => Err(Stop::Unknown),
        }
    }

    fn int(&self, v: &CoreVal) -> E<i64> {
        match self.held(v)? {
            Held::Int(i) => Ok(i),
            Held::Bool(_) | Held::Whole(_) => Err(Stop::Unknown),
        }
    }

    fn members(&self, v: &CoreVal) -> E<Vec<CanonValue>> {
        match self.value(v)?.node() {
            Node::Set(xs) => Ok(xs.to_vec()),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Unsorted(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Err(Stop::Unknown),
        }
    }

    /// What `b` yields, or where it stops. A block with an effect has no answer
    pub(crate) fn block(&mut self, b: &Block) -> E<CanonValue> {
        let v = self.ended(b, &mut |_, _| Err(Stop::Unknown))?;
        self.value(&v)
    }

    /// [`Self::block`] with the operand that holds the value
    fn ended(&mut self, mut b: &Block, effects: OnEffect<'_, 't>) -> E<CoreVal> {
        loop {
            self.stmts(&b.stmts, effects)?;
            b = match &b.end {
                End::Yield(v) => return Ok(v.clone()),
                End::Raise(site) => return Err(Stop::Fails(*site)),
                End::If { cond, then, els } => {
                    if self.truth(cond)? {
                        then
                    } else {
                        els
                    }
                }
            };
        }
    }

    /// Runs `stmts` in order
    pub(crate) fn stmts(&mut self, stmts: &[Stmt], effects: OnEffect<'_, 't>) -> E<()> {
        for s in stmts {
            match s {
                Stmt::Let {
                    dst,
                    def: Def::Expr(x),
                    ..
                } => {
                    let v = self.expr(x, effects)?;
                    self.set(*dst, v);
                }
                Stmt::Let {
                    def: Def::ReadRegister { .. },
                    ..
                }
                | Stmt::Witness { .. } => return Err(Stop::Unknown),
                Stmt::Check { cond, site } => {
                    if !self.truth(cond)? {
                        return Err(Stop::Fails(*site));
                    }
                }
                Stmt::Effect { effect, .. } => effects(self, effect)?,
                Stmt::If {
                    cond,
                    join,
                    then,
                    els,
                    ..
                } => {
                    let arm = if self.truth(cond)? { then } else { els };
                    let v = self.ended(arm, effects)?;
                    let v = self.held(&v)?;
                    self.set(*join, v);
                }
                Stmt::Fold { acc, plan, body } => self.fold(*acc, plan, body, effects)?,
            }
        }
        Ok(())
    }

    fn fold(
        &mut self,
        acc: TempId,
        plan: &FoldPlan,
        body: &Block,
        effects: OnEffect<'_, 't>,
    ) -> E<()> {
        let source = match plan {
            FoldPlan::Quantifier { forall, plan } => {
                self.set(acc, Held::Bool(*forall));
                let _ = self.contexts(plan, Way::Ahead, &mut |s| {
                    let v = s.ended(body, effects)?;
                    let holds = s.truth(&v)?;
                    s.set(acc, Held::Bool(holds));
                    Ok(match holds == *forall {
                        true => ControlFlow::Continue(()),
                        false => ControlFlow::Break(()),
                    })
                })?;
                return Ok(());
            }
            FoldPlan::Value { seed, source, .. } => {
                let seed = self.held(seed)?;
                self.set(acc, seed);
                source
            }
            FoldPlan::Entries { at, keys, .. } => {
                let keys = match keys {
                    EntryKeys::Positions(len) => (1..=*len)
                        .map(|i| i32::try_from(i).map(|i| self.tree.int(i)))
                        .collect::<Result<_, _>>()
                        .map_err(|_| Stop::Unknown)?,
                    EntryKeys::Listed(keys) => keys.clone(),
                };
                let mut entries = Vec::with_capacity(keys.len());
                for key in keys {
                    self.set(*at, key.clone().into());
                    let v = self.ended(body, effects)?;
                    entries.push((key, self.value(&v)?));
                }
                let whole = known(self.tree.function(entries))?;
                self.set(acc, whole);
                return Ok(());
            }
        };
        let mut round = |s: &mut Self| -> E<ControlFlow<()>> {
            let v = s.ended(body, effects)?;
            let v = s.held(&v)?;
            s.set(acc, v);
            Ok(ControlFlow::Continue(()))
        };
        match source {
            FoldSource::Members(plan) => {
                let _ = self.contexts(plan, Way::Ahead, &mut round)?;
            }
            FoldSource::Backward(plan) => {
                let _ = self.contexts(plan, Way::Back, &mut round)?;
            }
            FoldSource::Copies { count, invalid } => {
                let n = self.int(count)?;
                if n <= 0 {
                    return Err(Stop::Fails(*invalid));
                }
                for _ in 0..n {
                    let _ = round(self)?;
                }
            }
            FoldSource::While { most } => {
                for _ in 0..*most {
                    if !self.again(acc)? {
                        break;
                    }
                    let _ = round(self)?;
                }
            }
        }
        Ok(())
    }

    /// Whether the accumulator `acc` of a loop says that another round follows
    fn again(&self, acc: TempId) -> E<bool> {
        let held = self.value(&CoreVal::Dynamic(acc, Sort::Dynamic))?;
        let Node::Seq(parts) = held.node() else {
            return Err(Stop::Unknown);
        };
        match parts.first().map(CanonValue::node) {
            Some(Node::Bool(again)) => Ok(again),
            Some(_) | None => Err(Stop::Unknown),
        }
    }

    /// Runs `f` once per context of `plan`, every domain read before the first, until it breaks
    pub(crate) fn contexts<B>(
        &mut self,
        plan: &IterPlan,
        way: Way,
        f: &mut dyn FnMut(&mut Self) -> E<ControlFlow<B>>,
    ) -> E<ControlFlow<B>> {
        let mut domains = Vec::with_capacity(plan.bounds.len());
        for b in &plan.bounds {
            let members = match &b.domain {
                Domain::Set(set) => Members::Listed(self.members(set)?),
                Domain::Interval { lo, hi } => Members::Run(self.int(lo)?, self.int(hi)?),
            };
            domains.push((b.elem, members));
        }
        self.nest(&domains, way, f)
    }

    /// Runs `f` for the product of `domains`, the first of which varies fastest
    fn nest<B>(
        &mut self,
        domains: &[(TempId, Members)],
        way: Way,
        f: &mut dyn FnMut(&mut Self) -> E<ControlFlow<B>>,
    ) -> E<ControlFlow<B>> {
        let Some(((elem, members), inner)) = domains.split_last() else {
            return f(self);
        };
        let mut visit = |s: &mut Self, x: Held| {
            s.set(*elem, x);
            s.nest(inner, way, f)
        };
        let members: Box<dyn DoubleEndedIterator<Item = Held>> = match members {
            Members::Listed(xs) => Box::new(xs.iter().cloned().map(Held::from)),
            Members::Run(lo, hi) => Box::new((*lo..=*hi).map(Held::Int)),
        };
        let members: Box<dyn Iterator<Item = Held>> = match way {
            Way::Ahead => Box::new(members),
            Way::Back => Box::new(members.rev()),
        };
        for x in members {
            if let ControlFlow::Break(b) = visit(self, x)? {
                return Ok(ControlFlow::Break(b));
            }
        }
        Ok(ControlFlow::Continue(()))
    }

    fn expr(&mut self, x: &CoreExpr, effects: OnEffect<'_, 't>) -> E<Held> {
        let tree = self.tree;
        match x {
            CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => self.held(v),
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) | CoreExpr::Arena { .. } => {
                Err(Stop::Unknown)
            }
            CoreExpr::Unary(op, v) => self.unary(*op, v),
            CoreExpr::Binary(op, a, b) => self.binary(*op, a, b),
            CoreExpr::Select {
                cond,
                then_val,
                else_val,
            } => {
                let taken = self.truth(cond)?;
                self.held(if taken { then_val } else { else_val })
            }
            CoreExpr::Set(set) => self.source(&set.source, effects),
            CoreExpr::First(v) => known(ops::choose_min(tree, &self.value(v)?)),
            CoreExpr::MakeSeq(xs) => {
                let xs = xs.iter().map(|x| self.value(x)).collect::<E<_>>()?;
                known(tree.seq(xs))
            }
            CoreExpr::MakeRecord(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for (name, x) in fields {
                    let name = tree.names().get(name).ok_or(Stop::Unknown)?;
                    out.push((name, self.value(x)?));
                }
                known(tree.record(out))
            }
            CoreExpr::Except { base, key, value } => {
                let (base, key) = (self.value(base)?, self.value(key)?);
                known(ops::except(tree, &base, &key, &self.value(value)?))
            }
            CoreExpr::Put {
                base, key, value, ..
            } => {
                let (base, key, value) = (self.value(base)?, self.value(key)?, self.value(value)?);
                let keys: Result<_, OpError> = ops::domain(tree, &base);
                let keys = keys.map_err(|_| Stop::Unknown)?;
                if ops::mem::<_, OpError>(tree, &key, &keys).map_err(|_| Stop::Unknown)? {
                    return known(ops::except(tree, &base, &key, &value));
                }
                let one = ops::single::<_, OpError>(tree, &key, &value);
                let one = one.map_err(|_| Stop::Unknown)?;
                known(ops::merge_fcn(tree, &one, &base))
            }
            CoreExpr::Insert { base, key, value } => {
                let one = ops::single::<_, OpError>(tree, key, &self.value(value)?);
                let one = one.map_err(|_| Stop::Unknown)?;
                known(ops::merge_fcn(tree, &one, &self.value(base)?))
            }
        }
    }

    fn source(&mut self, source: &SetSource, effects: OnEffect<'_, 't>) -> E<Held> {
        let tree = self.tree;
        match source {
            SetSource::Listed(xs) => {
                let xs = xs.iter().map(|x| self.value(x)).collect::<E<_>>()?;
                known(tree.set(xs))
            }
            SetSource::Combine(op, a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                known(match op {
                    SetOp::Union => ops::union(tree, &a, &b),
                    SetOp::Intersect => ops::intersect(tree, &a, &b),
                    SetOp::Difference => ops::diff(tree, &a, &b),
                })
            }
            SetSource::Flatten(v) => known(ops::big_union(tree, &self.value(v)?)),
            SetSource::Power(v) => known(ops::subset(tree, &self.value(v)?)),
            SetSource::Image { base, graph } => {
                let mut out = Vec::new();
                for x in self.members(base)? {
                    let (_, y) = (graph.iter().find(|(k, _)| *k == x)).ok_or(Stop::Unknown)?;
                    out.push(y.clone());
                }
                known(tree.set(out))
            }
            SetSource::Comprehension { kind, plan, body } => {
                let mut out = Vec::new();
                let _ = self.contexts::<()>(plan, Way::Ahead, &mut |s| {
                    let v = s.ended(body, effects)?;
                    match kind {
                        Collect::Map => out.push(s.value(&v)?),
                        Collect::Filter => {
                            if s.truth(&v)? {
                                let b = plan.bounds.first().ok_or(Stop::Unknown)?;
                                out.push(s.value(&CoreVal::Dynamic(b.elem, b.sort.clone()))?);
                            }
                        }
                    }
                    Ok(ControlFlow::Continue(()))
                })?;
                known(tree.set(out))
            }
        }
    }

    fn unary(&self, op: CoreUnOp, v: &CoreVal) -> E<Held> {
        let count = |n: usize| i64::try_from(n).map(Held::Int).map_err(|_| Stop::Unknown);
        match op {
            CoreUnOp::Not => self.truth(v).map(|b| Held::Bool(!b)),
            CoreUnOp::Neg => self.int(v).map(|i| Held::Int(i.wrapping_neg())),
            CoreUnOp::BitNot => Err(Stop::Unknown),
            CoreUnOp::Card => {
                let set = self.value(v)?;
                count(ops::cardinality(&Reader, &set).map_err(|_| Stop::Unknown)?)
            }
            CoreUnOp::Len => {
                let xs = self.value(v)?;
                count(ops::len(&Reader, &xs).map_err(|_| Stop::Unknown)?)
            }
            CoreUnOp::Domain => known(ops::domain(self.tree, &self.value(v)?)),
            CoreUnOp::Head => known(ops::head(self.tree, &self.value(v)?)),
            CoreUnOp::Tail => known(ops::tail(self.tree, &self.value(v)?)),
        }
    }

    fn binary(&self, op: CoreBinOp, a: &CoreVal, b: &CoreVal) -> E<Held> {
        use CoreBinOp as O;
        let tree = self.tree;
        let ints = || Ok((self.int(a)?, self.int(b)?));
        let whole = || Ok((self.value(a)?, self.value(b)?));
        let same = || match (self.held(a)?, self.held(b)?) {
            (Held::Int(x), Held::Int(y)) => Ok(x == y),
            (Held::Bool(x), Held::Bool(y)) => Ok(x == y),
            (Held::Whole(x), Held::Whole(y)) => tree.eq(&x, &y).map_err(|_| Stop::Unknown),
            (Held::Bool(_) | Held::Int(_) | Held::Whole(_), _) => Err(Stop::Unknown),
        };
        Ok(match op {
            O::Eq => Held::Bool(same()?),
            O::Ne => Held::Bool(!same()?),
            O::Lt => ints().map(|(x, y)| Held::Bool(x < y))?,
            O::Le => ints().map(|(x, y)| Held::Bool(x <= y))?,
            O::Gt => ints().map(|(x, y)| Held::Bool(x > y))?,
            O::Ge => ints().map(|(x, y)| Held::Bool(x >= y))?,
            O::Add => ints().map(|(x, y)| Held::Int(x.wrapping_add(y)))?,
            O::Sub => ints().map(|(x, y)| Held::Int(x.wrapping_sub(y)))?,
            O::Mul => ints().map(|(x, y)| Held::Int(x.wrapping_mul(y)))?,
            // the check before each rules out the divisors that give none
            O::Div => {
                let (x, y) = ints()?;
                Held::Int(floor_quotient(x, y).ok_or(Stop::Unknown)?)
            }
            O::Mod => {
                let (x, y) = ints()?;
                Held::Int(x.checked_rem_euclid(y).ok_or(Stop::Unknown)?)
            }
            O::And => Held::Bool(self.truth(a)? && self.truth(b)?),
            O::Or => Held::Bool(self.truth(a)? || self.truth(b)?),
            O::In => {
                let (x, set) = whole()?;
                let held = ops::mem::<_, OpError>(tree, &x, &set);
                Held::Bool(held.map_err(|_| Stop::Unknown)?)
            }
            O::SubsetEq => {
                let (x, y) = whole()?;
                let within = ops::is_subseteq::<_, OpError>(tree, &x, &y);
                Held::Bool(within.map_err(|_| Stop::Unknown)?)
            }
            O::Apply => {
                let (f, x) = whole()?;
                known(ops::apply(tree, &f, &x))?
            }
            O::Append => {
                let (xs, x) = whole()?;
                known(ops::append(tree, &xs, &x))?
            }
            O::Concat => {
                let (xs, ys) = whole()?;
                known(ops::concat(tree, &xs, &ys))?
            }
            O::Bit(_) | O::Pow | O::Range => return Err(Stop::Unknown),
        })
    }
}

/// Which end of its domains a walk of contexts starts at
#[derive(Clone, Copy)]
pub(crate) enum Way {
    Ahead,
    Back,
}

/// The members one bound of a walk takes
enum Members {
    Listed(Vec<CanonValue>),
    /// From the first up to the second, none where it is less
    Run(i64, i64),
}
