//! Whether the numbers a loop over calls carries stay in range
//!
//! A loop evaluates an argument where its call is, and TLC where the body reads it, so a number
//! that leaves the range in an argument no call reads stops the loop and not the calls. The
//! statements of one round are run on magnitudes here, for as many rounds as calls are unfolded
//! at most: each value is the largest absolute value of an integer anywhere in it

use std::collections::HashMap;

use warpspec_value::canon::{CanonValue, Node};

use super::{MAX_UNFOLD, sorts, static_int};
use crate::pipeline::core_ir::{
    Block, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End, EntryKeys, FoldPlan,
    FoldSource, IterPlan, SetSource, Sort, Stmt, TempId,
};

/// The largest magnitude a compiled integer holds in both directions
const LIMIT: u64 = i32::MAX as u64;

/// What an integer from outside the loop, a count of members or a length is taken to be at most.
/// The run still stops where a larger one leaves the range
const START: u64 = 1 << 24;

/// Whether `f`, a loop whose accumulator is a tuple, keeps every integer in range for the calls that may be unfolded instead
pub(super) fn stays_in_range(f: &Stmt) -> bool {
    let Stmt::Fold {
        acc,
        plan:
            FoldPlan::Value {
                sort: Sort::Tuple(parts),
                source: FoldSource::While { .. },
                ..
            },
        body,
    } = f
    else {
        return false;
    };
    let mut held = vec![START; parts.len()];
    for _ in 0..MAX_UNFOLD {
        let mut round = Round {
            values: HashMap::from([(*acc, held.clone())]),
            past: false,
        };
        let next = round.block(body);
        if round.past {
            return false;
        }
        if next.iter().zip(&held).all(|(next, held)| next <= held) {
            return true;
        }
        held = joined(held, next);
    }
    true
}

/// The magnitude of each part of a tuple, or of all a value of another sort holds
type Magnitude = Vec<u64>;

/// The larger of both at each part
fn joined(a: Magnitude, b: Magnitude) -> Magnitude {
    match a.len() == b.len() {
        true => a.into_iter().zip(b).map(|(a, b)| a.max(b)).collect(),
        false => vec![all(&a).max(all(&b))],
    }
}

fn all(m: &[u64]) -> u64 {
    m.iter().copied().max().unwrap_or(0)
}

fn constant(v: &CanonValue) -> u64 {
    let largest = |xs: &mut dyn Iterator<Item = &CanonValue>| xs.map(constant).max().unwrap_or(0);
    match v.node() {
        Node::Int(i) => i.unsigned_abs().into(),
        Node::Bool(_) | Node::Str(_) | Node::Model(_) => 0,
        Node::Set(xs) | Node::Seq(xs) => largest(&mut xs.iter()),
        Node::Rec(fields) => largest(&mut fields.iter().map(|(_, v)| v)),
        Node::Fun(entries) => largest(&mut entries.iter().flat_map(|(k, v)| [k, v])),
    }
}

struct Round {
    values: HashMap<TempId, Magnitude>,
    /// Whether an integer may leave its range
    past: bool,
}

impl Round {
    fn parts(&self, v: &CoreVal) -> Magnitude {
        match v {
            CoreVal::Static(v) => vec![constant(v)],
            CoreVal::Dynamic(t, _) => self.values.get(t).cloned().unwrap_or(vec![START]),
        }
    }

    fn of(&self, v: &CoreVal) -> u64 {
        all(&self.parts(v))
    }

    fn largest<'v>(&self, vs: impl IntoIterator<Item = &'v CoreVal>) -> u64 {
        vs.into_iter().map(|v| self.of(v)).max().unwrap_or(0)
    }

    /// The result `m` of an operation that checks its range
    fn checked(&mut self, m: u64) -> u64 {
        self.past |= m > LIMIT;
        m
    }

    fn block(&mut self, b: &Block) -> Magnitude {
        b.stmts.iter().for_each(|s| self.stmt(s));
        match &b.end {
            End::Yield(v) => self.parts(v),
            End::Raise(_) => Vec::new(),
            End::If { then, els, .. } => self.either(then, els),
        }
    }

    /// What either arm gives, where one that fails gives nothing
    fn either(&mut self, then: &Block, els: &Block) -> Magnitude {
        let (a, b) = (self.block(then), self.block(els));
        match (a.is_empty(), b.is_empty()) {
            (true, _) => b,
            (_, true) => a,
            (false, false) => joined(a, b),
        }
    }

    fn plan(&mut self, plan: &IterPlan) {
        for bound in &plan.bounds {
            let members = match &bound.domain {
                Domain::Set(set) => self.of(set),
                Domain::Interval { lo, hi } => self.of(lo).max(self.of(hi)),
            };
            self.values.insert(bound.elem, vec![members]);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        let (t, value) = match s {
            Stmt::Let { dst, def, .. } => {
                let value = match def {
                    Def::Expr(e) => self.expr(e),
                    Def::ReadRegister { .. } => vec![START],
                };
                (*dst, value)
            }
            Stmt::Check { .. } | Stmt::Effect { .. } => return,
            Stmt::If {
                join, then, els, ..
            } => (*join, self.either(then, els)),
            Stmt::Fold { acc, plan, body } => (*acc, self.fold(*acc, plan, body)),
            Stmt::Witness { dst, .. } => (*dst, vec![START]),
        };
        self.values.insert(t, value);
    }

    /// A loop inside the round, which may run any number of times
    fn fold(&mut self, acc: TempId, plan: &FoldPlan, body: &Block) -> Magnitude {
        let seed = match plan {
            FoldPlan::Quantifier { plan, .. } => {
                self.plan(plan);
                vec![0]
            }
            FoldPlan::Entries { at, keys, .. } => {
                let keys = match keys {
                    EntryKeys::Positions(n) => u64::from(*n),
                    EntryKeys::Listed(keys) => keys.iter().map(constant).max().unwrap_or(0),
                };
                self.values.insert(*at, vec![keys]);
                return self.block(body);
            }
            FoldPlan::Value { seed, source, .. } => {
                if let FoldSource::Members(plan) = source {
                    self.plan(plan);
                }
                self.parts(seed)
            }
        };
        self.values.insert(acc, seed.clone());
        let next = self.block(body);
        if joined(seed.clone(), next) == seed {
            return seed;
        }
        let any = vec![u64::MAX; seed.len()];
        self.values.insert(acc, any.clone());
        self.block(body);
        any
    }

    fn expr(&mut self, e: &CoreExpr) -> Magnitude {
        let whole = match e {
            CoreExpr::Val(v) => return self.parts(v),
            CoreExpr::Convert { value, .. } => return self.parts(value),
            CoreExpr::MakeSeq(xs) if !xs.is_empty() => {
                return xs.iter().map(|x| self.of(x)).collect();
            }
            CoreExpr::MakeSeq(_) => 0,
            CoreExpr::Select {
                then_val, else_val, ..
            } => return joined(self.parts(then_val), self.parts(else_val)),
            CoreExpr::Binary(CoreBinOp::Apply, f, k)
                if matches!(sorts::of(f), Sort::Tuple(_)) && static_int(k).is_some() =>
            {
                let parts = self.parts(f);
                let at = static_int(k).and_then(|k| usize::try_from(k).ok()?.checked_sub(1));
                at.and_then(|at| parts.get(at).copied())
                    .filter(|_| parts.len() > 1)
                    .unwrap_or_else(|| all(&parts))
            }
            CoreExpr::Binary(op, a, b) => {
                let (x, y) = (self.of(a), self.of(b));
                match op {
                    CoreBinOp::Add | CoreBinOp::Sub => self.checked(x.saturating_add(y)),
                    CoreBinOp::Mul => self.checked(x.saturating_mul(y)),
                    CoreBinOp::Pow => self.checked(u64::MAX),
                    CoreBinOp::Div => x,
                    CoreBinOp::Mod => y,
                    CoreBinOp::Bit(_) => LIMIT,
                    CoreBinOp::Eq
                    | CoreBinOp::Ne
                    | CoreBinOp::Lt
                    | CoreBinOp::Le
                    | CoreBinOp::Gt
                    | CoreBinOp::Ge
                    | CoreBinOp::In
                    | CoreBinOp::SubsetEq
                    | CoreBinOp::And
                    | CoreBinOp::Or => 0,
                    CoreBinOp::Range | CoreBinOp::Append | CoreBinOp::Concat | CoreBinOp::Apply => {
                        x.max(y)
                    }
                }
            }
            CoreExpr::Unary(op, v) => match op {
                CoreUnOp::Not => 0,
                CoreUnOp::Card | CoreUnOp::Len => START,
                CoreUnOp::BitNot => LIMIT,
                CoreUnOp::Domain => self.of(v).max(START),
                CoreUnOp::Neg | CoreUnOp::Head | CoreUnOp::Tail => self.of(v),
            },
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => START,
            CoreExpr::First(v) => self.of(v),
            CoreExpr::MakeRecord(fields) => self.largest(fields.iter().map(|(_, v)| v)),
            CoreExpr::Except { base, key, value } => self.largest([base, key, value]),
            CoreExpr::Insert { base, key, value } => self.largest([base, value]).max(constant(key)),
            CoreExpr::Arena { .. } => LIMIT,
            CoreExpr::Set(set) => match &set.source {
                SetSource::Listed(xs) => self.largest(xs),
                SetSource::Combine(_, a, b) => self.largest([a, b]),
                SetSource::Flatten(v) | SetSource::Power(v) => self.of(v),
                SetSource::Image { graph, .. } => {
                    graph.iter().map(|(_, v)| constant(v)).max().unwrap_or(0)
                }
                SetSource::Comprehension { plan, body, .. } => {
                    self.plan(plan);
                    let members = plan.bounds.iter().filter_map(|b| self.values.get(&b.elem));
                    let members = members.map(|m| all(m)).max().unwrap_or(0);
                    members.max(all(&self.block(body)))
                }
            },
        };
        vec![whole]
    }
}
