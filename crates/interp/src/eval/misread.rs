//! How evaluation carries a [`Misread`], a record field TLC's Java reads another field's value
//! for, so that the run stops only once an answer rests on which of the two it is
//!
//! [`Machine::held`] gives one to what passes a value on without looking at it: a tuple's or
//! record's element, the value an `EXCEPT` puts in place and the one it names `@`, an argument, a
//! definition, a register. Everything else evaluates with [`Machine::eval`], which looks. An
//! operator that only computes from its operands is evaluated under each reading, and where both
//! give one value nothing rests on the reading

use std::cell::Cell;

use super::effects::Deferral;
use super::env::{Binding, Env, lookup};
use super::{Ctx, Machine};
use crate::error::{Fault, R};
use crate::value::Value;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LocalSlot, PathEl};
use warpspec_tlc_value::order::{MISREAD, Reading};

/// How many evaluations may be made again inside one made again, as a definition that reads itself
/// doubles them at each step
const AGAIN: u32 = 10_000;

/// What the operands of the operator being evaluated are read for
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Operands {
    /// Anything, so a misread one is looked into
    #[default]
    Looked,
    /// The operator's value under one reading
    Under(Reading),
    /// The same, and one of them was misread
    Misread(Reading),
}

impl Operands {
    /// The one reading the value is for, if it is for one
    fn reading(self) -> Option<Reading> {
        match self {
            Self::Looked => None,
            Self::Under(reading) | Self::Misread(reading) => Some(reading),
        }
    }
}

/// The state of [`Machine::held`] evaluation
#[derive(Default)]
pub(crate) struct Readings {
    operands: Cell<Operands>,
    /// Whether an evaluation is being made again, and how many were inside it
    again: Cell<Option<u32>>,
}

/// Whether the operator of `e` evaluates each of its operands, whatever the others give, and
/// computes its value from theirs alone, so evaluating it again repeats what the first did
fn combines(e: &Expr) -> bool {
    match &e.kind {
        // a conditional operand takes its branch as part of the comparison
        ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => ![a, b]
            .iter()
            .any(|x| matches!(x.kind, ExprKind::If(..) | ExprKind::Case(..))),
        ExprKind::Not(_) | ExprKind::Equiv(..) | ExprKind::SetEnum(_) | ExprKind::Field(..) => true,
        // a set named by a definition is kept as the test builds it, and one with a predicate
        // evaluates it on the member
        ExprKind::In(_, set) | ExprKind::NotIn(_, set) => {
            matches!(
                set.kind,
                ExprKind::SetEnum(_) | ExprKind::Builtin(BuiltinId::Range | BuiltinId::Domain, _)
            ) || names_a_set(set)
        }
        ExprKind::Builtin(bi, _) => computes(*bi),
        _ => false,
    }
}

/// Whether `set` is one the standard modules name
fn names_a_set(set: &Expr) -> bool {
    matches!(
        set.kind,
        ExprKind::Builtin(
            BuiltinId::Strings | BuiltinId::IntSet | BuiltinId::Nat | BuiltinId::Boolean,
            _
        )
    )
}

/// Whether `bi` evaluates each of its arguments and computes a number, string or Boolean
fn computes(bi: BuiltinId) -> bool {
    matches!(
        bi,
        BuiltinId::Plus
            | BuiltinId::Minus
            | BuiltinId::Times
            | BuiltinId::Div
            | BuiltinId::Mod
            | BuiltinId::Pow
            | BuiltinId::Neg
            | BuiltinId::Lt
            | BuiltinId::Gt
            | BuiltinId::Le
            | BuiltinId::Ge
            | BuiltinId::Concat
            | BuiltinId::Len
            | BuiltinId::Cardinality
            | BuiltinId::ToString
    )
}

/// The parts of a conditional expression that the value of its first part decides the use of.
/// Where a misread field decides it, TLC evaluates other parts than the field's own value leads
/// to, so those may run no effect, and sort nothing another use could show sorted
struct Conditional<'e, 'p, 'c> {
    m: &'e Machine<'p>,
    env: &'e Env<'p>,
    cx: &'e Ctx<'c>,
    /// What the first part evaluates whatever it finds
    evaluated: Vec<LocalSlot>,
    /// The operands of each comparison among the other parts, one of each pair a scalar
    compared: Vec<[&'p Expr; 2]>,
}

impl<'e, 'p, 'c> Conditional<'e, 'p, 'c> {
    /// The conditional expression `e`, if nothing but its value depends on its first part's
    fn of(m: &'e Machine<'p>, e: &'p Expr, env: &'e Env<'p>, cx: &'e Ctx<'c>) -> Option<Self> {
        let (first, rest): (&Expr, Vec<&Expr>) = match &e.kind {
            ExprKind::And(xs) | ExprKind::Or(xs) => {
                let (first, rest) = xs.split_first()?;
                (first, rest.iter().collect())
            }
            ExprKind::Implies(a, b) => (a, vec![b]),
            ExprKind::If(c, a, b) => (c, vec![a, b]),
            ExprKind::Case(arms, other) => {
                let ((first, x), rest) = arms.split_first()?;
                let rest = rest.iter().flat_map(|(p, x)| [p, x]);
                (
                    first,
                    std::iter::once(x)
                        .chain(rest)
                        .chain(other.as_deref())
                        .collect(),
                )
            }
            _ => return None,
        };
        let mut conditional = Self {
            m,
            env,
            cx,
            evaluated: Vec::new(),
            compared: Vec::new(),
        };
        conditional.evaluate(first);
        (rest.into_iter())
            .all(|x| conditional.repeats(x, 0))
            .then_some(conditional)
    }

    fn evaluate(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Local(s) => self.evaluated.push(*s),
            ExprKind::Field(x, _) | ExprKind::Not(x) => self.evaluate(x),
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) | ExprKind::Equiv(a, b) => {
                self.evaluate(a);
                self.evaluate(b);
            }
            ExprKind::In(x, _)
            | ExprKind::NotIn(x, _)
            | ExprKind::Implies(x, _)
            | ExprKind::If(x, ..) => self.evaluate(x),
            ExprKind::And(xs) | ExprKind::Or(xs) => {
                xs.first().into_iter().for_each(|x| self.evaluate(x));
            }
            ExprKind::Builtin(bi, xs) if computes(*bi) => {
                xs.iter().for_each(|x| self.evaluate(x));
            }
            _ => {}
        }
    }

    /// Whether evaluating `e`, `inside` that many frames of its own, only computes from values
    /// that are there
    fn repeats(&mut self, e: &'p Expr, inside: u32) -> bool {
        match &e.kind {
            ExprKind::Lit(_) => true,
            ExprKind::Local(s) => {
                s.depth < inside || {
                    let s = LocalSlot {
                        depth: s.depth - inside,
                        ..*s
                    };
                    self.evaluated.contains(&s) || self.value(s).is_some()
                }
            }
            ExprKind::Field(x, _) | ExprKind::Not(x) => self.repeats(x, inside),
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => {
                self.compared.push([a, b]);
                inside == 0 && self.repeats(a, 0) && self.repeats(b, 0)
            }
            ExprKind::Equiv(a, b) | ExprKind::Implies(a, b) => {
                self.repeats(a, inside) && self.repeats(b, inside)
            }
            ExprKind::If(c, a, b) => [c, a, b].into_iter().all(|x| self.repeats(x, inside)),
            ExprKind::And(xs) | ExprKind::Or(xs) | ExprKind::Tuple(xs) => {
                xs.iter().all(|x| self.repeats(x, inside))
            }
            ExprKind::Record(fs) => fs.iter().all(|(_, x)| self.repeats(x, inside)),
            ExprKind::Builtin(bi, xs) => {
                computes(*bi)
                    && *bi != BuiltinId::Cardinality
                    && xs.iter().all(|x| self.repeats(x, inside))
            }
            ExprKind::In(x, set) | ExprKind::NotIn(x, set) => {
                let literals = match &set.kind {
                    ExprKind::SetEnum(xs) => xs.iter().all(|x| matches!(x.kind, ExprKind::Lit(_))),
                    _ => names_a_set(set),
                };
                literals && self.repeats(x, inside)
            }
            ExprKind::Except(f, ups) => {
                self.repeats(f, inside)
                    && ups.iter().all(|(path, x)| {
                        path.iter().all(|at| matches!(at, PathEl::Field(_)))
                            && self.repeats(x, inside + 1)
                    })
            }
            _ => false,
        }
    }

    /// Whether each comparison has a scalar operand, so it sorted nothing. Asked once the first
    /// part has a value, as its definitions then have theirs
    fn compares_scalars(&self) -> bool {
        (self.compared.iter()).all(|pair| pair.iter().any(|x| self.is_scalar(x)))
    }

    fn is_scalar(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Lit(_) => true,
            ExprKind::Builtin(bi, _) => computes(*bi),
            ExprKind::Local(_) | ExprKind::Field(..) => match self.read(e) {
                Some(Value::Misread(read)) => read.readings().into_iter().all(is_scalar),
                v => v.as_ref().is_some_and(is_scalar),
            },
            _ => false,
        }
    }

    /// The value of a field or a definition that is there
    fn read(&self, e: &Expr) -> Option<Value> {
        match &e.kind {
            ExprKind::Local(s) => self.value(*s),
            ExprKind::Field(x, a) => match self.read(x)? {
                record @ Value::Rec(..) => {
                    let name = Value::Str(self.m.prog.atom(*a).clone());
                    record.apply(&name, self.m.budget()).ok()?
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The value a slot already has, which reading it evaluates nothing for
    fn value(&self, s: LocalSlot) -> Option<Value> {
        match lookup(self.env, s).0 {
            Binding::Val(v) => Some(v.clone()),
            Binding::Arg(_, _, memo) => memo.get(self.cx, self.m.budget()),
            Binding::Let(d, _, memo) if d.params.is_empty() && memo.may_keep() => {
                memo.get(self.cx, self.m.budget())
            }
            _ => None,
        }
    }
}

/// `v` under `reading`
fn under(reading: Reading, v: Value) -> Value {
    match v {
        Value::Misread(read) => read.under(reading).clone(),
        v => v,
    }
}

fn is_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

impl<'p> Machine<'p> {
    /// The value of `e`, which the caller looks into
    pub fn eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let operands = self.readings.operands.take();
        let value = self.held_for(operands.reading(), e, env, cx);
        let inner = self.readings.operands.replace(operands);
        let Some(reading) = operands.reading() else {
            return match value {
                Ok(Value::Misread(_)) => Err(self.refuse_misread()),
                value => value,
            };
        };
        if inner == Operands::Misread(reading) || matches!(value, Ok(Value::Misread(_))) {
            self.readings.operands.set(Operands::Misread(reading));
        }
        value.map(|v| under(reading, v))
    }

    /// The value of `e` for a caller that passes it on without looking into it, which may be a
    /// [`Value::Misread`]
    pub(crate) fn held(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // what a name stands for is kept for every use of it, so it is for no one reading
        if matches!(
            e.kind,
            ExprKind::Local(_) | ExprKind::CallLocal(..) | ExprKind::Call(..)
        ) {
            return self.for_any_reading(|| self.held_for(None, e, env, cx));
        }
        self.held_for(self.readings.operands.get().reading(), e, env, cx)
    }

    /// What `evaluate` gives whatever the operator being evaluated is read for
    pub(super) fn for_any_reading<T>(&self, evaluate: impl FnOnce() -> T) -> T {
        let operands = self.readings.operands.take();
        let value = evaluate();
        self.readings.operands.set(operands);
        value
    }

    fn held_for(&self, reading: Option<Reading>, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // Tool.eval passes the target's control to every operand, including Java
        // arguments. Only the target of an application adds KeepLazy
        let result = self
            .frame(e, || {
                if self.lazy.keep.get() {
                    self.eval_component(e, env, cx)
                } else {
                    let _g = self.enter()?;
                    self.read_node(reading, e, env, cx)
                }
            })
            .map_err(|f| self.leaves_call(e, env, f));
        self.prog.check_order().map_err(Fault::unsupported)?;
        result
    }

    /// The value of `e`, which may be a [`Value::Misread`]
    pub(super) fn eval_node(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.read_node(None, e, env, cx)
    }

    fn read_node(
        &self,
        reading: Option<Reading>,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        // no field is misread before the names are sorted
        if self.prog.exec_names.sorted() {
            if combines(e) {
                return self.under_each_reading(reading, || true, || self.node(e, env, cx));
            }
            if let Some(value) = self.conditional(reading, e, env, cx) {
                return value;
            }
        }
        self.node(e, env, cx)
    }

    /// The value of `e` under each reading where it is a [`Conditional`], and none where it is
    /// not or no field can be misread
    pub(super) fn conditional(
        &self,
        reading: Option<Reading>,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<R<Value>> {
        if !self.prog.exec_names.sorted() {
            return None;
        }
        let parts = Conditional::of(self, e, env, cx)?;
        Some(self.under_each_reading(
            reading,
            || parts.compares_scalars(),
            || self.node(e, env, cx),
        ))
    }

    /// What `evaluate` gives where a value it computes from may be misread, which `repeats` then
    /// says it may be asked again for. Only the value under `wanted` where that is given
    fn under_each_reading(
        &self,
        wanted: Option<Reading>,
        repeats: impl FnOnce() -> bool,
        evaluate: impl Fn() -> R<Value>,
    ) -> R<Value> {
        let read = |reading| {
            let outer = self.readings.operands.replace(Operands::Under(reading));
            let value = evaluate();
            let inner = self.readings.operands.replace(outer);
            (value, inner == Operands::Misread(reading))
        };
        if let Some(reading) = wanted {
            let (value, misread) = read(reading);
            if misread {
                if !repeats() {
                    return Err(self.refuse_misread());
                }
                self.readings.operands.set(Operands::Misread(reading));
            }
            return value;
        }
        let (own, misread) = read(Reading::Own);
        if !misread {
            return own;
        }
        let again = self.readings.again.get();
        if again.is_some_and(|n| n >= AGAIN) || !repeats() {
            return Err(self.refuse_misread());
        }
        // the first evaluation ran every effect the operands have
        let _deferred = self.defer_as(Deferral::Verification);
        self.readings.again.set(Some(again.unwrap_or(0) + 1));
        let (beside, _) = self.silently(|| read(Reading::Beside));
        if again.is_none() {
            self.readings.again.set(None);
        }
        self.either_reading(
            own.map(|v| under(Reading::Own, v)),
            beside.map(|v| under(Reading::Beside, v)),
        )
    }

    /// Notes that an answer rests on a misread field, which the run stops for
    fn refuse_misread(&self) -> Fault {
        self.prog.exec_names.look();
        Fault::unsupported(MISREAD)
    }

    /// The value that is `own` or `beside` as a field is read, which an answer may rest on only
    /// where both are one
    fn either_reading(&self, own: R<Value>, beside: R<Value>) -> R<Value> {
        match (own, beside) {
            (Ok(own), Ok(beside)) if own.is_one_with(&beside) => Ok(own),
            (Ok(own), Ok(beside)) => Ok(self.prog.exec_names.misread(own, beside)),
            (Err(own), Err(beside)) if own == beside => Err(own),
            // whether TLC stops here rests on the reading, or on an effect met twice
            _ => Err(self.refuse_misread()),
        }
    }

    /// The domain of `f`, which two readings of it may share
    pub(super) fn domain_of(&self, f: &Value) -> R<Value> {
        let domain = |f: &Value| f.domain(self.budget());
        match f {
            // neither a record nor a tuple is sorted to list its domain
            Value::Misread(read)
                if (read.readings().into_iter())
                    .all(|f| matches!(f, Value::Seq(..) | Value::Rec(..))) =>
            {
                self.either_reading(
                    domain(read.under(Reading::Own)),
                    domain(read.under(Reading::Beside)),
                )
            }
            f => domain(f),
        }
    }
}
