//! How evaluation carries a [`Misread`], a record field TLC's Java reads another field's value
//! for, so that the run stops only once an answer rests on which of the two it is
//!
//! [`Machine::held`] gives one to what passes a value on without looking at it: a tuple's or
//! record's element, the value an `EXCEPT` puts in place and the one it names `@`, an argument, a
//! definition, a register. Everything else evaluates with [`Machine::eval`], which looks.
//!
//! An operator whose operands look is evaluated under each reading. Nothing rests on the reading
//! where both give one value and normalize the same lists, and the value is a misread one itself
//! where they differ. An effect is not made twice, nor after the evaluation took one reading

use std::cell::Cell;

use super::env::Env;
use super::{Ctx, Machine};
use crate::error::{Fault, R};
use crate::value::Value;
use warpspec_sema::builtin::Replay;
use warpspec_sema::hir::BuiltinId;
use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_tlc_value::order::{MISREAD, OrderLog, Reading};

/// How many evaluations may be made again inside one made again, as a definition that reads itself
/// doubles them at each step
const AGAIN: u32 = 10_000;

/// What the operands of the operator being evaluated are read for
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Operands {
    /// Anything, so a misread one is looked into
    #[default]
    Looked,
    /// The operator's value under one reading
    Under(Reading),
    /// The same, and one of them was misread
    Misread(Reading),
}

/// The state of evaluation under a [`Reading`]
#[derive(Default)]
pub(crate) struct Readings {
    operands: Cell<Operands>,
    /// Whether an evaluation under way took one reading of a value, so what it does from then on
    /// may be what TLC does not
    taken: Cell<bool>,
    /// Whether an evaluation is being made again, and how many were inside it
    again: Cell<Option<u32>>,
    /// What the evaluations normalized
    pub(super) normalized: OrderLog,
}

/// What an evaluation gives
pub(super) enum Read<T> {
    /// The one value of either reading
    One(T),
    /// The value under each reading, the field's own first
    Each(T, T),
}

/// Whether `e` can be evaluated under one reading. What a name stands for is kept for every use
/// of it, an effect would be made for one reading, and a formula over steps keeps what it finds
fn reads_operands(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Local(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Fresh(_)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
        ExprKind::Builtin(bi, _) => replays(*bi),
        ExprKind::Label(_)
        | ExprKind::Prime(_)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(..)
        | ExprKind::Equiv(..)
        | ExprKind::Eq(..)
        | ExprKind::Neq(..)
        | ExprKind::In(..)
        | ExprKind::NotIn(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Let(..)
        | ExprKind::Quant(..)
        | ExprKind::Choose(..)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::App(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Product(_) => true,
    }
}

/// Whether `bi` has no effect, so evaluating it again repeats what the first evaluation did
fn replays(bi: BuiltinId) -> bool {
    match bi.facts().replay() {
        Replay::Direct | Replay::ReadRegister => true,
        Replay::Native => bi.facts().uses().is_pure(),
        Replay::WriteRegister | Replay::Effect => false,
    }
}

impl<'p> Machine<'p> {
    /// The value of `e`, which the caller looks into
    pub fn eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        match self.readings.operands.get() {
            Operands::Looked => self.held_for(false, e, env, cx).and_then(|v| self.taken(v)),
            Operands::Under(_) | Operands::Misread(_) => {
                let value = self.held_for(true, e, env, cx)?;
                self.taken(value)
            }
        }
    }

    /// The value of `e` for a caller that passes it on without looking into it, which may be a
    /// [`Value::Misread`]
    pub(crate) fn held(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.for_any_reading(|| self.held_for(false, e, env, cx))
    }

    /// What `v` is for the operator being evaluated, which looks into it
    pub(super) fn taken(&self, v: Value) -> R<Value> {
        // most specs hold no record whose names TLC sorted away
        if !v.holds_misread() {
            return Ok(v);
        }
        match self.readings.operands.get() {
            // a read of a part looks into the part
            Operands::Looked if !matches!(v, Value::Misread(_)) => Ok(v),
            Operands::Looked => Err(self.refuse_misread()),
            Operands::Under(reading) | Operands::Misread(reading) => {
                self.readings.operands.set(Operands::Misread(reading));
                self.readings.taken.set(true);
                v.under(reading, self.budget())
            }
        }
    }

    /// [`Machine::taken`] for an operator that gives a part of `v` or its domain, which looks into
    /// no part
    pub(super) fn taken_whole(&self, v: Value) -> R<Value> {
        match v {
            Value::Misread(_) => self.taken(v),
            v => Ok(v),
        }
    }

    /// Whether the evaluation under way took one reading of a value
    pub(super) fn took_reading(&self) -> bool {
        self.readings.taken.get()
    }

    /// What `evaluate` gives whatever the operator being evaluated is read for
    pub(super) fn for_any_reading<T>(&self, evaluate: impl FnOnce() -> T) -> T {
        let operands = self.readings.operands.take();
        let value = evaluate();
        self.readings.operands.set(operands);
        value
    }

    /// The value of `e` for the operator being evaluated, under the reading of its operands where
    /// `operand` says it is one
    fn held_for(&self, operand: bool, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // Tool.eval passes the target's control to every operand, including Java
        // arguments. Only the target of an application adds KeepLazy
        let result = self
            .frame(e, || {
                if self.lazy.keep.get() {
                    self.eval_component(e, env, cx)
                } else {
                    let _g = self.enter()?;
                    if operand && reads_operands(e) {
                        self.node(e, env, cx)
                    } else {
                        self.eval_node(e, env, cx)
                    }
                }
            })
            .map_err(|f| self.leaves_call(e, env, f));
        self.prog.check_order().map_err(Fault::unsupported)?;
        self.copied_by_replay(result?)
    }

    /// The value of `e`, which may be a [`Value::Misread`]
    pub(super) fn eval_node(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if !reads_operands(e) {
            return self.for_any_reading(|| self.node(e, env, cx));
        }
        self.read(|| self.node(e, env, cx))
            .map(|value| match value {
                Read::Each(own, beside) if !own.is_one_with(&beside) => {
                    self.prog.exec_names.misread(own, beside)
                }
                Read::One(value) | Read::Each(value, _) => value,
            })
    }

    /// What `evaluate` gives under each reading of the misread values it looks into
    pub(super) fn read<T>(&self, evaluate: impl Fn() -> R<T>) -> R<Read<T>> {
        // no field is misread before the names are sorted
        if !self.prog.exec_names.sorted() {
            return evaluate().map(Read::One);
        }
        let log = &self.readings.normalized;
        let under = |reading| {
            let outer = self.readings.operands.replace(Operands::Under(reading));
            let (value, normalized) = log.watch(&evaluate);
            let inner = self.readings.operands.replace(outer);
            (value, normalized, inner == Operands::Misread(reading))
        };
        let taken = self.readings.taken.get();
        let (own, normalized, misread) = under(Reading::Own);
        if !misread {
            log.keep(normalized);
            return own.map(Read::One);
        }
        let again = self.readings.again.get();
        if again.is_some_and(|n| n >= AGAIN) {
            return Err(self.refuse_misread());
        }
        self.readings.again.set(Some(again.unwrap_or(0) + 1));
        normalized.undo();
        // the first evaluation made what effects there are before it took a reading
        self.readings.taken.set(true);
        let (beside, renormalized, _) = self.silently(|| under(Reading::Beside));
        self.readings.taken.set(taken);
        if again.is_none() {
            self.readings.again.set(None);
        }
        let same = normalized.same(&renormalized);
        log.keep(renormalized);
        match (own, beside) {
            (Ok(own), Ok(beside)) if same => Ok(Read::Each(own, beside)),
            (Err(own), Err(beside)) if same && own == beside => Err(own),
            // whether TLC stops here, or in what order it shows a list later, rests on the reading
            _ => Err(self.refuse_misread()),
        }
    }

    /// Notes that an answer rests on a misread field, which the run stops for
    pub(super) fn refuse_misread(&self) -> Fault {
        self.prog.exec_names.look();
        Fault::unsupported(MISREAD)
    }

    /// The text TLC prints for `x`, which must be one whatever `text` reads for a misread part
    pub(crate) fn text_of(&self, x: &Value, text: impl Fn(&Value) -> R<String>) -> R<String> {
        if !x.holds_misread() {
            return text(x);
        }
        let read = self.read(|| self.taken(x.clone()).and_then(|x| text(&x)))?;
        match read {
            Read::One(text) => Ok(text),
            Read::Each(own, beside) if own == beside => Ok(own),
            Read::Each(..) => Err(self.refuse_misread()),
        }
    }
}
