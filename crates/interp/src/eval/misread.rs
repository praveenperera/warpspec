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
use super::env::Env;
use super::{Ctx, Machine};
use crate::error::{Fault, R};
use crate::value::Value;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind};
use warpspec_tlc_value::order::{MISREAD, Reading};

/// How many operators evaluated under each reading may stand inside each other, as each doubles
/// the work of those inside it
const NESTED: u32 = 6;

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

/// The state of [`Machine::held`] evaluation
#[derive(Default)]
pub(crate) struct Readings {
    operands: Cell<Operands>,
    nested: Cell<u32>,
}

/// Whether the operator of `e` evaluates each of its operands, whatever the others give, and
/// computes its value from theirs alone, so evaluating it again repeats what the first did
fn combines(e: &Expr) -> bool {
    match &e.kind {
        // a conditional operand takes its branch as part of the comparison
        ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => ![a, b]
            .iter()
            .any(|x| matches!(x.kind, ExprKind::If(..) | ExprKind::Case(..))),
        ExprKind::Not(_) | ExprKind::Equiv(..) | ExprKind::SetEnum(_) => true,
        ExprKind::Builtin(bi, _) => matches!(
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
        ),
        _ => false,
    }
}

impl<'p> Machine<'p> {
    /// The value of `e`, which the caller looks into
    pub fn eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let operands = self.readings.operands.take();
        let value = self.held(e, env, cx);
        self.readings.operands.set(operands);
        match value {
            Ok(Value::Misread(read)) => match operands {
                Operands::Looked => {
                    read.look();
                    Err(Fault::unsupported(MISREAD))
                }
                Operands::Under(reading) | Operands::Misread(reading) => {
                    self.readings.operands.set(Operands::Misread(reading));
                    Ok(read.under(reading).clone())
                }
            },
            value => value,
        }
    }

    /// The value of `e` for a caller that passes it on without looking into it, which may be a
    /// [`Value::Misread`]
    pub(crate) fn held(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // Tool.eval passes the target's control to every operand, including Java
        // arguments. Only the target of an application adds KeepLazy
        let result = self.frame(e, || {
            if self.lazy.keep.get() {
                self.eval_component(e, env, cx)
            } else {
                let _g = self.enter()?;
                self.eval_node(e, env, cx)
            }
        });
        self.prog.check_order().map_err(Fault::unsupported)?;
        result
    }

    pub(super) fn eval_node(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // no field is misread before the names are sorted
        if self.prog.exec_names.sorted() && combines(e) {
            return self.under_each_reading(|| self.node(e, env, cx));
        }
        self.node(e, env, cx)
    }

    /// What `operator`, which [`combines`] its operands, gives where one may be misread
    fn under_each_reading(&self, operator: impl Fn() -> R<Value>) -> R<Value> {
        let read = |reading| {
            let outer = self.readings.operands.replace(Operands::Under(reading));
            let value = operator();
            let misread = self.readings.operands.replace(outer) == Operands::Misread(reading);
            (value, misread)
        };
        let (own, misread) = read(Reading::Own);
        if !misread {
            return own;
        }
        let nested = self.readings.nested.get();
        if nested == NESTED {
            self.prog.exec_names.look();
            return Err(Fault::unsupported(MISREAD));
        }
        // the first evaluation ran every effect the operands have
        let _deferred = self.defer_as(Deferral::Verification);
        self.readings.nested.set(nested + 1);
        let (beside, _) = self.silently(|| read(Reading::Beside));
        self.readings.nested.set(nested);
        match (own, beside) {
            (Ok(own), Ok(beside)) if own.identical(&beside) => Ok(own),
            (Ok(own), Ok(beside)) => Ok(self.prog.exec_names.misread(own, beside)),
            // whether TLC stops here rests on the reading, or on an effect met twice
            _ => {
                self.prog.exec_names.look();
                Err(Fault::unsupported(MISREAD))
            }
        }
    }
}
