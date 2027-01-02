//! `Sequences` and `TLC!SortSeq`. TLC's Len, `\o`, Tail and SubSeq take a string as the
//! sequence of its characters, in Java's UTF-16 units, and the others refuse one

use warpspec_sema::hir::{BuiltinId, Expr};

use super::{arg_error, in_module};
use crate::error::{Fault, R};
use crate::eval::{Closure, Ctx, Env, Machine};
use crate::value::{Items, Value};

/// SubSeq's first argument: a string's UTF-16 units, or a sequence's members
enum Chars {
    Str(Vec<u16>),
    Seq(Items<Value>),
}

impl Chars {
    fn len(&self) -> usize {
        match self {
            Self::Str(units) => units.len(),
            Self::Seq(xs) => xs.len(),
        }
    }
}

impl<'p> Machine<'p> {
    /// A sequence parameter of a Java method, including its diagnostic on rejection
    pub(super) fn sequence_argument(
        &self,
        v: &Value,
        op: &str,
        rejected: impl FnOnce() -> Fault,
    ) -> R<Items<Value>> {
        match self.to_tuple(v)? {
            Some(xs) => Ok(xs),
            // to_tuple has excluded effects in the rejected body. FcnLambdaValue
            // falls back to the expression text if expanding the function fails
            None if matches!(v, Value::LazyFun(_)) => Err(Fault::module(format!(
                "Attempted to apply {op} to a function that is not a sequence"
            ))),
            None => Err(rejected()),
        }
    }

    /// The members of `v`, which operator `op` of `Sequences` takes as a sequence
    fn sequence_of(&self, v: &Value, op: &str) -> R<Items<Value>> {
        self.sequence_argument(v, op, || {
            Value::module_fault(
                v,
                format!(
                    "Attempted to apply {op} to {} {v}, which is not a sequence",
                    v.describe()
                ),
            )
        })
    }

    /// The string of the UTF-16 units `units`, interned when first built, as TLC interns
    /// the strings its operators build, which orders them. TLC keeps a lone surrogate, as
    /// `Tail` or `SubSeq` leave of a character outside the BMP, which no Rust string holds,
    /// so such a string is refused rather than replaced by U+FFFD, which would compare equal
    /// to other such strings and unequal to what TLC compares it with
    fn utf16_string(&self, units: &[u16]) -> R<Value> {
        // the string, and the interner's copy of it, take up to three bytes a unit
        self.budget()
            .admit((units.len() as u64).saturating_mul(6))?;
        let s = String::from_utf16(units).map_err(|_| {
            Fault::unsupported(
                "a string Tail or SubSeq cuts inside a character outside the BMP, which TLC keeps as a lone UTF-16 surrogate",
            )
        })?;
        Ok(Value::Str(self.prog.interner.atom(&s)))
    }

    pub(super) fn sequence_len(&self, v: &Value) -> R<Value> {
        let len = match v {
            Value::Str(a) => a.as_str().encode_utf16().count(),
            v => self.sequence_of(v, "Len")?.len(),
        };
        Ok(Value::Int(len as i64))
    }

    /// `a \o b`
    pub(super) fn concat(&self, a: &Value, b: &Value) -> R<Value> {
        let budget = self.budget();
        match (a, b) {
            (Value::Str(a), Value::Str(b)) => {
                let (a, b) = (a.as_str(), b.as_str());
                let mut s = String::new();
                budget.reserve_str(&mut s, a.len().saturating_add(b.len()))?;
                s.push_str(a);
                s.push_str(b);
                // interning keeps a copy of its own
                budget.admit(s.len() as u64)?;
                Ok(Value::Str(self.prog.interner.atom(&s)))
            }
            (Value::Str(_), b) => Err(arg_error("second", "\\o", "a string", b)),
            (a, b) => {
                let (xs, ys) = (self.sequence_of(a, "\\o")?, self.sequence_of(b, "\\o")?);
                // TLC returns the other operand itself, with the source it has
                match (xs.is_empty(), ys.is_empty()) {
                    (true, _) => return Ok(Value::tuple(ys)),
                    (false, true) => return Ok(Value::tuple(xs)),
                    (false, false) => {}
                }
                let n = xs.len().saturating_add(ys.len());
                let joined = xs.stored().iter().chain(ys.stored()).cloned();
                Ok(Value::tuple(budget.items_from(n, joined)?).with_source(false))
            }
        }
    }

    pub(super) fn append(&self, seq: &Value, x: Value) -> R<Value> {
        let xs = self.sequence_of(seq, "Append")?;
        let x = x.normalized(self.budget())?;
        let n = xs.len().saturating_add(1);
        let appended = xs.stored().iter().cloned().chain(std::iter::once(x));
        Ok(Value::tuple(self.budget().items_from(n, appended)?).with_source(false))
    }

    pub(super) fn head(&self, seq: &Value) -> R<Value> {
        self.sequence_of(seq, "Head")?
            .stored()
            .first()
            .cloned()
            .ok_or_else(|| Fault::empty_sequence("Head"))
    }

    pub(super) fn tail(&self, v: &Value) -> R<Value> {
        if let Value::Str(a) = v {
            let units = self.budget().collect(a.as_str().encode_utf16())?;
            return match units.as_slice() {
                [] => Err(Fault::empty_sequence("Tail")),
                [_, rest @ ..] => self.utf16_string(rest),
            };
        }
        match self.sequence_of(v, "Tail")?.stored() {
            [] => Err(Fault::empty_sequence("Tail")),
            [_, rest @ ..] => Ok(Value::tuple(self.budget().items_of(rest)?).with_source(false)),
        }
    }

    /// `SubSeq(v, from, to)`
    pub(super) fn sub_seq(&self, v: &Value, from: &Value, to: &Value) -> R<Value> {
        let whole = match v {
            Value::Str(a) => Chars::Str(self.budget().collect(a.as_str().encode_utf16())?),
            v => Chars::Seq(self.sequence_of(v, "SubSeq")?),
        };
        // Java converts the sequence before validating either bound
        let bound = |which, value: &Value| match value {
            Value::Int(i) => Ok(*i),
            _ => Err(arg_error(which, "SubSeq", "an integer", value)),
        };
        let (m, n) = (bound("second", from)?, bound("third", to)?);
        let out_of = |which: &str, k: i64| {
            Value::module_fault(
                v,
                format!(
                    "The {which} argument of SubSeq must be in the domain of its first argument:\n{v}\n, but instead it is\n{k}"
                ),
            )
        };
        let range = if m > n {
            0..0
        } else if m < 1 {
            return Err(out_of("second", m));
        } else if n > whole.len() as i64 {
            return Err(out_of("third", n));
        } else {
            m as usize - 1..n as usize
        };
        match whole {
            Chars::Str(units) => self.utf16_string(&units[range]),
            Chars::Seq(xs) => {
                Ok(Value::tuple(self.budget().items_of(&xs.stored()[range])?).with_source(false))
            }
        }
    }

    /// `op(vals)` as `Sequences`' Java asks it, which raises a module error for a value that
    /// is no Boolean
    fn sequence_test(&self, op: &Closure<'p>, vals: Vec<Value>, cx: &Ctx) -> R<bool> {
        self.apply_closure(op, vals, cx)?
            .as_bool()
            .map_err(in_module)
    }

    /// `SelectSeq(s, Test)`
    pub(super) fn select_seq(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let xs = self.sequence_of(&self.eval(&args[0], env, cx)?, "SelectSeq")?;
        let test = self.closure_of(&args[1], env)?;
        self.check_java_operators(BuiltinId::SelectSeq, [&test], Some(xs.len()))?;
        let budget = self.budget();
        let mut out = Vec::new();
        for x in xs.iter() {
            if self.sequence_test(&test, vec![x.clone()], cx)? {
                // `Sequences.SelectSeq` keeps each selected element in a growing
                // `ValueVec`, which -maxSetSize bounds
                budget.push(&mut out, x.clone())?;
                budget.check_set_size(out.len() as u64)?;
            }
        }
        Ok(Value::tuple(budget.items(out)?).with_source(false))
    }

    /// `SortSeq(s, Op)`
    pub(super) fn sort_seq(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let xs = self.sequence_of(&self.eval(&args[0], env, cx)?, "SortSeq")?;
        let before = self.closure_of(&args[1], env)?;
        self.check_java_operators(BuiltinId::SortSeq, [&before], Some(xs.len()))?;
        let budget = self.budget();
        let mut v = budget.vec_of(&xs)?;
        // an insertion sort: stable, and asks the order only of neighbours
        for i in 1..v.len() {
            let mut j = i;
            while j > 0 && self.sequence_test(&before, vec![v[j].clone(), v[j - 1].clone()], cx)? {
                v.swap(j, j - 1);
                j -= 1;
            }
        }
        Ok(Value::tuple(budget.items(v)?))
    }
}
