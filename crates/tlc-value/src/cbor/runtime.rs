//! Budgeted interpreter values and TLC name interning
use super::{Build, Data, Expand, View};
use crate::{Atom, Budget, Dom, Interner, Items, Lazy, Value, finite, fun_sorted, lazy_len};
use std::cmp::Ordering;
use warpspec_value::{Fault, R};

impl Data for Value {
    type Name = Atom;
    const ENGINE: &'static str = "interpreter";
    fn text(name: &Self::Name) -> &str {
        name.as_str()
    }
    fn string(name: Self::Name) -> Self {
        Self::Str(name)
    }
    fn error(message: String) -> Fault {
        Fault::eval(message)
    }
    fn view(&self) -> View<'_, Self> {
        match self {
            Self::Int(n) => View::Int(*n),
            Self::Bool(b) => View::Bool(*b),
            Self::Str(s) => View::Str(s),
            Self::Model(s) => View::Model(s),
            Self::Rec(fs, _) => View::Rec(fs),
            Self::Set(xs) => View::Set(xs),
            Self::Fun(kv, _) => View::Fun(kv),
            Self::Seq(xs, _) => View::Seq(xs),
            Self::Lazy(_) | Self::LazyFun(_) => View::Lazy,
            Self::Misread(m) => m.look().view(),
        }
    }
}

pub(super) struct Reader<'a> {
    pub interner: &'a Interner,
    pub budget: Budget<'a>,
}

impl Build<Value> for Reader<'_> {
    fn intern(&mut self, s: &str) -> R<Atom> {
        Ok(self.interner.atom(s))
    }
    fn compare(&self, a: &Atom, b: &Atom) -> Ordering {
        a.cmp(b)
    }
    fn model(&self, n: Atom) -> Value {
        Value::Model(n)
    }
    fn boolean(&self, b: bool) -> Value {
        Value::Bool(b)
    }
    fn integer(&self, n: i64) -> Value {
        Value::Int(n)
    }
    fn sequence(&self, xs: Vec<Value>) -> R<Value> {
        Value::seq(xs, self.budget)
    }
    fn set(&self, xs: Vec<Value>) -> R<Value> {
        // TLC wraps the complete decoded array, so no ValueVec grows
        Ok(Value::set_sorted(self.budget.items(xs)?))
    }
    fn record(&self, fields: Vec<(Atom, Value)>) -> R<Value> {
        Value::rec(fields, self.budget)
    }
    fn function(&self, kv: Vec<(Value, Value)>) -> R<Value> {
        fun_sorted(kv, Dom::Listed, self.budget)
    }
    fn listed(&self, v: &Value) -> R<Value> {
        Ok(Value::Set(v.members(self.budget)?))
    }
}

impl Expand<Value> for Budget<'_> {
    fn integer(&self, value: i64, error: impl FnOnce() -> Fault) -> R<i32> {
        self.java_int(value, error)
    }

    fn expand(&self, v: &Value, op: &str) -> R<Value> {
        let finite = |s: &Value| -> R<bool> {
            match s {
                Value::Lazy(l) => finite(l, *self).map_err(|f| match f {
                    Fault::Eval(why) => Fault::unsupported(format!(
                        "{} on the set {s}, which TLC may fail to tell finite ({why}) or refuse \
                     as infinite",
                        op
                    )),
                    f => f,
                }),
                _ => Ok(true),
            }
        };
        match v {
            Value::LazyFun(id) => self.lazy_eval()?.fun_materialize(*id),
            Value::Lazy(l) => Ok(match &**l {
                // TLC holds these as special constants, which it never enumerates, even
                // Seq({}) whose one member is <<>>
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
                    return Err(Fault::eval(format!(
                        "{op} cannot encode a special set constant:\n{v}"
                    )));
                }
                // TLC deems [D -> {x}] finite whatever D, then fails to enumerate D
                Lazy::FunSet(d, c) if !finite(d)? && count(c, *self)? == Some(1) => {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate a set of the form [D -> R],but the domain D:\n\
                         {d}\ncannot be enumerated."
                    )));
                }
                // the one function on an empty domain, whatever the codomain, which the
                // interpreter would otherwise fail to list when the codomain is infinite
                Lazy::FunSet(d, _) if count(d, *self)? == Some(0) => {
                    Value::Set(Items::small(vec![Value::empty_seq()]))
                }
                // a product with an empty factor is empty, whatever the other factors
                Lazy::RecSet(fs) if any_empty(fs.iter().map(|(_, x)| x), *self)? => {
                    Value::empty_set()
                }
                Lazy::Product(xs) if any_empty(xs.iter(), *self)? => Value::empty_set(),
                _ if !finite(v)? => {
                    return Err(Fault::eval(format!(
                        "{op} cannot encode an infinite set:\n{v}"
                    )));
                }
                _ => Value::Set(v.members(*self)?),
            }),
            _ => unreachable!(),
        }
    }
}

/// How many members a set has, told without listing it; none when it is infinite or too
/// many to count
fn count(s: &Value, budget: Budget<'_>) -> R<Option<u64>> {
    match s {
        Value::Set(xs) => Ok(Some(xs.len() as u64)),
        Value::Lazy(l) => lazy_len(l, budget),
        _ => Ok(None),
    }
}

fn any_empty<'v>(mut xs: impl Iterator<Item = &'v Value>, budget: Budget<'_>) -> R<bool> {
    xs.try_fold(false, |any, x| Ok(any || count(x, budget)? == Some(0)))
}

/// The value of the one CBOR data item in `bytes`, as `FromCBOR` gives it; `op` starts every
/// error message, such as `FromCBOR` or `CBORDeserialize could not read FILE`, and
/// `model(name)` says whether the model defines a model value of that name, as the Java
/// reuses model values but never creates them. Each string is interned through `interner`
/// as the decoder reads it, as the Java interns each as it decodes it, so a new string ranks
/// after every string interned before
pub fn decode_value(
    bytes: &[u8],
    op: &str,
    interner: &Interner,
    model: &dyn Fn(&str) -> bool,
    budget: Budget<'_>,
) -> R<Value> {
    super::decode(bytes, op, model, Reader { interner, budget })
}
