//! Whether TLC can compare the keys of a function whichever one it asks

use warpspec_sema::Atom;

use super::budget::Budget;
use super::compare::model_type;
use super::lazy::Lazy;
use super::{R, Value};

/// What a collection of values has in common at one position. Values that join one shape
/// compare by value alone: no order of comparisons can raise, and every sort ends the same
#[derive(Default)]
enum Shape {
    /// No value has reached this position
    #[default]
    Unseen,
    Bool,
    Int,
    Str,
    /// Model values of at most one type, which an untyped one takes from a typed one
    Model(Option<char>),
    /// The members of every set
    Set(Box<Shape>),
    /// The elements of every sequence, by position
    Seq(Vec<Shape>),
    /// The fields of every record, by name
    Rec(Vec<(Atom, Shape)>),
    /// The keys and the values of every other function
    Fun(Box<(Shape, Shape)>),
}

impl Shape {
    /// Joins `v`, or reports that its comparison with an earlier value may raise
    fn join(&mut self, v: &Value, budget: Budget<'_>) -> R<bool> {
        budget.tick()?;
        if matches!(self, Self::Unseen) {
            *self = match v {
                Value::Bool(_) => Self::Bool,
                Value::Int(_) => Self::Int,
                Value::Str(_) => Self::Str,
                Value::Model(m) => Self::Model(model_type(m)),
                Value::Set(_) => Self::Set(Box::default()),
                Value::Seq(..) => Self::Seq(Vec::new()),
                Value::Rec(..) => Self::Rec(Vec::new()),
                Value::Fun(..) => Self::Fun(Box::default()),
                Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => Self::Set(Box::default()),
                Value::Lazy(_) | Value::LazyFun(_) | Value::Misread(_) => return Ok(false),
            };
        }
        match (self, v) {
            (Self::Bool, Value::Bool(_))
            | (Self::Int, Value::Int(_))
            | (Self::Str, Value::Str(_)) => Ok(true),
            (Self::Model(of), Value::Model(m)) => {
                let joined = model_type(m).or(*of);
                let alike = of.is_none_or(|t| Some(t) == joined);
                *of = joined;
                Ok(alike)
            }
            (Self::Set(member), Value::Set(xs)) => all(xs, |x| member.join(x, budget)),
            (Self::Set(member), Value::Lazy(l)) => match &**l {
                Lazy::Interval(a, _) => member.join(&Value::Int(*a), budget),
                _ => Ok(false),
            },
            (Self::Seq(columns), Value::Seq(xs, _)) => {
                if columns.len() < xs.len() {
                    columns.resize_with(xs.len(), Self::default);
                }
                all(columns.iter_mut().zip(xs.iter()), |(column, x)| {
                    column.join(x, budget)
                })
            }
            (Self::Rec(columns), Value::Rec(fields, _)) => all(fields, |(name, x)| {
                let at = match columns.iter().position(|(n, _)| n == name) {
                    Some(at) => at,
                    None => {
                        columns.push((name.clone(), Self::Unseen));
                        columns.len() - 1
                    }
                };
                columns[at].1.join(x, budget)
            }),
            (Self::Fun(entry), Value::Fun(kv, _)) => all(kv, |(k, x)| {
                Ok(entry.0.join(k, budget)? && entry.1.join(x, budget)?)
            }),
            _ => Ok(false),
        }
    }
}

fn all<T>(items: impl IntoIterator<Item = T>, mut holds: impl FnMut(T) -> R<bool>) -> R<bool> {
    for item in items {
        if !holds(item)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether any two of `keys` compare by value alone, so that any sort of them gives TLC's order
/// and none raises. A false answer proves nothing
pub(super) fn sort_alike<'a>(
    keys: impl IntoIterator<Item = &'a Value>,
    budget: Budget<'_>,
) -> R<bool> {
    let mut shape = Shape::Unseen;
    all(keys, |key| shape.join(key, budget))
}
