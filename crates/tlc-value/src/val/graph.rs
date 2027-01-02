//! Functions as graphs: the domain, the key and value pairs, and application

use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::budget::Budget;
use super::lazy::{Lazy, LazySet};
use super::{Dom, Value};

pub(crate) enum IntervalCheck {
    Equality,
    Left,
    Right,
}

impl Value {
    pub(crate) fn prepare_domain(&self, budget: Budget<'_>) -> R<()> {
        if self.domain_sorts() {
            budget.compare_function(self)?;
        }
        Ok(())
    }

    // compareToInterval checks the key class even for untyped model values
    pub(crate) fn check_interval_key(
        &self,
        key: &Value,
        check: IntervalCheck,
        b: Budget<'_>,
    ) -> R<()> {
        if matches!(
            self,
            Self::Fun(_, Dom::Interval) | Self::Seq(_, Dom::Interval | Dom::Tuple)
        ) && !matches!(key, Self::Int(_))
        {
            let detail = match check {
                IntervalCheck::Equality => "an integer with non-integer:",
                IntervalCheck::Left => "integer with non-integer:",
                IntervalCheck::Right => "integer with non-integer",
            };
            return Err(Fault::eval(format!(
                "Attempted to compare {detail}\n{}.",
                crate::formats::ppr(&key.argument_text(b)?)
            )));
        }
        Ok(())
    }

    /// The domain of a function, in the form it was built in
    pub fn domain(&self, budget: Budget<'_>) -> R<Value> {
        self.prepare_domain(budget)?;
        match self {
            // TLC's domain is the set the function was built on, which may raise an error
            // testing a member where its listing, empty, does not
            Value::Seq(xs, Dom::Unbuilt) if xs.is_empty() => Err(Fault::unsupported(
                "DOMAIN of an empty function built on a set TLC holds unbuilt, which it tests members against",
            )),
            Value::Seq(xs, Dom::Interval | Dom::Tuple) => Ok(Value::Lazy(LazySet::new(
                Lazy::Interval(1, xs.len() as i64),
            ))),
            Value::Seq(xs, Dom::Listed | Dom::Unbuilt) => Ok(Value::set_sorted(
                budget.items_from(xs.len(), (1..=xs.len() as i64).map(Value::Int))?,
            )),
            // the names alone, which are right whatever values they stand beside
            Value::Rec(fs, _) => Ok(Value::set_sorted(budget.items_from(
                fs.stored().len(),
                fs.stored().iter().map(|(a, _)| Value::Str(a.clone())),
            )?)),
            Value::Fun(kv, Dom::Interval) => match (kv.stored().first(), kv.stored().last()) {
                (Some((Value::Int(a), _)), Some((Value::Int(b), _))) => {
                    Ok(Value::Lazy(LazySet::new(Lazy::Interval(*a, *b))))
                }
                _ => unreachable!("a function on an interval has integer keys"),
            },
            Value::Fun(kv, Dom::Listed | Dom::Unbuilt) => Ok(Value::set_sorted(
                budget.items_from(kv.len(), kv.stored().iter().map(|(k, _)| k.clone()))?,
            )),
            Value::LazyFun(id) => budget.lazy_eval()?.fun_domain(*id),
            v => Err(Fault::eval(format!(
                "Attempted to compute the domain of {} {}, which is not a function",
                v.describe(),
                v
            ))),
        }
    }

    /// The function's graph, in key order
    pub fn graph(&self, budget: Budget<'_>) -> R<Option<Vec<(Value, Value)>>> {
        if let Some(f) = self.sort_fault() {
            return Err(f.to_fault());
        }
        Ok(Some(match self {
            Value::Seq(xs, _) => budget.collect(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| (Value::Int(i as i64 + 1), x.clone())),
            )?,
            Value::Rec(fs, _) => {
                budget.collect(fs.iter().map(|(a, v)| (Value::Str(a.clone()), v.clone())))?
            }
            Value::Fun(kv, _) => budget.vec_of(kv)?,
            Value::LazyFun(id) => return budget.lazy_eval()?.fun_materialize(*id)?.graph(budget),
            _ => return Ok(None),
        }))
    }

    // comparisons have already checked the domain fault, so explicit keys
    // can be borrowed even during the many comparisons of a set sort
    pub(super) fn comparison_graph(
        &self,
        b: Budget<'_>,
    ) -> R<std::borrow::Cow<'_, [(Value, Value)]>> {
        match self {
            Self::Fun(kv, _) => Ok(std::borrow::Cow::Borrowed(kv)),
            _ => Ok(std::borrow::Cow::Owned(
                self.graph(b)?.expect("function graph"),
            )),
        }
    }

    /// [`Self::apply`] where TLC puts a new value in place of `f[k]` without reading it
    pub fn apply_unread(&self, k: &Value, budget: Budget<'_>) -> R<Option<Value>> {
        match self {
            Value::Rec(fs, _) => {
                let slot = self.select_slot(k, budget)?;
                Ok(slot.map(|i| fs.stored()[i].1.clone()))
            }
            _ => self.apply(k, budget),
        }
    }

    /// `f[k]`, a [`Value::Misread`] where TLC reads another field's value, or None when `k` is
    /// not in the domain; an error where TLC cannot compare `k`
    /// with the domain's members
    pub fn apply(&self, k: &Value, budget: Budget<'_>) -> R<Option<Value>> {
        Ok(match self {
            Value::LazyFun(id) => return budget.lazy_eval()?.fun_select(*id, k),
            Value::Seq(xs, _) => self.select_slot(k, budget)?.map(|i| xs.stored()[i].clone()),
            Value::Rec(fs, _) => self.select_slot(k, budget)?.map(|i| fs.field(i)),
            Value::Fun(kv, _) => kv.lookup_slot(k, budget)?.map(|i| kv.stored()[i].1.clone()),
            _ => return self.select_slot(k, budget).map(|_| None),
        })
    }
}
