//! Startup observations shared by the interpreter and replay evaluator

use crate::{Budget, Lazy, Value, is_unlisted, set_len};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::Arc;
use warpspec_value::{Fault, LISTED_SUBSET_BASE, R};

/// A startup draw with its evaluated arguments and printed or parsed result
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StartupDraw<T = String, I = Input> {
    /// The operation and all its inputs in argument order
    pub call: DrawCall<I>,
    /// The value returned at startup
    pub result: T,
}

/// A complete startup record with each distinct argument stored once
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct DrawRecord {
    inputs: Vec<Input>,
    draws: Vec<StartupDraw<String, usize>>,
}

impl DrawRecord {
    /// Resolve all argument references before replay can consume a result
    pub fn resolve(self) -> Result<Vec<StartupDraw>, String> {
        self.draws
            .into_iter()
            .map(|draw| {
                let call = draw.call.try_map(|id| {
                    self.inputs
                        .get(id)
                        .cloned()
                        .ok_or_else(|| format!("missing startup draw input {id}"))
                })?;
                Ok(StartupDraw {
                    call,
                    result: draw.result,
                })
            })
            .collect()
    }
}

/// Interns evaluated arguments by structural equality for a single startup
#[derive(Default)]
pub struct DrawRecorder {
    table: BTreeMap<Input, usize>,
    record: DrawRecord,
}

impl DrawRecorder {
    /// Append a call in evaluation order without storing another copy of a repeated domain
    pub fn push(&mut self, draw: StartupDraw) {
        let call = draw
            .call
            .try_map(|input| {
                let id = self.table.entry(input.clone()).or_insert_with(|| {
                    self.record.inputs.push(input);
                    self.record.inputs.len() - 1
                });
                Ok::<_, std::convert::Infallible>(*id)
            })
            .unwrap();
        self.record.draws.push(StartupDraw {
            call,
            result: draw.result,
        });
    }

    /// Discard the lookup table after startup
    pub fn finish(self) -> DrawRecord {
        self.record
    }
}

/// The arguments of each recorded operation
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DrawCall<T> {
    /// Signed Java seconds with the sign bit cleared
    JavaTime,
    /// A member of the domain
    RandomElement(T),
    /// Sample size and domain
    RandomSubset(T, T),
    /// Sample count, expected size and domain
    RandomSetOfSubsets(T, T, T),
    /// One of five trials with the given count, expected size and domain
    TestRandomSetOfSubsets(T, T, T),
    /// Sample count, probability and domain
    RandomSubsetSet(T, T, T),
    /// Sample count, expected size, domain and fourth argument
    RandomSetOfSubsetsSet(T, T, T, T),
}

impl<T> DrawCall<T> {
    /// TLC operator name for diagnostics and effect tracking
    pub fn name(&self) -> &'static str {
        match self {
            Self::JavaTime => "JavaTime",
            Self::RandomElement(_) => "RandomElement",
            Self::RandomSubset(..) => "RandomSubset",
            Self::RandomSetOfSubsets(..) => "RandomSetOfSubsets",
            Self::TestRandomSetOfSubsets(..) => "TestRandomSetOfSubsets",
            Self::RandomSubsetSet(..) => "RandomSubsetSet",
            Self::RandomSetOfSubsetsSet(..) => "RandomSetOfSubsetsSet",
        }
    }

    /// Convert all arguments in order without changing the operator
    pub fn try_map<U, E>(self, mut key: impl FnMut(T) -> Result<U, E>) -> Result<DrawCall<U>, E> {
        use DrawCall::*;
        Ok(match self {
            JavaTime => JavaTime,
            RandomElement(s) => RandomElement(key(s)?),
            RandomSubset(k, s) => RandomSubset(key(k)?, key(s)?),
            RandomSetOfSubsets(k, n, s) => RandomSetOfSubsets(key(k)?, key(n)?, key(s)?),
            TestRandomSetOfSubsets(k, n, s) => TestRandomSetOfSubsets(key(k)?, key(n)?, key(s)?),
            RandomSubsetSet(k, p, s) => RandomSubsetSet(key(k)?, key(p)?, key(s)?),
            RandomSetOfSubsetsSet(k, n, s, t) => {
                RandomSetOfSubsetsSet(key(k)?, key(n)?, key(s)?, key(t)?)
            }
        })
    }
}

/// Structural argument identity independent of interner indices and display syntax
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Input(Arc<Key>);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
enum Key {
    Bool(bool),
    Int(i64),
    Str(String),
    Model(String),
    Set(Vec<Key>),
    Tuple(Vec<Key>),
    Record(Vec<(String, Key)>),
    Function(Vec<(Key, Key)>),
    Nat,
    Integers,
    Strings,
    Sequences(Box<Key>),
    Cup(Box<(Key, Key)>),
    Cap(Box<(Key, Key)>),
    Difference(Box<(Key, Key)>),
    Union(Box<Key>),
    Interval(i64, i64),
    Product(Vec<Key>),
    Subset(Box<Key>),
    Functions(Box<(Key, Key)>),
    Any,
    Permutations(Box<Key>),
    Records(Vec<(String, Key)>),
}

impl Input {
    /// Keep symbolic sampling domains compact even when their members cannot be listed
    pub fn new(value: &Value, budget: Budget<'_>) -> R<Self> {
        // recording must never invoke predicates or functions the draw did not evaluate
        if value.has_opaque_lazy() {
            return Err(Fault::unsupported("opaque input to a startup draw"));
        }
        Key::new(value, budget).map(|key| Self(Arc::new(key)))
    }
}

impl Key {
    fn new(value: &Value, budget: Budget<'_>) -> R<Self> {
        budget.tick()?;
        let key = |v: &Value| Self::new(v, budget);
        let list = |xs: &[Value]| budget.try_collect(xs.iter().map(key));
        let fields = |xs: &[(crate::Atom, Value)]| -> R<Vec<(String, Self)>> {
            let mut out =
                budget.try_collect(xs.iter().map(|(k, v)| Ok((k.as_str().to_owned(), key(v)?))))?;
            out.sort_unstable();
            Ok(out)
        };
        Ok(match value {
            Value::Int(i) => Self::Int(*i),
            Value::Bool(b) => Self::Bool(*b),
            Value::Str(s) => Self::Str(s.as_str().to_owned()),
            Value::Model(m) => Self::Model(m.as_str().to_owned()),
            Value::Seq(xs, _) => Self::Tuple(list(xs)?),
            Value::Rec(xs, _) => Self::Record(fields(xs)?),
            Value::Fun(xs, _) => {
                let mut out = budget.try_collect(xs.iter().map(|(k, v)| Ok((key(k)?, key(v)?))))?;
                out.sort_unstable();
                Self::Function(out)
            }
            Value::Misread(m) => key(m.look())?,
            Value::LazyFun(_) => {
                return Err(Fault::unsupported("opaque function in a startup draw"));
            }
            Value::Lazy(l) => match &**l {
                Lazy::Any => Self::Any,
                Lazy::Perms(s) => Self::Permutations(Box::new(key(s)?)),
                Lazy::Interval(a, b) if a > b => Self::Set(Vec::new()),
                Lazy::Interval(a, b) => Self::Interval(*a, *b),
                Lazy::Nat => Self::Nat,
                Lazy::Int => Self::Integers,
                Lazy::Strings => Self::Strings,
                Lazy::Seq(s) => Self::Sequences(Box::new(key(s)?)),
                Lazy::Diff(a, b) => Self::Difference(Box::new((key(a)?, key(b)?))),
                Lazy::Cup(a, b, _) if is_unlisted(l) => Self::Cup(Box::new((key(a)?, key(b)?))),
                Lazy::Cap(a, b) if is_unlisted(l) => Self::Cap(Box::new((key(a)?, key(b)?))),
                Lazy::Union(s) if is_unlisted(l) => Self::Union(Box::new(key(s)?)),
                // CV lists small power sets, including those nested in other domains
                Lazy::Subset(s)
                    if set_len(s, budget)?.is_some_and(|n| n <= LISTED_SUBSET_BASE as u64) =>
                {
                    Self::set(list(&value.members_for_enum(budget)?)?)
                }
                Lazy::Product(xs) => Self::Product(list(xs)?),
                Lazy::Subset(s) => Self::Subset(Box::new(key(s)?)),
                Lazy::RecSet(xs) => Self::Records(fields(xs)?),
                Lazy::FunSet(a, b) => Self::Functions(Box::new((key(a)?, key(b)?))),
                Lazy::Held(xs, _) | Lazy::Unreduced(xs, ..) => Self::set(list(xs)?),
                Lazy::Filter(_) | Lazy::FailedFilter(..) => {
                    return Err(Fault::unsupported("opaque filter in a startup draw"));
                }
                Lazy::Cup(..) | Lazy::Cap(..) | Lazy::Union(_) => {
                    Self::set(list(&value.members_for_enum(budget)?)?)
                }
            },
            Value::Set(xs) => Self::set(list(xs)?),
        })
    }

    fn set(mut xs: Vec<Self>) -> Self {
        xs.sort_unstable();
        xs.dedup();
        // the generator lists small intervals while the interpreter keeps their bounds
        if let (Some(Self::Int(lo)), Some(Self::Int(hi))) = (xs.first(), xs.last())
            && xs.iter().enumerate().all(
                |(i, v)| matches!(v, Self::Int(n) if i128::from(*n) - i128::from(*lo) == i as i128),
            )
        {
            return Self::Interval(*lo, *hi);
        }
        Self::Set(xs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equivalent_inputs_share_one_entry_without_merging_draws() {
        let budget = Budget::TLC32_TEST;
        let interval = |a, b| Value::Lazy(Lazy::Interval(a, b).into());
        let listed = Value::set(vec![Value::Int(2), Value::Int(1)], budget, false).unwrap();
        let mut recorder = DrawRecorder::default();
        for (domain, result) in [(interval(1, 2), "1"), (listed, "2"), (interval(1, 3), "1")] {
            recorder.push(StartupDraw {
                call: DrawCall::RandomElement(Input::new(&domain, budget).unwrap()),
                result: result.into(),
            });
        }
        let record = recorder.finish();
        assert_eq!(record.inputs.len(), 2);
        assert_eq!(
            record.draws.iter().map(|d| d.call).collect::<Vec<_>>(),
            [
                DrawCall::RandomElement(0),
                DrawCall::RandomElement(0),
                DrawCall::RandomElement(1)
            ]
        );
        let bytes = serde_json::to_vec(&record).unwrap();
        let draws = serde_json::from_slice::<DrawRecord>(&bytes)
            .unwrap()
            .resolve()
            .unwrap();
        assert_eq!(draws[0].call, draws[1].call);
        assert_ne!(draws[0].call, draws[2].call);
        assert_eq!(
            draws.iter().map(|d| d.result.as_str()).collect::<Vec<_>>(),
            ["1", "2", "1"]
        );
        assert_eq!(
            Input::new(&interval(1, 0), budget).unwrap(),
            Input::new(&Value::empty_set(), budget).unwrap()
        );
    }

    #[test]
    fn power_sets_follow_the_shared_listing_limit() {
        let key = |n| {
            let base = Value::Lazy(Lazy::Interval(1, n).into());
            let domain = Value::Lazy(Lazy::Subset(base).into());
            Input::new(&domain, Budget::TLC32_TEST).unwrap()
        };
        let limit = LISTED_SUBSET_BASE as i64;
        assert!(matches!(&*key(limit).0, Key::Set(xs) if xs.len() == 1 << LISTED_SUBSET_BASE));
        assert!(
            matches!(&*key(limit+1).0, Key::Subset(base) if **base == Key::Interval(1,limit+1))
        );
    }
}
