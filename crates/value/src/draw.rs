//! Startup random calls shared by the interpreter and replay evaluator

use crate::{Budget, Fault, LISTED_SUBSET_BASE, Lazy, R, Value, is_unlisted, set_len};
use serde::{Deserialize, Serialize};

/// A startup draw with its evaluated arguments and printed or parsed result
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StartupDraw<T = String> {
    /// The operation and all its inputs in argument order
    pub call: DrawCall<Input>,
    /// The value returned at startup
    pub result: T,
}

/// The arguments of each random operation
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum DrawCall<T> {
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
            Self::RandomElement(_) => "RandomElement",
            Self::RandomSubset(..) => "RandomSubset",
            Self::RandomSetOfSubsets(..) => "RandomSetOfSubsets",
            Self::TestRandomSetOfSubsets(..) => "TestRandomSetOfSubsets",
            Self::RandomSubsetSet(..) => "RandomSubsetSet",
            Self::RandomSetOfSubsetsSet(..) => "RandomSetOfSubsetsSet",
        }
    }

    /// Convert every evaluated argument to its shared identity
    pub fn identity<E>(
        self,
        mut key: impl FnMut(T) -> Result<Input, E>,
    ) -> Result<DrawCall<Input>, E> {
        use DrawCall::*;
        Ok(match self {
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Input(Key);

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
    Records(Vec<(String, Key)>),
}

impl Input {
    /// Keep symbolic sampling domains compact even when their members cannot be listed
    pub fn new(value: &Value, budget: Budget<'_>) -> R<Self> {
        // recording must never invoke predicates or functions the draw did not evaluate
        if value.has_opaque_lazy() {
            return Err(Fault::unsupported("opaque input to a startup draw"));
        }
        Key::new(value, budget).map(Self)
    }
}

impl Key {
    fn new(value: &Value, budget: Budget<'_>) -> R<Self> {
        budget.tick()?;
        let key = |v: &Value| Self::new(v, budget);
        let list = |xs: &[Value]| budget.try_collect(xs.iter().map(key));
        let fields = |xs: &[(crate::Atom, Value)]| {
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
            Value::Rec(xs) => Self::Record(fields(xs)?),
            Value::Fun(xs, _) => {
                let mut out = budget.try_collect(xs.iter().map(|(k, v)| Ok((key(k)?, key(v)?))))?;
                out.sort_unstable();
                Self::Function(out)
            }
            Value::LazyFun(_) => {
                return Err(Fault::unsupported("opaque function in a startup draw"));
            }
            Value::Lazy(l) => match &**l {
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
