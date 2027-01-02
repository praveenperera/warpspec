//! TLC's `elements()` over a set that holds a lazy filter, one member at a time: a filter runs
//! its predicate on a member only as the walk reaches it, after whatever the caller did with the
//! member before

use crate::builtins::Keeps;
use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, WalkFault};
use crate::eval::Machine;
use crate::eval::filter::LazyFilterEntry;
use crate::eval::members::{Members, Walked, value_is_empty};
use crate::value::{self, Atom, Dom, Items, Lazy, LazyFilterId, LazySet, Value};

/// A walk of a set in the order, and with the predicate runs, of TLC's `ValueEnumeration`
pub(crate) enum Elements<'p> {
    /// A set whose members are told with no lazy filter
    Members { members: Members, at: u128 },
    /// `SetPredValue$Enumerator`
    Filter {
        id: LazyFilterId,
        entry: LazyFilterEntry<'p>,
        base: Box<Elements<'p>>,
    },
    /// `SetCupValue$Enumerator`, the left side's members and then the right's
    Cup(Box<Elements<'p>>, Box<Elements<'p>>),
    /// `SetCapValue$Enumerator` and `SetDiffValue$Enumerator`
    Narrowed {
        walked: Box<Elements<'p>>,
        other: Value,
        keeps: Keeps,
    },
    /// `UnionValue$Enumerator`
    Union {
        sets: Box<Elements<'p>>,
        current: Option<Box<Elements<'p>>>,
    },
    /// The enumerators of `SetOfTuplesValue`, `SetOfRcdsValue` and `SetOfFcnsValue`
    Combined(Combined<'p>),
}

/// One member of each part, the last part fastest. TLC draws the next combination before it
/// returns the one it holds
pub(crate) struct Combined<'p> {
    parts: Vec<Elements<'p>>,
    next: Option<Vec<Value>>,
    form: Form,
}

/// What a combination of members makes
enum Form {
    Tuple,
    Record(Vec<Atom>),
    Function(Items<Value>, Dom),
}

impl Form {
    fn build(&self, parts: &[Value], budget: value::Budget<'_>) -> R<Value> {
        let mut values = budget.vec(parts.len())?;
        for x in parts {
            values.push(x.clone().normalized(budget)?);
        }
        match self {
            Self::Tuple => Ok(Value::tuple(budget.items(values)?)),
            Self::Record(fields) => Ok(Value::Rec(
                budget.items(fields.iter().cloned().zip(values).collect())?,
                warpspec_tlc_value::RecordForm::Record,
            )),
            Self::Function(domain, form) => {
                value::fun_sorted(domain.iter().cloned().zip(values).collect(), *form, budget)
            }
        }
    }
}

impl<'p> Combined<'p> {
    /// Opens each part and draws its first member before the next part, up to one with none
    fn open<'v>(
        m: &Machine<'p>,
        sets: impl IntoIterator<Item = &'v Value>,
        form: Form,
    ) -> Walked<Self> {
        let mut parts = Vec::new();
        let mut drawn = Vec::new();
        for set in sets {
            let mut part = Elements::open(m, set, false)?;
            let first = part.next(m)?;
            parts.push(part);
            let Some(x) = first else {
                return Ok(Self {
                    parts,
                    next: None,
                    form,
                });
            };
            drawn.push(x);
        }
        Ok(Self {
            parts,
            next: Some(drawn),
            form,
        })
    }

    fn next(&mut self, m: &Machine<'p>) -> R<Option<Value>> {
        let Some(held) = self.next.take() else {
            return Ok(None);
        };
        let mut ahead = held.clone();
        for i in (0..self.parts.len()).rev() {
            if let Some(x) = self.parts[i].next(m)? {
                ahead[i] = x;
                self.next = Some(ahead);
                break;
            }
            if i > 0 {
                ahead[i] = self.parts[i].again(m)?;
            }
        }
        self.form.build(&held, m.budget()).map(Some)
    }
}

impl<'p> Elements<'p> {
    /// Opens TLC's enumerator over `set`. `fresh_unions` holds where the unions it reaches were
    /// built for this walk
    pub(crate) fn open(m: &Machine<'p>, set: &Value, fresh_unions: bool) -> Walked<Self> {
        let budget = m.budget();
        let whole = || {
            Members::walk_in(set, budget, fresh_unions, Some(m))
                .map(|members| Self::Members { members, at: 0 })
        };
        let Value::Lazy(l) = set else { return whole() };
        if l.converted() || !tests_as_it_walks(set) {
            return whole();
        }
        match &**l {
            Lazy::Filter(id) => {
                let entry = m.lazy_filter(*id);
                entry.enumerable(m)?;
                let base = Self::open(m, &entry.set, false).map_err(|f| {
                    f.map(|f| {
                        m.leaves_filter(*id, &entry.set, &f);
                        f
                    })
                })?;
                Ok(Self::Filter {
                    id: *id,
                    entry,
                    base: Box::new(base),
                })
            }
            Lazy::Cup(a, b, _) => Ok(Self::Cup(
                Box::new(Self::open(m, a, fresh_unions)?),
                Box::new(Self::open(m, b, fresh_unions)?),
            )),
            Lazy::Cap(a, b) if value::walkable(a) => Self::narrowed(m, a, b, Keeps::Inside),
            Lazy::Cap(a, b) if value::walkable(b) => Self::narrowed(m, b, a, Keeps::Inside),
            Lazy::Diff(a, b) if value::walkable(a) => Self::narrowed(m, a, b, Keeps::Outside),
            Lazy::Union(sets) if fresh_unions && value::walkable(sets) => {
                let opened = |f| caught(l, f, budget);
                let mut sets = Box::new(Self::open(m, sets, false).map_err(opened)?);
                let current = Self::next_set(m, &mut sets).map_err(|f| l.caught(f, budget))?;
                Ok(Self::Union { sets, current })
            }
            Lazy::Union(_) => Err(WalkFault::UnionOrder(value::union_walk_refused(set))),
            Lazy::Product(ss) => Self::combined(m, set, l, ss, || Form::Tuple),
            Lazy::RecSet(fs) => {
                let mut ordered: Vec<_> = fs.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                Self::combined(m, set, l, ordered.iter().map(|(_, s)| s), || {
                    Form::Record(ordered.iter().map(|(a, _)| a.clone()).collect())
                })
            }
            Lazy::FunSet(domain, range) => {
                if is_empty(m, set).map_err(|f| caught(l, f, budget))? {
                    return Ok(Self::none());
                }
                let keys = domain.members(budget)?;
                let ranges = std::iter::repeat_n(range, keys.len());
                Self::parts(m, l, ranges, Form::Function(keys, Dom::of(domain)))
            }
            _ => whole(),
        }
    }

    fn none() -> Self {
        Self::Members {
            members: Members::Listed(Items::small(Vec::new())),
            at: 0,
        }
    }

    fn narrowed(m: &Machine<'p>, walked: &Value, other: &Value, keeps: Keeps) -> Walked<Self> {
        Ok(Self::Narrowed {
            walked: Box::new(Self::open(m, walked, false)?),
            other: other.clone(),
            keeps,
        })
    }

    fn combined<'v>(
        m: &Machine<'p>,
        set: &Value,
        l: &LazySet,
        parts: impl IntoIterator<Item = &'v Value>,
        form: impl FnOnce() -> Form,
    ) -> Walked<Self> {
        if is_empty(m, set).map_err(|f| caught(l, f, m.budget()))? {
            return Ok(Self::none());
        }
        Self::parts(m, l, parts, form())
    }

    fn parts<'v>(
        m: &Machine<'p>,
        l: &LazySet,
        parts: impl IntoIterator<Item = &'v Value>,
        form: Form,
    ) -> Walked<Self> {
        Combined::open(m, parts, form)
            .map(Self::Combined)
            .map_err(|f| caught(l, f, m.budget()))
    }

    fn next_set(m: &Machine<'p>, sets: &mut Self) -> R<Option<Box<Self>>> {
        let Some(set) = sets.next(m)? else {
            return Ok(None);
        };
        if !value::walkable(&set) {
            return Err(Fault::eval(format!(
                "Attempted to enumerate a UNION whose member {set} is non-enumerable"
            )));
        }
        let members = Self::open(m, &set, false).map_err(WalkFault::into_fault)?;
        Ok(Some(Box::new(members)))
    }

    /// The next member, `nextElement()`
    pub(crate) fn next(&mut self, m: &Machine<'p>) -> R<Option<Value>> {
        let budget = m.budget();
        match self {
            Self::Members { members, at } => {
                if *at == members.len() {
                    return Ok(None);
                }
                budget.tick()?;
                let x = members.get(*at, budget)?;
                *at += 1;
                Ok(Some(x))
            }
            Self::Filter { id, entry, base } => {
                let mut passing = || {
                    while let Some(x) = base.next(m)? {
                        if entry.test(m, &x, None)? {
                            return Ok(Some(x));
                        }
                    }
                    Ok(None)
                };
                passing().inspect_err(|f| m.leaves_filter(*id, &entry.set, f))
            }
            Self::Cup(a, b) => match a.next(m)? {
                Some(x) => Ok(Some(x)),
                None => b.next(m),
            },
            Self::Narrowed {
                walked,
                other,
                keeps,
            } => {
                while let Some(x) = walked.next(m)? {
                    let inside = m.member_in(&x, other, ValueSource::Unknown)?;
                    if keeps.accepts(inside) {
                        return Ok(Some(x));
                    }
                }
                Ok(None)
            }
            Self::Union { sets, current } => {
                while let Some(set) = current {
                    if let Some(x) = set.next(m)? {
                        return Ok(Some(x));
                    }
                    *current = Self::next_set(m, sets)?;
                }
                Ok(None)
            }
            Self::Combined(combined) => combined.next(m),
        }
    }

    /// Walks the set again from its first member, `reset()`, testing each member anew
    fn reset(&mut self, m: &Machine<'p>) -> R<()> {
        match self {
            Self::Members { at, .. } => *at = 0,
            Self::Filter { base, .. } => base.reset(m)?,
            Self::Cup(a, b) => {
                a.reset(m)?;
                b.reset(m)?;
            }
            Self::Narrowed { walked, .. } => walked.reset(m)?,
            Self::Union { sets, current } => {
                sets.reset(m)?;
                *current = Self::next_set(m, sets)?;
            }
            Self::Combined(combined) => {
                let drawn = (combined.parts.iter_mut())
                    .map(|part| part.again(m))
                    .collect::<R<Vec<_>>>()?;
                combined.next = Some(drawn);
            }
        }
        Ok(())
    }

    /// The first member of another walk of a part that gave one before
    fn again(&mut self, m: &Machine<'p>) -> R<Value> {
        self.reset(m)?;
        self.next(m)?.ok_or_else(|| {
            Fault::unsupported(
                "a lazy filter in a product that holds no member when TLC walks it again",
            )
        })
    }
}

/// Whether a walk of `set` runs a predicate on a member only as it reaches it, so the members
/// before one that fails are met first
pub(crate) fn tests_as_it_walks(set: &Value) -> bool {
    let Value::Lazy(l) = set else { return false };
    value::any_lazy_filter(set, &mut |_| true)
        || match &**l {
            Lazy::Cap(..) | Lazy::Diff(..) => value::contains_failed_filter(set),
            Lazy::Cup(a, b, listed) if !listed.known() => {
                tests_as_it_walks(a) || tests_as_it_walks(b)
            }
            _ => false,
        }
}

/// `l` catching what opening its walk raised
fn caught(l: &LazySet, fault: WalkFault, budget: value::Budget<'_>) -> WalkFault {
    fault.map(|f| l.caught(f, budget))
}

/// `set.isEmpty()`, which a filter answers at its first passing member
fn is_empty<'p>(m: &Machine<'p>, set: &Value) -> Walked<bool> {
    if !value::any_lazy_filter(set, &mut |_| true) {
        return value_is_empty(set, m.budget(), Some(m));
    }
    let Value::Lazy(l) = set else {
        unreachable!("a lazy set holds the filter")
    };
    match &**l {
        Lazy::FunSet(domain, range) => Ok(!is_empty(m, domain)? && is_empty(m, range)?),
        Lazy::RecSet(fs) => {
            let mut ordered: Vec<_> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            any_empty(m, ordered.iter().map(|(_, s)| s))
        }
        Lazy::Product(ss) => any_empty(m, ss),
        Lazy::Filter(_) | Lazy::Cup(..) | Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Union(_) => {
            Ok(Elements::open(m, set, false)?.next(m)?.is_none())
        }
        _ => value_is_empty(set, m.budget(), Some(m)),
    }
}

fn any_empty<'p, 'v>(m: &Machine<'p>, parts: impl IntoIterator<Item = &'v Value>) -> Walked<bool> {
    for part in parts {
        if is_empty(m, part)? {
            return Ok(true);
        }
    }
    Ok(false)
}
