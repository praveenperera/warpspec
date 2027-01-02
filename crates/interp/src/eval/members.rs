//! The members of a set in TLC's enumeration orders, and the walks that bind them

use warpspec_sema::hir::{Bind, Expr, ExprKind};
use warpspec_tlc_value::val::ValueSources;

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, WalkFault};
use crate::eval::Machine;
use crate::eval::context::Ctx;
use crate::eval::effects::Deferral;
use crate::eval::elements::{Elements, tests_as_it_walks};
use crate::eval::env::{Env, bind_slots, enumeration_slots, push};
use crate::eval::provenance::{Provenance, Shown};
use crate::eval::state_memo::{MemoKey, StateMemo};
use crate::value::{self, Atom, Dom, Items, Lazy, LazySet, Origin, Value};

/// The members of a set value in one of TLC's enumeration orders, an interval kept as its
/// ends. [`Members::of`] is TLC's `elements()`, which a membership assignment `x' \in S`
/// walks; [`Members::normalized`] is TLC's `Ordering.NORMALIZED`, which `CHOOSE` and every
/// bounded quantifier walk
pub(crate) enum Members {
    Interval(i64, u128),
    /// `SUBSET` of a listed set, each subset made when it is reached, so a search that stops
    /// at a limit never lists them all. Its count stops at the largest `u128`, which no walk
    /// reaches
    Subset(Items<Value>, u128),
    /// `[D -> R]` with non-empty sorted `dom` and non-empty `rng`, enumerated lazily without
    /// materializing all `|R|^|D|` functions (last domain key changes fastest). Preserves
    /// repeats and element order when `rng` is an unreduced union (`!rng.sorted()`).
    FunSet {
        dom: Items<Value>,
        dom_form: Dom,
        rng: Box<Members>,
        len: u128,
    },
    /// `[f1 : S1, ...]` with fields sorted by `Atom`, enumerated lazily without materializing
    /// all records (last field changes fastest). Preserves repeats when any field set is
    /// unsorted (`!s.sorted()`).
    RecSet {
        fields: Vec<Atom>,
        sets: Vec<Members>,
        len: u128,
    },
    /// `S1 \X S2 \X ...` enumerated lazily without materializing all tuples (last factor
    /// changes fastest). Preserves raw repeats and order when any factor is unsorted
    /// (`!s.sorted()`), and computes raw length in O(k) time before `-maxSetSize` checks.
    Product {
        sets: Vec<Members>,
        len: u128,
    },
    /// A lazy union `a \cup b` whose sides are enumerated in order without deduplicating, as
    /// TLC's `SetCupValue.Enumerator` does
    Pair(Box<Members>, Box<Members>),
    Listed(Items<Value>),
    /// Members in TLC's `elements()` order, unsorted and with repeats, as a filter,
    /// intersection or difference built over a lazy union meets them
    Walk(Items<Value>),
    /// A lazy filter's prefix of passing members before the element whose predicate raised a
    /// fault: yields the prefix on demand and raises the fault only if walked past it
    PrefixFault(value::FilterPrefix),
}

/// The set of a membership assignment, opened
pub(crate) enum AssignmentWalk<'p> {
    /// Members no predicate has yet to choose, which workers may share
    Members(Members),
    OnDemand(Elements<'p>),
}

/// The result of walking a set, which keeps a union's walk order apart from other faults
pub(super) type Walked<T> = Result<T, WalkFault>;

/// Mirrors TLC's `Value.isEmpty()` (`Value.java:150-245`): delegates all non-`Cup`/`Diff`
/// leaf sets to [`value::tlc_is_empty`] so interval bounds, unreduced sets, and failed
/// filters stay owned in one place, while checking `Cup` via `Members::walk_in` + element `0`
/// (matching `SetCupValue$Enumerator.<init>()` + `nextElement() == null`).
pub(super) fn value_is_empty(
    v: &Value,
    budget: value::Budget<'_>,
    machine: Option<&Machine<'_>>,
) -> Walked<bool> {
    if let Value::Lazy(l) = v {
        match &**l {
            Lazy::FunSet(d, r) => {
                return Ok(
                    !value_is_empty(d, budget, machine)? && value_is_empty(r, budget, machine)?
                );
            }
            Lazy::RecSet(fs) => {
                // TLC's `SetOfRcdsValue` sorts fields by `UniqueString` intern order (`Atom::cmp`)
                // on construction, so `isEmpty()` inspects fields in interned order, not written order.
                let mut order: Vec<usize> = (0..fs.len()).collect();
                order.sort_by(|&i, &j| fs[i].0.cmp(&fs[j].0));
                for i in order {
                    if value_is_empty(&fs[i].1, budget, machine)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            Lazy::Product(ss) => {
                for s in ss {
                    if value_is_empty(s, budget, machine)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            Lazy::Filter(id) => {
                if let Some(m) = machine {
                    let _deferred = m.defer(Deferral::FilterPredicate);
                    let out = m.walk_filter(*id, true)?;
                    let Value::Set(xs) = Value::set_unsized(out, budget, false)? else {
                        unreachable!("set_unsized returns a Set");
                    };
                    return Ok(xs.is_empty());
                }
                return Ok(v.members_for_enum(budget)?.is_empty());
            }
            _ => {}
        }
    }
    Ok(value::tlc_is_empty(v, budget)?)
}

/// A quantifier's bound, evaluated but not yet opened
#[derive(Clone)]
pub(super) enum Bound<'p> {
    /// The members of a definition's value an earlier quantifier listed in the same state
    Walked(Items<Value>),
    Set {
        set: Value,
        /// Where a diagnostic pass says the set came from
        from: Provenance,
        /// Where to keep the members once listed
        keep: Option<(&'p StateMemo, MemoKey)>,
    },
}

impl Members {
    /// The members in TLC's `elements()` order: a lazy union's sides one after the other,
    /// a member of both met twice, and huge `SUBSET` / `[D -> R]` / `[f : S]` / `S \X T`
    /// walked lazily without materializing all members
    pub(crate) fn of(set: &Value, budget: value::Budget<'_>) -> R<Self> {
        Self::walk_in(set, budget, false, None).map_err(WalkFault::into_fault)
    }

    /// [`Members::of`] with why a walk failed, over the unions `set` reaches as built for this
    /// walk where `fresh_unions` holds
    #[cfg(test)]
    pub(super) fn walk(set: &Value, budget: value::Budget<'_>, fresh_unions: bool) -> Walked<Self> {
        Self::walk_in(set, budget, fresh_unions, None)
    }

    /// [`Members::of`] with why a walk failed, over the unions `set` reaches as built for this
    /// walk where `fresh_unions` holds; when `machine` is given, lazy filters are walked through
    /// it directly so [`WalkFault::UnionOrder`] is preserved across nested filters
    pub(super) fn walk_in(
        set: &Value,
        budget: value::Budget<'_>,
        fresh_unions: bool,
        machine: Option<&Machine<'_>>,
    ) -> Walked<Self> {
        if let Value::Lazy(l) = set {
            if l.converted() {
                return Ok(Self::Listed(set.members_for_enum(budget)?));
            }
            match &**l {
                Lazy::Interval(a, z) => {
                    let len = if z < a {
                        0
                    } else {
                        (*z as i128 - *a as i128 + 1) as u128
                    };
                    return Ok(Self::Interval(*a, len));
                }
                Lazy::Subset(s) => {
                    // `SubsetValue.elementsNormalized` lists its base with `toSetEnum`, whose
                    // growing vector -maxSetSize bounds
                    let base = s.members(budget).map_err(|f| l.caught(f, budget))?;
                    let len = u32::try_from(base.len())
                        .ok()
                        .and_then(|n| 1u128.checked_shl(n))
                        .unwrap_or(u128::MAX);
                    return Ok(Self::Subset(base, len));
                }
                Lazy::FunSet(d, r) => {
                    // Check `isEmpty()` first (`SetOfFcnsValue.elements()` checks domain then range,
                    // handling `[Nat -> {}]` and `[F -> {}]` without enumerating domain while
                    // raising errors on invalid domains such as `[[1 -> {0}] -> {}]`).
                    if value_is_empty(set, budget, machine)? {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    // `SetOfFcnsValue$Enumerator` lists its domain with `toSetEnum`, whose growing
                    // vector -maxSetSize bounds, and walks its range raw
                    let dom = d.members(budget)?;
                    if dom.is_empty() {
                        return Ok(Self::Listed(Items::small(vec![value::fun_sorted(
                            Vec::new(),
                            Dom::of(d),
                            budget,
                        )?])));
                    }
                    let rng = Self::walk_in(r, budget, false, machine)?;
                    if rng.len() == 0 {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    if rng.has_prefix_fault() {
                        return Err(Fault::unsupported(
                            "enumerating a function set whose range is a lazy filtered set whose \
                             predicate fails, whose lookahead order depends on TLC's enumerator",
                        )
                        .into());
                    }
                    let len = if rng.len() <= 1 {
                        rng.len()
                    } else {
                        u32::try_from(dom.len())
                            .ok()
                            .and_then(|exp| rng.len().checked_pow(exp))
                            .unwrap_or(u128::MAX)
                    };
                    return Ok(Self::FunSet {
                        dom,
                        dom_form: Dom::of(d),
                        rng: Box::new(rng),
                        len,
                    });
                }
                Lazy::RecSet(fs) => {
                    if value_is_empty(set, budget, machine)? {
                        return Ok(Self::Listed(Items::small(Vec::new())));
                    }
                    // Sort fields by `UniqueString` intern order before calling `Members::of`,
                    // matching `SetOfRcdsValue$Enumerator.<init>()`.
                    let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                    ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                    let mut pairs: Vec<(Atom, Members)> = Vec::with_capacity(ordered.len());
                    for (a, s) in ordered {
                        let m = Self::walk_in(s, budget, false, machine)?;
                        if m.len() == 0 {
                            return Ok(Self::Listed(Items::small(Vec::new())));
                        }
                        if m.has_prefix_fault() {
                            return Err(Fault::unsupported(
                                "enumerating a record set containing a lazy filtered set whose \
                                 predicate fails, whose lookahead order depends on TLC's enumerator",
                            ).into());
                        }
                        pairs.push((a.clone(), m));
                    }
                    let len = pairs
                        .iter()
                        .fold(1u128, |acc, (_, s)| acc.saturating_mul(s.len()));
                    let (fields, sets) = pairs.into_iter().unzip();
                    return Ok(Self::RecSet { fields, sets, len });
                }
                Lazy::Cup(a, b, _) => {
                    let ma = Self::walk_in(a, budget, fresh_unions, machine)?;
                    let mb = Self::walk_in(b, budget, fresh_unions, machine)?;
                    return Ok(Self::Pair(Box::new(ma), Box::new(mb)));
                }
                Lazy::Product(ss) => {
                    let product = Self::product_in(l, ss, budget, machine)?;
                    if product.has_prefix_fault() {
                        return Err(Fault::unsupported(
                            "enumerating a Cartesian product containing a lazy filtered set \
                                 whose predicate fails, whose lookahead order depends on TLC's \
                                 enumerator",
                        )
                        .into());
                    }
                    return Ok(product);
                }
                Lazy::Union(s) => {
                    return Self::of_union_in(set, s, budget, fresh_unions, machine);
                }
                // TLC sorts an unsorted set enumeration to walk it
                Lazy::Unreduced(_, _, value::Origin::Enum) => {}
                Lazy::Unreduced(xs, value::Walk::Elements, _) => {
                    return Ok(Self::Walk(xs.clone()));
                }
                Lazy::Held(xs, Value::Lazy(hl)) => match &**hl {
                    Lazy::Union(s) => {
                        let raw = Self::of_union_in(set, s, budget, false, machine)?;
                        if !Self::same_walk(&[raw], xs, budget)? {
                            return Err(WalkFault::UnionOrder(value::union_walk_refused(set)));
                        }
                    }
                    Lazy::Cup(a, b, _) => {
                        let ma = Self::walk_in(a, budget, false, machine)?;
                        let mb = Self::walk_in(b, budget, false, machine)?;
                        if !Self::same_walk(&[ma, mb], xs, budget)? {
                            return Err(Fault::unsupported(format!(
                                "the union {set} kept inside a value or state, which TLC \
                                 walks as written and with repeats until it converts it \
                                 in place"
                            ))
                            .into());
                        }
                    }
                    _ => {}
                },
                Lazy::Filter(id) => {
                    if let Some(m) = machine {
                        let out = m.walk_filter(*id, true)?;
                        let Value::Set(xs) = Value::set_unsized(out, budget, false)? else {
                            unreachable!("set_unsized returns a Set");
                        };
                        return Ok(Self::Listed(xs));
                    }
                }
                Lazy::FailedFilter(_, passed, failure) => {
                    return Ok(Self::PrefixFault(value::FilterPrefix::new(
                        passed.clone(),
                        failure.clone(),
                    )));
                }
                _ => {}
            }
        }
        Ok(Self::Listed(set.members_for_enum(budget)?))
    }

    /// Compare a held listing to the original walk, checking length before
    /// forcing any member and stopping at the first mismatch.
    fn same_walk(parts: &[Self], held: &[Value], budget: value::Budget<'_>) -> R<bool> {
        let len = parts.iter().fold(0u128, |n, m| n.saturating_add(m.len()));
        if len != held.len() as u128 {
            return Ok(false);
        }
        let mut expected = held.iter();
        for part in parts {
            for i in 0..part.len() {
                if Some(&part.get(i, budget)?) != expected.next() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// SetOfTuplesValue.elements catches errors opening the factors, including
    /// the first lookup for isEmpty, before nextElement walks them outside the catch
    pub(super) fn product(
        product: &LazySet,
        ss: &[Value],
        budget: value::Budget<'_>,
    ) -> Walked<Self> {
        Self::product_in(product, ss, budget, None)
    }

    fn product_in(
        product: &LazySet,
        ss: &[Value],
        budget: value::Budget<'_>,
        machine: Option<&Machine<'_>>,
    ) -> Walked<Self> {
        if value_is_empty(&Value::Lazy(product.clone()), budget, machine)
            .map_err(|f| f.map(|f| product.caught(f, budget)))?
        {
            return Ok(Self::Listed(Items::small(Vec::new())));
        }
        let mut sets = Vec::with_capacity(ss.len());
        for s in ss {
            let m = Self::walk_in(s, budget, false, machine)
                .map_err(|f| f.map(|f| product.caught(f, budget)))?;
            if m.len() == 0 {
                return Ok(Self::Listed(Items::small(Vec::new())));
            }
            sets.push(m);
        }
        let len = sets.iter().fold(1u128, |n, m| n.saturating_mul(m.len()));
        Ok(Self::Product { sets, len })
    }

    /// Walks `UNION s` in TLC's `UnionValue.elements()` order, accepting a strictly sorted
    /// duplicate-free walk unconditionally, a raw walk when `allow_unsorted` is set (freshly
    /// constructed `UNION`), and refusing otherwise because TLC's walk order changes once it
    /// converts the `UnionValue` in place
    pub(super) fn of_union_in(
        set: &Value,
        s: &Value,
        budget: value::Budget<'_>,
        allow_unsorted: bool,
        machine: Option<&Machine<'_>>,
    ) -> Walked<Self> {
        // `elements()` catches what making its enumerator raises
        let unlistable = |why: String| match set {
            Value::Lazy(l) => l.caught(Fault::eval(why), budget),
            _ => Fault::eval(why),
        };
        if !value::walkable(s) {
            return Err(unlistable(format!(
                "Attempted to enumerate the non-enumerable set {set}"
            ))
            .into());
        }
        let ms = Self::walk_in(s, budget, false, machine)?;
        if ms.has_prefix_fault() {
            return Err(Fault::unsupported(
                "enumerating UNION over a lazy filtered set whose predicate fails, whose \
                 lookahead order depends on TLC's enumerator",
            )
            .into());
        }
        let mut xs = Vec::new();
        for i in 0..ms.len() {
            budget.tick()?;
            let m = ms.get(i, budget)?;
            if !value::walkable(&m) {
                let why = format!("Attempted to enumerate {set}, but member {m} is non-enumerable");
                // the enumerator opens the first member as it is made, and any other as it steps
                return Err(match i {
                    0 => unlistable(why),
                    _ => Fault::eval(why),
                }
                .into());
            }
            let mm = Self::walk_in(&m, budget, false, machine)?;
            if mm.has_prefix_fault() {
                return Err(Fault::unsupported(
                    "enumerating UNION containing a lazy filtered set whose predicate fails, \
                     whose lookahead order depends on TLC's enumerator",
                )
                .into());
            }
            let next_total = (xs.len() as u128).saturating_add(mm.len());
            if next_total > value::LIST_LIMIT as u128 {
                return Err(Fault::unsupported(format!(
                    "listing a set of {next_total} members, more than the interpreter lists"
                ))
                .into());
            }
            for j in 0..mm.len() {
                budget.tick()?;
                budget.push(&mut xs, mm.get(j, budget)?)?;
            }
        }
        if ms.sorted() && value::strictly_sorted(&xs, budget)? {
            return Ok(Self::Listed(budget.items(xs)?));
        }
        if allow_unsorted && ms.sorted() {
            return Ok(Self::Walk(budget.items(xs)?));
        }
        Err(WalkFault::UnionOrder(value::union_walk_refused(set)))
    }

    /// The members in TLC's `Ordering.NORMALIZED`, sorted and without repeats, as
    /// `CHOOSE`, `\E`, `\A` and `{e : x \in S}` walk them. TLC's `SubsetValue` walks its
    /// subsets in that order and an interval is in it already; any other set it lists with
    /// `toSetEnum`, whose `ValueVec` enforces `-maxSetSize`
    pub(crate) fn normalized(set: &Value, budget: value::Budget<'_>) -> R<Self> {
        if let Value::Lazy(l) = set {
            match &**l {
                Lazy::Interval(a, b) => {
                    value::check_interval_size(*a, *b, budget)?;
                    return Self::of(set, budget);
                }
                Lazy::Subset(_) => return Self::of(set, budget),
                Lazy::Product(ss) => {
                    // toSetEnum walks every tuple before sorting. Asking a union for
                    // its size here would wrap a later predicate error too early
                    let m = Self::product(l, ss, budget).map_err(WalkFault::into_fault)?;
                    if m.has_prefix_fault() {
                        for i in 0..m.len() {
                            budget.tick()?;
                            m.get(i, budget)?;
                            budget.check_set_size((i + 1).min(u64::MAX as u128) as u64)?;
                        }
                    }
                    budget.check_set_size(m.len().min(u64::MAX as u128) as u64)?;
                    if m.sorted() {
                        return Ok(m);
                    }
                }
                Lazy::FunSet(..) | Lazy::RecSet(..) => {
                    // TLC's `toSetEnum` appends raw elements into a `ValueVec` before sorting
                    // and deduplicating, so `-maxSetSize` bounds the raw element count (`m.len()`),
                    // not only the deduplicated `lazy_count`. Oversized sets fall through to
                    // `set.members` (`toSetEnum`), the single owner of enumerator-init and
                    // `-maxSetSize` checks.
                    if let value::SetCount::Exact(n) = value::lazy_count(l, budget)?
                        && n <= warpspec_value::kind::value_vec_limit(budget.max_set_size)
                    {
                        let m = Self::of(set, budget)?;
                        budget.check_set_size(m.len().min(u64::MAX as u128) as u64)?;
                        if m.sorted() {
                            return Ok(m);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(Self::Listed(set.members(budget)?))
    }

    /// The set of `picked`, members taken from these in order: sorted as they are, unless
    /// a union's sides left them unsorted or repeated
    pub(crate) fn subset(&self, picked: Vec<Value>, budget: value::Budget<'_>) -> R<Value> {
        if self.sorted() {
            return Ok(Value::set_sorted(budget.items(picked)?));
        }
        Value::set_unsized(picked, budget, false)
    }

    /// The set TLC keeps lazy of `picked`, members taken from these in order, built from
    /// `origin`, which keeps the order these were met in where they are unsorted
    pub(crate) fn unreduced(
        &self,
        picked: Vec<Value>,
        origin: Origin,
        budget: value::Budget<'_>,
    ) -> R<Value> {
        Ok(Value::unreduced_walk(
            budget.items(picked)?,
            self.sorted(),
            origin,
        ))
    }

    /// Whether this enumeration wraps a lazy failed filter (`PrefixFault`) whose lookahead
    /// advance order inside compound enumerators (`FunSet`, `RecSet`, `Product`) differs from
    /// on-demand single-element indexing
    fn has_prefix_fault(&self) -> bool {
        match self {
            Self::PrefixFault(_) => true,
            Self::Pair(a, b) => a.has_prefix_fault() || b.has_prefix_fault(),
            Self::FunSet { rng, .. } => rng.has_prefix_fault(),
            Self::RecSet { sets, .. } | Self::Product { sets, .. } => {
                sets.iter().any(Self::has_prefix_fault)
            }
            Self::Listed(_) | Self::Walk(_) | Self::Interval(_, _) | Self::Subset(_, _) => false,
        }
    }

    /// Whether the members are in TLC's order without repeats
    pub(super) fn sorted(&self) -> bool {
        match self {
            Self::Interval(..) | Self::Subset(..) | Self::Listed(_) => true,
            Self::FunSet { rng, .. } => rng.sorted(),
            Self::RecSet { sets, .. } | Self::Product { sets, .. } => sets.iter().all(Self::sorted),
            Self::Pair(..) | Self::Walk(_) | Self::PrefixFault(_) => false,
        }
    }

    pub(crate) fn len(&self) -> u128 {
        match self {
            Self::Interval(_, n)
            | Self::Subset(_, n)
            | Self::FunSet { len: n, .. }
            | Self::RecSet { len: n, .. }
            | Self::Product { len: n, .. } => *n,
            Self::Pair(a, b) => a.len().saturating_add(b.len()),
            Self::Listed(xs) | Self::Walk(xs) => xs.len() as u128,
            Self::PrefixFault(passed) => passed.len() as u128 + 1,
        }
    }

    /// Split the index from the right, then force and normalize components
    /// left to right so a later error never overtakes an earlier one.
    fn combination<'a, T>(
        mut rank: u128,
        len: usize,
        part: impl Fn(usize) -> &'a Self,
        entry: impl Fn(usize, Value) -> T,
        budget: value::Budget<'_>,
    ) -> R<Vec<T>> {
        let mut indices = vec![0; len];
        for i in (0..len).rev() {
            let size = part(i).len();
            indices[i] = rank % size;
            rank /= size;
        }
        let mut out = budget.vec(len)?;
        for (i, index) in indices.into_iter().enumerate() {
            let x = part(i).get(index, budget)?.normalized(budget)?;
            out.push(entry(i, x));
        }
        Ok(out)
    }

    pub(crate) fn get(&self, i: u128, budget: value::Budget<'_>) -> R<Value> {
        Ok(match self {
            Self::Interval(a, _) => Value::Int(a + i as i64),
            Self::Subset(base, _) => value::subset_at(base, i),
            Self::FunSet {
                dom, dom_form, rng, ..
            } => {
                let kv =
                    Self::combination(i, dom.len(), |_| rng, |j, x| (dom[j].clone(), x), budget)?;
                value::fun_sorted(kv, *dom_form, budget)?
            }
            Self::RecSet { fields, sets, .. } => {
                let rec = Self::combination(
                    i,
                    fields.len(),
                    |j| &sets[j],
                    |j, x| (fields[j].clone(), x),
                    budget,
                )?;
                Value::Rec(budget.items(rec)?, warpspec_tlc_value::RecordForm::Record)
            }
            Self::Product { sets, .. } => {
                let vals = Self::combination(i, sets.len(), |j| &sets[j], |_, x| x, budget)?;
                Value::tuple(budget.items(vals)?)
            }
            Self::Pair(a, b) => {
                let n = a.len();
                if i < n {
                    a.get(i, budget)?
                } else {
                    b.get(i - n, budget)?
                }
            }
            Self::Listed(xs) | Self::Walk(xs) => xs[i as usize].clone(),
            Self::PrefixFault(prefix) => prefix.get(i as usize, budget)?,
        })
    }
}

impl<'p> Machine<'p> {
    /// Assignment walks a fresh UNION before TLC can convert it to a set enumeration. The
    /// `elements()` call on the set, built at `source`, wraps what opening the walk raises, but
    /// nothing wraps what a later member raises
    pub(crate) fn assignment_walk(
        &self,
        expr: &Expr,
        set: &Value,
        source: ValueSource,
    ) -> R<AssignmentWalk<'p>> {
        self.walk_shared(set)?;
        let fresh_unions = self.fresh_unions(expr, 32);
        let walk = if tests_as_it_walks(set) {
            Elements::open(self, set, fresh_unions).map(AssignmentWalk::OnDemand)
        } else {
            Members::walk_in(set, self.budget(), fresh_unions, Some(self))
                .map(AssignmentWalk::Members)
        };
        walk.map_err(WalkFault::into_fault)
            .inspect_err(|f| self.raised_on(source, &[], f))
    }

    /// The next member of an assignment's walk on demand
    pub(crate) fn next_element(&self, elements: &mut Elements<'p>) -> R<Option<Value>> {
        elements
            .next(self)
            .inspect_err(|f| self.leaves_enumerator(f))
    }

    /// The members of `set` as `Ordering.NORMALIZED` lists them, or none where no predicate
    /// with an effect says which they are
    fn listed_on_demand(&self, set: &Value) -> R<Option<Members>> {
        if !self.holds_filter_effect(set) {
            return Ok(None);
        }
        let listed = self.enumerated_on_demand(set)?;
        Ok(Some(Members::Listed(listed.members(self.budget())?)))
    }

    /// `set.toSetEnum()`, running each predicate as the walk reaches a member
    fn enumerated_on_demand(&self, set: &Value) -> R<Value> {
        let budget = self.budget();
        let mut elements = Elements::open(self, set, false).map_err(WalkFault::into_fault)?;
        let mut out = Vec::new();
        while let Some(x) = elements.next(self)? {
            budget.push(&mut out, x)?;
            budget.check_set_size(out.len() as u64)?;
        }
        Value::set_unsized(out, budget, false)
    }

    /// The listing `x = y` compares in place of a set of tuples, records or functions `x`, where
    /// a predicate with an effect says what `x` holds and `y` is listed already. TLC keeps the
    /// listing in the set from then on (`convertAndCache`)
    pub(super) fn listed_to_compare(&self, x: &Value, y: &Value) -> R<Option<Value>> {
        let combined = matches!(x, Value::Lazy(l)
            if matches!(**l, Lazy::Product(_) | Lazy::RecSet(_) | Lazy::FunSet(..)));
        if !combined || !matches!(y, Value::Set(_)) || !self.holds_filter_effect(x) {
            return Ok(None);
        }
        let listed = self.enumerated_on_demand(x);
        self.keeps_listing(x);
        listed.map(Some)
    }

    /// Member `i` of the walk [`Self::assignment_walk`] opened
    pub(crate) fn next_member(&self, members: &Members, i: u128) -> R<Value> {
        members
            .get(i, self.budget())
            .inspect_err(|f| self.leaves_enumerator(f))
    }

    pub(crate) fn bind_sets(&self, binds: &'p [Bind], env: &Env<'p>, cx: &Ctx) -> R<Vec<Value>> {
        Self::bounds(binds, |set| self.eval(set, env, cx))
    }

    pub(super) fn function_domains(
        &self,
        binds: &'p [Bind],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Value>> {
        Self::bounds(binds, |set| self.function_domain(set, env, cx))
    }

    /// A bound sharing the set of the one before it (`x, y \in S`) reuses its
    /// value, as TLC evaluates `S` once
    fn bounds<T: Clone>(binds: &'p [Bind], eval: impl Fn(&'p Expr) -> R<T>) -> R<Vec<T>> {
        let mut sets: Vec<T> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                _ => eval(&b.set)?,
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// The bounds of a quantifier, each evaluated before any is opened
    pub(super) fn quantifier_bounds(
        &self,
        binds: &'p [Bind],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Bound<'p>>> {
        Self::bounds(binds, |set| self.quantifier_bound(set, env, cx))
    }

    pub(super) fn quantifier_bound(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Bound<'p>> {
        let keep = match self.walk_memo(set, env) {
            None => None,
            Some(memo) => match memo.walked(cx) {
                Ok(members) => return Ok(Bound::Walked(members)),
                Err(key) => key.map(|key| (memo, key)),
            },
        };
        let (v, from) = (self.eval(set, env, cx)?, self.provenance(set, env, cx));
        // every bound is listed before the body runs
        self.sets_sorted(&[(set, &v)], env, cx);
        Ok(Bound::Set { set: v, from, keep })
    }

    /// The memo of the definition `set` names, where a use gives what its body does in the
    /// state alone. A diagnostic pass follows each evaluation through its frames
    fn walk_memo(&self, set: &'p Expr, env: &Env<'p>) -> Option<&'p StateMemo> {
        let ExprKind::Call(id, args) = &set.kind else {
            return None;
        };
        let alone = args.is_empty()
            && !self.in_diagnostic()
            && !self.lazy.keep.get()
            && !self.prog.hir.ops[*id].startup.keeps_value();
        let memo = self.prog.cache(*id).state_memo.as_ref().filter(|_| alone)?;
        self.definition_env(*id, env).is_none().then_some(memo)
    }

    /// Notes that listing the bound `set` raised `fault`. A set lists its own members, so its
    /// failure is raised through it and through the part of it that failed, where `from` says
    /// that came from. `Tool` refuses any value it cannot list itself, in a message that prints
    /// the value where `printed` says where that came from
    pub(super) fn listing_refused(
        &self,
        set: &Value,
        from: impl FnOnce() -> Provenance,
        printed: Option<Provenance>,
        fault: &Fault,
    ) {
        if value::walkable(set) {
            let source = match self.value_sources() {
                ValueSources::Inherited if self.in_diagnostic() => {
                    self.listing_source(set, &from())
                }
                _ => self.source_of(set),
            };
            return self.raised_on(source, &[], fault);
        }
        let printed: Vec<_> = (printed.into_iter())
            .map(|from| Shown::new(set, from))
            .collect();
        self.raised_on(ValueSource::Unsourced, &printed, fault);
    }

    /// The members of `bound` in the order a quantifier walks them
    pub(super) fn open(&self, bound: Bound<'p>) -> R<Members> {
        let (set, from, keep) = match bound {
            Bound::Walked(members) => return Ok(Members::Listed(members)),
            Bound::Set { set, from, keep } => (set, from, keep),
        };
        let members = match self.listed_on_demand(&set) {
            Ok(Some(members)) => return Ok(members),
            Ok(None) => Members::normalized(&set, self.budget()),
            Err(f) => Err(f),
        };
        let members = members
            .inspect_err(|f| self.listing_refused(&set, || from.clone(), Some(from.clone()), f))?;
        if let (Some((memo, key)), Members::Listed(xs)) = (keep, &members) {
            memo.keep_walk(key, xs);
        }
        Ok(members)
    }

    /// Calls `f` with the environment of each binding of `binds` to members of `sets` until it
    /// returns false, in the order of TLC's `ContextEnumerator`, which varies the first bound
    /// fastest and walks each set normalized, so a quantifier over two bounds meets an error
    /// or a witness when TLC does. `from` gives where the sets came from in a diagnostic pass
    pub(crate) fn each_binding(
        &self,
        binds: &'p [Bind],
        (sets, from): (&[Value], &[Provenance]),
        env: &Env<'p>,
        f: &mut dyn FnMut(&Env<'p>) -> R<bool>,
    ) -> R<bool> {
        let bound = |(at, set): (usize, &Value)| {
            let from = from.get(at).cloned().unwrap_or(Provenance::UNKNOWN);
            self.open(Bound::Set {
                set: set.clone(),
                from,
                keep: None,
            })
        };
        let dims = (sets.iter().enumerate())
            .map(bound)
            .collect::<R<Vec<_>>>()?;
        self.each_member_binding(binds, (&dims, from), env, f)
    }

    /// [`Machine::each_binding`] over opened bounds
    pub(super) fn each_member_binding(
        &self,
        binds: &'p [Bind],
        (dims, from): (&[Members], &[Provenance]),
        env: &Env<'p>,
        f: &mut dyn FnMut(&Env<'p>) -> R<bool>,
    ) -> R<bool> {
        let budget = self.budget();
        if dims.iter().any(|d| d.len() == 0) {
            return Ok(true);
        }
        let mut at = vec![0u128; dims.len()];
        loop {
            budget.tick()?;
            let mut inner = env.clone();
            for (at, ((b, d), &i)) in binds.iter().zip(dims).zip(&at).enumerate() {
                let x = d.get(i, budget)?;
                // `ContextEnumerator` refuses a member of another shape itself
                let slots = bind_slots(b, &x).inspect_err(|f| self.raised_here(f))?;
                let slots = self.placed(slots, (b, &x), from.get(at));
                inner = push(&inner, slots);
            }
            if !f(&inner)? {
                return Ok(false);
            }
            // advance the first bound, carrying into the next as each wraps
            let mut k = 0;
            loop {
                let Some(i) = at.get_mut(k) else {
                    return Ok(true);
                };
                *i += 1;
                if *i < dims[k].len() {
                    break;
                }
                *i = 0;
                k += 1;
            }
        }
    }

    /// Calls `f` with the environment and key of each entry of a function over `sets`, the first
    /// bound fastest, as `FcnParams.elements` walks the domain, until it returns false. `from` gives
    /// where the sets came from in a diagnostic pass
    pub(super) fn each_entry_key(
        &self,
        binds: &'p [Bind],
        (sets, from): (&[Value], &[Provenance]),
        env: &Env<'p>,
        f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>,
    ) -> R<bool> {
        let budget = self.budget();
        let domains = self.normalized_domains((sets, from))?;
        if domains.iter().any(|d| d.len() == 0) {
            return Ok(true);
        }
        let mut at = vec![0; domains.len()];
        let mut key = domains
            .iter()
            .map(|d| d.get(0, budget))
            .collect::<R<Vec<_>>>()?;
        loop {
            budget.tick()?;
            let mut entry_env = env.clone();
            for (at, (bind, part)) in binds.iter().zip(&key).enumerate() {
                let slots = enumeration_slots(bind, part)?;
                entry_env = push(&entry_env, self.placed(slots, (bind, part), from.get(at)));
            }
            if !f(&entry_env, &key)? {
                return Ok(false);
            }
            let Some(next) = (0..at.len()).find(|&i| at[i] + 1 < domains[i].len()) else {
                return Ok(true);
            };
            at[next] += 1;
            at[..next].fill(0);
            for i in 0..=next {
                key[i] = domains[i].get(at[i], budget)?;
            }
        }
    }

    /// Every domain normalized once, in order, before any key is read, as `FcnParams` creates
    /// each enumerator first. Even a domain past an empty one must sort
    fn normalized_domains(&self, (sets, from): (&[Value], &[Provenance])) -> R<Vec<Members>> {
        sets.iter()
            .enumerate()
            .map(|(at, s)| {
                let of_set = || from.get(at).cloned().unwrap_or(Provenance::UNKNOWN);
                Members::normalized(s, self.budget())
                    .inspect_err(|f| self.listing_refused(s, of_set, None, f))
            })
            .collect()
    }

    /// Calls `f` with the environment and keys of each binding of `binds` to members of
    /// `sets`, the first bound slowest, until it returns false. `from` gives where the sets
    /// came from in a diagnostic pass
    pub(crate) fn each_binding_keys(
        &self,
        binds: &'p [Bind],
        (sets, from): (&[Value], &[Provenance]),
        env: &Env<'p>,
        keys: &mut Vec<Value>,
        f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>,
    ) -> R<bool> {
        let domains = self.normalized_domains((sets, from))?;
        self.each_domain_key(binds, (&domains, from), env, keys, f)
    }

    fn each_domain_key(
        &self,
        binds: &'p [Bind],
        (domains, from): (&[Members], &[Provenance]),
        env: &Env<'p>,
        keys: &mut Vec<Value>,
        f: &mut dyn FnMut(&Env<'p>, &[Value]) -> R<bool>,
    ) -> R<bool> {
        let Some((b, rest)) = binds.split_first() else {
            return f(env, keys);
        };
        let members = &domains[0];
        let budget = self.budget();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            let slots = self.placed(enumeration_slots(b, &x)?, (b, &x), from.first());
            let env2 = push(env, slots);
            keys.push(x);
            let left = (&domains[1..], from.get(1..).unwrap_or_default());
            let more = self.each_domain_key(rest, left, &env2, keys, f)?;
            keys.pop();
            if !more {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::TlcError;

    #[test]
    fn an_out_of_order_union_walk_is_told_apart_from_other_faults() {
        let budget = value::Budget::TLC32_TEST;
        let set = |xs: &[i64]| {
            let xs = xs.iter().copied().map(Value::Int).collect();
            Value::set(xs, budget, true).unwrap()
        };
        let union = |sets: Vec<Value>| {
            let sets = Value::set(sets, budget, true).unwrap();
            Value::Lazy(LazySet::new(Lazy::Union(sets)))
        };

        let in_order = union(vec![set(&[1, 2]), set(&[3, 4])]);
        let walked = Members::walk(&in_order, budget, false).unwrap_or_else(|f| panic!("{f:?}"));
        assert_eq!(walked.len(), 4);

        let out_of_order = union(vec![set(&[1, 3]), set(&[2, 4])]);
        let fault = Members::walk(&out_of_order, budget, false).err();
        assert!(matches!(fault, Some(WalkFault::UnionOrder(_))), "{fault:?}");

        // the same refusal reached through a product keeps its kind
        let product = Value::Lazy(LazySet::new(Lazy::Product(vec![out_of_order])));
        let fault = Members::walk(&product, budget, false).err();
        assert!(matches!(fault, Some(WalkFault::UnionOrder(_))), "{fault:?}");

        let no_set = Members::walk(&Value::Int(1), budget, false).err();
        assert!(matches!(no_set, Some(WalkFault::Other(_))), "{no_set:?}");
    }

    #[test]
    fn union_order_survives_nested_lazy_filters() {
        let dir = std::env::temp_dir().join(format!(
            "warpspec_members_nested_filter_{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("NestedUnionFilter.tla");
        let cfg = dir.join("NestedUnionFilter.cfg");
        std::fs::write(
            &spec,
            "---- MODULE NestedUnionFilter ----\n\
             EXTENDS Integers\n\
             VARIABLE x\n\
             USets == UNION {SUBSET {1}, SUBSET {1, 2}}\n\
             F1 == {s \\in (USets \\cup {{3}}) : TRUE}\n\
             F2 == {s \\in F1 : TRUE}\n\
             U2 == UNION F2\n\
             Init == x = 0\n\
             Next == UNCHANGED x\n\
             ====\n",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        let prog = crate::load::load(
            &spec,
            &cfg,
            &crate::load::Options::default(),
            crate::load::LoadMode::Bfs,
        )
        .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::recursion::stack_for(None),
        );
        let eval_def = |name: &str| {
            let (id, _) = prog.hir.ops.iter().find(|(_, op)| op.name == name).unwrap();
            let expr = &prog.hir.ops[id].body;
            m.eval(expr, &None, &Ctx::CONSTANT).unwrap()
        };
        let f1 = eval_def("F1");
        let f2 = eval_def("F2");
        let u2 = eval_def("U2");
        let prod = Value::Lazy(LazySet::new(Lazy::Product(vec![f2.clone()])));

        for (label, set) in [
            ("F1", &f1),
            ("F2", &f2),
            ("UNION F2", &u2),
            ("F2 \\X", &prod),
        ] {
            let fault = Members::walk_in(set, m.budget(), false, Some(&m)).err();
            assert!(
                matches!(fault, Some(WalkFault::UnionOrder(_))),
                "{label}: {fault:?}"
            );
        }
    }

    /// A quantifier over a definition walks the members an earlier one listed in the same state,
    /// and none of another state's
    #[test]
    fn quantifiers_share_the_members_a_state_gives_a_definition() {
        let dir = std::env::temp_dir().join(format!("warpspec_walks_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (spec, cfg) = (dir.join("Walks.tla"), dir.join("Walks.cfg"));
        std::fs::write(
            &spec,
            "---- MODULE Walks ----\n\
             EXTENDS Integers\n\
             CONSTANT Procs\n\
             VARIABLES queue, other\n\
             Ids == UNION {[proc : {p}, at : DOMAIN queue[p]] : p \\in Procs}\n\
             Most == {S \\in SUBSET Ids : \\E i \\in Ids : i \\in S}\n\
             Long == \\E i \\in Ids : i.at = 2\n\
             All == \\A S \\in Most : \\E i \\in Ids : i \\in S\n\
             One == [p \\in Procs |-> <<7>>]\n\
             Two == [p \\in Procs |-> <<7, 8>>]\n\
             Init == queue = One /\\ other = 0\n\
             Next == UNCHANGED <<queue, other>>\n\
             ====\n",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nCONSTANT Procs = {p, q}\n").unwrap();
        let prog = crate::load::load(
            &spec,
            &cfg,
            &crate::load::Options::default(),
            crate::load::LoadMode::Bfs,
        )
        .unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::recursion::stack_for(None),
        );
        let named = |name: &str| {
            (prog.hir.ops.iter())
                .find(|(_, op)| op.name == name)
                .unwrap()
        };
        let state = |queue: &str| {
            let queue = m.eval(&named(queue).1.body, &None, &Ctx::CONSTANT);
            [queue.unwrap(), Value::Int(0)]
        };
        let holds = |name: &str, state: &[Value]| {
            let cx = Ctx::succ(None, crate::eval::St::Full(state));
            m.bool(&named(name).1.body, &None, &cx).unwrap()
        };
        let walked = |name: &str| {
            let memo = prog.cache(named(name).0).state_memo.as_ref().unwrap();
            memo.walk.borrow().as_ref().map(|(_, xs)| xs.clone())
        };

        let (one, two) = (state("One"), state("Two"));
        assert!(!holds("Long", &one));
        let first = walked("Ids").expect("the members of Ids");
        assert_eq!(first.len(), 2);
        assert!(holds("All", &one));
        assert!(Items::ptr_eq(&first, &walked("Ids").unwrap()));
        assert_eq!(walked("Most").unwrap().len(), 3);

        assert!(holds("Long", &two));
        assert_eq!(walked("Ids").unwrap().len(), 4);
        assert!(!holds("Long", &one));
        assert_eq!(walked("Ids").unwrap()[..], first[..]);
    }

    #[test]
    fn normalized_union_walk_keeps_the_predicate_exception() {
        let budget = value::Budget::TLC32_TEST;
        let fault = TlcError::Assert("predicate".into());
        let filter = Value::Lazy(LazySet::new(Lazy::FailedFilter(
            Value::Lazy(LazySet::new(Lazy::Interval(1, 2))),
            Items::small(vec![Value::Int(1)]),
            value::FilterFailure::new(fault.clone()),
        )));
        let union = Value::Lazy(LazySet::new(Lazy::cup(filter, Value::empty_set())));
        let walk = Members::of(&union, budget).unwrap();
        assert_eq!(walk.get(0, budget).unwrap(), Value::Int(1));
        assert_eq!(walk.get(1, budget).unwrap_err(), fault.to_fault());
        assert!(matches!(Members::normalized(&union, budget), Err(f) if f == fault.to_fault()));
    }
}
