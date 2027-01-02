//! Sets TLC keeps unlisted: their descriptions, sources and cached listings
//!
//! A [`LazySet`] owns its source and its listing. Other modules ask it to list, sort or mark
//! itself, so no comparison or walk can publish half of a listing

use crate::SetSource;
use std::cell::Cell;
use std::cell::OnceCell;
use std::cmp::Ordering;
use std::hash::Hash;
use std::hash::Hasher;
use std::rc::Rc;
use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::closure::{FilterFailure, LazyFilterId};
use super::items::Items;
use super::sort::sort_dedup_with;

/// A shared lazy set with the source TLC attaches during error replay
///
/// Source belongs to the object, never its structural equality or hash. TLC's
/// FastTool builds constants and earlier states without a source. CallStackTool
/// attaches one to the result of a set operator when it replays the failing action
#[derive(Clone)]
pub struct LazySet(Rc<LazyObject>);

/// Generation-specific comparison of described sets used as layout keys
pub trait SetOrder {
    /// Compare the sets, or defer to the structural tie break
    fn compare(&self, a: &Value, b: &Value) -> Option<Ordering>;
}

struct LazyObject {
    order: Option<Rc<dyn SetOrder>>,
    set: Lazy,
    source: Cell<SetSource>,
    listing: ListingState,
}

// keep mutable TLC iteration state separate from the structural Rust key
#[derive(Clone)]
enum ListingState {
    None,
    Converted(Listed),
    Permutations(Listed),
    Literal(Rc<OnceCell<Items<Value>>>),
    ModelUnion {
        position: usize,
        cache: Rc<OnceCell<Items<Value>>>,
    },
}

/// Whether TLC holds `set` as a `SetPredValue`, which `CallStackTool.eval` copies without its
/// source each time an expression evaluates to one
fn drops_source(set: &Lazy) -> bool {
    match set {
        Lazy::Filter(_) | Lazy::FailedFilter(..) | Lazy::Unreduced(_, _, Origin::Filter(..)) => {
            true
        }
        Lazy::Held(_, Value::Lazy(held)) => drops_source(held),
        _ => false,
    }
}

impl LazySet {
    /// A set built in the expression being evaluated. Module values come
    /// from Java overrides, outside Tool's calls to setSource
    pub fn new(set: Lazy) -> Self {
        let source = match set {
            Lazy::Any
            | Lazy::Perms(_)
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Seq(_) => SetSource::None,
            _ => SetSource::Expression,
        };
        let listing = match set {
            Lazy::Union(_)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::FunSet(..)
            | Lazy::RecSet(_)
            | Lazy::Product(_)
            | Lazy::Unreduced(_, _, Origin::Cap(..) | Origin::Diff(..)) => {
                ListingState::Converted(Listed::default())
            }
            Lazy::Perms(_) => ListingState::Permutations(Listed::default()),
            Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => {
                ListingState::Literal(Rc::default())
            }
            _ => ListingState::None,
        };
        Self::with_source(set, source, listing)
    }

    /// Attach the comparison owner before publishing a staged set
    pub fn staged(set: Lazy, order: Rc<dyn SetOrder>) -> Self {
        let mut value = Self::new(set);
        Rc::get_mut(&mut value.0).expect("new description").order = Some(order);
        value
    }

    /// Source status used when TLC catches a fault on this object
    pub fn source(&self) -> SetSource {
        self.0.source.get()
    }

    fn with_source(set: Lazy, source: SetSource, listing: ListingState) -> Self {
        let source = match drops_source(&set) {
            true => SetSource::None,
            false => source,
        };
        Self(Rc::new(LazyObject {
            order: None,
            set,
            source: Cell::new(source),
            listing,
        }))
    }

    /// The union of a listed set of untyped model values and one more, written at the end: the
    /// sorted place of that last member is known, so listing the union compares nothing
    pub(super) fn model_union(written: Items<Value>, position: usize) -> Self {
        Self::with_source(
            Lazy::Unreduced(written, Walk::Elements, Origin::Enum),
            SetSource::Expression,
            ListingState::ModelUnion {
                position,
                cache: Rc::default(),
            },
        )
    }

    /// Whether the set is a [`LazySet::model_union`], whose members can defer no fault
    pub(super) fn is_model_union(&self) -> bool {
        matches!(self.0.listing, ListingState::ModelUnion { .. })
    }

    /// What compares this set with another where it was staged under an owner
    pub(super) fn order_owner(&self) -> Option<&dyn SetOrder> {
        self.0.order.as_deref()
    }

    /// This filter as TLC builds it for one use that only tests members, which never lists it,
    /// over `base` of its own base; none for any other set
    pub fn unlisted_filter(&self, base: Value) -> Option<Self> {
        let Lazy::Unreduced(xs, walk, Origin::Filter(_, listed)) = &**self else {
            return None;
        };
        if listed.known() {
            return None;
        }
        let origin = Origin::Filter(base, Listed::unlisted());
        Some(self.normalized(Lazy::Unreduced(xs.clone(), *walk, origin)))
    }

    // normalization changes the representation of the same TLC object
    pub(crate) fn normalized(&self, set: Lazy) -> Self {
        Self(Rc::new(LazyObject {
            order: self.0.order.clone(),
            set,
            source: Cell::new(self.source()),
            listing: self.0.listing.clone(),
        }))
    }

    /// Whether two handles refer to the same TLC object
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Rc::ptr_eq(&a.0, &b.0)
    }

    /// Whether listing one set converts the other, even through a new source
    pub fn shares_listing(&self, other: &Self) -> bool {
        matches!((self.conversion(), other.conversion()), (Some(a), Some(b)) if Rc::ptr_eq(&a.0, &b.0))
    }

    /// Whether TLC has replaced the set by its sorted listing in place (`convertAndCache`),
    /// shared by every alias of the object. Until then TLC walks the set it was built from,
    /// repeats included. A held set answers for the set TLC holds, and a set TLC never
    /// converts, or sizes without a walk, has none
    pub fn conversion(&self) -> Option<&Listed> {
        match (&**self, &self.0.listing) {
            (Lazy::Held(_, Value::Lazy(held)), _) => held.conversion(),
            (Lazy::Held(..), _) => None,
            (Lazy::Cup(_, _, listed), _)
            | (Lazy::Unreduced(_, _, Origin::Filter(_, listed)), _)
            | (_, ListingState::Converted(listed)) => Some(listed),
            _ => None,
        }
    }

    /// Whether TLC is known to have converted the set ([`LazySet::conversion`])
    pub fn converted(&self) -> bool {
        self.conversion().is_some_and(Listed::known)
    }

    /// Records that TLC has converted the set in place, for every alias of the object
    pub fn mark_converted(&self) {
        if let Some(listed) = self.conversion() {
            listed.set();
        }
    }

    /// Shared normalization state of a symbolic permutation enumeration
    pub fn permutation_listing(&self) -> Option<&Listed> {
        if let Lazy::Held(_, Value::Lazy(base)) = &**self {
            return base.permutation_listing();
        }
        match &self.0.listing {
            ListingState::Permutations(listed) => Some(listed),
            _ => None,
        }
    }

    pub(crate) fn list_permutations(&self, b: Budget<'_>) {
        if b.publishes_listings() {
            self.mark_permutations_listed();
        }
    }

    pub(crate) fn mark_permutations_listed(&self) {
        if let Some(listed) = self.permutation_listing() {
            listed.set();
        }
    }

    /// The cached listing of a literal, distinct from its written order
    pub fn sorted_literal(&self) -> Option<&Items<Value>> {
        self.literal_cache()?.get()
    }

    fn literal_cache(&self) -> Option<&OnceCell<Items<Value>>> {
        match &self.0.listing {
            ListingState::Literal(cache) | ListingState::ModelUnion { cache, .. } => Some(cache),
            _ => None,
        }
    }

    /// Restore a worker's literal without repeating comparisons or changing its structural key
    pub fn listed_literal(written: Items<Value>, sorted: Items<Value>) -> Self {
        Self::with_source(
            Lazy::Unreduced(written, Walk::Elements, Origin::Enum),
            SetSource::Expression,
            ListingState::Literal(Rc::new(OnceCell::from(sorted))),
        )
    }

    /// A literal's members sorted, kept for every alias where `budget` compares as TLC does
    pub(super) fn normalize_literal(
        &self,
        xs: &Items<Value>,
        budget: Budget<'_>,
    ) -> R<Items<Value>> {
        if let Some(items) = self.sorted_literal() {
            return Ok(items.clone());
        }
        let items = if xs.len() <= 1 {
            xs.clone()
        } else if let ListingState::ModelUnion { position, .. } = self.0.listing {
            let (last, prefix) = xs.split_last().expect("nonempty model union");
            if position == prefix.len() {
                xs.clone()
            } else {
                budget.items_from(
                    xs.len(),
                    prefix[..position]
                        .iter()
                        .chain(std::iter::once(last))
                        .chain(&prefix[position..])
                        .cloned(),
                )?
            }
        } else {
            let mut sorted = budget.vec_of(xs)?;
            sort_dedup_with(&mut sorted, budget)?;
            budget.items(sorted)?
        };
        // TLC sorts the set in place
        if let Some(sourced) = xs.0.sourced() {
            items.0.set_sourced(sourced);
        }
        if budget.publishes_listings()
            && let Some(cache) = self.literal_cache()
        {
            cache.get_or_init(|| items.clone());
        }
        Ok(items)
    }

    /// A value available before TLC starts replay has no source
    pub fn clear_source(&self) {
        self.0.source.set(SetSource::None);
    }

    /// Apply TLC's hasSource check at the operation that caught the fault
    pub fn caught(&self, fault: Fault, budget: Budget<'_>) -> Fault {
        match self.source() {
            SetSource::Expression => budget.caught(fault, |fault| fault.wrapped().sourced()),
            SetSource::None => fault,
        }
    }
}

impl From<Lazy> for LazySet {
    fn from(set: Lazy) -> Self {
        Self::new(set)
    }
}

impl std::ops::Deref for LazySet {
    type Target = Lazy;

    fn deref(&self) -> &Lazy {
        &self.0.set
    }
}

impl AsRef<Lazy> for LazySet {
    fn as_ref(&self) -> &Lazy {
        self
    }
}

/// A set kept unlisted
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lazy {
    /// Universal set, which has no enumeration or equality operation
    Any,
    /// Permutations of a finite domain, stored without listing its bijections
    Perms(Value),
    /// `a..b`
    Interval(i64, i64),
    Nat,
    Int,
    /// `STRING`
    Strings,
    /// `SUBSET S`
    Subset(Value),
    /// `[S -> T]`
    FunSet(Value, Value),
    /// `[a : S, ...]`, sorted by field
    RecSet(Vec<(Atom, Value)>),
    /// `S \X T \X ...`
    Product(Vec<Value>),
    /// `Seq(S)`
    Seq(Value),
    /// `S \cup T` kept lazy (`SetCupValue`), tracking whether TLC has converted and cached
    /// its sorted listing in place (`convertAndCache`)
    Cup(Value, Value, Listed),
    /// `S \cap T` with neither side enumerable, which TLC keeps unlisted to test membership in
    Cap(Value, Value),
    /// `S \ T` with `S` infinite, which TLC keeps unlisted to test membership in
    Diff(Value, Value),
    /// `UNION S` kept lazy (`UnionValue`), for any `S` that is not a set enumeration of set
    /// enumerations. TLC tests a member against each member of `S` in turn ([`union_member`])
    /// and asks each whether it is finite ([`union_finite`]), listing the union only where it
    /// must (to size, compare, write, enumerate or fingerprint it)
    Union(Value),
    /// `{x \in S : P}` kept lazy (`SetPredValue`) as an opaque evaluator handle
    Filter(LazyFilterId),
    /// A set TLC keeps lazy until it must normalize it (`{x \in S : P}` over an `S` that is
    /// no set enumeration or interval, `S \cap T` with neither one, and `S \ T` with `S` no
    /// one), listed as the interpreter built it, in the order [`Walk`] says, with the sets
    /// TLC built it from. TLC's `-maxSetSize` bounds it only where TLC normalizes it, never
    /// in a membership test or an `x' \in` walk
    Unreduced(Items<Value>, Walk, Origin),
    /// A lazy set other than an interval kept inside a value or a state, listed sorted and
    /// without repeats, and the set TLC holds there, the second value. TLC holds no set
    /// enumeration there, so the set is never `Reducible`, and TLC tests a member against
    /// the set it holds rather than the listing. Listing it settled `-maxSetSize`, which
    /// bounds the same count wherever it is listed again
    Held(Items<Value>, Value),
    /// A lazy filter `{x \in S : P}` over a non-`Reducible` base `S` whose predicate raised a
    /// TLC evaluation fault while walking `S` after yielding `passed`: TLC builds a
    /// `SetPredValue` without evaluating `P`, yields `passed` on demand in `elements()`, and
    /// raises the fault only if walked past `passed` or forced (`toSetEnum`, `toString`,
    /// `size`, `=`, or `fingerPrint`)
    FailedFilter(Value, Items<Value>, FilterFailure),
}

impl Lazy {
    /// Constructs an un-converted `S \cup T` (`SetCupValue`)
    pub fn cup(a: Value, b: Value) -> Self {
        Self::Cup(a, b, Listed::default())
    }
}

/// The sets TLC built a [`Lazy::Unreduced`] set from, which it tests a member against
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    /// `{x \in S : P}`, holding S: TLC tests `x \in S` and then `P(x)` until it lists the
    /// filter, and the listing after
    Filter(Value, Listed),
    /// `S \cap T`, which TLC tests as `x \in S /\ x \in T`
    Cap(Value, Value),
    /// `S \ T`, which TLC tests as `x \in S /\ x \notin T`
    Diff(Value, Value),
    /// A literal or mapped set whose comparisons can fail or depend on operand order.
    /// Membership scans the written order until a successful listing sorts the set
    Enum,
}

/// Whether TLC has listed a filter (`SetPredValue.convertAndCache`), which it does to
/// fingerprint, compare, size or permute it, and after which it tests a member against the
/// listing. It is shared by every copy of the filter, as TLC shares the one object, and is
/// set only where the interpreter knows TLC listed the filter: fingerprinting a state that
/// holds it. Equality, order and hashing ignore it
#[derive(Clone, Default)]
pub struct Listed(Rc<Cell<Known>>);

/// What the interpreter knows of whether TLC has listed a filter
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Known {
    /// TLC may have listed it in ways the interpreter does not follow
    #[default]
    Unknown,
    /// TLC builds it for the one use that holds it, which has not listed it
    Unlisted,
    Listed,
}

impl Listed {
    /// Whether TLC is known to have listed the filter or union in place
    pub fn known(&self) -> bool {
        self.0.get() == Known::Listed
    }

    /// The mark of a filter TLC builds for one use, which only tests members
    fn unlisted() -> Self {
        Self(Rc::new(Cell::new(Known::Unlisted)))
    }

    /// Whether TLC is known not to have listed the filter
    pub(super) fn known_unlisted(&self) -> bool {
        self.0.get() == Known::Unlisted
    }

    /// Marks the filter or union as converted and cached in place
    pub fn set(&self) {
        self.0.set(Known::Listed);
    }
}

impl PartialEq for Listed {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Listed {}

impl PartialOrd for Listed {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Listed {
    fn cmp(&self, _: &Self) -> Ordering {
        Ordering::Equal
    }
}

impl Hash for Listed {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// The order the members of a [`Lazy::Unreduced`] set are held in
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Walk {
    /// Sorted in TLC's order and without repeats, as a listed set
    Sorted,
    /// In the order TLC's `elements()` walks them, which takes a lazy union's sides one after
    /// the other, so unsorted and with a member of both met twice
    Elements,
}

impl Value {
    /// Attach the operator's source to its result without changing a cached
    /// operand. A normalized set still delegates membership to the original
    pub fn at_source(self) -> Self {
        match self {
            Self::Lazy(l) if l.source() == SetSource::None && !drops_source(&l) => {
                let set = match &*l {
                    Lazy::Held(xs, base) => Lazy::Held(xs.clone(), base.clone().at_source()),
                    set => set.clone(),
                };
                Self::Lazy(LazySet::with_source(
                    set,
                    SetSource::Expression,
                    l.0.listing.clone(),
                ))
            }
            v => v,
        }
    }
}

/// Marks a set as converted in place where TLC calls `convertAndCache` on it, as the receiver
/// of an equality or a comparison, to size it or to fingerprint it
pub(crate) fn mark_converted(v: &Value) {
    if let Value::Lazy(l) = v {
        l.mark_converted();
    }
}
