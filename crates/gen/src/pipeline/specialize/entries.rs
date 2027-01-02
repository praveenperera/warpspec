//! TLC's growing vectors see a receiver's entries, not its normalized cardinality.
//! Keep those facts with the evaluated value, including through local caches and joins.

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Name, PathEl};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};
use warpspec_value::entries::{self, Allocation};
use warpspec_value::integer::Division;

use super::env::{Bound, Callable, Env, Source, lookup};
use super::sets::{Arm, Choice, SetVal};
use super::value::{Demand, all_static, comparable};
use super::{Halt, R, Spec, St, sorts, static_bool, static_int};
use crate::pipeline::analysis::{Basis, ExceptUpdate, FuncKind, MAX_REPEATS, ValueClass, kept};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, SetOp, Sort};
use crate::pipeline::types::{ArenaOp, DeclineReason, TrapReason};

/// Largest single lazy listing available to a later enumeration.
#[derive(Clone, Copy, Default)]
pub(super) struct LazyListings(u64);

impl LazyListings {
    pub(super) fn bound(self) -> RawEntries {
        RawEntries::Bounded(self.0)
    }

    fn including(self, distinct: u64) -> u64 {
        if distinct == 0 {
            0
        } else {
            self.0.max(distinct)
        }
    }

    pub(super) fn join(&mut self, other: Self) {
        self.0 = self.0.max(other.0);
    }
}

/// How TLC walks a set to list what it builds from the set's members
#[derive(Clone, Copy)]
enum SetWalk {
    /// Each member once
    Canonical,
    /// A set TLC may keep lazily, whose repeats no listing on the path passes
    Lazy(LazyListings),
}

/// What TLC's walk of a set, or of the product of several, costs against `-maxSetSize`. It is
/// made only from how each set is walked, so no count of members stands for the entries TLC lists
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CardinalityCharge {
    members: u64,
    entries: u64,
}

impl CardinalityCharge {
    /// The one context, or the one tuple, of no sets
    pub(super) const EMPTY_PRODUCT: Self = Self {
        members: 1,
        entries: 1,
    };

    /// The entries of no set
    pub(super) const EMPTY_UNION: Self = Self {
        members: 0,
        entries: 0,
    };

    fn of(members: u64, walk: SetWalk) -> Self {
        let entries = match walk {
            SetWalk::Canonical => members,
            SetWalk::Lazy(listings) => listings.including(members),
        };
        Self { members, entries }
    }

    /// A literal of `entries` that hold this many `members`
    pub(super) fn listed(members: usize, entries: usize) -> Self {
        Self {
            members: members as u64,
            entries: entries as u64,
        }
    }

    /// Every combination of the entries of both, none past 64 bits
    pub(super) fn product(self, other: Self) -> Option<Self> {
        Some(Self {
            members: self.members.checked_mul(other.members)?,
            entries: self.entries.checked_mul(other.entries)?,
        })
    }

    /// The most entries listed, repeats included
    pub(super) fn entries(self) -> u64 {
        self.entries
    }

    /// The entries of both, one after the other, none past 64 bits
    pub(super) fn sum(self, other: Self) -> Option<Self> {
        Some(Self {
            members: self.members.checked_add(other.members)?,
            entries: self.entries.checked_add(other.entries)?,
        })
    }

    fn repeats(self) -> bool {
        self.entries > self.members
    }
}

/// How often TLC lists the entries of a set an operation builds
#[derive(Clone, Copy)]
enum Listed {
    /// As it builds the set, which it holds as its members from then on
    Once,
    /// At every later walk too, since it keeps the set lazily with its repeats
    EachWalk,
}

/// How TLC walks the sets a `UNION` joins and the members of each
#[derive(Clone, Copy)]
pub(super) struct UnionWalk {
    sets: SetWalk,
    members: SetWalk,
    listed: Listed,
}

impl UnionWalk {
    /// What the union of `sets` sets lists, each of at most `largest` members
    pub(super) fn charge(self, sets: u64, largest: u64) -> Option<CardinalityCharge> {
        CardinalityCharge::of(sets, self.sets).product(CardinalityCharge::of(largest, self.members))
    }

    /// What the union of sets of these `sizes` lists. A set TLC may walk twice can be any of them
    pub(super) fn charge_each(self, sizes: &[u64]) -> Option<CardinalityCharge> {
        match self.sets {
            SetWalk::Canonical => sizes
                .iter()
                .map(|size| CardinalityCharge::of(*size, self.members))
                .try_fold(CardinalityCharge::EMPTY_UNION, CardinalityCharge::sum),
            SetWalk::Lazy(_) => {
                let largest = sizes.iter().copied().max().unwrap_or(0);
                self.charge(sizes.len() as u64, largest)
            }
        }
    }

    /// Whether TLC builds the union at once, as a set it holds as its members
    pub(super) fn reducible(self) -> bool {
        match self.listed {
            Listed::Once => true,
            Listed::EachWalk => false,
        }
    }
}

/// A set some larger set is built from, with how TLC walks it once it is evaluated
#[derive(Clone)]
pub(super) struct Factor<S> {
    set: S,
    walk: SetWalk,
}

impl<S> Factor<S> {
    pub(super) fn set(&self) -> &S {
        &self.set
    }

    pub(super) fn into_set(self) -> S {
        self.set
    }

    /// The factor where its set is known to be `set`
    pub(super) fn known_as<T>(&self, set: T) -> Factor<T> {
        Factor {
            set,
            walk: self.walk,
        }
    }

    pub(super) fn charge(&self, members: u64) -> CardinalityCharge {
        CardinalityCharge::of(members, self.walk)
    }
}

impl Factor<CoreVal> {
    /// The factor where its set is known at compile time
    pub(super) fn constant(&self) -> Option<Factor<CanonValue>> {
        match &self.set {
            CoreVal::Static(set) => Some(self.known_as(set.clone())),
            CoreVal::Dynamic(..) => None,
        }
    }
}

/// How a set TLC appends to one entry at a time stays within `-maxSetSize`, settled before the
/// walk that builds it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SetMaterializationPlan {
    /// No walk of its operands lists more entries than TLC allows
    Fits,
    /// Some walk may, and TLC appends exactly the entries the compiled walk keeps, so the run
    /// counts those
    CountAppends(Option<CardinalityCharge>),
}

/// The canonical value and what a Reducible operation can copy before normalization.
#[derive(Clone)]
pub(super) struct Evaluated {
    pub value: CoreVal,
    pub raw: RawEntries,
    /// Whether TLC certainly holds the set as a `Reducible`, which combines at once
    pub reduces: bool,
    /// How TLC holds it where it is a function
    pub func: FuncKind,
}

#[derive(Clone)]
pub(super) enum RawEntries {
    Distinct,
    /// Membership may retain only some of these copies.
    Listed(std::rc::Rc<[CoreVal]>),
    /// This many entries, and what bounds the repeats among them.
    Exact(CoreVal, Repeats),
    /// At most [`MAX_REPEATS`] entries repeat a member, wherever they are, and no more than
    /// this many are listed where that is known.
    FewRepeats(Option<u64>),
    /// An upper bound, not evidence that any particular entry survives.
    Bounded(u64),
    Unknown,
}

/// One step from a function to a value in it
#[derive(Clone)]
enum Selector<'a> {
    Field(Name),
    Key(&'a [Expr], Env<'a>),
}

/// What a conditional learns of the entries of the set one of its arms yields
struct ArmEntries {
    raw: RawEntries,
    repeats: Repeats,
    most: Option<u64>,
    reduces: bool,
    func: FuncKind,
}

impl ArmEntries {
    /// An arm that always fails gives the conditional nothing
    const FAILS: Self = Self {
        raw: RawEntries::Distinct,
        repeats: Repeats::None,
        most: Some(0),
        reduces: true,
        func: FuncKind::NotFunction,
    };
}

impl From<CoreVal> for Evaluated {
    fn from(value: CoreVal) -> Self {
        Self::new(value, RawEntries::Unknown)
    }
}

impl Evaluated {
    pub(super) fn new(value: CoreVal, raw: RawEntries) -> Self {
        Self {
            value,
            raw,
            reduces: false,
            func: FuncKind::Unknown,
        }
    }

    pub(super) fn bounded(value: CoreVal, bound: Option<u64>) -> Self {
        Self::new(
            value,
            bound.map_or(RawEntries::Unknown, RawEntries::Bounded),
        )
    }

    pub(super) fn reducible(mut self, reduces: bool) -> Self {
        self.reduces = reduces;
        self
    }

    pub(super) fn held_as(mut self, func: FuncKind) -> Self {
        self.func = func;
        self
    }

    /// The set enumeration TLC converts this value to, whose entries are the ones it has now
    /// where it is one already and `as_listed`, and otherwise may have lost their repeats. A
    /// set TLC holds lazily is listed into it, which repeats a member only where the listing
    /// does
    pub(super) fn converted(mut self, as_listed: bool) -> Self {
        if !self.reduces {
            self.raw = match self.raw {
                RawEntries::Distinct => RawEntries::Distinct,
                RawEntries::Listed(_)
                | RawEntries::Exact(..)
                | RawEntries::FewRepeats(_)
                | RawEntries::Bounded(_)
                | RawEntries::Unknown => RawEntries::Unknown,
            };
        } else if !as_listed {
            self.raw = match self.repeats() {
                Repeats::None => RawEntries::Distinct,
                Repeats::Few => RawEntries::FewRepeats(self.listed()),
                Repeats::Unknown => self
                    .listed()
                    .map_or(RawEntries::Unknown, RawEntries::Bounded),
            };
        }
        self.func = FuncKind::Unknown;
        self
    }

    fn exact(&self, spec: &mut Spec, id: Option<ExprId>) -> R<Option<CoreVal>> {
        match &self.raw {
            RawEntries::Distinct => spec.set_count(&self.value, id).map(Some),
            RawEntries::Listed(items) => spec.int(items.len()).map(Some),
            RawEntries::Exact(n, _) => Ok(Some(n.clone())),
            RawEntries::FewRepeats(_) | RawEntries::Bounded(_) | RawEntries::Unknown => Ok(None),
        }
    }

    fn upper(&self, spec: &mut Spec) -> Option<u64> {
        match &self.raw {
            RawEntries::Distinct => spec.most(&self.value).map(u64::from),
            RawEntries::Listed(items) => Some(items.len() as u64),
            RawEntries::Exact(v, repeats) => static_int(v)
                .and_then(|n| u64::try_from(n).ok())
                .or_else(|| repeats.upper(spec, &self.value)),
            RawEntries::FewRepeats(most) => (Repeats::Few.upper(spec, &self.value))
                .into_iter()
                .chain(*most)
                .min(),
            RawEntries::Bounded(n) => Some(*n),
            RawEntries::Unknown => None,
        }
    }

    /// A run-time bound on the entries, none where nothing bounds them
    fn room(&self, spec: &mut Spec, id: Option<ExprId>) -> R<Option<CoreVal>> {
        match &self.raw {
            RawEntries::FewRepeats(_) => {
                let members = spec.set_count(&self.value, id)?;
                let repeats = spec.int(MAX_REPEATS as usize)?;
                spec.arith(CoreBinOp::Add, members, repeats, id).map(Some)
            }
            RawEntries::Bounded(n) => match usize::try_from(*n) {
                Ok(n) if n <= i32::MAX as usize => spec.int(n).map(Some),
                _ => Ok(None),
            },
            RawEntries::Distinct
            | RawEntries::Listed(_)
            | RawEntries::Exact(..)
            | RawEntries::Unknown => self.exact(spec, id),
        }
    }

    /// The most entries the form alone tells of, whatever the value holds
    fn listed(&self) -> Option<u64> {
        match &self.raw {
            RawEntries::Listed(items) => Some(items.len() as u64),
            RawEntries::Exact(v, _) => static_int(v).and_then(|n| u64::try_from(n).ok()),
            RawEntries::Bounded(n) => Some(*n),
            RawEntries::FewRepeats(most) => *most,
            RawEntries::Distinct | RawEntries::Unknown => None,
        }
    }

    fn distinct(&self) -> bool {
        matches!(self.raw, RawEntries::Distinct) || self.listed().is_some_and(|n| n <= 1)
    }

    fn few_repeats(&self) -> bool {
        self.distinct()
            || matches!(
                self.raw,
                RawEntries::FewRepeats(_) | RawEntries::Exact(_, Repeats::None | Repeats::Few)
            )
            || self.listed().is_some_and(|n| n <= u64::from(MAX_REPEATS))
    }

    pub(super) fn repeats(&self) -> Repeats {
        if self.distinct() {
            Repeats::None
        } else if self.few_repeats() {
            Repeats::Few
        } else {
            Repeats::Unknown
        }
    }
}

/// How many entries of a set repeat a member, in a form that holds across a fold's steps
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Repeats {
    None,
    /// At most [`MAX_REPEATS`]
    Few,
    Unknown,
}

impl Repeats {
    /// The most entries of the set `value` that repeats its members as this says
    fn upper(self, spec: &mut Spec, value: &CoreVal) -> Option<u64> {
        let more = match self {
            Repeats::None => 0,
            Repeats::Few => u64::from(MAX_REPEATS),
            Repeats::Unknown => return None,
        };
        Some(u64::from(spec.most(value)?) + more)
    }

    pub(super) fn of(self, value: CoreVal) -> Evaluated {
        let raw = match self {
            Self::None => RawEntries::Distinct,
            Self::Few => RawEntries::FewRepeats(None),
            Self::Unknown => RawEntries::Unknown,
        };
        Evaluated::new(value, raw)
    }
}

/// What holds of how TLC keeps a value, whichever step of a loop gave it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct HeldAs {
    repeats: Repeats,
    reduces: bool,
    func: FuncKind,
}

impl HeldAs {
    /// A step that always fails gives no value
    pub(super) const FAILS: Self = Self {
        repeats: Repeats::None,
        reduces: true,
        func: FuncKind::NotFunction,
    };

    pub(super) fn of(v: &Evaluated) -> Self {
        Self {
            repeats: v.repeats(),
            reduces: v.reduces,
            func: v.func,
        }
    }

    /// What holds of a value that either step may have given
    pub(super) fn join(self, other: Self) -> Self {
        Self {
            repeats: self.repeats.max(other.repeats),
            reduces: self.reduces && other.reduces,
            func: self.func.join(other.func),
        }
    }

    /// `value` as a step reads it
    pub(super) fn entries(self, value: CoreVal) -> Evaluated {
        self.repeats
            .of(value)
            .reducible(self.reduces)
            .held_as(self.func)
    }
}

/// The value the name `e` is bound to, where it was evaluated before. What is known of how TLC
/// keeps it, such as what a loop carries, is on the value and not in the syntax
fn evaluated_name<'a>(e: &Expr, env: &Env<'a>) -> Option<Evaluated> {
    let ExprKind::Local(slot) = &e.kind else {
        return None;
    };
    match lookup(env, *slot)?.0 {
        Bound::Val(v) => Some(v),
        Bound::Lazy(_) | Bound::Op(_) | Bound::Let(_) => None,
    }
}

pub(super) fn empty_set(v: &CoreVal) -> bool {
    matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
}

#[derive(Debug, PartialEq, Eq)]
enum CopyError<E> {
    Membership(E),
    Growth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    Receiver,
    Other,
}

#[derive(Debug, PartialEq, Eq)]
enum Copies {
    Other,
    Built,
}

/// The receiver still has its original order. Only the other side of a
/// nonempty union is enumerated in normalized order.
fn copy_entries<T, E>(
    op: SetOp,
    receiver: &[T],
    other_members: &[T],
    bound: u64,
    mut member: impl FnMut(&T, Target) -> Result<bool, E>,
    mut emit: impl FnMut(&T),
) -> Result<Copies, CopyError<E>> {
    let mut vector = Allocation::Growing.start();
    let mut append = |item: &T| {
        vector = vector.append(bound).ok_or(CopyError::Growth)?;
        emit(item);
        Ok(())
    };
    let (inputs, target, keep_members) = match op {
        SetOp::Union if receiver.is_empty() => return Ok(Copies::Other),
        SetOp::Union => {
            entries::map(receiver, Ok, &mut append)?;
            (other_members, Target::Receiver, false)
        }
        SetOp::Intersect => (receiver, Target::Other, true),
        SetOp::Difference => (receiver, Target::Other, false),
    };
    entries::filter(
        inputs,
        |x| {
            let present = member(x, target).map_err(CopyError::Membership)?;
            Ok(present == keep_members)
        },
        append,
    )?;
    Ok(Copies::Built)
}

/// A `\cap` or `\` that keeps the members of one set TLC tests in another
#[derive(Clone, Copy)]
struct Narrowing {
    op: SetOp,
    /// Whether TLC makes the set at once. It lists one it keeps lazily instead
    at_once: bool,
    /// Whether TLC tests every member, whatever the tests before it gave
    every: bool,
}

impl Narrowing {
    /// The set TLC makes at once, and the one it keeps, where it is asked for `d`.
    /// `SetEnumValue.cap` and `diff` test every member, and so does listing a lazy set. Its
    /// `isEmpty` ends at the first member left
    fn eager_and_lazy(op: SetOp, d: Demand) -> (Self, Self) {
        let narrowing = |at_once| Self {
            op,
            at_once,
            every: at_once || d.lists_whole(),
        };
        (narrowing(true), narrowing(false))
    }
}

impl<'a> Spec<'a> {
    /// Declines a walk of `charge`, or of no known size, that may pass what TLC lists
    fn charge_listing(
        &mut self,
        charge: Option<CardinalityCharge>,
        listed: Listed,
        id: Option<ExprId>,
    ) -> R<()> {
        let entries = charge.map(CardinalityCharge::entries);
        self.lists(entries, id)?;
        match (listed, entries) {
            (Listed::EachWalk, Some(entries)) => self.entries.join(LazyListings(entries)),
            (Listed::EachWalk, None) | (Listed::Once, _) => {}
        }
        Ok(())
    }

    /// How TLC walks `UNION sets` after it evaluated `sets`
    pub(super) fn union_walk(&self, sets: &'a Expr, env: &Env<'a>, st: &St) -> UnionWalk {
        let enumerated = self.form_scope(st).enumerated(self.input, sets, env);
        let walk = |canonical| match canonical {
            true => SetWalk::Canonical,
            false => SetWalk::Lazy(self.entries),
        };
        UnionWalk {
            sets: walk(enumerated || self.enumerates_distinct(st, sets, env)),
            members: walk(enumerated || self.computed(st, sets, env)),
            listed: match enumerated {
                true => Listed::Once,
                false => Listed::EachWalk,
            },
        }
    }

    /// Charges listing a union walked as `walk`, and the most entries it then has
    pub(super) fn charge_union(
        &mut self,
        walk: UnionWalk,
        charge: Option<CardinalityCharge>,
        id: Option<ExprId>,
    ) -> R<Option<u64>> {
        self.charge_listing(charge, walk.listed, id)?;
        Ok(charge.map(CardinalityCharge::entries))
    }

    /// Charges listing the operands of `op`, each with the most members it may have where TLC
    /// holds it as its members or may keep it lazily
    pub(super) fn charge_operands(
        &mut self,
        op: SetOp,
        operands: [(Option<u64>, bool); 2],
        id: Option<ExprId>,
    ) -> R<()> {
        let listings = self.entries;
        let [receiver, other] = operands.map(|(members, reduces)| {
            let walk = match reduces {
                true => SetWalk::Canonical,
                false => SetWalk::Lazy(listings),
            };
            members.map(|members| CardinalityCharge::of(members, walk))
        });
        let charge = match op {
            SetOp::Union => receiver.zip(other).and_then(|(x, y)| x.sum(y)),
            SetOp::Intersect | SetOp::Difference => receiver,
        };
        let listed = match operands.map(|(_, reduces)| reduces) {
            [true, true] => Listed::Once,
            [false, _] | [_, false] => Listed::EachWalk,
        };
        self.charge_listing(charge, listed, id)
    }

    /// `set`, which `expr` evaluated to, as a factor of a set built from it
    pub(super) fn factor<S>(&self, set: S, expr: &'a Expr, env: &Env<'a>, st: &St) -> Factor<S> {
        let walk = match self.form(st, expr, env).lists_canonically() {
            true => SetWalk::Canonical,
            false => SetWalk::Lazy(self.entries),
        };
        Factor { set, walk }
    }

    /// What TLC lists to walk the contexts of `binds` over `sets`, none where nothing bounds it
    pub(super) fn contexts_charge(
        &mut self,
        st: &St,
        binds: &'a [Bind],
        sets: &[CoreVal],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Option<CardinalityCharge>> {
        let mut charge = Some(CardinalityCharge::EMPTY_PRODUCT);
        for (b, set) in binds.iter().zip(sets) {
            let Some(members) = self.listed_most(set, id)? else {
                return Ok(None);
            };
            let factor = self.factor(set, &b.set, env, st).charge(members);
            charge = charge.and_then(|charge| charge.product(factor));
        }
        Ok(charge)
    }

    /// Charges listing the product of `factors`, each with the most members it may have. TLC
    /// keeps the product lazily, so its own walk gives every combination of their entries
    pub(super) fn charge_product<'f, S: 'f>(
        &mut self,
        factors: impl IntoIterator<Item = (&'f Factor<S>, Option<u64>)>,
        id: Option<ExprId>,
    ) -> R<()> {
        let charge = factors.into_iter().try_fold(
            CardinalityCharge::EMPTY_PRODUCT,
            |charge, (factor, members)| charge.product(factor.charge(members?)),
        );
        self.charge_walk(charge, id)
    }

    /// Charges a walk of a set TLC may keep lazily, which costs `charge`. One that repeats a
    /// member does so at every later walk too
    pub(super) fn charge_walk(
        &mut self,
        charge: Option<CardinalityCharge>,
        id: Option<ExprId>,
    ) -> R<()> {
        let listed = match charge.is_some_and(CardinalityCharge::repeats) {
            true => Listed::EachWalk,
            false => Listed::Once,
        };
        self.charge_listing(charge, listed, id)
    }

    /// Charges the listing TLC makes of a product or a record set as a bound starts to walk it:
    /// TLC's error where the members it has pass `-maxSetSize`
    pub(super) fn charge_parts(&mut self, parts: &[Factor<CoreVal>], id: Option<ExprId>) -> R<()> {
        let sizes: Vec<_> = (parts.iter())
            .map(|part| self.most(part.set()).map(u64::from))
            .collect();
        let charge = (parts.iter().zip(&sizes))
            .try_fold(CardinalityCharge::EMPTY_PRODUCT, |charge, (part, size)| {
                charge.product(part.charge((*size)?))
            });
        let canonical = parts.iter().all(|part| match part.walk {
            SetWalk::Canonical => true,
            SetWalk::Lazy(_) => false,
        });
        let limit = self.vector_limit();
        if charge.is_some_and(|charge| charge.entries <= limit) || !canonical {
            return self.charge_product(parts.iter().zip(sizes), id);
        }
        let Ok(max) = i32::try_from(limit) else {
            return self.lists(None, id);
        };
        // dividing the limit by each count in turn is exact and cannot pass the integers
        let (zero, one) = (self.tree.int(0), self.tree.int(1));
        let (zero, one) = (CoreVal::Static(zero), CoreVal::Static(one));
        let mut room = CoreVal::Static(self.tree.int(max));
        let mut empty = self.bool(false);
        for part in parts {
            let count = self.set_count(part.set(), id)?;
            let none = self.eq(count.clone(), zero.clone(), id)?;
            let by = self.cond(none.clone(), |_| Ok(one.clone()), |_| Ok(count))?;
            room = self.divide(Division::Quotient, room, by, id)?;
            empty = self.short(false, empty, |_| Ok(none))?;
        }
        let fits = self.short(false, empty, |s| s.compare(CoreBinOp::Le, one, room, id))?;
        self.check_set_size(fits, id)
    }

    /// How a set built by walking contexts that cost `charge` stays within `-maxSetSize`, where
    /// `appends_kept` tells that TLC appends exactly the entries the walk keeps. Declines where
    /// the walk may pass the limit and nothing counts what TLC appends
    pub(super) fn materialization(
        &self,
        charge: Option<CardinalityCharge>,
        appends_kept: bool,
        id: Option<ExprId>,
    ) -> R<SetMaterializationPlan> {
        let fits = charge.is_some_and(|charge| charge.entries <= self.vector_limit());
        if appends_kept && !fits {
            return Ok(SetMaterializationPlan::CountAppends(charge));
        }
        self.lists(charge.map(CardinalityCharge::entries), id)?;
        Ok(SetMaterializationPlan::Fits)
    }

    /// Stops the run where the `appended` entries of a set pass what its `plan` leaves room for
    pub(super) fn check_appended(
        &mut self,
        plan: SetMaterializationPlan,
        appended: impl FnOnce(&mut Self) -> R<CoreVal>,
        id: Option<ExprId>,
    ) -> R<()> {
        match plan {
            SetMaterializationPlan::Fits => Ok(()),
            SetMaterializationPlan::CountAppends(_) => {
                let count = appended(self)?;
                self.check_count(count, id)
            }
        }
    }

    /// Declines a walk whose appends turned out not to be counted, unless it always fits
    pub(super) fn require_fit(&self, plan: SetMaterializationPlan, id: Option<ExprId>) -> R<()> {
        match plan {
            SetMaterializationPlan::Fits => Ok(()),
            SetMaterializationPlan::CountAppends(charge) => {
                self.lists(charge.map(CardinalityCharge::entries), id)
            }
        }
    }

    pub(super) fn check_listed(&mut self, n: u64, id: Option<ExprId>) -> R<()> {
        if n <= self.vector_limit() {
            return Ok(());
        }
        self.check_set_size(self.bool(false), id)
    }

    fn set_size_error(&self) -> String {
        format!(
            "Attempted to construct a set with too many elements (>{}).",
            self.input.config.max_set_size
        )
    }

    pub(super) fn check_set_size(&mut self, fits: CoreVal, id: Option<ExprId>) -> R<()> {
        self.check(fits, FaultCause::EvalError, self.set_size_error(), id)
    }

    pub(super) fn conditional_value(
        &mut self,
        cond: CoreVal,
        yes: impl FnOnce(&mut Self) -> R<Evaluated>,
        no: impl FnOnce(&mut Self) -> R<Evaluated>,
    ) -> R<Evaluated> {
        match static_bool(&cond) {
            Some(true) => return yes(self),
            Some(false) => return no(self),
            None => {}
        }
        let mut arms = [ArmEntries::FAILS, ArmEntries::FAILS];
        let [a, b] = &mut arms;
        let value = self.cond(
            cond.clone(),
            |s| yes(s).and_then(|v| s.leave_arm(v, a)),
            |s| no(s).and_then(|v| s.leave_arm(v, b)),
        )?;
        self.join_entries(cond, value, arms)
    }

    /// The value of `v`, an arm's, with what the conditional learns of its entries in `kept`
    fn leave_arm(&mut self, v: Evaluated, kept: &mut ArmEntries) -> R<CoreVal> {
        let (repeats, most) = (v.repeats(), v.upper(self));
        // only constants can leave an arm without their own join temporary
        let raw = match v.raw {
            RawEntries::Listed(items) => RawEntries::Exact(self.int(items.len())?, repeats),
            RawEntries::Exact(CoreVal::Dynamic(..), _) => RawEntries::Unknown,
            other => other,
        };
        *kept = ArmEntries {
            raw,
            repeats,
            most,
            reduces: v.reduces,
            func: v.func,
        };
        Ok(v.value)
    }

    fn join_entries(
        &mut self,
        cond: CoreVal,
        value: CoreVal,
        [a, b]: [ArmEntries; 2],
    ) -> R<Evaluated> {
        let most = a.most.zip(b.most).map(|(x, y)| x.max(y));
        let raw = match (a.raw, b.raw, a.repeats.max(b.repeats)) {
            (RawEntries::Distinct, RawEntries::Distinct, _) => RawEntries::Distinct,
            (RawEntries::Exact(x, _), RawEntries::Exact(y, _), repeats) => {
                RawEntries::Exact(self.select(cond, x, y)?, repeats)
            }
            (_, _, Repeats::None | Repeats::Few) => RawEntries::FewRepeats(most),
            (_, _, Repeats::Unknown) => most.map_or(RawEntries::Unknown, RawEntries::Bounded),
        };
        Ok(Evaluated {
            value,
            raw,
            reduces: a.reduces && b.reduces,
            func: a.func.join(b.func),
        })
    }

    pub(super) fn bound_key(
        &mut self,
        key: Evaluated,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Evaluated {
        if !matches!(sorts::of(&key.value), Sort::Set(_) | Sort::Dynamic) {
            return key;
        }
        // Domain membership can normalize a set key before its body runs.
        let key = self.with_entry_facts(key, expr, env, st);
        let bound = key.upper(self).or_else(|| self.kept_entries(expr, env, st));
        let raw = if key.few_repeats() {
            RawEntries::FewRepeats(bound)
        } else {
            bound.map_or(RawEntries::Unknown, RawEntries::Bounded)
        };
        Evaluated { raw, ..key }
    }

    /// What the syntax of `expr` tells of the repeats in each set its value holds
    pub(super) fn part_repeats(&self, expr: &'a Expr, env: &Env<'a>, st: &St) -> Repeats {
        let forms = self.form_scope(st);
        if forms.unique_entries(self.input, expr, env) {
            Repeats::None
        } else if forms.few_repeats(self.input, expr, env) {
            Repeats::Few
        } else {
            Repeats::Unknown
        }
    }

    pub(super) fn operand(&mut self, expr: &'a Expr, env: &Env<'a>, st: &St) -> R<Evaluated> {
        self.operand_by(expr, env, st, Demand::Value)
    }

    pub(super) fn operand_by(
        &mut self,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let v = self.evaluated(expr, env, st, d)?;
        let mut v = self.with_entry_facts(v, expr, env, st);
        if matches!(v.raw, RawEntries::Unknown) {
            let bound = match &expr.kind {
                ExprKind::Local(slot)
                    if matches!(sorts::of(&v.value), Sort::Set(_))
                        && self.form_scope(st).mapped_set(self.input, *slot, env) =>
                {
                    Some(self.vector_limit())
                }
                ExprKind::Field(..) | ExprKind::App(..) | ExprKind::Local(_)
                    if matches!(sorts::of(&v.value), Sort::Set(_) | Sort::Dynamic) =>
                {
                    let selected = self.trial(|s| {
                        s.selected_entries(expr, env, &mut Vec::new(), st, super::MAX_UNFOLD)
                    });
                    match selected {
                        Ok(n) => n,
                        Err(h @ Halt::Halted(_)) => return Err(h),
                        Err(Halt::Fails(_) | Halt::Decline(_)) => None,
                    }
                }
                // a filter lists the entries of its set that pass
                ExprKind::SetFilter(b, _) => {
                    let most = self.trial(|s| Ok(s.operand(&b.set, env, st)?.upper(s)));
                    match most {
                        Ok(n) => n,
                        Err(h @ Halt::Halted(_)) => return Err(h),
                        Err(Halt::Fails(_) | Halt::Decline(_)) => None,
                    }
                }
                _ => self.kept_entries(expr, env, st),
            };
            if let Some(n) = bound {
                v.raw = RawEntries::Bounded(n);
            }
        }
        Ok(v)
    }

    /// The most entries of the set a field, an application or `@` selects, from the constructor
    /// and the updates that made it. A trial can supply the bound, but none of the temporaries
    /// it emits can escape into the caller
    fn selected_entries(
        &mut self,
        expr: &'a Expr,
        env: &Env<'a>,
        path: &mut Vec<Selector<'a>>,
        st: &St,
        depth: u32,
    ) -> R<Option<u64>> {
        self.charge(1)?;
        let Some(next) = depth.checked_sub(1) else {
            return Ok(None);
        };
        let Some((current, scope)) = self.unwrap_set_tracked(st, expr, env) else {
            return Ok(None);
        };
        if self.facts.effects.at(current.id()).any() {
            return Ok(None);
        }
        match &current.kind {
            ExprKind::Field(source, name) => {
                path.push(Selector::Field(*name));
                return self.selected_entries(source, &scope, path, st, next);
            }
            ExprKind::App(source, args) => {
                path.push(Selector::Key(args, scope.clone()));
                return self.selected_entries(source, &scope, path, st, next);
            }
            ExprKind::Local(slot) => {
                let Some((Bound::Val(_), Some(frame))) = lookup(&scope, *slot) else {
                    return Ok(None);
                };
                // `@` is what the clause's path selects before any clause changed it
                let Source::PartOf(update, at) = &frame.from else {
                    return Ok(None);
                };
                let (base, earlier) = update.before();
                path.extend(update.path.iter().rev().map(|el| match el {
                    PathEl::Field(name) => Selector::Field(*name),
                    PathEl::Idx(key) => Selector::Key(key, at.clone()),
                }));
                return self.updated_entries((base, earlier), at, path, st, next);
            }
            ExprKind::Except(base, updates) => {
                return self.updated_entries((base, updates), &scope, path, st, next);
            }
            ExprKind::If(_, yes, no) => {
                let mut other = path.clone();
                let yes = self.selected_entries(yes, &scope, path, st, next)?;
                let no = self.selected_entries(no, &scope, &mut other, st, next)?;
                return Ok(yes.zip(no).map(|(yes, no)| yes.max(no)));
            }
            _ => {}
        }
        let repeats = self.part_repeats(current, &scope, st);
        if !path.is_empty() && repeats != Repeats::Unknown {
            let mut part = self.value(current, &scope, st)?;
            for step in path.iter().rev() {
                let key = match step {
                    Selector::Field(name) => CoreVal::Static(self.string(*name)?),
                    Selector::Key(key, at) => self.key(key, at, st, None)?.value,
                };
                part = self.apply(part, key, None)?;
            }
            if let Some(n) = repeats.upper(self, &part) {
                return Ok(Some(n));
            }
        }
        let (value, at) = match (&current.kind, path.pop()) {
            (_, None) => return Ok(self.operand(current, &scope, st)?.upper(self)),
            (ExprKind::Record(values), Some(Selector::Field(field))) => {
                match values.iter().find(|(name, _)| *name == field) {
                    Some((_, value)) => (value, scope),
                    None => return Ok(None),
                }
            }
            (ExprKind::FuncCons(binds, body), Some(Selector::Key(key, at))) => {
                let [bind] = binds.as_slice() else {
                    return Ok(None);
                };
                if bind.tuple || bind.n != 1 {
                    return Ok(None);
                }
                let key = self.key(key, &at, st, Some(current.id()))?.value;
                (&**body, self.push_env(&scope, vec![Bound::value(key)]))
            }
            (ExprKind::Call(op, args), Some(selector)) if !args.is_empty() => {
                let def = &self.input.program.ops[*op];
                if def.recursive || def.rec_fn || def.rec_dom_owner.is_some() {
                    return Ok(None);
                }
                path.push(selector);
                self.call_frame(&Callable::Global(*op), args, &scope)?
            }
            _ => return Ok(None),
        };
        self.selected_entries(value, &at, path, st, next)
    }

    /// [`Self::selected_entries`] of `base` after `updates`: of the base itself or of any clause
    /// that may have replaced what `path` selects
    fn updated_entries(
        &mut self,
        (base, updates): (&'a Expr, &'a [(Vec<PathEl>, Expr)]),
        env: &Env<'a>,
        path: &[Selector<'a>],
        st: &St,
        depth: u32,
    ) -> R<Option<u64>> {
        let Some(mut most) = self.selected_entries(base, env, &mut path.to_vec(), st, depth)?
        else {
            return Ok(None);
        };
        for update in ExceptUpdate::walk(base, updates) {
            let reaches = update
                .path
                .iter()
                .zip(path.iter().rev())
                .all(|pair| match pair {
                    (PathEl::Field(own), Selector::Field(other)) => own == other,
                    (PathEl::Field(_) | PathEl::Idx(_), _) => true,
                });
            if !reaches {
                continue;
            }
            // a clause past the set changes what it holds
            let Some(left) = path.len().checked_sub(update.path.len()) else {
                return Ok(None);
            };
            // the clause selects from what the ones before it left
            let (_, earlier) = update.before();
            let mut at = match earlier {
                [] => self.value(base, env, st)?,
                _ => self.except(base, earlier, env, st, (Demand::Value, update.value))?,
            };
            for el in update.path {
                let key = match el {
                    PathEl::Field(name) => CoreVal::Static(self.string(*name)?),
                    PathEl::Idx(key) => self.key(key, env, st, None)?.value,
                };
                at = self.apply(at, key, None)?;
            }
            let inner = self.push_env_from(
                env,
                vec![Bound::value(at)],
                Source::PartOf(update, env.clone()),
            );
            let mut rest = path[..left].to_vec();
            let Some(n) = self.selected_entries(update.value, &inner, &mut rest, st, depth)? else {
                return Ok(None);
            };
            most = most.max(n);
        }
        Ok(Some(most))
    }

    /// The most entries of the set combination startup kept for the definition `expr` names
    fn kept_entries(&mut self, expr: &'a Expr, env: &Env<'a>, st: &St) -> Option<u64> {
        let ExprKind::Call(op, args) = &expr.kind else {
            return None;
        };
        let combined = matches!(
            self.input.program.ops[*op].body.kind,
            ExprKind::Builtin(
                BuiltinId::BigUnion | BuiltinId::Union | BuiltinId::Intersect | BuiltinId::SetMinus,
                _
            )
        );
        if !combined || !kept(self.input, *op) {
            return None;
        }
        let bound = self.trial(|s| {
            s.called(&Callable::Global(*op), args, env, st, |s, body, env| {
                let v = s.operand(body, env, st)?;
                Ok(v.upper(s))
            })
        });
        bound.ok().flatten()
    }

    fn with_entry_facts(
        &self,
        mut v: Evaluated,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Evaluated {
        if matches!(v.raw, RawEntries::Unknown) {
            v.raw = self.part_repeats(expr, env, st).of(v.value.clone()).raw;
        }
        v.reduces |= self.form(st, expr, env).reduces() == Some(true);
        if v.func == FuncKind::Unknown {
            v.func = self.func_kind(st, expr, env).lasting();
        }
        v
    }

    pub(super) fn combine_sets(
        &mut self,
        op: BuiltinId,
        [left, right]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let op = match op {
            BuiltinId::Union => SetOp::Union,
            BuiltinId::Intersect => SetOp::Intersect,
            BuiltinId::SetMinus => SetOp::Difference,
            _ => unreachable!("not a set combination"),
        };
        self.combine_sets_in(op, (left, env), (right, env), st, d, id)
    }

    fn combine_left_choice(
        &mut self,
        op: SetOp,
        choice: &Choice<'a>,
        right: (&'a Expr, &Env<'a>),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.conditional_value(
                    test,
                    |s| s.combine_sets_in(op, (set, &choice.env), right, st, d, id),
                    |s| s.combine_left_choice(op, &rest, right, st, d, id),
                )
            }
            Arm::Other(set) => self.combine_sets_in(op, (set, &choice.env), right, st, d, id),
            Arm::None(case) => self.no_case(case),
        }
    }

    fn combine_right_choice(
        &mut self,
        op: SetOp,
        left: (&'a Expr, &Env<'a>),
        choice: &Choice<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.conditional_value(
                    test,
                    |s| s.combine_sets_in(op, left, (set, &choice.env), st, d, id),
                    |s| s.combine_right_choice(op, left, &rest, st, d, id),
                )
            }
            Arm::Other(set) => self.combine_sets_in(op, left, (set, &choice.env), st, d, id),
            Arm::None(case) => self.no_case(case),
        }
    }

    /// `left \cap right` where `left` is known not to be `Reducible` at run time. TLC's
    /// `SetCapValue` runs `right.cap(left)` if `right` is `Reducible`; otherwise it stays lazy,
    /// and when listed `SetCapValue$Enumerator` opens `left` if it implements `Enumerable`, else
    /// `right`, else fails
    fn intersect_lazy_left(
        &mut self,
        (left, left_env): (&'a Expr, &Env<'a>),
        target_left: SetVal<'a>,
        (right, right_env, right_form): (&'a Expr, &Env<'a>, ValueClass),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let (eager, lazy) = Narrowing::eager_and_lazy(SetOp::Intersect, d);
        let enumerate_lazy = |s: &mut Self, target_right: SetVal<'a>| -> R<Evaluated> {
            if d.is_evaluated() {
                return s.discarded_set(id).map(Evaluated::from);
            }
            if !d.tests_empty() {
                return s.not_at_once(d, id);
            }
            let left_enum = s.is_enumerable(&target_left, id)?;
            s.conditional_value(
                left_enum,
                |s| {
                    let a = s.operand_by(left, left_env, st, Demand::Listed)?;
                    s.narrow_receiver(a, target_right.clone(), (left, left_env, st), lazy, id)
                },
                |s| {
                    let b = s.operand_by(right, right_env, st, Demand::Listed)?;
                    s.narrow_receiver(b, target_left.clone(), (right, right_env, st), lazy, id)
                },
            )
        };
        if self.may_stay_lazy(right, right_env, st)? {
            let target_right = self.set_val(right, right_env, st)?;
            let second = self.reducible(&target_right, id)?;
            return self.conditional_value(
                second,
                |s| {
                    let b = s.operand(right, right_env, st)?;
                    s.narrow_receiver(b, target_left.clone(), (right, right_env, st), eager, id)
                },
                |s| enumerate_lazy(s, target_right),
            );
        }
        if right_form.class.reduces() == Some(true) {
            let b = self.operand(right, right_env, st)?;
            let second = self.reduces(&b.value, right_form.basis, id)?;
            return self.conditional_value(
                second,
                |s| {
                    s.narrow_receiver(
                        b.clone(),
                        target_left.clone(),
                        (right, right_env, st),
                        eager,
                        id,
                    )
                },
                |s| {
                    if d.is_evaluated() {
                        return s.discarded_set(id).map(Evaluated::from);
                    }
                    if !d.tests_empty() {
                        return s.not_at_once(d, id);
                    }
                    let left_enum = s.is_enumerable(&target_left, id)?;
                    s.conditional_value(
                        left_enum,
                        |s| {
                            let a = s.operand_by(left, left_env, st, Demand::Listed)?;
                            s.narrow_receiver(
                                a,
                                SetVal::Value(b.value.clone()),
                                (left, left_env, st),
                                lazy,
                                id,
                            )
                        },
                        |s| s.not_at_once(d, id),
                    )
                },
            );
        }
        if d.is_evaluated() {
            self.value_by(right, right_env, st, Demand::Evaluated)?;
            return self.discarded_set(id).map(Evaluated::from);
        }
        if !d.tests_empty() {
            return self.not_at_once(d, id);
        }
        let left_enum = self.is_enumerable(&target_left, id)?;
        self.conditional_value(
            left_enum,
            |s| {
                let a = s.operand_by(left, left_env, st, Demand::Listed)?;
                s.narrow_by_set(a, (right, right_env), (left, left_env, st), lazy, id)
            },
            |s| {
                let b = s.operand_by(right, right_env, st, Demand::Listed)?;
                s.narrow_receiver(b, target_left.clone(), (right, right_env, st), lazy, id)
            },
        )
    }

    fn combine_sets_in(
        &mut self,
        op: SetOp,
        (left, left_env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        if op == SetOp::Intersect
            && !self.facts.effects.at(left.id()).any()
            && let Some(choice) = self.unsettled_choice(left, left_env, st)?
        {
            return self.combine_left_choice(op, &choice, (right, right_env), st, d, id);
        }
        // the set a choice gives tells whether TLC keeps what it builds and never lists
        if d.is_evaluated() {
            if let Some(choice) = self.evaluated_choice(left, left_env, st)? {
                return self.combine_left_choice(op, &choice, (right, right_env), st, d, id);
            }
            if let Some(choice) = self.evaluated_choice(right, right_env, st)? {
                self.value_by(left, left_env, st, d)?;
                return self.combine_right_choice(op, (left, left_env), &choice, st, d, id);
            }
        }
        let held = [
            self.held(st, left, left_env),
            self.held(st, right, right_env),
        ];
        self.holding_all(held, |s| {
            s.combine_settled(op, (left, left_env), (right, right_env), st, d, id)
        })
    }

    /// `op` on two sets neither of which is left to choose
    fn combine_settled(
        &mut self,
        op: SetOp,
        (left, left_env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let forms = [
            self.value_class(st, left, left_env),
            self.value_class(st, right, right_env),
        ];
        let known = |x, env| {
            evaluated_name(x, env)
                .is_some_and(|v| v.reduces)
                .then_some(true)
        };
        let ca = known(left, left_env).or(forms[0].class.reduces());
        let cb = known(right, right_env).or(forms[1].class.reduces());
        let reduces = [ca, cb].map(|c| c == Some(true));
        if d.is_evaluated() && {
            let a = self.stays_lazy(left, left_env, st)?;
            match op {
                SetOp::Union => a || self.stays_lazy(right, right_env, st)?,
                SetOp::Intersect => a && self.stays_lazy(right, right_env, st)?,
                SetOp::Difference => a,
            }
        } {
            self.value_by(left, left_env, st, Demand::Evaluated)?;
            self.value_by(right, right_env, st, Demand::Evaluated)?;
            return self.discarded_set(id).map(Evaluated::from);
        }
        self.evaluated_first(&[(left, left_env), (right, right_env)], st, d)?;
        let d = match op {
            SetOp::Union => d,
            SetOp::Intersect => d.of_tested(),
            SetOp::Difference => self.opened((left, left_env), st, d, id)?,
        };
        let (eager, lazy) = Narrowing::eager_and_lazy(op, d);
        if op == SetOp::Intersect
            && (reduces[1] || d.tests_empty())
            && (ca == Some(false) || self.may_stay_lazy(left, left_env, st)?)
        {
            let target = self.set_val(left, left_env, st)?;
            let first = self.reducible(&target, id)?;
            return self.conditional_value(
                first,
                |s| {
                    let a = s.operand(left, left_env, st)?;
                    s.narrow_by_set(a, (right, right_env), (left, left_env, st), eager, id)
                },
                |s| {
                    s.intersect_lazy_left(
                        (left, left_env),
                        target,
                        (right, right_env, forms[1]),
                        st,
                        d,
                        id,
                    )
                },
            );
        }
        if op == SetOp::Intersect && reduces[0] && self.may_stay_lazy(right, right_env, st)? {
            let a = self.operand(left, left_env, st)?;
            let first = self.reduces(&a.value, forms[0].basis, id)?;
            return self.conditional_value(
                first,
                |s| {
                    s.narrow_by_set(
                        a.clone(),
                        (right, right_env),
                        (left, left_env, st),
                        eager,
                        id,
                    )
                },
                |s| {
                    let target_right = s.set_val(right, right_env, st)?;
                    let second = s.reducible(&target_right, id)?;
                    s.conditional_value(
                        second,
                        |s| {
                            let b = s.operand(right, right_env, st)?;
                            s.narrow_receiver(
                                b,
                                SetVal::Value(a.value.clone()),
                                (right, right_env, st),
                                eager,
                                id,
                            )
                        },
                        |s| {
                            if d.is_evaluated() {
                                return s.discarded_set(id).map(Evaluated::from);
                            }
                            if !d.tests_empty() {
                                return s.not_at_once(d, id);
                            }
                            let b = s.operand_by(right, right_env, st, Demand::Listed)?;
                            s.narrow_receiver(
                                b,
                                SetVal::Value(a.value.clone()),
                                (right, right_env, st),
                                lazy,
                                id,
                            )
                        },
                    )
                },
            );
        }
        // TLC lists a union's operands and a difference's left one to list the set, and takes
        // the members of an intersection from either
        let inner = match op {
            SetOp::Union | SetOp::Difference if d.is_evaluated() => Demand::Value,
            SetOp::Union => d.of_union(None),
            SetOp::Difference => d.of_operand(),
            SetOp::Intersect => Demand::Value,
        };
        if op != SetOp::Union
            && reduces[0]
            && (!reduces[1] || self.may_stay_lazy(right, right_env, st)?)
        {
            let a = self.operand_by(left, left_env, st, inner)?;
            if d.is_evaluated()
                && static_bool(&self.reduces(&a.value, forms[0].basis, id)?) == Some(false)
            {
                self.value_by(right, right_env, st, Demand::Evaluated)?;
                return self.discarded_set(id).map(Evaluated::from);
            }
            self.computed_at_once(op, [Some((&a.value, forms[0].basis)), None], d, id)?;
            return self.narrow_by_set(a, (right, right_env), (left, left_env, st), eager, id);
        }
        if op == SetOp::Difference
            && !reduces[0]
            && d.tests_empty()
            && (!reduces[1] || self.may_stay_lazy(right, right_env, st)?)
        {
            let a = self.operand_by(left, left_env, st, Demand::Listed)?;
            return self.narrow_by_set(a, (right, right_env), (left, left_env, st), lazy, id);
        }
        if op == SetOp::Intersect && !reduces[0] && reduces[1] {
            let target = self.set_val(left, left_env, st)?;
            let b = self.operand(right, right_env, st)?;
            if d.is_evaluated()
                && static_bool(&self.reduces(&b.value, forms[1].basis, id)?) == Some(false)
            {
                return self.discarded_set(id).map(Evaluated::from);
            }
            if ca.is_none() {
                // Either operand may supply the surviving copies.
                self.require_distinct(left, left_env, st, id)?;
                self.require_distinct(right, right_env, st, id)?;
            }
            self.computed_at_once(op, [None, Some((&b.value, forms[1].basis))], d, id)?;
            return self.narrow_receiver(b, target, (right, right_env, st), eager, id);
        }
        let a = self.operand_by(left, left_env, st, inner)?;
        let b = match op {
            SetOp::Union if d.is_evaluated() => self.operand_by(right, right_env, st, inner)?,
            SetOp::Union => {
                let right_d = d.of_union(Some(empty_set(&a.value)));
                self.operand_by(right, right_env, st, right_d)?
            }
            SetOp::Intersect | SetOp::Difference => self.operand(right, right_env, st)?,
        };
        let ca = ca.or(a.reduces.then_some(true));
        let cb = cb.or(b.reduces.then_some(true));
        let reduces = [ca, cb].map(|c| c == Some(true));
        if d.is_evaluated() {
            let a_not_set = static_bool(&self.is_set(&a.value, id)?) == Some(false);
            let b_not_set = static_bool(&self.is_set(&b.value, id)?) == Some(false);
            let lazy = match op {
                SetOp::Union => a_not_set || b_not_set,
                SetOp::Intersect => a_not_set && b_not_set,
                SetOp::Difference => a_not_set,
            };
            if lazy {
                return self.discarded_set(id).map(Evaluated::from);
            }
        }
        let known = self.computed_val(st, left, left_env, &a.value)
            && self.computed_val(st, right, right_env, &b.value);
        let (sa, sb) = (sorts::of(&a.value), sorts::of(&b.value));
        let claimed = match op {
            SetOp::Union => reduces == [true, true],
            SetOp::Intersect => reduces != [false, false],
            SetOp::Difference => reduces[0],
        };
        // a set TLC makes at once, or lists as soon as it has it, tests every member
        let every = claimed
            || d.lists_whole()
            || d.tests_empty() && self.each_of_another_kind(op, &a.value, &b.value);
        if claimed {
            let [x, y] = forms.map(|f| f.basis);
            let operands = [
                reduces[0].then_some((&a.value, x)),
                reduces[1].then_some((&b.value, y)),
            ];
            self.computed_at_once(op, operands, d, id)?;
        }
        if op == SetOp::Union
            && d.sorts()
            && let (CoreVal::Static(x), CoreVal::Static(y)) = (&a.value, &b.value)
            && let (Some(x), Some(y)) = (super::members(x), super::members(y))
        {
            self.sorted_together(&[x, y].concat(), id)?;
        }
        self.compared(&sa, &sb, id, |_| !known)?;
        if op == SetOp::Union && reduces[0] && empty_set(&a.value) {
            return Ok(b);
        }
        if op == SetOp::Intersect && ca != Some(true) && cb.is_none() {
            self.require_distinct(right, right_env, st, id)?;
            let bound = self.most(&b.value).map(u64::from);
            if bound.is_none_or(|n| n > self.vector_limit()) {
                self.lists(bound, id)?;
            }
        }
        // TLC compares no members to list a union it kept, and sorts the list only where asked
        let apart = op == SetOp::Union
            && d == Demand::Converted
            && !claimed
            && !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types);
        let every = every && !apart;
        let ordered =
            !apart && (known || (self.one_at_most(&a.value) && self.one_at_most(&b.value)));
        let possible = ca != Some(false) && (op != SetOp::Union || cb != Some(false));
        if !possible || !matches!(sa, Sort::Set(_) | Sort::Dynamic) {
            return self
                .walked(ordered, every, id, |s| {
                    s.set_op(op, a.value.clone(), b.value.clone(), reduces, id)
                })
                .map(Evaluated::from);
        }

        let most = match op {
            SetOp::Union => a
                .upper(self)
                .zip(self.most(&b.value))
                .and_then(|(n, m)| n.checked_add(u64::from(m))),
            SetOp::Intersect | SetOp::Difference => a.upper(self),
        };
        let needs_count = most.is_none_or(|n| n > self.vector_limit());
        let eager = reduces == [true, true];
        if !eager
            && needs_count
            && op == SetOp::Union
            && reduces[0]
            && self
                .form_scope(st)
                .empty_reduces(self.input, right, right_env)
        {
            let empty = self.is_empty_set(&b.value, id)?;
            self.trap_unless(
                empty,
                TrapReason::SetCharge,
                "a union whose right operand may be lazy",
                id,
            )?;
            self.check_receiver(&a, id)?;
            return Ok(a);
        }
        let countable = eager
            && !matches!(
                a.raw,
                RawEntries::FewRepeats(_) | RawEntries::Bounded(_) | RawEntries::Unknown
            )
            // a bound settles a union that cannot pass the limit. Any other is counted
            && (needs_count
                || !matches!(b.raw, RawEntries::FewRepeats(_) | RawEntries::Bounded(_)))
            && matches!((&sa, &sb), (Sort::Set(_), Sort::Set(_)))
            && (empty_set(&b.value)
                || comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types));
        if !countable {
            let bound = if op == SetOp::Union && !matches!(a.value, CoreVal::Static(_)) {
                most.zip(b.upper(self)).map(|(n, m)| n.max(m))
            } else {
                most
            };
            let few = eager && a.few_repeats() && b.few_repeats();
            // a run-time stop comes before any error the operation raises, and counting an
            // operand that is no set raises the operation's own
            let counted = needs_count
                && most.is_none()
                && [&sa, &sb]
                    .iter()
                    .all(|s| matches!(s, Sort::Set(_) | Sort::Dynamic));
            if counted {
                let added = (op == SetOp::Union).then_some((&b, reduces[1]));
                let copies = self.shortcut(op, [&a.value, &b.value], reduces, id)?;
                self.short(false, copies, |s| {
                    s.check_room(&a, added, None, id)?;
                    Ok(s.bool(true))
                })?;
            }
            let value = self.walked(ordered, every, id, |s| {
                s.set_op(op, a.value.clone(), b.value.clone(), reduces, id)
            })?;
            if needs_count && !counted {
                self.lists(most, id)?;
            }
            let value = match few {
                true => Evaluated::new(value, RawEntries::FewRepeats(bound)),
                false => Evaluated::bounded(value, bound),
            };
            return Ok(value.reducible(eager));
        }

        if needs_count
            && let (RawEntries::Listed(items), RawEntries::Listed(_)) = (&a.raw, &b.raw)
            && let (CoreVal::Static(left), CoreVal::Static(right)) = (&a.value, &b.value)
            && let Node::Set(members) = right.node()
            && let Some(receiver) = all_static(items)
        {
            let mut out = Vec::with_capacity(receiver.len());
            match copy_entries(
                op,
                &receiver,
                members,
                self.input.config.max_set_size,
                |x, target| {
                    ops::mem::<_, OpError>(
                        &self.told(),
                        x,
                        match target {
                            Target::Receiver => left,
                            Target::Other => right,
                        },
                    )
                },
                |x| out.push(x.clone()),
            ) {
                Ok(Copies::Other) => return Ok(b),
                Ok(Copies::Built) => {
                    let raw = if out.is_empty() {
                        RawEntries::Distinct
                    } else {
                        RawEntries::Exact(self.int(out.len())?, a.repeats().max(b.repeats()))
                    };
                    let value = self.op(self.tree.set(out), id)?;
                    return Ok(Evaluated::new(CoreVal::Static(value), raw).reducible(true));
                }
                Err(CopyError::Membership(e)) => return self.op(Err(e), id),
                Err(CopyError::Growth) => {
                    return self.fail(FaultCause::EvalError, self.set_size_error(), id);
                }
            }
        }
        if op == SetOp::Union {
            self.check_receiver(&a, id)?;
            if empty_set(&b.value) {
                return Ok(a);
            }
        }
        let result = if !needs_count && matches!(a.raw, RawEntries::Listed(_)) {
            self.set_op(op, a.value.clone(), b.value.clone(), reduces, id)?
        } else {
            self.canonical_set_op(op, a.value.clone(), b.value.clone(), reduces, id)?
        };
        let built = match op {
            SetOp::Union => self.union_entries(a, b, result, needs_count, id),
            SetOp::Intersect | SetOp::Difference => self.survivors(a, result, id),
        }?;
        Ok(built.reducible(true))
    }

    /// Checks that TLC computes `op` at once, which it does not where an operand whose class
    /// says so is no set. Only the operands a class says it computes are given
    fn computed_at_once(
        &mut self,
        op: SetOp,
        operands: [Option<(&CoreVal, Basis)>; 2],
        d: Demand,
        id: Option<ExprId>,
    ) -> R<()> {
        let [a, b] = operands;
        let mut reducible = |x: Option<(&CoreVal, Basis)>| match x {
            Some((v, basis)) => self.reduces(v, basis, id),
            None => Ok(self.bool(false)),
        };
        let [x, y] = [reducible(a)?, reducible(b)?];
        let mut at_once = self.at_once(op, [x.clone(), y.clone()])?;
        // an empty enumeration gives the other operand of a union back as it is
        if op == SetOp::Union {
            for (set, v) in [(x, a), (y, b)] {
                let Some((v, _)) = v else { continue };
                at_once = self.short(false, at_once, |s| {
                    s.short(true, set, |s| s.is_empty_set(v, id))
                })?;
            }
        }
        self.kept_at_once(at_once, d, id)
    }

    /// Whether `v`, whose class says TLC holds it reduced, is so
    pub(super) fn reduces(&mut self, v: &CoreVal, basis: Basis, id: Option<ExprId>) -> R<CoreVal> {
        match basis {
            Basis::Set => Ok(self.bool(true)),
            Basis::IfSet => self.is_set(v, id),
        }
    }

    /// Goes on only where TLC computes a set `at_once`, having otherwise kept it lazily for an
    /// operand that is no set. Listing that set fails, and a compiled value is listed, so a run
    /// stops without an answer where nothing says that TLC lists it here
    pub(super) fn kept_at_once(
        &mut self,
        at_once: CoreVal,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<()> {
        match d.tests_empty() {
            true => self.check(
                at_once,
                FaultCause::EvalError,
                "Attempted to enumerate a set operation on an operand that is no set".into(),
                id,
            ),
            false => self.trap_unless(
                at_once,
                TrapReason::Unsupported,
                "a set operation on an operand that is no set, which TLC keeps lazily",
                id,
            ),
        }
    }

    /// Terminates a branch where TLC kept a set lazily because an operand is no set: faults
    /// where `d` says TLC lists the set, and traps otherwise
    pub(super) fn not_at_once<T>(&mut self, d: Demand, id: Option<ExprId>) -> R<T> {
        self.kept_at_once(self.bool(false), d, id)?;
        unreachable!("kept_at_once(false) always halts")
    }

    /// Stops the run where listing `receiver` and the operand added to it might pass
    /// `-maxSetSize`, or declines where nothing bounds their entries. TLC walks an `added`
    /// operand that implements Reducible in normalized order, without its repeats
    fn check_room(
        &mut self,
        receiver: &Evaluated,
        added: Option<(&Evaluated, bool)>,
        most: Option<u64>,
        id: Option<ExprId>,
    ) -> R<()> {
        let max = match i32::try_from(self.vector_limit()) {
            Ok(max) if most.is_none() => CoreVal::Static(self.tree.int(max)),
            Ok(_) | Err(_) => return self.lists(most, id),
        };
        let Some(mut entries) = receiver.room(self, id)? else {
            return self.lists(most, id);
        };
        if let Some((operand, normalized)) = added {
            let more = if normalized {
                self.set_count(&operand.value, id)?
            } else {
                match operand.room(self, id)? {
                    Some(n) => n,
                    None => return self.lists(most, id),
                }
            };
            entries = self.arith(CoreBinOp::Add, entries, more, id)?;
        }
        let fits = self.compare(CoreBinOp::Le, entries, max, id)?;
        if static_bool(&fits) == Some(false) {
            return self.lists(None, id);
        }
        self.trap_unless(
            fits,
            TrapReason::SetCharge,
            "a set whose repeated entries TLC counts",
            id,
        )
    }

    fn require_distinct(
        &mut self,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        if evaluated_name(expr, env).is_some_and(|v| v.distinct())
            || self.form_scope(st).unique_entries(self.input, expr, env)
        {
            return Ok(());
        }
        self.lists(None, id)
    }

    /// Whether an empty operand gives TLC the answer, which then lists neither operand
    fn shortcut(
        &mut self,
        op: SetOp,
        [a, b]: [&CoreVal; 2],
        reduces: [bool; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let left = match reduces[0] {
            true => self.is_empty_set(a, id)?,
            false => self.bool(false),
        };
        let right = match op {
            SetOp::Union | SetOp::Intersect => reduces[1],
            SetOp::Difference => false,
        };
        self.short(false, left, |s| match right {
            true => s.is_empty_set(b, id),
            false => Ok(s.bool(false)),
        })
    }

    /// The members of `base` that `op` keeps against the set `other` denotes, in `other`'s own
    /// frames. Each branch of an `IF` between sets TLC
    /// holds in different forms is tested in its own
    fn narrow_by_set(
        &mut self,
        base: Evaluated,
        (other, env): (&'a Expr, &Env<'a>),
        at: (&'a Expr, &Env<'a>, &St),
        op: Narrowing,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let (_, _, st) = at;
        if let Some(choice) = self.unsettled_choice(other, env, st)? {
            return self.narrow_by_choice(base, &choice, at, op, id);
        }
        if self.sorts_when_tested(st, other, env) {
            self.value_by(other, env, st, Demand::Evaluated)?;
            let empty = self.is_empty_set(&base.value, id)?;
            let none = base.clone().reducible(true);
            return self.conditional_value(
                empty,
                |_| Ok(none),
                |s| {
                    let target = s.set_val(other, env, st)?;
                    s.narrow_receiver(base, target, at, op, id)
                },
            );
        }
        let target = self.set_val(other, env, st)?;
        self.narrow_receiver(base, target, at, op, id)
    }

    fn narrow_by_choice(
        &mut self,
        base: Evaluated,
        choice: &Choice<'a>,
        at: (&'a Expr, &Env<'a>, &St),
        op: Narrowing,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, at.2, choice.what())?;
                let kept = base.clone();
                self.conditional_value(
                    test,
                    |s| s.narrow_by_set(kept, (set, &choice.env), at, op, id),
                    |s| s.narrow_by_choice(base, &rest, at, op, id),
                )
            }
            Arm::Other(set) => self.narrow_by_set(base, (set, &choice.env), at, op, id),
            Arm::None(case) => self.no_case(case),
        }
    }

    fn narrow_receiver(
        &mut self,
        mut base: Evaluated,
        target: SetVal<'a>,
        (expr, env, st): (&'a Expr, &Env<'a>, &St),
        Narrowing { op, at_once, every }: Narrowing,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        // TLC lists a set it keeps to narrow it, with the entries of every set that one lists
        if matches!(base.raw, RawEntries::Unknown)
            && self.value_class(st, expr, env).class.reduces() == Some(false)
        {
            let members = self.listed_most(&base.value, id)?;
            self.charge_operands(op, [(members, false), (None, false)], id)?;
            base.raw = self.entries.bound();
        }
        let known = self.computed_val(st, expr, env, &base.value);
        let kind = self.member_func_kind(st, expr, env);
        let pure_op = id.is_none_or(|eid| !self.facts.effects.at(eid).any());
        // A set with at most one member has only one enumeration order
        let single_or_empty = matches!(
            &base.value,
            CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.len() <= 1)
        );
        let order_known = known || (single_or_empty && pure_op);
        let outer = std::mem::replace(&mut self.unlisted, !known);
        // a walk that ends early still fails where every member does
        let every = every
            || match &base.value {
                CoreVal::Static(xs) if !order_known => {
                    let xs = self.set_members(xs, id)?;
                    self.each_raises(xs.len(), |s, i| {
                        s.member_of_operand(CoreVal::Static(xs[i].clone()), &target, kind, st, id)
                    })?
                }
                CoreVal::Static(_) | CoreVal::Dynamic(..) => false,
            };
        let result = self.walked(order_known, every && pure_op, id, |s| {
            s.filter_by_set_val(
                base.value.clone(),
                &target,
                op == SetOp::Intersect,
                kind,
                st,
                id,
            )
        });
        self.unlisted = outer;
        Ok(self.survivors(base, result?, id)?.reducible(at_once))
    }

    fn survivors(&mut self, base: Evaluated, value: CoreVal, id: Option<ExprId>) -> R<Evaluated> {
        if empty_set(&value) || matches!(base.raw, RawEntries::Distinct) {
            self.check_materialized(&value, id)?;
            return Ok(Evaluated::new(value, RawEntries::Distinct));
        }
        if value == base.value {
            self.check_receiver(&base, id)?;
            return Ok(base);
        }
        if let RawEntries::Listed(items) = &base.raw {
            let mut count = self.int(0)?;
            for item in items.iter() {
                let kept = self.contains(item.clone(), value.clone(), id)?;
                let add = self.select(kept, self.int(1)?, self.int(0)?)?;
                count = self.arith(CoreBinOp::Add, count, add, id)?;
            }
            self.check_count(count.clone(), id)?;
            return Ok(Evaluated::new(
                value,
                RawEntries::Exact(count, base.repeats()),
            ));
        }
        if let RawEntries::Exact(n, _) = &base.raw {
            let empty = self.is_empty_set(&value, id)?;
            let before = self.set_count(&base.value, id)?;
            let after = self.set_count(&value, id)?;
            let distinct = self.eq(n.clone(), before.clone(), id)?;
            let all = self.eq(before, after.clone(), id)?;
            let uniform = self.short(false, empty.clone(), |_| Ok(all))?;
            let determined = self.short(false, distinct.clone(), |_| Ok(uniform))?;
            self.trap_unless(
                determined,
                TrapReason::SetCharge,
                "a partial filter of a set with unknown multiplicities",
                id,
            )?;
            let retained = self.select(empty, self.int(0)?, n.clone())?;
            let count = self.select(distinct, after, retained)?;
            self.check_count(count.clone(), id)?;
            return Ok(Evaluated::new(
                value,
                RawEntries::Exact(count, base.repeats()),
            ));
        }
        let bound = base.upper(self);
        self.check_room(&base, None, bound, id)?;
        if base.few_repeats() {
            return Ok(Evaluated::new(value, RawEntries::FewRepeats(bound)));
        }
        Ok(Evaluated::bounded(value, bound))
    }

    fn check_receiver(&mut self, a: &Evaluated, id: Option<ExprId>) -> R<()> {
        if let Some(bound) = a.upper(self)
            && bound <= self.vector_limit()
        {
            return Ok(());
        }
        if let Some(n) = a.exact(self, id)? {
            return self.check_count(n, id);
        }
        let bound = a.upper(self);
        self.check_room(a, None, bound, id)
    }

    /// A nonempty receiver grows by exactly the change in cardinality. An empty
    /// receiver returns the other operand, with its own raw entries, without growing.
    fn union_entries(
        &mut self,
        a: Evaluated,
        b: Evaluated,
        value: CoreVal,
        needs_count: bool,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let empty = self.is_empty_set(&a.value, id)?;
        let distinct = a.distinct();
        if distinct && !needs_count && b.distinct() {
            return Ok(Evaluated::new(value, RawEntries::Distinct));
        }
        let after = self.set_count(&value, id)?;
        let count = if distinct {
            if needs_count {
                self.short(false, empty.clone(), |s| {
                    s.check_count(after.clone(), id)?;
                    Ok(s.bool(true))
                })?;
            }
            if static_bool(&empty) == Some(false) || b.distinct() {
                return Ok(Evaluated::new(value, RawEntries::Distinct));
            }
            after
        } else {
            let raw = a
                .exact(self, id)?
                .ok_or_else(|| DeclineReason::UnboundedSet {
                    expr: id,
                    entries: a.upper(self),
                    limit: self.vector_limit(),
                })?;
            let before = self.set_count(&a.value, id)?;
            let added = self.arith(CoreBinOp::Sub, after, before, id)?;
            if needs_count {
                let max = self.int(self.vector_limit() as usize)?;
                let room = self.arith(CoreBinOp::Sub, max, raw.clone(), id)?;
                let fits = self.compare(CoreBinOp::Le, added.clone(), room, id)?;
                let ok = self.short(false, empty.clone(), |_| Ok(fits))?;
                self.check_set_size(ok, id)?;
            }
            self.arith(CoreBinOp::Add, raw, added, id)?
        };
        let repeats = a.repeats().max(b.repeats());
        let raw = if static_bool(&empty) == Some(false) {
            RawEntries::Exact(count, repeats)
        } else if let Some(other) = b.exact(self, id)? {
            RawEntries::Exact(self.select(empty, other, count)?, repeats)
        } else {
            // a receiver with a member gave no more than the count allowed
            let most = match needs_count {
                true => b.upper(self).map(|n| n.max(self.vector_limit())),
                false => None,
            };
            match (repeats, most) {
                (Repeats::None | Repeats::Few, most) => RawEntries::FewRepeats(most),
                (Repeats::Unknown, Some(n)) => RawEntries::Bounded(n),
                (Repeats::Unknown, None) => RawEntries::Unknown,
            }
        };
        Ok(Evaluated::new(value, raw))
    }

    /// The members TLC lists for `set` to build another, which fails as a set operation does
    /// where `set` is no set
    pub(super) fn set_count(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match set {
            CoreVal::Static(c) => {
                let n = self.set_members(c, id)?.len();
                self.int(n)
            }
            CoreVal::Dynamic(_, Sort::Set(_)) => self.cardinality(set.clone(), id),
            CoreVal::Dynamic(..) => self.on_arena(ArenaOp::SetSize, [set.clone()], id),
        }
    }

    pub(super) fn check_count(&mut self, count: CoreVal, id: Option<ExprId>) -> R<()> {
        let Ok(max) = i32::try_from(self.vector_limit()) else {
            return self.lists(None, id);
        };
        let fits = self.compare(
            CoreBinOp::Le,
            count,
            CoreVal::Static(self.tree.int(max)),
            id,
        )?;
        self.check_set_size(fits, id)
    }

    /// Stops the run where a vector TLC grows one entry at a time passes `-maxSetSize`
    pub(super) fn check_vector(&mut self, len: CoreVal, id: Option<ExprId>) -> R<()> {
        let limit = self.vector_limit();
        let Ok(max) = i32::try_from(limit) else {
            return Ok(());
        };
        let entries = static_int(&len).and_then(|n| u64::try_from(n).ok());
        if entries.is_some_and(|n| n > limit) {
            return Err(DeclineReason::UnboundedSet {
                expr: id,
                entries,
                limit,
            }
            .into());
        }
        let max = CoreVal::Static(self.tree.int(max));
        let fits = self.compare(CoreBinOp::Le, len, max, id)?;
        self.trap_unless(
            fits,
            TrapReason::SetCharge,
            "a vector growing past -maxSetSize",
            id,
        )
    }

    /// Stops the run where the keys of a function TLC lists into a growing vector pass
    /// `-maxSetSize`
    pub(super) fn check_keys(&mut self, keys: &CoreVal, id: Option<ExprId>) -> R<()> {
        let most = self.most(keys).map(u64::from);
        if most.is_some_and(|n| n <= self.vector_limit()) {
            return Ok(());
        }
        let count = self.set_count(keys, id)?;
        self.check_vector(count, id)
    }

    pub(super) fn check_materialized(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<()> {
        let count = self.set_count(set, id)?;
        self.check_count(count, id)
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;

    fn copies(
        op: SetOp,
        receiver: &[u8],
        other: &[u8],
    ) -> (Result<Copies, CopyError<()>>, Vec<u8>) {
        let mut out = Vec::new();
        let result = copy_entries(
            op,
            receiver,
            other,
            10,
            |x, target| {
                Ok(match target {
                    Target::Receiver => receiver.contains(x),
                    Target::Other => other.contains(x),
                })
            },
            |&x| out.push(x),
        );
        (result, out)
    }

    #[test]
    fn a_product_charges_the_repeats_of_every_factor() {
        let lazy = |listed| SetWalk::Lazy(LazyListings(listed));
        let factor = |walk| Factor { set: (), walk };
        let charge = |(walk, members)| factor(walk).charge(members);
        let product = |factors: &[(SetWalk, u64)]| {
            (factors.iter().copied()).try_fold(CardinalityCharge::EMPTY_PRODUCT, |all, f| {
                all.product(charge(f))
            })
        };
        let twice = product(&[(lazy(16), 8), (SetWalk::Canonical, 2)]).unwrap();
        assert_eq!((twice.members, twice.entries()), (16, 32));
        assert!(twice.repeats());
        let once = product(&[(SetWalk::Canonical, 8), (SetWalk::Canonical, 2)]).unwrap();
        assert_eq!((once.entries(), once.repeats()), (16, false));
        // an empty factor leaves nothing to walk, however much was listed before it
        assert_eq!(product(&[(lazy(16), 0)]).unwrap().entries(), 0);
        assert_eq!(
            product(&[(SetWalk::Canonical, u64::MAX), (lazy(2), 1)]),
            None
        );
        let known = factor(lazy(16)).known_as(8);
        assert_eq!(known.charge(8).entries(), 16);
    }

    #[test]
    fn a_union_charges_the_repeats_of_its_sets_and_of_their_members() {
        let lazy = |listed| SetWalk::Lazy(LazyListings(listed));
        let entries = |sets, members, sizes: &[u64]| {
            let listed = Listed::EachWalk;
            (UnionWalk {
                sets,
                members,
                listed,
            }
            .charge_each(sizes))
            .map(CardinalityCharge::entries)
        };
        let canonical = SetWalk::Canonical;
        assert_eq!(entries(canonical, canonical, &[3, 0, 5]), Some(8));
        // each nonempty part may hold what was listed before it, an empty one nothing
        assert_eq!(entries(canonical, lazy(7), &[3, 0, 5]), Some(14));
        // any of the sets may be walked again, up to the largest
        assert_eq!(entries(lazy(4), canonical, &[3, 0, 5]), Some(20));
        assert_eq!(entries(lazy(4), lazy(7), &[3, 0, 5]), Some(28));
        assert_eq!(entries(canonical, canonical, &[]), Some(0));
        assert_eq!(entries(canonical, canonical, &[u64::MAX, 1]), None);
    }

    #[test]
    fn copies_in_receiver_order_and_enumerates_only_new_union_members() {
        let raw = &[2, 0, 2, 0, 2];
        let other = &[1, 2];
        assert_eq!(
            copies(SetOp::Union, raw, other),
            (Ok(Copies::Built), vec![2, 0, 2, 0, 2, 1])
        );
        assert_eq!(
            copies(SetOp::Intersect, raw, other),
            (Ok(Copies::Built), vec![2, 2, 2])
        );
        assert_eq!(
            copies(SetOp::Difference, raw, other),
            (Ok(Copies::Built), vec![0, 0])
        );
        assert_eq!(
            copies(SetOp::Union, &[], other),
            (Ok(Copies::Other), vec![])
        );
    }

    #[test]
    fn prior_normalization_changes_which_append_fails() {
        for (op, other) in [
            (SetOp::Union, &[1][..]),
            (SetOp::Intersect, &[1]),
            (SetOp::Difference, &[2]),
        ] {
            assert_eq!(
                copies(op, &[1; 11], other),
                (Err(CopyError::Growth), vec![1; 10])
            );
            assert_eq!(copies(op, &[1], other), (Ok(Copies::Built), vec![1]));
        }
        assert_eq!(
            copies(SetOp::Union, &[1; 10], &[1, 2]),
            (Err(CopyError::Growth), vec![1; 10])
        );
    }
}
