//! How TLC holds the sets a model writes, read from syntax and configured value forms
//!
//! TLC computes some sets at once and keeps others lazily, and a set it keeps lists its
//! members in an order of its own, repeats included. A definition, an argument and a LET
//! name are followed to the expression they stand for; a state variable or a value taken out
//! of one is a set TLC computed only where every assignment to it writes such sets. What the
//! syntax does not tell is [`SetClass::Unknown`], never a guess. Domains and intersections
//! link different properties of variables and parameters, so the scan settles all the
//! properties together before specialization reads any of them

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::alias::{self, Host as AliasHost, Local, Target as AliasTarget};
use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, FreshVar, LetDef, LetGroup, Literal, LocalSlot, OpId,
    Ops, PathEl, VarId,
};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::{CompilerInput, ConstantForm};
use warpspec_value::canon::{CanonValue, Node};

use super::callgraph::kept;
use super::effects::EffectFacts;
use super::recursion::{RecursionPlans, constant};
use super::{Capture, SearchPlan};

/// How many names and calls a form is followed through
const DEPTH: u32 = 32;

/// How many nodes one question about a form may visit, since arguments used more than once
/// are followed at each use
const STEPS: u32 = 1 << 14;

/// How TLC holds a set
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SetClass {
    /// A `SetEnumValue`
    Enumerated,
    /// An `IntervalValue`
    Interval,
    /// A `SetEnumValue` or an `IntervalValue`, TLC's `Reducible`
    Reduced,
    /// A set TLC keeps lazily
    Lazy(LazyForm),
    /// The syntax does not tell
    Unknown,
}

/// How TLC represents a function's domain for `EXCEPT` key checks and `toRcd()` conversion
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum FuncKind {
    /// A `TupleValue` (`<<...>>`): integer-indexed; empty `<<>>` converts via `toRcd()`
    Tuple,
    /// A `RecordValue` (`[a |-> ...]`): string-indexed; converts via `toRcd()`
    Record,
    /// A `FcnRcdValue` with a listed domain (`[i \in {..} |-> ..]`, `:>`, `@@`, multi-bound):
    /// compares EXCEPT keys against domain members; empty converts via `toRcd()`
    Listed,
    /// A `FcnRcdValue` with an `IntervalValue` domain (`[i \in a..b |-> ..]`):
    /// requires integer EXCEPT keys even when empty; empty does not convert via `toRcd()`
    Interval,
    /// Built, but the key check depends on the selected arm
    BuiltNonInterval,
    Built,
    /// Single ordinary bound over a SetEnumValue. Its membership and graph key tests agree.
    LazyListed,
    /// An unconverted constructor over an interval
    LazyInterval,
    /// A `FcnLambdaValue` with a lazy domain (`[i \in SUBSET S |-> ..]`):
    /// tests EXCEPT keys against the lazy domain; empty converts via `toRcd()`
    Lazy,
    /// A mix of non-interval function forms (tuples, records, listed or lazy functions):
    /// empty always converts via `toRcd()`, while `EXCEPT` key rules vary by arm
    NonInterval,
    /// Proven not to be any function (literal, set, boolean, etc.): ignored when joining arms
    NotFunction,
    /// The syntax does not determine the function's TLC representation
    Unknown,
}

/// The key test of an already built function. Mixed forms require a key
/// accepted by every possible receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GraphKeys {
    Tuple,
    Record,
    Listed,
    Interval,
    Mixed,
}

impl FuncKind {
    pub(crate) fn graph_keys(self) -> Option<GraphKeys> {
        match self {
            Self::Tuple => Some(GraphKeys::Tuple),
            Self::Record => Some(GraphKeys::Record),
            Self::Listed => Some(GraphKeys::Listed),
            Self::Interval => Some(GraphKeys::Interval),
            Self::BuiltNonInterval | Self::Built => Some(GraphKeys::Mixed),
            Self::Lazy
            | Self::LazyListed
            | Self::LazyInterval
            | Self::NonInterval
            | Self::Unknown
            | Self::NotFunction => None,
        }
    }

    pub(crate) fn is_built(self) -> bool {
        self.graph_keys().is_some()
    }

    pub(crate) fn converts_empty_to_record(self) -> Option<bool> {
        match self {
            Self::Tuple
            | Self::Record
            | Self::Listed
            | Self::BuiltNonInterval
            | Self::Lazy
            | Self::LazyListed
            | Self::NonInterval => Some(true),
            Self::Interval | Self::LazyInterval => Some(false),
            Self::Built | Self::NotFunction | Self::Unknown => None,
        }
    }

    /// This where a later use of the value cannot change it: a lambda is converted in place
    pub(crate) fn lasting(self) -> Self {
        match self.is_built() || self == Self::NotFunction {
            true => self,
            false => Self::Unknown,
        }
    }

    pub(crate) fn join(self, other: Self) -> Self {
        if self == other || other == Self::NotFunction {
            return self;
        }
        if self == Self::NotFunction {
            return other;
        }
        let non_interval = self.converts_empty_to_record() == Some(true)
            && other.converts_empty_to_record() == Some(true);
        match (self.is_built() && other.is_built(), non_interval) {
            (true, true) => Self::BuiltNonInterval,
            (true, false) => Self::Built,
            (false, true) => Self::NonInterval,
            (false, false) => Self::Unknown,
        }
    }
}

/// The order a union TLC keeps lazily tests its operands in for membership. `Tool` hands
/// `\cup` to a reducible operand where either is one, which keeps itself first, so the
/// right operand comes first where only it is computed at once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnionOrder {
    Written,
    Swapped,
}

impl UnionOrder {
    /// The order for a left and right operand TLC computes at once or not as `left` and
    /// `right` say; none where the order turns on a class the analysis does not know
    pub(crate) fn of(left: Option<bool>, right: Option<bool>) -> Option<UnionOrder> {
        match (left, right) {
            (Some(false), Some(true)) => Some(UnionOrder::Swapped),
            (Some(true), _) | (_, Some(false)) => Some(UnionOrder::Written),
            (Some(false) | None, None) | (None, Some(true)) => None,
        }
    }

    /// `parts`, written left then right, in this order
    pub(crate) fn arrange<T>(self, mut parts: Vec<T>) -> Vec<T> {
        if self == UnionOrder::Swapped {
            parts.reverse();
        }
        parts
    }
}

/// Structured set representation resolved through transparent definitions, LET bindings,
/// labels, pure calls, and frozen initial bindings by the single owner in this module
pub(crate) enum SetForm<'a, F> {
    /// A shared function can expose its graph instead of the original bound.
    SharedDomain,
    /// `Nat`
    Nat,
    /// `Int`
    Int,
    /// `STRING`
    Strings,
    /// `lo..hi`
    Interval(&'a Expr, &'a Expr, F),
    /// `Seq(base)`
    Sequences(Box<SetForm<'a, F>>),
    /// `SUBSET base`
    Subset(Box<SetForm<'a, F>>),
    /// `[domain -> range]`
    FuncSet(Box<SetForm<'a, F>>, Box<SetForm<'a, F>>),
    /// `[a : S, b : T, ...]` in written order
    RecordSet(Vec<(warpspec_sema::hir::Name, SetForm<'a, F>)>),
    /// `S1 \X ... \X Sn`
    Product(Vec<SetForm<'a, F>>),
    /// A union TLC keeps lazily, with its resolved operand order (or `None` if unknown)
    Union {
        order: Option<UnionOrder>,
        parts: Vec<SetForm<'a, F>>,
    },
    /// A lazy intersection whose operands are tested in order
    Intersect(Box<SetForm<'a, F>>, Box<SetForm<'a, F>>),
    /// A lazy difference whose operands are tested in order
    Difference(Box<SetForm<'a, F>>, Box<SetForm<'a, F>>),
    /// `{x \in base : pred}` over a proven lazy base
    Filter {
        base: Box<SetForm<'a, F>>,
        pred: &'a Expr,
        frames: F,
    },
    /// A fresh composite expression whose membership errors wrap module faults as core errors
    Sourced(Box<SetForm<'a, F>>),
    /// A `UNION` over an enumeration of finite function/product sets evaluated as a doubtful value
    BigUnionProduct { expr: &'a Expr, frames: F },
    /// Any other set expression, evaluated as a value in `frames` with its classified `SetClass`
    Value {
        expr: &'a Expr,
        frames: F,
        class: SetClass,
    },
}

impl<'a, F> SetForm<'a, F> {
    /// Whether testing membership in this form may enter a powerset or an opaque non-reducible set
    pub(crate) fn tests_subsets(&self) -> bool {
        match self {
            Self::Nat | Self::Int | Self::Strings | Self::Interval(..) => false,
            Self::SharedDomain | Self::Subset(_) | Self::BigUnionProduct { .. } => true,
            Self::Sequences(base) | Self::Sourced(base) => base.tests_subsets(),
            Self::FuncSet(d, r) | Self::Intersect(d, r) | Self::Difference(d, r) => {
                d.tests_subsets() || r.tests_subsets()
            }
            Self::RecordSet(fields) => fields.iter().any(|(_, s)| s.tests_subsets()),
            Self::Product(parts) | Self::Union { parts, .. } => {
                parts.iter().any(Self::tests_subsets)
            }
            Self::Filter { base, .. } => base.tests_subsets(),
            Self::Value { class, .. } => class.reduces() != Some(true),
        }
    }

    /// The expression this is the powerset of the value of
    pub(crate) fn power_base(self) -> Option<(&'a Expr, F)> {
        match self {
            Self::Sourced(inner) => inner.power_base(),
            Self::Subset(base) => match *base {
                Self::Value { expr, frames, .. } => Some((expr, frames)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Visits every frame captured by this form so a caller can register untracked frames
    pub(crate) fn for_each_frame(&self, f: &mut impl FnMut(&F)) {
        match self {
            Self::SharedDomain | Self::Nat | Self::Int | Self::Strings => {}
            Self::Interval(_, _, frames)
            | Self::BigUnionProduct { frames, .. }
            | Self::Value { frames, .. } => f(frames),
            Self::Sequences(inner) | Self::Subset(inner) | Self::Sourced(inner) => {
                inner.for_each_frame(f);
            }
            Self::FuncSet(a, b) | Self::Intersect(a, b) | Self::Difference(a, b) => {
                a.for_each_frame(f);
                b.for_each_frame(f);
            }
            Self::RecordSet(fields) => {
                for (_, s) in fields {
                    s.for_each_frame(f);
                }
            }
            Self::Product(parts) | Self::Union { parts, .. } => {
                for p in parts {
                    p.for_each_frame(f);
                }
            }
            Self::Filter { base, frames, .. } => {
                base.for_each_frame(f);
                f(frames);
            }
        }
    }
}

/// The lazy class TLC keeps a set in
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LazyForm {
    /// `SubsetValue`, the one lazy set that lists in canonical order
    Subset,
    /// `SetCupValue`
    Union,
    /// `SetCapValue`
    Intersect,
    /// `SetDiffValue`
    Difference,
    /// `SetPredValue`
    Filter,
    /// `SetOfRcdsValue`, `SetOfFcnsValue` or `SetOfTuplesValue`
    Product,
    /// `Nat`, `Int`, `STRING`, `Seq(S)`
    Infinite,
}

impl SetClass {
    /// Whether TLC computes with the set at once, keeps it lazily, or may do either
    pub fn reduces(self) -> Option<bool> {
        match self {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reduced => Some(true),
            SetClass::Lazy(_) => Some(false),
            SetClass::Unknown => None,
        }
    }

    /// Whether TLC lists the set in canonical order, each member once
    pub fn lists_canonically(self) -> bool {
        match self {
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reduced
            | SetClass::Lazy(LazyForm::Subset) => true,
            SetClass::Lazy(
                LazyForm::Union
                | LazyForm::Intersect
                | LazyForm::Difference
                | LazyForm::Filter
                | LazyForm::Product
                | LazyForm::Infinite,
            )
            | SetClass::Unknown => false,
        }
    }

    fn join(self, o: SetClass) -> SetClass {
        match (self.reduces(), o.reduces()) {
            _ if self == o => self,
            (Some(true), Some(true)) => SetClass::Reduced,
            _ => SetClass::Unknown,
        }
    }
}

/// One EXCEPT clause and the function TLC selects from before it binds `@`
#[derive(Clone, Copy)]
pub(crate) struct ExceptUpdate<'a> {
    base: &'a Expr,
    earlier: &'a [(Vec<PathEl>, Expr)],
    pub(crate) path: &'a [PathEl],
    pub(crate) value: &'a Expr,
}

impl<'a> ExceptUpdate<'a> {
    /// Each clause sees exactly the updates that precede it
    pub(crate) fn walk(
        base: &'a Expr,
        updates: &'a [(Vec<PathEl>, Expr)],
    ) -> impl Iterator<Item = Self> {
        updates
            .iter()
            .enumerate()
            .map(move |(i, (path, value))| Self {
                base,
                earlier: &updates[..i],
                path,
                value,
            })
    }

    /// Whether this clause leaves whatever `path` reaches as it is, since the two name
    /// different fields of one function
    fn misses(&self, path: &[PathEl]) -> bool {
        self.path
            .iter()
            .zip(path)
            .any(|(own, other)| match (own, other) {
                (PathEl::Field(a), PathEl::Field(b)) => a != b,
                (PathEl::Field(_) | PathEl::Idx(_), _) => false,
            })
    }
}

/// A function inside another, `depth` applications in, the first of them known to be at `path`
#[derive(Clone, Copy)]
struct Inside<'a> {
    depth: usize,
    path: &'a [PathEl],
}

/// The frames a set expression's names are read in, as one pass lays them out
pub(crate) trait ShapeFrames<'a>: Clone {
    /// The frames of a global operator's body, which reads no local name
    fn global() -> Self;
    /// These frames with LET group `g`'s frame pushed
    fn let_group(&self, g: &'a LetGroup) -> Self;
    /// These frames with one that binds each of `args`, written in `caller`
    fn arguments(&self, args: &'a [Expr], caller: &Self) -> Self;
    /// These frames with the names `b` binds to members of its set, which is written in `at`
    fn members(&self, b: &'a Bind, at: &Self) -> Self;
    /// These frames with one of names that stand for unknown values
    fn values(&self) -> Self;
    /// The expression a local name aliases with the frames it is written in: a LET
    /// definition of no arguments or an operator argument; none for an evaluated value or
    /// an operator
    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)>;
    /// Only a definition walked anew can rule out a prior conversion.
    fn evaluates_per_use(&self, _slot: LocalSlot) -> bool {
        false
    }
    /// What a local slot binds for variable-alias resolution
    fn local(&self, slot: LocalSlot) -> Local<'a, Self>;
    /// What is known of the evaluated value `slot` names
    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self>;
    fn graph_origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        self.origin(slot)
    }
    /// How TLC represents the function `slot` was given, where evaluating it proved that
    fn func_kind(&self, _slot: LocalSlot) -> Option<FuncKind> {
        None
    }
    /// Bind `@` to the part selected before this update
    fn updated(&self, update: ExceptUpdate<'a>) -> Self;
}

/// What is known of a value a local name was given
pub(crate) enum Origin<'a, F> {
    /// Nothing
    Unknown,
    /// It holds no set, or startup normalized every set in it
    Settled,
    /// Its evaluated sort admits no function anywhere
    Functionless,
    /// Captured action-split constant values whose shape properties were inspected directly
    Constant(ConstProps),
    /// It is a member of a set, or a part of one
    MemberOf(&'a Expr, F),
    /// It is the value selected by an EXCEPT clause
    PartOf(ExceptUpdate<'a>, F),
    /// It is parameter `.1` of the definition with body `.0`
    Parameter(ExprId, u32),
}

/// Set/function shape properties inspected directly from action-captured canonical values
#[derive(Clone, Copy, Debug)]
pub(crate) struct ConstProps {
    /// Contains no sets at any depth (every set inside is vacuously a `SetEnumValue`)
    enum_sets: bool,
    /// Contains no sets and no functions/sequences at any depth (scalars only)
    listed: bool,
    /// Contains no empty functions at any depth (so `toRcd()` provenance cannot be lost)
    non_interval: bool,
}

impl ConstProps {
    fn of(vals: &[&CanonValue]) -> Self {
        let mut out = Self {
            enum_sets: true,
            listed: true,
            non_interval: true,
        };
        for v in vals {
            let p = Self::of_value(v);
            out.enum_sets &= p.enum_sets;
            out.listed &= p.listed;
            out.non_interval &= p.non_interval;
        }
        out
    }

    fn of_value(v: &CanonValue) -> Self {
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => Self {
                enum_sets: true,
                listed: true,
                non_interval: true,
            },
            Node::Set(xs) => Self {
                enum_sets: false,
                listed: false,
                non_interval: xs.iter().all(|x| Self::of_value(x).non_interval),
            },
            Node::Seq(xs) => Self {
                enum_sets: xs.iter().all(|x| Self::of_value(x).enum_sets),
                listed: false,
                non_interval: !xs.is_empty() && xs.iter().all(|x| Self::of_value(x).non_interval),
            },
            Node::Rec(fs) => Self {
                enum_sets: fs.iter().all(|(_, x)| Self::of_value(x).enum_sets),
                // canonical fields alone do not identify the constructor
                listed: false,
                non_interval: fs.iter().all(|(_, x)| Self::of_value(x).non_interval),
            },
            Node::Fun(kv) => Self {
                enum_sets: kv
                    .iter()
                    .all(|(k, x)| Self::of_value(k).enum_sets && Self::of_value(x).enum_sets),
                listed: false,
                non_interval: !kv.is_empty()
                    && kv.iter().all(|(k, x)| {
                        Self::of_value(k).non_interval && Self::of_value(x).non_interval
                    }),
            },
        }
    }
}

/// The most entries of [`Asked::FewRepeats`] that repeat a member
pub(crate) const MAX_REPEATS: u32 = 64;

/// What is asked of a value and of every part of it, at any depth
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Asked {
    /// No enumeration in the value contains duplicate raw entries.
    Unique,
    /// No enumeration in the value holds more than [`MAX_REPEATS`] entries past its distinct
    /// members. Only a set literal writes a repeat, and TLC's eager set operations never copy
    /// one that its receiver does not hold
    FewRepeats,
    /// Every empty set in the value implements Reducible.
    EmptyReduced,
    /// TLC computed every set in it when it built the value
    Computed,
    /// [`Asked::Computed`], and it computed the domain of every function in it and every set
    /// in a key
    Keyed,
    /// Every function was built as a value, including functions stored in keys
    /// and entries. A reducible domain alone does not imply this under KeepLazy
    Built,
    /// The value itself is no unconverted function, whatever its parts are
    Graph,
    /// Built or a single ordinary bound with a reducible domain or reducible product factors.
    WholeKey,
    /// TLC holds every sequence in it as a tuple, which a tuple of names binds, and none as a
    /// function on `1..n`, which it refuses to bind
    Tuples,
    /// Every set in it is a `SetEnumValue` (never an `IntervalValue` or lazy set) and every
    /// function in it has a listed domain, so EXCEPT compares keys by value
    Listed,
    /// As for listed domains, but every function is a record and requires string keys
    Records,
    /// Every set in it is a `SetEnumValue` (never an `IntervalValue` or lazy set), regardless of
    /// tuples or functions inside
    EnumSets,
    /// Every function in it converts to the empty record under `toRcd()` when empty (never an
    /// interval-domain function `[i \in a..b |-> ...]`)
    NonInterval,
}

/// What the assignments of the search say of each variable, or of a single witness value
#[derive(Clone, Copy, Debug)]
pub(crate) struct VarForms<T = Holders> {
    unique: T,
    few_repeats: T,
    empty_reduced: T,
    computed: T,
    keyed: T,
    built: T,
    graph: T,
    whole_key: T,
    tuples: T,
    listed: T,
    records: T,
    enum_sets: T,
    non_interval: T,
}

impl<T> VarForms<T> {
    fn from_fn(f: impl Fn(Asked) -> T) -> Self {
        Self {
            unique: f(Asked::Unique),
            few_repeats: f(Asked::FewRepeats),
            empty_reduced: f(Asked::EmptyReduced),
            computed: f(Asked::Computed),
            keyed: f(Asked::Keyed),
            built: f(Asked::Built),
            graph: f(Asked::Graph),
            whole_key: f(Asked::WholeKey),
            tuples: f(Asked::Tuples),
            listed: f(Asked::Listed),
            records: f(Asked::Records),
            enum_sets: f(Asked::EnumSets),
            non_interval: f(Asked::NonInterval),
        }
    }

    fn of(&self, asked: Asked) -> &T {
        match asked {
            Asked::Unique => &self.unique,
            Asked::FewRepeats => &self.few_repeats,
            Asked::EmptyReduced => &self.empty_reduced,
            Asked::Computed => &self.computed,
            Asked::Keyed => &self.keyed,
            Asked::Built => &self.built,
            Asked::Graph => &self.graph,
            Asked::WholeKey => &self.whole_key,
            Asked::Tuples => &self.tuples,
            Asked::Listed => &self.listed,
            Asked::Records => &self.records,
            Asked::EnumSets => &self.enum_sets,
            Asked::NonInterval => &self.non_interval,
        }
    }
}

/// Facts about one assigned value, including every set nested inside it
pub(crate) type ValueForm = VarForms<bool>;

/// The primed slots on the current ENABLED path, independent of Init and Next
pub(crate) trait WitnessForms {
    fn assigned_form(&self, v: VarId) -> Option<ValueForm>;
}

/// Which assignments a form query reads. Inside a prime, even a plain variable
/// denotes a witness slot and cannot be replaced by its frozen Init expression
#[derive(Clone, Copy)]
pub(crate) struct FormScope<'v> {
    stored: &'v VarForms,
    recursion: &'v RecursionPlans,
    target: FunctionTarget,
    slots: Slots<'v>,
    /// Unprimed variables are read from a state TLC fingerprinted whole, which converts
    /// every function and normalizes every enumeration it stores
    fingerprinted: bool,
}

#[derive(Clone, Copy)]
enum Slots<'v> {
    Stored,
    Witness(&'v dyn WitnessForms),
    Primed(&'v dyn WitnessForms),
}

impl<'v> FormScope<'v> {
    pub(crate) fn new(
        stored: &'v VarForms,
        recursion: &'v RecursionPlans,
        target: FunctionTarget,
    ) -> Self {
        Self {
            stored,
            recursion,
            target,
            slots: Slots::Stored,
            fingerprinted: false,
        }
    }

    pub(crate) fn fingerprinted(self, fingerprinted: bool) -> Self {
        Self {
            fingerprinted,
            ..self
        }
    }

    pub(crate) fn witness(self, witness: &'v dyn WitnessForms) -> Self {
        Self {
            slots: Slots::Witness(witness),
            ..self
        }
    }

    pub(crate) fn primed(self, witness: &'v dyn WitnessForms) -> Self {
        Self {
            slots: Slots::Primed(witness),
            ..self
        }
    }

    fn holds(self, v: VarId, primed: bool, asked: Asked) -> bool {
        if self.fingerprinted
            && !primed
            && !matches!(self.slots, Slots::Primed(_))
            && matches!(
                asked,
                Asked::Built | Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
            )
        {
            return true;
        }
        match self.slots {
            Slots::Witness(_) if !primed => self.stored.holds(v, asked),
            Slots::Stored => self.stored.holds(v, asked),
            Slots::Witness(witness) | Slots::Primed(witness) => {
                witness.assigned_form(v).is_some_and(|form| *form.of(asked))
            }
        }
    }

    pub(crate) fn takes_whole_key<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::WholeKey).settled(e, frames, DEPTH)
    }

    pub(crate) fn updates_whole_key<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        update: ExceptUpdate<'a>,
        frames: &F,
    ) -> bool {
        self.takes_whole_key(input, update.base, frames)
    }

    pub(crate) fn unique_entries<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::Unique).settled(e, frames, DEPTH)
    }

    /// Whether the set `e` holds at most [`MAX_REPEATS`] entries that repeat a member
    pub(crate) fn few_repeats<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::FewRepeats).settled(e, frames, DEPTH)
    }

    /// Whether TLC lists `e` and every set in it as an enumeration
    pub(crate) fn enumerated<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::EnumSets).settled(e, frames, DEPTH)
    }

    pub(crate) fn empty_reduces<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        e: &'a Expr,
        frames: &F,
    ) -> bool {
        Forms::new(input, self, None, Asked::EmptyReduced).settled(e, frames, DEPTH)
    }

    /// A set map appends every entry to a growing vector. A successful evaluation
    /// therefore bounds all its copies, even after destructuring a mapped tuple.
    pub(crate) fn mapped_set<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        slot: LocalSlot,
        frames: &F,
    ) -> bool {
        let Origin::MemberOf(source, outer) = frames.origin(slot) else {
            return false;
        };
        let forms = Forms::new(input, self, None, Asked::EnumSets);
        let resolve = |mut e: &'a Expr, mut at: F| {
            for _ in 0..DEPTH {
                let Some(next) = forms.follow(e, &at) else {
                    return Some((e, at));
                };
                (e, at) = next;
            }
            None
        };
        let Some((source, outer)) = resolve(source, outer) else {
            return false;
        };
        let ExprKind::SetMap(body, binds) = &source.kind else {
            return false;
        };
        let Some((body, _)) = resolve(body, bound(&outer, binds)) else {
            return false;
        };
        match &body.kind {
            ExprKind::Tuple(xs) => xs
                .get(slot.idx as usize)
                .is_some_and(|x| matches!(x.kind, ExprKind::SetMap(..))),
            ExprKind::SetMap(..) => true,
            _ => false,
        }
    }

    /// The form every value of this assignment has, even through a member or subset binding
    pub(crate) fn assignment<'a, F: ShapeFrames<'a>>(
        self,
        input: &'a CompilerInput<'a>,
        frozen: Option<&FrozenVars<'a>>,
        given: Given,
        e: &'a Expr,
        frames: &F,
    ) -> ValueForm {
        ValueForm::from_fn(|asked| Forms::new(input, self, frozen, asked).given(given, e, frames))
    }
}

impl VarForms {
    fn holds(&self, v: VarId, asked: Asked) -> bool {
        self.of(asked).vars.get(v.index()).copied().unwrap_or(false)
    }

    /// Whether every assignment to `v` stores only built functions
    pub(crate) fn built_functions(&self, v: VarId) -> bool {
        self.holds(v, Asked::Built)
    }

    /// UNCHANGED copies the current variable, including its nested set forms
    pub(crate) fn current(&self, v: VarId) -> ValueForm {
        ValueForm::from_fn(|asked| self.holds(v, asked))
    }
}

/// The variables and parameters every value of which has what is asked
#[derive(Clone, Debug)]
pub(crate) struct Holders {
    vars: Vec<bool>,
    /// Parameters some call gives a value the syntax does not tell this of
    lost: HashSet<(ExprId, u32)>,
    /// Definitions some evaluation of whose body gives a value the syntax does not tell this of
    results: HashSet<ExprId>,
}

/// The variables no step changes: each keeps the value the initial states give it
#[derive(Debug)]
pub(crate) struct FrozenVars<'a> {
    holds: Vec<bool>,
    /// Single unconditional variable-free `Init` RHS expression for a frozen variable, when
    /// `Init` assigns `v = rhs` at top-level conjunction with no other assignment to `v`
    init_rhs: Vec<Option<&'a Expr>>,
}

impl<'a> FrozenVars<'a> {
    pub fn holds(&self, v: VarId) -> bool {
        self.holds.get(v.index()).copied().unwrap_or(false)
    }

    pub fn init_expr(&self, v: VarId) -> Option<&'a Expr> {
        self.init_rhs.get(v.index()).copied().flatten()
    }
}

/// The class of the set `e` evaluates to in `frames`
pub(crate) fn set_form<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> SetClass {
    Forms::new(input, vars, frozen, Asked::Computed).class(e, frames, DEPTH)
}

/// Whether TLC computed the set `e` evaluates to and every set inside it at once, so that it
/// lists each in canonical order
pub(crate) fn computed<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> bool {
    let forms = || Forms::new(input, vars, frozen, Asked::Computed);
    forms().class(e, frames, DEPTH).reduces() == Some(true) && forms().settled(e, frames, DEPTH)
}

/// Whether TLC holds every member of the set `e` evaluates to as a tuple, if it is a sequence
pub(crate) fn lists_tuples<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    e: &'a Expr,
    frames: &F,
) -> bool {
    Forms::new(input, vars, None, Asked::Tuples).settled(e, frames, DEPTH)
}

/// How TLC represents the function `e` evaluates to in `frames`
pub(crate) fn func_kind<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> FuncKind {
    Forms::new(input, vars, frozen, Asked::Computed).func_kind(e, frames, DEPTH)
}

/// How TLC represents every function member of the set `e` in `frames`
pub(crate) fn member_func_kind<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> FuncKind {
    Forms::new(input, vars, frozen, Asked::Computed).member_func_kind(e, frames, DEPTH)
}

/// How TLC represents the function reached at `depth` before this update
pub(crate) fn func_kind_at<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    update: ExceptUpdate<'a>,
    frames: &F,
    depth: usize,
) -> FuncKind {
    Forms::new(input, vars, frozen, Asked::Computed).kind_after(
        update.base,
        update.earlier,
        frames,
        Inside {
            depth,
            path: &update.path[..depth],
        },
        DEPTH,
    )
}

/// Whether TLC builds the function `e` over an interval, whose keys it walks in ascending
/// order. One built with `@@` can equal it and keep its keys in another order
pub(crate) fn over_interval<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> bool {
    matches!(
        func_kind(input, vars, frozen, e, frames),
        FuncKind::Tuple | FuncKind::Interval
    )
}

/// Unwraps transparent wrappers (`Label`, `Fresh`, `Let`, pure `Local` aliases, pure 0-arg
/// non-memoized calls) before inspecting a set for streaming enumeration
pub(crate) fn unwrap_set<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    effects: &EffectFacts,
    e: &'a Expr,
    frames: &F,
) -> Option<(&'a Expr, F)> {
    let mut cur = e;
    let mut env = frames.clone();
    for _ in 0..DEPTH {
        match &cur.kind {
            ExprKind::Label(x) => cur = x,
            ExprKind::Fresh(f) if !matches!(vars.slots, Slots::Primed(..)) => cur = &f.sub,
            ExprKind::Let(g, body) => {
                env = env.let_group(g);
                cur = body;
            }
            ExprKind::Local(slot) => {
                let Some((x, at)) = env.alias(*slot) else {
                    return Some((cur, env));
                };
                if effects.at(x.id()).any() {
                    return Some((cur, env));
                }
                cur = x;
                env = at;
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &input.program.ops[*op];
                let kept = matches!(input.startup.memos.get(op.index()), Some(Some(Ok(_))));
                if !kept
                    && def.params.is_empty()
                    && !def.rec_fn
                    && !def.recursive
                    && def.rec_dom_owner.is_none()
                    && !effects.op(*op).any()
                {
                    cur = &def.body;
                    env = F::global();
                } else {
                    return Some((cur, env));
                }
            }
            _ => return Some((cur, env)),
        }
    }
    None
}

/// Whether enumerating `e` yields each member once without repeats
pub(crate) fn enumerates_distinct<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    effects: &EffectFacts,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> bool {
    Forms::new(input, vars, frozen, Asked::Computed).enumerates_distinct(e, effects, frames, DEPTH)
}

/// Structured set representation of `e` in `frames`, resolved by the single owner
pub(crate) fn inspect_set<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    effects: &EffectFacts,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> SetForm<'a, F> {
    Forms::new(input, vars, frozen, Asked::Computed).inspect(e, effects, frames, true, DEPTH)
}

struct Forms<'a, 'v> {
    input: &'a CompilerInput<'a>,
    vars: FormScope<'v>,
    frozen: Option<&'v FrozenVars<'a>>,
    asked: Asked,
    steps: Cell<u32>,
}

impl<'a, 'v> Forms<'a, 'v> {
    fn new(
        input: &'a CompilerInput<'a>,
        vars: FormScope<'v>,
        frozen: Option<&'v FrozenVars<'a>>,
        asked: Asked,
    ) -> Self {
        Forms {
            input,
            vars,
            frozen: if matches!(vars.slots, Slots::Primed(..)) {
                None
            } else {
                frozen
            },
            asked,
            steps: Cell::new(STEPS),
        }
    }

    /// One node nearer to `depth`, or none once the question has visited enough
    fn next(&self, depth: u32) -> Option<u32> {
        self.steps.set(self.steps.get().checked_sub(1)?);
        depth.checked_sub(1)
    }

    /// The body `e` stands for with its frames, where it is a definition, an argument, a
    /// name for one, or a frozen variable with a single pure Init expression
    fn follow<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F) -> Option<(&'a Expr, F)> {
        match &e.kind {
            ExprKind::Label(x) => Some((x, frames.clone())),
            ExprKind::Fresh(f) if !matches!(self.vars.slots, Slots::Primed(..)) => {
                Some((&f.sub, frames.clone()))
            }
            ExprKind::Let(g, body) => Some((body, frames.let_group(g))),
            ExprKind::Local(slot) => frames.alias(*slot),
            ExprKind::Var(v) => self
                .frozen
                .and_then(|f| f.init_expr(*v))
                .map(|rhs| (rhs, F::global())),
            ExprKind::Call(op, args) => {
                let def = &self.input.program.ops[*op];
                (!def.recursive
                    && !def.rec_fn
                    && def.rec_dom_owner.is_none()
                    && def.params.len() == args.len()
                    && def
                        .params
                        .iter()
                        .zip(args)
                        .all(|(&arity, arg)| arity == 0 || matches!(arg.kind, ExprKind::Lambda(_))))
                .then(|| {
                    let inner = match args.is_empty() {
                        true => F::global(),
                        false => F::global().arguments(args, frames),
                    };
                    (&def.body, inner)
                })
            }
            _ => None,
        }
    }

    /// Whether `e` syntactically evaluates to TLC's `SetEnumValue.EmptySet` (`{}`)
    fn is_empty_enum<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.is_empty_enum(body, &inner, next);
        }
        matches!(&e.kind, ExprKind::SetEnum(xs) if xs.is_empty())
    }

    /// Whether every set and function inside `e` satisfies `asked`
    fn settled_as<F: ShapeFrames<'a>>(
        &self,
        asked: Asked,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        self.query_as(asked, |forms| forms.settled(e, frames, depth))
    }

    fn query_as(&self, asked: Asked, query: impl FnOnce(&Self) -> bool) -> bool {
        let forms = Forms {
            asked,
            steps: Cell::new(self.steps.get()),
            ..*self
        };
        let res = query(&forms);
        self.steps.set(forms.steps.get());
        res
    }

    fn class<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> SetClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.class(e, &frames, next);
        }
        let of = |x: &'a Expr| self.class(x, frames, next);
        let lazy = SetClass::Lazy;
        match &e.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap(..) => SetClass::Enumerated,
            ExprKind::FuncSet(..) | ExprKind::RecordSet(_) | ExprKind::Product(_) => {
                lazy(LazyForm::Product)
            }
            ExprKind::SetFilter(b, _) => match of(&b.set).reduces() {
                Some(true) => SetClass::Enumerated,
                Some(false) => lazy(LazyForm::Filter),
                None => SetClass::Unknown,
            },
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => of(a),
                ExprKind::Lit(Literal::Bool(false)) => of(b),
                _ => of(a).join(of(b)),
            },
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| x)
                .chain(other.as_deref())
                .map(of)
                .reduce(SetClass::join)
                .unwrap_or(SetClass::Unknown),
            ExprKind::Builtin(b, args) => self.builtin_class(e, (*b, args), frames, next),
            _ => self.held(e, frames, next),
        }
    }

    /// The class of what `b` gives on `args`, the built-in expression `e`. Every built-in states
    /// its own, so a new one cannot take a set's form from its argument unnoticed
    fn builtin_class<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        (b, args): (BuiltinId, &'a [Expr]),
        frames: &F,
        next: u32,
    ) -> SetClass {
        use BuiltinId as B;
        let of = |x: &'a Expr| self.class(x, frames, next);
        let lazy = SetClass::Lazy;
        let held = || self.held(e, frames, next);
        match b {
            B::Range => SetClass::Interval,
            B::Boolean => SetClass::Enumerated,
            B::Permutations => match args {
                [x] if self.is_empty_enum(x, frames, next) => SetClass::Enumerated,
                _ => held(),
            },
            B::Subset => lazy(LazyForm::Subset),
            B::Nat | B::IntSet | B::Real | B::Strings | B::Seq => lazy(LazyForm::Infinite),
            B::Union => match args {
                [a, b] => self.union_class(a, b, frames, next),
                _ => held(),
            },
            // the first operand TLC computes at once takes the other and builds a SetEnumValue
            B::Intersect => match args {
                [a, b] => match (of(a).reduces(), of(b).reduces()) {
                    (Some(true), _) | (_, Some(true)) => SetClass::Enumerated,
                    (Some(false), Some(false)) => lazy(LazyForm::Intersect),
                    (None, _) | (_, None) => SetClass::Unknown,
                },
                _ => held(),
            },
            B::SetMinus => match args {
                [a, _] => match of(a).reduces() {
                    Some(true) => SetClass::Enumerated,
                    Some(false) => lazy(LazyForm::Difference),
                    None => SetClass::Unknown,
                },
                _ => held(),
            },
            // UNION is computed at once only over an enumeration of enumerations
            B::BigUnion => match args {
                [x] if self.enumerates_sets(x, frames, next) => SetClass::Enumerated,
                _ => held(),
            },
            B::Domain => match args {
                [f] => self.domain_class(f, frames, next),
                _ => held(),
            },
            // `toSetEnum` converts every set but one with no enumeration
            B::TlcEval => match args {
                [x] => match of(x) {
                    SetClass::Lazy(LazyForm::Infinite) => lazy(LazyForm::Infinite),
                    SetClass::Unknown => SetClass::Unknown,
                    SetClass::Enumerated
                    | SetClass::Interval
                    | SetClass::Reduced
                    | SetClass::Lazy(_) => SetClass::Enumerated,
                },
                _ => held(),
            },
            B::BagMethod(check) => match (check, args) {
                // BagToSet converts the bag, which keeps an interval and lists any other domain
                (BagCheck::Function, [_, body]) => match of(body) {
                    SetClass::Lazy(_) => SetClass::Enumerated,
                    class => class,
                },
                // a bag or a Boolean
                _ => held(),
            },
            // the set is a part of an argument, what a callback gives, or computed in Java
            B::Concat
            | B::Append
            | B::Head
            | B::Tail
            | B::SubSeq
            | B::SelectSeq
            | B::Print
            | B::TlcGet
            | B::ColonGt
            | B::AtAt
            | B::SortSeq
            | B::RandomElement
            | B::Any
            | B::FoldSet
            | B::FoldFunction
            | B::FoldSeq
            | B::FoldFunctionOnSet
            | B::FoldLeft
            | B::FoldRight
            | B::FoldLeftDomain
            | B::FoldRightDomain
            | B::RemoveFirstMatch
            | B::FoldBag
            | B::Java(_) => held(),
            // no set
            B::Plus
            | B::Minus
            | B::Times
            | B::Div
            | B::Mod
            | B::Pow
            | B::Lt
            | B::Gt
            | B::Le
            | B::Ge
            | B::Neg
            | B::Subseteq
            | B::Len
            | B::IsFiniteSet
            | B::Cardinality
            | B::PrintT
            | B::Assert
            | B::JavaTime
            | B::TlcSet
            | B::ToString
            | B::Quantify
            | B::SelectInSeq
            | B::SelectInSubSeq
            | B::SelectLastInSeq
            | B::SelectLastInSubSeq
            | B::DotDiGraph => held(),
        }
    }

    fn union_class<F: ShapeFrames<'a>>(
        &self,
        a: &'a Expr,
        b: &'a Expr,
        frames: &F,
        next: u32,
    ) -> SetClass {
        let of = |x: &'a Expr| self.class(x, frames, next);
        // TLC's `SetEnumValue.EmptySet.cup(b)` returns `b` unchanged
        if self.is_empty_enum(a, frames, next) {
            return of(b);
        }
        let (ca, cb) = (of(a), of(b));
        if self.is_empty_enum(b, frames, next) {
            return match ca.reduces() {
                Some(true) => SetClass::Enumerated,
                Some(false) => SetClass::Lazy(LazyForm::Union),
                None => SetClass::Unknown,
            };
        }
        match (ca, cb) {
            (SetClass::Enumerated, SetClass::Enumerated) => SetClass::Enumerated,
            (x, y) if x.reduces() == Some(true) && y.reduces() == Some(true) => SetClass::Reduced,
            (x, y) if x.reduces() == Some(false) || y.reduces() == Some(false) => {
                SetClass::Lazy(LazyForm::Union)
            }
            _ => SetClass::Unknown,
        }
    }

    // A prior application may have supplied KeepLazy to a shared name.
    // An action LET and an alias with an eager first use have no such ambiguity.
    fn shared_local<F: ShapeFrames<'a>>(e: &Expr, frames: &F) -> bool {
        matches!(e.kind, ExprKind::Local(slot) if !frames.evaluates_per_use(slot))
    }

    fn through_alias<F: ShapeFrames<'a>, T>(
        &self,
        e: &Expr,
        body: &Expr,
        frames: &F,
        query: impl FnOnce(&Self) -> T,
    ) -> T {
        let target = match &e.kind {
            _ if Self::shared_local(e, frames) => self.shared_target(body),
            ExprKind::Call(op, args) if args.is_empty() && kept(self.input, *op) => {
                FunctionTarget::Reduce
            }
            _ => return query(self),
        };
        self.under_target(target, query)
    }

    fn shared_target(&self, body: &Expr) -> FunctionTarget {
        match self.vars.recursion.keeps_lazy(body.id()) {
            true => FunctionTarget::KeepLazy,
            false => FunctionTarget::Reduce,
        }
    }

    /// Whether every value `levels` applications of `e` can give is built, however deep
    fn entries<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        levels: u32,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let inner = bound(frames, binds);
                binds.iter().all(|b| self.settled(&b.set, frames, next))
                    && match levels {
                        1 => self.settled(body, &inner, next),
                        _ => self.entries(body, &inner, levels - 1, next),
                    }
            }
            ExprKind::If(_, a, b) => {
                self.entries(a, frames, levels, next) && self.entries(b, frames, levels, next)
            }
            ExprKind::Case(arms, other) => {
                arms.iter()
                    .all(|(_, x)| self.entries(x, frames, levels, next))
                    && other
                        .as_deref()
                        .is_none_or(|x| self.entries(x, frames, levels, next))
            }
            ExprKind::App(f, args) => {
                args.iter().all(|x| self.settled(x, frames, next))
                    && self.entries(f, frames, levels + 1, next)
            }
            ExprKind::Call(op, _) if self.input.program.ops[*op].rec_fn => !self
                .holders()
                .results
                .contains(&self.input.program.ops[*op].body.id()),
            _ => match self.follow(e, frames) {
                Some((body, _)) if self.vars.recursion.recursive_function(body.id()) => {
                    !self.holders().results.contains(&body.id())
                }
                Some((body, inner)) if matches!(e.kind, ExprKind::Local(_)) => self
                    .under_target(FunctionTarget::KeepLazy, |s| {
                        s.entries(body, &inner, levels, next)
                    }),
                Some((body, inner)) => self.entries(body, &inner, levels, next),
                None => self.under_target(FunctionTarget::KeepLazy, |s| s.settled(e, frames, next)),
            },
        }
    }

    fn under_target<T>(&self, target: FunctionTarget, query: impl FnOnce(&Self) -> T) -> T {
        if self.vars.target == target {
            return query(self);
        }
        let inner = Forms {
            vars: FormScope {
                target,
                ..self.vars
            },
            steps: Cell::new(self.steps.get()),
            ..*self
        };
        let result = query(&inner);
        self.steps.set(inner.steps.get());
        result
    }

    fn func_cons_builds<F: ShapeFrames<'a>>(
        &self,
        e: &Expr,
        binds: &'a [Bind],
        frames: &F,
        depth: u32,
    ) -> bool {
        Constructor::of(
            self.vars.recursion.recursive_function(e.id()),
            binds
                .iter()
                .map(|b| self.class(&b.set, frames, depth).reduces() == Some(true)),
        )
        .builds(self.vars.target)
    }

    /// The class of `DOMAIN f` in `frames`
    fn domain_class<F: ShapeFrames<'a>>(&self, f: &'a Expr, frames: &F, depth: u32) -> SetClass {
        let Some(next) = self.next(depth) else {
            return SetClass::Unknown;
        };
        if let Some((body, inner)) = self.follow(f, frames) {
            return self.through_alias(f, body, frames, |s| s.domain_class(body, &inner, next));
        }
        if let ExprKind::FuncCons(binds, _) = &f.kind {
            return match binds.as_slice() {
                [b] => self.class(&b.set, frames, next),
                _ if self.func_cons_builds(f, binds, frames, next) => SetClass::Enumerated,
                _ => SetClass::Lazy(LazyForm::Product),
            };
        }
        match self.func_kind(f, frames, next) {
            FuncKind::Tuple | FuncKind::Interval | FuncKind::LazyInterval => SetClass::Interval,
            FuncKind::Built | FuncKind::BuiltNonInterval => SetClass::Reduced,
            FuncKind::Record | FuncKind::Listed | FuncKind::LazyListed => SetClass::Enumerated,
            FuncKind::Lazy | FuncKind::NonInterval | FuncKind::NotFunction | FuncKind::Unknown => {
                if self.settled_as(Asked::Listed, f, frames, next) {
                    SetClass::Enumerated
                } else if self.settled_as(Asked::Keyed, f, frames, next) {
                    SetClass::Reduced
                } else {
                    SetClass::Unknown
                }
            }
        }
    }

    /// Fallback function kind inferred from `VarForms` when syntax does not identify one constructor
    fn fallback_func_kind<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> FuncKind {
        if self.settled_as(Asked::Listed, e, frames, depth) {
            FuncKind::Listed
        } else if self.settled_as(Asked::Records, e, frames, depth) {
            FuncKind::Record
        } else if self.settled_as(Asked::Graph, e, frames, depth) {
            if self.settled_as(Asked::NonInterval, e, frames, depth) {
                FuncKind::BuiltNonInterval
            } else {
                FuncKind::Built
            }
        } else if self.settled_as(Asked::NonInterval, e, frames, depth) {
            FuncKind::NonInterval
        } else {
            FuncKind::Unknown
        }
    }

    /// How TLC represents the function `e` evaluates to in `frames`
    fn func_kind<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> FuncKind {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return FuncKind::Unknown;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.through_alias(e, body, frames, |s| s.func_kind(body, &inner, next));
        }
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::SetEnum(_)
            | ExprKind::SetMap(..)
            | ExprKind::SetFilter(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..) => FuncKind::NotFunction,
            ExprKind::Const(c) => match self.input.startup.cfg.get(c.index()) {
                Some(Ok(v))
                    if matches!(
                        v.node(),
                        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_)
                    ) =>
                {
                    FuncKind::NotFunction
                }
                _ => FuncKind::Unknown,
            },
            ExprKind::Tuple(_) => FuncKind::Tuple,
            ExprKind::Record(_) => FuncKind::Record,
            ExprKind::FuncCons(binds, _) => {
                let built = self.func_cons_builds(e, binds, frames, next);
                match binds.as_slice() {
                    [b] => match (built, self.class(&b.set, frames, next)) {
                        (true, SetClass::Enumerated) => FuncKind::Listed,
                        (true, SetClass::Interval) => FuncKind::Interval,
                        (true, SetClass::Reduced) => FuncKind::Built,
                        (false, SetClass::Interval) => FuncKind::LazyInterval,
                        (false, SetClass::Enumerated) if !b.tuple => FuncKind::LazyListed,
                        (false, SetClass::Enumerated | SetClass::Lazy(_)) => FuncKind::Lazy,
                        (true, SetClass::Lazy(_))
                        | (false, SetClass::Reduced)
                        | (_, SetClass::Unknown) => FuncKind::Unknown,
                    },
                    _ if built => FuncKind::Listed,
                    _ => FuncKind::Lazy,
                }
            }
            ExprKind::Except(f, _) => self.func_kind(f, frames, next),
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => self.func_kind(a, frames, next),
                ExprKind::Lit(Literal::Bool(false)) => self.func_kind(b, frames, next),
                _ => self
                    .func_kind(a, frames, next)
                    .join(self.func_kind(b, frames, next)),
            },
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| self.func_kind(x, frames, next))
                .chain(other.as_deref().map(|x| self.func_kind(x, frames, next)))
                .reduce(FuncKind::join)
                .unwrap_or(FuncKind::Unknown),
            ExprKind::Choose(b, _) => self.member_func_kind(&b.set, frames, next),
            ExprKind::Builtin(B::AtAt | B::ColonGt, _) => FuncKind::Listed,
            ExprKind::Builtin(B::Tail | B::Append | B::Concat | B::SubSeq | B::SelectSeq, _) => {
                FuncKind::Tuple
            }
            ExprKind::Builtin(B::TlcEval, args) if args.len() == 1 => {
                self.func_kind(&args[0], frames, next)
            }
            // the Java methods list the domain of the bag they build, even one of an interval
            ExprKind::Builtin(B::BagMethod(check), _) => match check {
                BagCheck::Set | BagCheck::Image | BagCheck::Difference => FuncKind::Listed,
                // BagUnion returns a sole bag unchanged
                BagCheck::Union => FuncKind::Unknown,
                BagCheck::Function | BagCheck::Subset => FuncKind::NotFunction,
            },
            ExprKind::Builtin(
                B::Plus
                | B::Minus
                | B::Times
                | B::Div
                | B::Mod
                | B::Pow
                | B::Neg
                | B::Lt
                | B::Gt
                | B::Le
                | B::Ge
                | B::Range
                | B::Boolean
                | B::Union
                | B::Intersect
                | B::SetMinus
                | B::Subseteq
                | B::Subset
                | B::BigUnion
                | B::Domain
                | B::Cardinality
                | B::IsFiniteSet
                | B::Len
                | B::Nat
                | B::IntSet
                | B::Real
                | B::Strings
                | B::Seq
                | B::PrintT
                | B::Assert,
                _,
            ) => FuncKind::NotFunction,
            ExprKind::Local(slot) if let Some(kind) = frames.func_kind(*slot) => kind,
            ExprKind::Local(slot) => match frames.origin(*slot) {
                Origin::MemberOf(set, at) => self.member_func_kind(set, &at, next),
                Origin::PartOf(u, at) => {
                    let inside = Inside {
                        depth: u.path.len(),
                        path: u.path,
                    };
                    self.kind_after(u.base, u.earlier, &at, inside, next)
                }
                Origin::Settled
                | Origin::Functionless
                | Origin::Constant(_)
                | Origin::Unknown
                | Origin::Parameter(..) => self.fallback_func_kind(e, frames, next),
            },
            _ => self.fallback_func_kind(e, frames, next),
        }
    }

    /// How TLC represents the function reached `path_depth` applications inside `e`
    fn func_kind_at<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        path_depth: usize,
        depth: u32,
    ) -> FuncKind {
        if path_depth == 0 {
            return self.func_kind(e, frames, depth);
        }
        let Some(next) = self.next(depth) else {
            return FuncKind::Unknown;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.through_alias(e, body, frames, |s| {
                s.func_kind_at(body, &inner, path_depth, next)
            });
        }
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let inner = binds.iter().fold(frames.clone(), |f, _| f.values());
                self.func_kind_at(body, &inner, path_depth - 1, next)
            }
            ExprKind::Record(fs) => fs
                .iter()
                .map(|(_, x)| self.func_kind_at(x, frames, path_depth - 1, next))
                .reduce(FuncKind::join)
                .unwrap_or(FuncKind::Unknown),
            ExprKind::Tuple(xs) => xs
                .iter()
                .map(|x| self.func_kind_at(x, frames, path_depth - 1, next))
                .reduce(FuncKind::join)
                .unwrap_or(FuncKind::Unknown),
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => {
                    self.func_kind_at(a, frames, path_depth, next)
                }
                ExprKind::Lit(Literal::Bool(false)) => {
                    self.func_kind_at(b, frames, path_depth, next)
                }
                _ => self
                    .func_kind_at(a, frames, path_depth, next)
                    .join(self.func_kind_at(b, frames, path_depth, next)),
            },
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| self.func_kind_at(x, frames, path_depth, next))
                .chain(
                    other
                        .as_deref()
                        .map(|x| self.func_kind_at(x, frames, path_depth, next)),
                )
                .reduce(FuncKind::join)
                .unwrap_or(FuncKind::Unknown),
            ExprKind::Except(f, ups) => {
                let inside = Inside {
                    depth: path_depth,
                    path: &[],
                };
                self.kind_after(f, ups, frames, inside, next)
            }
            _ => self.fallback_func_kind(e, frames, next),
        }
    }

    /// An update can replace the selected function or an ancestor. Keep the original
    /// possibility too, since the keys can differ or lie outside the domain. One at another
    /// field replaces neither
    fn kind_after<F: ShapeFrames<'a>>(
        &self,
        base: &'a Expr,
        updates: &'a [(Vec<PathEl>, Expr)],
        frames: &F,
        inside: Inside<'a>,
        depth: u32,
    ) -> FuncKind {
        let mut kind = self.func_kind_at(base, frames, inside.depth, depth);
        if inside.depth == 0 {
            return kind;
        }
        for u in ExceptUpdate::walk(base, updates) {
            if kind == FuncKind::Unknown {
                break;
            }
            if u.misses(inside.path) {
                continue;
            }
            if let Some(rest) = inside.depth.checked_sub(u.path.len()) {
                kind = kind.join(self.func_kind_at(u.value, &frames.updated(u), rest, depth));
            }
        }
        kind
    }

    /// TLC's Tool calls cap on the first reducible operand. Otherwise SetCapValue
    /// enumerates the first Enumerable. Losing a proof of reducibility must expand
    /// the possible sources to both operands, never imply that an operand is lazy
    fn intersection_sources<F: ShapeFrames<'a>>(
        &self,
        left: &'a Expr,
        right: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> impl Iterator<Item = &'a Expr> {
        let a = self.class(left, frames, depth);
        let (first, other) = match (a.reduces(), self.class(right, frames, depth).reduces()) {
            (Some(true), _) => (left, None),
            (Some(false), Some(true)) => (right, None),
            (Some(false), Some(false)) if a != SetClass::Lazy(LazyForm::Infinite) => (left, None),
            _ => (left, Some(right)),
        };
        std::iter::once(first).chain(other)
    }

    /// How TLC represents every function member of the set `set` in `frames`
    fn member_func_kind<F: ShapeFrames<'a>>(
        &self,
        set: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> FuncKind {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return FuncKind::Unknown;
        };
        if let Some((body, inner)) = self.follow(set, frames) {
            return self.through_alias(set, body, frames, |s| {
                s.member_func_kind(body, &inner, next)
            });
        }
        match &set.kind {
            ExprKind::SetEnum(xs) => xs
                .iter()
                .map(|x| self.func_kind(x, frames, next))
                .reduce(FuncKind::join)
                .unwrap_or(FuncKind::NotFunction),
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                self.func_kind(body, &inner, next)
            }
            ExprKind::FuncSet(d, _) => match self.class(d, frames, next) {
                SetClass::Enumerated => FuncKind::Listed,
                SetClass::Interval => FuncKind::Interval,
                SetClass::Reduced | SetClass::Lazy(_) | SetClass::Unknown => FuncKind::Built,
            },
            ExprKind::RecordSet(_) => FuncKind::Record,
            ExprKind::Product(_) => FuncKind::Tuple,
            ExprKind::SetFilter(b, _) => self.member_func_kind(&b.set, frames, next),
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => self.member_func_kind(a, frames, next),
                ExprKind::Lit(Literal::Bool(false)) => self.member_func_kind(b, frames, next),
                _ => self
                    .member_func_kind(a, frames, next)
                    .join(self.member_func_kind(b, frames, next)),
            },
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (B::Permutations, [x]) if self.is_empty_enum(x, frames, next) => FuncKind::Listed,
                (B::Seq, _) => FuncKind::Tuple,
                (B::Intersect, [a, b]) => self
                    .intersection_sources(a, b, frames, next)
                    .map(|x| self.member_func_kind(x, frames, next))
                    // adding a possible source must never turn a non-function into
                    // evidence for a particular domain in an enclosing DOMAIN
                    .reduce(|a, b| match (a, b) {
                        (FuncKind::NotFunction, FuncKind::NotFunction) => FuncKind::NotFunction,
                        (FuncKind::NotFunction, _) | (_, FuncKind::NotFunction) => {
                            FuncKind::Unknown
                        }
                        _ => a.join(b),
                    })
                    .unwrap_or(FuncKind::Unknown),
                // `\` always keeps members from its left operand
                (B::SetMinus, [a, _]) => self.member_func_kind(a, frames, next),
                (B::Union, [a, b]) => self
                    .member_func_kind(a, frames, next)
                    .join(self.member_func_kind(b, frames, next)),
                (B::TlcEval, [x]) => self.member_func_kind(x, frames, next),
                _ => self.fallback_func_kind(set, frames, next),
            },
            _ => self.fallback_func_kind(set, frames, next),
        }
    }

    /// The class of a set taken out of another value
    fn held<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> SetClass {
        if self.settled_as(Asked::EnumSets, e, frames, depth) {
            SetClass::Enumerated
        } else if self.settled_as(Asked::Computed, e, frames, depth) {
            SetClass::Reduced
        } else {
            SetClass::Unknown
        }
    }

    fn enumerates_distinct<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        effects: &EffectFacts,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let Some((e, env)) = unwrap_set(self.input, self.vars, effects, e, frames) else {
            return false;
        };
        match self.class(e, &env, next) {
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reduced
            | SetClass::Lazy(LazyForm::Subset) => return true,
            // TLC walks each field set, factor or range as it enumerates, repeats included
            SetClass::Lazy(LazyForm::Product) => {
                let parts: Vec<&'a Expr> = if let ExprKind::RecordSet(fields) = &e.kind {
                    fields.iter().map(|(_, x)| x).collect()
                } else if let ExprKind::Product(xs) = &e.kind {
                    xs.iter().collect()
                } else if let ExprKind::FuncSet(a, b) = &e.kind {
                    vec![&**a, &**b]
                } else {
                    return false;
                };
                return parts
                    .into_iter()
                    .all(|part| self.enumerates_distinct(part, effects, &env, next));
            }
            SetClass::Lazy(LazyForm::Union | LazyForm::Infinite) => return false,
            SetClass::Lazy(LazyForm::Intersect | LazyForm::Difference | LazyForm::Filter)
            | SetClass::Unknown => {}
        }
        if let ExprKind::Builtin(op, args) = &e.kind
            && let [a, b] = args.as_slice()
        {
            return match op {
                BuiltinId::Intersect => self
                    .intersection_sources(a, b, &env, next)
                    .all(|x| self.enumerates_distinct(x, effects, &env, next)),
                BuiltinId::SetMinus => self.enumerates_distinct(a, effects, &env, next),
                _ => false,
            };
        }
        if let ExprKind::SetFilter(b, _) = &e.kind {
            return self.enumerates_distinct(&b.set, effects, &env, next);
        }
        false
    }

    /// Resolves `e` into its structured [`SetForm`] for membership and lazy set operations
    fn inspect<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        effects: &EffectFacts,
        frames: &F,
        fresh: bool,
        depth: u32,
    ) -> SetForm<'a, F> {
        use BuiltinId as B;
        let value = |expr: &'a Expr, at: F| {
            let class = self.class(expr, &at, depth);
            SetForm::Value {
                expr,
                frames: at,
                class,
            }
        };
        let Some(next) = self.next(depth) else {
            return value(e, frames.clone());
        };
        let sourced = |inner: SetForm<'a, F>| match fresh {
            true => SetForm::Sourced(Box::new(inner)),
            false => inner,
        };
        match &e.kind {
            ExprKind::Label(x) => self.inspect(x, effects, frames, fresh, next),
            ExprKind::Fresh(f) if !matches!(self.vars.slots, Slots::Primed(..)) => {
                self.inspect(&f.sub, effects, frames, fresh, next)
            }
            ExprKind::Let(g, body) => {
                let inner = frames.let_group(g);
                match self.inspect(body, effects, &inner, fresh, next) {
                    SetForm::Value { .. } => value(e, frames.clone()),
                    form => form,
                }
            }
            ExprKind::Local(slot) => match frames.alias(*slot) {
                Some((x, at)) if !effects.at(x.id()).any() => {
                    match self.inspect(x, effects, &at, fresh, next) {
                        SetForm::Value { .. } => value(e, frames.clone()),
                        form => form,
                    }
                }
                _ => value(e, frames.clone()),
            },
            ExprKind::Var(v) => match self.frozen.and_then(|f| f.init_expr(*v)) {
                Some(rhs) if !effects.at(rhs.id()).any() => {
                    // a frozen state variable was built in Init and carries no replay source
                    match self.inspect(rhs, effects, &F::global(), false, next) {
                        SetForm::Value { .. } => value(e, frames.clone()),
                        form => form,
                    }
                }
                _ => value(e, frames.clone()),
            },
            ExprKind::Call(op, args) => {
                let def = &self.input.program.ops[*op];
                let kept = args.is_empty()
                    && matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
                let pure_args = args.iter().all(|a| !effects.at(a.id()).any());
                if def.recursive
                    || def.rec_fn
                    || def.rec_dom_owner.is_some()
                    || def.params.len() != args.len()
                    || !def.params.iter().all(|&arity| arity == 0)
                    || !pure_args
                    || (kept && self.input.startup.had_effects)
                    || (!args.is_empty() && effects.op(*op).any())
                {
                    return value(e, frames.clone());
                }
                // a zero-arg constant definition is cached without a replay source; a
                // parameterized call evaluates freshly in the caller's context
                let child_fresh = if args.is_empty() { false } else { fresh };
                let inner = match args.is_empty() {
                    true => F::global(),
                    false => F::global().arguments(args, frames),
                };
                match self.inspect(&def.body, effects, &inner, child_fresh, next) {
                    SetForm::Value { .. } => value(e, frames.clone()),
                    form => form,
                }
            }
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => self.inspect(a, effects, frames, fresh, next),
                ExprKind::Lit(Literal::Bool(false)) => {
                    self.inspect(b, effects, frames, fresh, next)
                }
                _ => value(e, frames.clone()),
            },
            ExprKind::Builtin(B::Nat, args) if args.is_empty() => SetForm::Nat,
            ExprKind::Builtin(B::IntSet, args) if args.is_empty() => SetForm::Int,
            ExprKind::Builtin(B::Strings, args) if args.is_empty() => SetForm::Strings,
            ExprKind::Builtin(B::Range, args) if args.len() == 2 => {
                SetForm::Interval(&args[0], &args[1], frames.clone())
            }
            ExprKind::Builtin(B::Seq, args) if args.len() == 1 => {
                let inner = self.inspect(&args[0], effects, frames, false, next);
                SetForm::Sequences(Box::new(inner))
            }
            ExprKind::Builtin(B::Subset, args) if args.len() == 1 => {
                let inner = self.inspect(&args[0], effects, frames, false, next);
                sourced(SetForm::Subset(Box::new(inner)))
            }
            ExprKind::FuncSet(d, r) => {
                let dom = self.inspect(d, effects, frames, false, next);
                let rng = self.inspect(r, effects, frames, false, next);
                sourced(SetForm::FuncSet(Box::new(dom), Box::new(rng)))
            }
            ExprKind::RecordSet(fs) => {
                let fields = fs
                    .iter()
                    .map(|(n, x)| (*n, self.inspect(x, effects, frames, false, next)))
                    .collect();
                sourced(SetForm::RecordSet(fields))
            }
            ExprKind::Product(xs) => {
                let parts = xs
                    .iter()
                    .map(|x| self.inspect(x, effects, frames, false, next))
                    .collect();
                sourced(SetForm::Product(parts))
            }
            ExprKind::Builtin(B::Union, args) if args.len() == 2 => {
                // TLC's `SetEnumValue.EmptySet.cup(b)` returns `b` unchanged, while the `\cup`
                // expression itself still attaches a replay source when evaluated freshly
                if self.is_empty_enum(&args[0], frames, next) {
                    return sourced(self.inspect(&args[1], effects, frames, false, next));
                }
                let class = self.class(e, frames, next);
                if class.reduces() == Some(true) {
                    return SetForm::Value {
                        expr: e,
                        frames: frames.clone(),
                        class,
                    };
                }
                let left_red = self.class(&args[0], frames, next).reduces();
                let right_red = self.class(&args[1], frames, next).reduces();
                let order =
                    UnionOrder::of(left_red, right_red).filter(|_| class.reduces().is_some());
                let a = self.inspect(&args[0], effects, frames, false, next);
                let b = self.inspect(&args[1], effects, frames, false, next);
                sourced(SetForm::Union {
                    order,
                    parts: vec![a, b],
                })
            }
            ExprKind::Builtin(B::Intersect, args) if args.len() == 2 => {
                let class = self.class(e, frames, next);
                if class.reduces() == Some(true) {
                    return SetForm::Value {
                        expr: e,
                        frames: frames.clone(),
                        class,
                    };
                }
                if class.reduces() == Some(false) {
                    let a = self.inspect(&args[0], effects, frames, false, next);
                    let b = self.inspect(&args[1], effects, frames, false, next);
                    return sourced(SetForm::Intersect(Box::new(a), Box::new(b)));
                }
                value(e, frames.clone())
            }
            ExprKind::Builtin(B::SetMinus, args) if args.len() == 2 => {
                let class = self.class(e, frames, next);
                if class.reduces() == Some(true) {
                    return SetForm::Value {
                        expr: e,
                        frames: frames.clone(),
                        class,
                    };
                }
                if class.reduces() == Some(false) {
                    let a = self.inspect(&args[0], effects, frames, false, next);
                    let b = self.inspect(&args[1], effects, frames, false, next);
                    return sourced(SetForm::Difference(Box::new(a), Box::new(b)));
                }
                value(e, frames.clone())
            }
            ExprKind::Builtin(B::BigUnion, args) if args.len() == 1 => {
                if let Some((arg, arg_env)) =
                    unwrap_set(self.input, self.vars, effects, &args[0], frames)
                {
                    if let ExprKind::SetEnum(xs) = &arg.kind
                        && let [single] = xs.as_slice()
                    {
                        let inner = self.inspect(single, effects, &arg_env, false, next);
                        if !matches!(inner, SetForm::Value { .. }) {
                            return sourced(inner);
                        }
                    }
                    if self.is_big_union_of_products(arg, &arg_env, next) {
                        return SetForm::BigUnionProduct {
                            expr: e,
                            frames: frames.clone(),
                        };
                    }
                }
                value(e, frames.clone())
            }
            ExprKind::Builtin(B::Domain, args) if args.len() == 1 => self
                .domain_source(&args[0], effects, frames, next)
                .map(sourced)
                .unwrap_or_else(|| value(e, frames.clone())),
            ExprKind::SetFilter(b, p)
                if !b.tuple && self.class(&b.set, frames, next).reduces() == Some(false) =>
            {
                // TLC copies a filter it keeps lazy without a source, and the set under it holds
                // its own
                let base = self.inspect(&b.set, effects, frames, fresh, next);
                SetForm::Filter {
                    base: Box::new(base),
                    pred: p,
                    frames: frames.clone(),
                }
            }
            _ => value(e, frames.clone()),
        }
    }

    fn domain_source<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        effects: &EffectFacts,
        frames: &F,
        depth: u32,
    ) -> Option<SetForm<'a, F>> {
        let next = self.next(depth)?;
        if let ExprKind::FuncCons(binds, _) = &e.kind {
            if self.func_cons_builds(e, binds, frames, next) {
                return None;
            }
            if binds
                .iter()
                .any(|b| b.shares_set && effects.at(b.set.id()).any())
            {
                return Some(SetForm::SharedDomain);
            }
            let inspect = |b: &'a Bind| self.inspect(&b.set, effects, frames, false, next);
            return match binds.as_slice() {
                [b] if self.class(&b.set, frames, next).reduces() == Some(true) => None,
                [b] => Some(inspect(b)),
                _ => Some(SetForm::Product(binds.iter().map(inspect).collect())),
            };
        }
        let (body, inner) = self.follow(e, frames)?;
        match &e.kind {
            ExprKind::Call(op, args) if !args.is_empty() || effects.op(*op).any() => return None,
            ExprKind::Local(_) if effects.at(body.id()).any() => return None,
            ExprKind::Var(_) => return None,
            _ => {}
        }
        self.through_alias(e, body, frames, |s| {
            let source = s.domain_source(body, effects, &inner, next)?;
            // A shared lambda may already have been compared, replacing its
            // original domain with the keys of its graph.
            Some(if Self::shared_local(e, frames) {
                SetForm::SharedDomain
            } else {
                source
            })
        })
    }

    /// Whether `arg` is a finite enumeration (`SetMap` or `SetEnum`) whose members are finite
    /// function sets or Cartesian products over reducible operands (no filters, powersets, or
    /// record sets whose empty-function conversion depends on domain form)
    fn is_big_union_of_products<F: ShapeFrames<'a>>(
        &self,
        arg: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let is_plain_product = |x: &'a Expr, at: &F| -> bool {
            let x = match self.follow(x, at) {
                Some((body, inner)) => {
                    return self.is_plain_product_expr(body, &inner, next);
                }
                None => x,
            };
            self.is_plain_product_expr(x, at, next)
        };
        match &arg.kind {
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                is_plain_product(body, &inner)
            }
            ExprKind::SetEnum(xs) if !xs.is_empty() => {
                xs.iter().all(|x| is_plain_product(x, frames))
            }
            _ => false,
        }
    }

    fn is_plain_product_expr<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.is_plain_product_expr(body, &inner, next);
        }
        match &e.kind {
            ExprKind::If(_, yes, no) => {
                self.is_plain_product_expr(yes, frames, next)
                    && self.is_plain_product_expr(no, frames, next)
            }
            ExprKind::FuncSet(d, r) => {
                self.class(d, frames, next).reduces() == Some(true)
                    && self.class(r, frames, next).reduces() == Some(true)
            }
            ExprKind::Product(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next).reduces() == Some(true)),
            _ => self.class(e, frames, next).reduces() == Some(true),
        }
    }

    fn enumerates_sets<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((e, frames)) = self.follow(e, frames) {
            return self.enumerates_sets(e, &frames, next);
        }
        match &e.kind {
            ExprKind::SetEnum(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next) == SetClass::Enumerated),
            ExprKind::SetMap(body, binds) => {
                let inner = bound(frames, binds);
                self.class(body, &inner, next) == SetClass::Enumerated
            }
            _ => self.settled_as(Asked::EnumSets, e, frames, next),
        }
    }

    /// A member or subset may be settled even if its enclosing set is lazy
    fn given<F: ShapeFrames<'a>>(&self, given: Given, e: &'a Expr, frames: &F) -> bool {
        if matches!(given, Given::Part) && matches!(self.asked, Asked::Graph | Asked::WholeKey) {
            return self.settled_parts(e, frames, DEPTH);
        }
        if self.settled(e, frames, DEPTH) {
            return true;
        }
        if matches!(given, Given::Part) {
            self.steps.set(STEPS);
            return self.settled_parts(e, frames, DEPTH);
        }
        false
    }

    /// Whether the value of `e` and every part of it has what is asked
    fn settled<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return false;
        };
        let counted = matches!(self.asked, Asked::Unique | Asked::FewRepeats);
        // startup normalizes the enumerations in a definition's value, but lists no lazy union
        if counted
            && matches!(&e.kind, ExprKind::Call(op, _) if kept(self.input, *op))
            && self.settled_as(Asked::EnumSets, e, frames, next)
        {
            return true;
        }
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.through_alias(e, body, frames, |s| s.settled(body, &inner, next));
        }
        let of = |x: &'a Expr| self.settled(x, frames, next);
        let all = |xs: &'a [Expr]| xs.iter().all(&of);
        let tuples = self.asked == Asked::Tuples;
        let built = self.asked == Asked::Built;
        if matches!(self.asked, Asked::Graph | Asked::WholeKey) {
            return self.receiver(e, frames, next);
        }
        let listed = matches!(self.asked, Asked::Listed | Asked::Records);
        let enum_sets = self.asked == Asked::EnumSets;
        let non_interval = self.asked == Asked::NonInterval;
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::EvalError(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..) => true,
            ExprKind::Const(c) => match self.input.startup.cfg.form(*c) {
                ConstantForm::Scalar => true,
                ConstantForm::ScalarSet => true,
                ConstantForm::Listed => matches!(
                    self.asked,
                    Asked::Unique
                        | Asked::FewRepeats
                        | Asked::EmptyReduced
                        | Asked::Computed
                        | Asked::Keyed
                        | Asked::Tuples
                ),
                ConstantForm::Unknown => {
                    matches!(self.asked, Asked::Computed | Asked::Keyed | Asked::Tuples)
                }
            },
            ExprKind::Local(slot) => match if built {
                frames.graph_origin(*slot)
            } else {
                frames.origin(*slot)
            } {
                Origin::Unknown => false,
                // startup keeps the value alone, not how TLC holds a sequence or interval in it
                Origin::Functionless => true,
                Origin::Settled => !(built || tuples || listed || enum_sets || non_interval),
                Origin::Constant(props) => match self.asked {
                    Asked::Unique | Asked::FewRepeats | Asked::EmptyReduced => props.enum_sets,
                    Asked::Computed | Asked::Keyed => true,
                    // a captured scalar cannot contain a lambda
                    Asked::Built | Asked::Graph | Asked::WholeKey => props.listed,
                    Asked::Tuples => false,
                    Asked::Listed | Asked::Records => props.listed,
                    Asked::EnumSets => props.enum_sets,
                    Asked::NonInterval => props.non_interval,
                },
                Origin::MemberOf(set, at) => self.settled_parts(set, &at, next),
                Origin::PartOf(u, at) => self.settled_after(u.base, u.earlier, &at, next),
                Origin::Parameter(body, i) => !self.holders().lost.contains(&(body, i)),
            },
            ExprKind::Var(v) => self.vars.holds(*v, false, self.asked),
            ExprKind::Primed(v) => self.vars.holds(*v, true, self.asked),
            ExprKind::Fresh(f) => {
                self.vars
                    .holds(VarId::from_index(f.slot as usize), true, self.asked)
            }
            ExprKind::Prime(x) => match self.vars.slots {
                Slots::Stored => of(x),
                Slots::Primed(..) => false,
                Slots::Witness(witness) => {
                    let shifted = Forms {
                        vars: self.vars.primed(witness),
                        frozen: None,
                        steps: Cell::new(self.steps.get()),
                        ..*self
                    };
                    let result = shifted.settled(x, frames, next);
                    self.steps.set(shifted.steps.get());
                    result
                }
            },
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => of(a),
                ExprKind::Lit(Literal::Bool(false)) => of(b),
                _ => of(a) && of(b),
            },
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, x)| of(x)) && other.as_deref().is_none_or(of)
            }
            ExprKind::SetEnum(xs) => {
                (match self.asked {
                    Asked::Unique => self.distinct_entries(xs),
                    Asked::FewRepeats => xs.len() <= MAX_REPEATS as usize,
                    _ => true,
                }) && all(xs)
            }
            ExprKind::Tuple(xs) => !listed && all(xs),
            ExprKind::Record(fs) => self.asked != Asked::Listed && fs.iter().all(|(_, x)| of(x)),
            // TLC lists none of these when it builds one
            ExprKind::Product(xs) => match self.asked {
                // each of a part's repeats is walked with every member of the others
                Asked::FewRepeats => self.settled_as(Asked::Unique, e, frames, next),
                Asked::Unique => all(xs),
                _ => (built || tuples || non_interval) && all(xs),
            },
            ExprKind::RecordSet(fs) => match self.asked {
                Asked::FewRepeats => self.settled_as(Asked::Unique, e, frames, next),
                Asked::Unique => fs.iter().all(|(_, x)| of(x)),
                _ => (built || tuples || non_interval) && fs.iter().all(|(_, x)| of(x)),
            },
            ExprKind::FuncSet(d, r) => match self.asked {
                Asked::Tuples => self.no_sequence(d) && of(r),
                Asked::NonInterval => {
                    self.class(d, frames, next) == SetClass::Enumerated && of(d) && of(r)
                }
                Asked::Built => of(d) && of(r),
                Asked::Unique
                | Asked::FewRepeats
                | Asked::EmptyReduced
                | Asked::Computed
                | Asked::Keyed
                | Asked::Graph
                | Asked::WholeKey
                | Asked::Listed
                | Asked::Records
                | Asked::EnumSets => false,
            },
            ExprKind::Choose(b, _) => self.settled_parts(&b.set, frames, next),
            ExprKind::SetFilter(b, _) => {
                if listed || enum_sets {
                    self.class(&b.set, frames, next).reduces() == Some(true)
                        && self.settled_parts(&b.set, frames, next)
                } else if non_interval {
                    self.settled_parts(&b.set, frames, next)
                } else {
                    of(&b.set)
                        && (built
                            || tuples
                            || self.class(&b.set, frames, next).reduces() == Some(true))
                }
            }
            ExprKind::SetMap(body, binds) => {
                !counted && self.settled(body, &bound(frames, binds), next)
            }
            ExprKind::FuncCons(binds, body) => {
                // over a set TLC keeps, the function keeps it as its domain
                let computed = |b: &'a Bind| {
                    self.class(&b.set, frames, next).reduces() == Some(true) && of(&b.set)
                };
                let keys = match self.asked {
                    // DOMAIN gives an unbuilt function's bound, and a built one's distinct keys
                    Asked::Unique => binds.iter().all(|b| of(&b.set)),
                    Asked::FewRepeats => match binds.as_slice() {
                        [b] => of(&b.set),
                        _ => (binds.iter())
                            .all(|b| self.settled_as(Asked::Unique, &b.set, frames, next)),
                    },
                    Asked::EmptyReduced => false,
                    Asked::Computed | Asked::EnumSets => true,
                    // eager construction uses the actual domain members. A later
                    // application can instead give the body an equal argument
                    Asked::Graph | Asked::WholeKey | Asked::Built => {
                        return self.func_cons_builds(e, binds, frames, next)
                            && binds.iter().all(|b| of(&b.set))
                            && self.settled(body, &bound(frames, binds), next);
                    }
                    // a function of several arguments may give its domain as a product
                    Asked::Keyed => {
                        matches!(binds.as_slice(), [b] if !b.tuple && b.n == 1 && computed(b))
                    }
                    Asked::Tuples => binds.len() > 1 || self.no_sequence(&binds[0].set),
                    Asked::Records => false,
                    Asked::Listed => {
                        self.func_cons_builds(e, binds, frames, next)
                            && (binds.len() > 1
                                || self.class(&binds[0].set, frames, next) == SetClass::Enumerated)
                            && binds.iter().all(|b| of(&b.set))
                    }
                    Asked::NonInterval => {
                        binds.len() > 1
                            || matches!(
                                self.class(&binds[0].set, frames, next),
                                SetClass::Enumerated | SetClass::Lazy(_)
                            ) && of(&binds[0].set)
                    }
                };
                let inner = binds.iter().fold(frames.clone(), |f, _| f.values());
                keys && self.settled(body, &inner, next)
            }
            // application sets KeepLazy for the entire receiver, even inside a
            // tuple or record. Field selection passes the current control through
            ExprKind::App(x, args) if built => all(args) && self.entries(x, frames, 1, next),
            ExprKind::Call(op, _) if built => {
                let def = &self.input.program.ops[*op];
                !def.rec_fn && !self.holders().results.contains(&def.body.id())
            }
            ExprKind::CallLocal(slot, _) if built => match frames.local(*slot) {
                Local::Let(d, _) => !self.holders().results.contains(&d.body.id()),
                _ => false,
            },
            ExprKind::App(x, _) => {
                self.under_target(FunctionTarget::KeepLazy, |s| s.settled(x, frames, next))
            }
            ExprKind::Field(x, _) => of(x),
            ExprKind::Except(f, ups) => self.settled_after(f, ups, frames, next),
            ExprKind::Builtin(b, args) => match b {
                B::Plus
                | B::Minus
                | B::Times
                | B::Div
                | B::Mod
                | B::Pow
                | B::Neg
                | B::Lt
                | B::Gt
                | B::Le
                | B::Ge
                | B::Boolean
                | B::Subseteq
                | B::Cardinality
                | B::IsFiniteSet
                | B::Len
                | B::PrintT
                | B::Assert
                | B::TlcSet => true,
                B::Range => !(listed || enum_sets),
                B::Union => {
                    if listed || enum_sets {
                        self.class(e, frames, next) == SetClass::Enumerated && all(args)
                    } else if non_interval {
                        all(args)
                    } else {
                        (built || tuples || self.class_of_operands(args, frames, next)) && all(args)
                    }
                }
                B::Intersect | B::SetMinus => {
                    if listed || enum_sets || non_interval {
                        (non_interval || self.class(e, frames, next) == SetClass::Enumerated)
                            && self.settled_parts(e, frames, next)
                    } else {
                        (built || tuples || self.class_of_operands(args, frames, next)) && all(args)
                    }
                }
                B::Head | B::Tail | B::Append | B::Concat | B::SubSeq => !listed && all(args),
                B::ColonGt | B::AtAt => !tuples && self.asked != Asked::Records && all(args),
                B::Domain if counted => of(&args[0]),
                B::Domain if self.asked == Asked::EmptyReduced => false,
                B::Domain => {
                    if enum_sets {
                        self.domain_class(&args[0], frames, next) == SetClass::Enumerated
                            && of(&args[0])
                    } else if built || listed || non_interval {
                        of(&args[0])
                    } else {
                        !tuples && self.settled_as(Asked::Keyed, &args[0], frames, next)
                    }
                }
                // SetToBag lists the members of its set as the domain, with a count of 1
                B::BagMethod(BagCheck::Set) => match self.asked {
                    Asked::Records => false,
                    Asked::Graph | Asked::WholeKey => true,
                    Asked::Tuples => self.no_sequence(&args[0]) && of(&args[0]),
                    Asked::Unique
                    | Asked::FewRepeats
                    | Asked::EmptyReduced
                    | Asked::Computed
                    | Asked::Keyed
                    | Asked::Built
                    | Asked::Listed
                    | Asked::EnumSets
                    | Asked::NonInterval => self.settled_parts(&args[0], frames, next),
                },
                // the definition's own body gives a bag operation's result
                B::BagMethod(_) if built => all(&args[..args.len() - 1]),
                B::BagMethod(_) => args.last().is_some_and(of),
                B::Nat | B::IntSet | B::Strings | B::Real | B::ToString | B::JavaTime if built => {
                    true
                }
                B::Permutations | B::TlcEval if built => all(args),
                B::Print if built => args.last().is_some_and(of),
                B::RandomElement if built => self.settled_parts(&args[0], frames, next),
                // UNION keeps the repeats of every set it lists, not of one
                B::BigUnion if self.asked == Asked::FewRepeats => {
                    self.settled_as(Asked::Unique, e, frames, next)
                }
                B::BigUnion => {
                    (built
                        || tuples
                        || non_interval
                        || self.enumerates_sets(&args[0], frames, next))
                        && of(&args[0])
                }
                B::Permutations if self.asked == Asked::Records => false,
                B::Permutations if non_interval || listed || enum_sets => args
                    .first()
                    .is_some_and(|x| self.is_empty_enum(x, frames, next)),
                B::Subset if counted || self.asked == Asked::EmptyReduced => of(&args[0]),
                B::Subset | B::Seq | B::SelectSeq => {
                    (built || tuples || non_interval) && of(&args[0])
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether the literal of `xs` writes no member twice
    fn distinct_entries(&self, xs: &'a [Expr]) -> bool {
        if xs.len() <= 1 {
            return true;
        }
        let known: Option<Vec<CanonValue>> = xs.iter().map(|x| self.written(x)).collect();
        known.is_some_and(|vs| {
            vs.len() <= MAX_REPEATS as usize
                && vs.iter().enumerate().all(|(i, v)| !vs[..i].contains(v))
        })
    }

    /// The value of a literal or a name for a constant
    fn written(&self, x: &'a Expr) -> Option<CanonValue> {
        let tree = &self.input.startup.tree;
        match &x.kind {
            ExprKind::Lit(Literal::Int(n)) => Some(tree.int(i32::try_from(*n).ok()?)),
            ExprKind::Lit(Literal::Bool(b)) => Some(tree.bool(*b)),
            ExprKind::Lit(Literal::Str(name)) => {
                let name = tree.names().get(self.input.program.names.text(*name))?;
                tree.str(name).ok()
            }
            _ => constant(self.input, x),
        }
    }

    fn plain_domain<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.plain_domain(body, &inner, next);
        }
        match &e.kind {
            ExprKind::Product(xs) => xs
                .iter()
                .all(|x| self.class(x, frames, next).reduces() == Some(true)),
            _ => self.class(e, frames, next).reduces() == Some(true),
        }
    }

    fn receiver<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, next: u32) -> bool {
        use BuiltinId as B;
        let of = |x: &'a Expr| self.settled(x, frames, next);
        match &e.kind {
            ExprKind::Except(f, _) => of(f),
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => of(a),
                ExprKind::Lit(Literal::Bool(false)) => of(b),
                _ => of(a) && of(b),
            },
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, x)| of(x)) && other.as_deref().is_none_or(of)
            }
            ExprKind::FuncCons(binds, _) => {
                (self.asked == Asked::WholeKey
                    && matches!(binds.as_slice(), [b] if !b.tuple && b.n == 1 && self.plain_domain(&b.set, frames, next)))
                    || self.func_cons_builds(e, binds, frames, next)
            }
            ExprKind::Var(v) => self.vars.holds(*v, false, self.asked),
            ExprKind::Primed(v) => self.vars.holds(*v, true, self.asked),
            ExprKind::Fresh(f) => {
                self.vars
                    .holds(VarId::from_index(f.slot as usize), true, self.asked)
            }
            ExprKind::Prime(x) if matches!(self.vars.slots, Slots::Stored) => of(x),
            ExprKind::Local(slot) => match frames.graph_origin(*slot) {
                Origin::Functionless => true,
                Origin::Parameter(body, i) => !self.holders().lost.contains(&(body, i)),
                Origin::MemberOf(set, at) => self.settled_parts(set, &at, next),
                _ => self.settled_as(Asked::Built, e, frames, next),
            },
            ExprKind::Call(op, _) => {
                let def = &self.input.program.ops[*op];
                !def.rec_fn && !self.holders().results.contains(&def.body.id())
            }
            ExprKind::CallLocal(slot, _) => match frames.local(*slot) {
                Local::Let(d, _) => !self.holders().results.contains(&d.body.id()),
                _ => false,
            },
            ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::SetEnum(_)
            | ExprKind::SetMap(..)
            | ExprKind::SetFilter(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_)
            | ExprKind::Builtin(
                B::AtAt
                | B::ColonGt
                | B::BagMethod(_)
                | B::Tail
                | B::Append
                | B::Concat
                | B::SubSeq
                | B::SelectSeq
                | B::SortSeq
                | B::Union
                | B::Intersect
                | B::SetMinus
                | B::Subset
                | B::BigUnion
                | B::Range
                | B::Domain
                | B::Seq
                | B::Permutations,
                _,
            ) => true,
            _ => self.settled_as(Asked::Built, e, frames, next),
        }
    }

    /// All parts can come from the base or any completed update, including through `@`
    fn settled_after<F: ShapeFrames<'a>>(
        &self,
        base: &'a Expr,
        updates: &'a [(Vec<PathEl>, Expr)],
        frames: &F,
        depth: u32,
    ) -> bool {
        self.settled(base, frames, depth)
            && ExceptUpdate::walk(base, updates)
                .all(|u| self.settled(u.value, &frames.updated(u), depth))
    }

    fn holders(&self) -> &Holders {
        self.vars.stored.of(self.asked)
    }

    /// Whether no function on `keys` is one TLA+ calls a sequence
    fn no_sequence(&self, keys: &Expr) -> bool {
        let one = |x: &CanonValue| matches!(x.node(), Node::Int(1));
        constant(self.input, keys)
            .is_some_and(|k| matches!(k.node(), Node::Set(xs) if !xs.iter().any(one)))
    }

    fn class_of_operands<F: ShapeFrames<'a>>(
        &self,
        args: &'a [Expr],
        frames: &F,
        depth: u32,
    ) -> bool {
        args.iter()
            .all(|a| self.class(a, frames, depth).reduces() == Some(true))
    }
}

/// `frames` inside `binds`, one frame for each
fn bound<'a, F: ShapeFrames<'a>>(frames: &F, binds: &'a [Bind]) -> F {
    binds
        .iter()
        .fold(frames.clone(), |f, b| f.members(b, frames))
}

/// `frames` inside a function's `binds`. An application gives a name its own argument, only
/// equal to a member, which is as good as the member where every member is a scalar
fn keyed<'a, F: ShapeFrames<'a>>(frames: &F, binds: &'a [Bind]) -> F {
    binds.iter().fold(frames.clone(), |f, b| {
        match matches!(
            b.set.kind,
            ExprKind::Builtin(
                BuiltinId::Range
                    | BuiltinId::Nat
                    | BuiltinId::IntSet
                    | BuiltinId::Boolean
                    | BuiltinId::Strings,
                _
            )
        ) {
            true => f.members(b, frames),
            false => f.values(),
        }
    })
}

/// The frames the scan of the assignments reads names in
#[derive(Clone)]
struct Scope<'a>(Option<Rc<(Layer<'a>, Scope<'a>)>>);

#[derive(Clone)]
enum Layer<'a> {
    Let(&'a LetGroup),
    Arguments(&'a [Expr], Scope<'a>),
    /// The names bound to members of a set
    Members(&'a Expr, Scope<'a>),
    /// `@` in an update of this EXCEPT
    Updated(ExceptUpdate<'a>, Scope<'a>),
    /// The parameters of the definition with this body
    Parameters(ExprId),
    /// Values startup normalized, with inspected shape properties
    Constants(ConstProps),
    Values,
}

impl<'a> Scope<'a> {
    fn push(&self, layer: Layer<'a>) -> Self {
        Scope(Some(Rc::new((layer, self.clone()))))
    }

    fn at(&self, depth: u32) -> Option<&Self> {
        (0..depth).try_fold(self, |s, _| s.0.as_ref().map(|f| &f.1))
    }
}

impl<'a> Scope<'a> {
    /// The LET definition taking arguments that `slot` names
    fn definition(&self, slot: LocalSlot) -> Option<&'a LetDef> {
        let Layer::Let(g) = self.at(slot.depth)?.0.as_ref()?.0 else {
            return None;
        };
        g.defs
            .get(slot.idx as usize)
            .filter(|d| !d.params.is_empty())
    }
}

impl<'a> ShapeFrames<'a> for Scope<'a> {
    fn global() -> Self {
        Scope(None)
    }

    fn let_group(&self, g: &'a LetGroup) -> Self {
        self.push(Layer::Let(g))
    }

    fn arguments(&self, args: &'a [Expr], caller: &Self) -> Self {
        self.push(Layer::Arguments(args, caller.clone()))
    }

    fn members(&self, b: &'a Bind, at: &Self) -> Self {
        self.push(Layer::Members(&b.set, at.clone()))
    }

    fn values(&self) -> Self {
        self.push(Layer::Values)
    }

    fn updated(&self, update: ExceptUpdate<'a>) -> Self {
        self.push(Layer::Updated(update, self.clone()))
    }

    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)> {
        let at = self.at(slot.depth)?;
        match &at.0.as_ref()?.0 {
            Layer::Let(g) => {
                let d = g.defs.get(slot.idx as usize)?;
                (d.params.is_empty() && !d.recursive).then(|| (&d.body, at.clone()))
            }
            Layer::Arguments(args, caller) => Some((args.get(slot.idx as usize)?, caller.clone())),
            Layer::Members(..)
            | Layer::Updated(..)
            | Layer::Parameters(_)
            | Layer::Constants(_)
            | Layer::Values => None,
        }
    }

    fn local(&self, slot: LocalSlot) -> Local<'a, Self> {
        let Some(at) = self.at(slot.depth) else {
            return Local::Value;
        };
        let Some(node) = at.0.as_ref() else {
            return Local::Value;
        };
        match &node.0 {
            Layer::Let(g) => g
                .defs
                .get(slot.idx as usize)
                .map_or(Local::Value, |d| Local::Let(d, at.clone())),
            Layer::Arguments(args, caller) => args
                .get(slot.idx as usize)
                .map_or(Local::Value, |a| Local::Alias(a, caller.clone())),
            Layer::Parameters(_) => Local::Argument,
            Layer::Members(..) | Layer::Updated(..) | Layer::Constants(_) | Layer::Values => {
                Local::Value
            }
        }
    }

    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        match self.at(slot.depth).and_then(|s| s.0.as_deref()) {
            Some((Layer::Members(set, at), _)) => Origin::MemberOf(set, at.clone()),
            Some((Layer::Updated(u, at), _)) => Origin::PartOf(*u, at.clone()),
            Some((Layer::Parameters(body), _)) => Origin::Parameter(*body, slot.idx),
            Some((Layer::Constants(props), _)) => Origin::Constant(*props),
            Some((Layer::Let(..) | Layer::Arguments(..) | Layer::Values, _)) | None => {
                Origin::Unknown
            }
        }
    }
}

/// What an assignment gives a variable
#[derive(Clone, Copy)]
pub(crate) enum Given {
    /// The value itself
    Value,
    /// A member or a subset of the value
    Part,
}

/// Init binds unprimed names. Next can also bind variables primed
/// apart by an enclosing ENABLED, up to the available witness slots.
#[derive(Clone, Copy)]
pub(crate) enum Assignment {
    Init,
    Next { slots: usize },
}

impl Assignment {
    pub(crate) fn is_apart(self, fresh: &FreshVar) -> bool {
        matches!(self, Self::Next {slots} if (fresh.slot as usize) < slots)
    }
}

struct FormsHost<'a, F> {
    assignment: Assignment,
    input: &'a CompilerInput<'a>,
    _frames: std::marker::PhantomData<F>,
}

impl<'a, F: ShapeFrames<'a>> AliasHost<'a> for FormsHost<'a, F> {
    type Frames = F;
    type Error = std::convert::Infallible;

    fn ops(&self) -> &'a Ops {
        &self.input.program.ops
    }

    fn max_depth(&self) -> u32 {
        warpspec_sema::MAX_UNFOLD_DEPTH
    }

    fn global(&self) -> Self::Frames {
        F::global()
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        _site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames {
        frames.let_group(group)
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        _site: ExprId,
        _arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        Ok(callee.arguments(args, caller))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames> {
        frames.local(slot)
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        Ok(kept(self.input, op))
    }

    fn is_apart(&self, fresh: &FreshVar) -> bool {
        self.assignment.is_apart(fresh)
    }
}

pub(crate) fn scan_target<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    lhs: &'a Expr,
    assignment: Assignment,
    frames: &F,
) -> AliasTarget<'a, F> {
    let mut host = FormsHost {
        assignment,
        input,
        _frames: std::marker::PhantomData,
    };
    match alias::target(
        &mut host,
        lhs,
        matches!(assignment, Assignment::Init),
        frames.clone(),
    ) {
        Ok(t) => t,
    }
}

struct Scan<'a, 'r> {
    recursion: &'r RecursionPlans,
    input: &'a CompilerInput<'a>,
    assignment: Assignment,
    sites: Vec<(VarId, Given, &'a Expr, Scope<'a>)>,
    writes: Vec<FormalWrite<'a>>,
    /// What each call gives a parameter
    passed: Vec<((ExprId, u32), &'a Expr, Scope<'a>)>,
    /// Parameters given values the scan cannot see
    hidden: HashSet<(ExprId, u32)>,
    /// Bodies of definitions no alias follows
    bodies: Vec<(&'a Expr, Scope<'a>)>,
    /// Variables passed by name, whose assignments the scan cannot all see
    escaped: Vec<bool>,
    /// Variables passed by name to be read, unless a parameter is primed
    named: Vec<VarId>,
    /// Whether an action assigns through a primed parameter, whose argument the scan does not
    /// follow
    indirect: bool,
    changed: Vec<bool>,
    seen: Vec<bool>,
}

struct FormalWrite<'a> {
    parameter: (ExprId, u32),
    given: Given,
    value: &'a Expr,
    scope: Scope<'a>,
}

/// What the assignments of the search say of each variable
pub(super) fn variables<'a>(
    input: &'a CompilerInput<'a>,
    recursion: &RecursionPlans,
    search: &SearchPlan<'a>,
) -> (VarForms, FrozenVars<'a>) {
    let vars = input.program.vars.len();
    let mut scan = Scan {
        input,
        recursion,
        assignment: Assignment::Init,
        sites: Vec::new(),
        writes: Vec::new(),
        passed: Vec::new(),
        hidden: HashSet::new(),
        bodies: Vec::new(),
        escaped: vec![false; vars],
        named: Vec::new(),
        indirect: false,
        changed: vec![false; vars],
        seen: vec![false; input.program.ops.len()],
    };
    scan.visit(search.init, &Scope(None));
    let init_site_counts: Vec<usize> = {
        let mut counts = vec![0usize; vars];
        for (v, ..) in &scan.sites {
            counts[v.index()] += 1;
        }
        counts
    };
    scan.assignment = Assignment::Next { slots: 0 };
    scan.seen.fill(false);
    for a in &search.actions {
        let scope = a.frames.iter().fold(Scope(None), |s, f| match f {
            Capture::Values(vals) => s.push(Layer::Constants(ConstProps::of(vals))),
            Capture::Definitions(g) => scan.group(g, &s),
        });
        scan.visit(a.root.expr, &scope);
    }
    scan.resolve_writes();
    if scan.indirect {
        (scan.named.iter()).for_each(|v| scan.escaped[v.index()] = true);
    }
    let forms = scan.settle();
    let holds: Vec<bool> = (scan.changed.iter().zip(&scan.escaped))
        .map(|(changed, escaped)| !changed && !escaped)
        .collect();
    let mut init_rhs = vec![None; vars];
    let mut seen_ops = vec![false; input.program.ops.len()];
    collect_top_init_eqs(
        input,
        search.init,
        &holds,
        &init_site_counts,
        &mut seen_ops,
        &mut init_rhs,
    );
    (forms, FrozenVars { holds, init_rhs })
}

/// Records top-level unconditional `v = rhs` Init bindings for frozen variables when `rhs`
/// reads no state variables or local slots
fn collect_top_init_eqs<'a>(
    input: &'a CompilerInput<'a>,
    e: &'a Expr,
    frozen: &[bool],
    init_site_counts: &[usize],
    seen_ops: &mut [bool],
    out: &mut [Option<&'a Expr>],
) {
    match &e.kind {
        ExprKind::Label(x) => {
            collect_top_init_eqs(input, x, frozen, init_site_counts, seen_ops, out);
        }
        ExprKind::And(xs) => {
            for x in xs {
                collect_top_init_eqs(input, x, frozen, init_site_counts, seen_ops, out);
            }
        }
        ExprKind::Call(op, args) if args.is_empty() && !seen_ops[op.index()] => {
            let def = &input.program.ops[*op];
            if !def.recursive && !def.rec_fn && def.params.is_empty() {
                seen_ops[op.index()] = true;
                collect_top_init_eqs(input, &def.body, frozen, init_site_counts, seen_ops, out);
            }
        }
        ExprKind::Eq(l, r) => {
            if let ExprKind::Var(v) = l.kind
                && frozen.get(v.index()).copied().unwrap_or(false)
                && init_site_counts.get(v.index()).copied().unwrap_or(0) == 1
                && is_closed_const_expr(input, r, 0)
                && !has_fingerprint_mutated_lazy_form(input, r)
            {
                out[v.index()] = Some(r);
            }
        }
        _ => {}
    }
}

/// Whether `e` contains a `SetFilter`, `Intersect`, or `SetMinus`: TLC's state fingerprinting
/// normalizes a `SetPredValue` in place unless `VIEW` omits the variable, and compiled search
/// declines stored lazy `\cap`/`\` sets rather than replaying their deferred errors
fn has_fingerprint_mutated_lazy_form(input: &CompilerInput<'_>, e: &Expr) -> bool {
    let mut seen = HashSet::new();
    lazy_state_walk(input, e, &mut seen)
}

fn lazy_state_walk(input: &CompilerInput<'_>, e: &Expr, seen: &mut HashSet<OpId>) -> bool {
    match &e.kind {
        ExprKind::SetFilter(..)
        | ExprKind::Builtin(BuiltinId::Intersect | BuiltinId::SetMinus, _) => true,
        ExprKind::Call(op, args) => {
            if args.iter().any(|a| lazy_state_walk(input, a, seen)) {
                return true;
            }
            if !seen.insert(*op) {
                return false;
            }
            lazy_state_walk(input, &input.program.ops[*op].body, seen)
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && lazy_state_walk(input, c, seen) {
                    found = true;
                }
            });
            found
        }
    }
}

/// Whether `e` reads no state variable and no free local slot outside its own binders
fn is_closed_const_expr(input: &CompilerInput<'_>, e: &Expr, local_depth: u32) -> bool {
    let mut seen = HashSet::new();
    closed_walk(input, e, local_depth, &mut seen)
}

fn closed_walk(
    input: &CompilerInput<'_>,
    e: &Expr,
    local_depth: u32,
    seen: &mut HashSet<OpId>,
) -> bool {
    match &e.kind {
        ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
        ExprKind::Local(slot) => slot.depth < local_depth,
        ExprKind::CallLocal(slot, args) => {
            slot.depth < local_depth
                && args
                    .iter()
                    .all(|a| closed_walk(input, a, local_depth, seen))
        }
        ExprKind::Call(op, args) => {
            let args_ok = args
                .iter()
                .all(|a| closed_walk(input, a, local_depth, seen));
            if !args_ok {
                return false;
            }
            if !seen.insert(*op) {
                return true;
            }
            let def = &input.program.ops[*op];
            let body_depth = u32::from(!def.params.is_empty());
            closed_walk(input, &def.body, body_depth, seen)
        }
        ExprKind::OpRef(op) => {
            if !seen.insert(*op) {
                return true;
            }
            let def = &input.program.ops[*op];
            let body_depth = u32::from(!def.params.is_empty());
            closed_walk(input, &def.body, body_depth, seen)
        }
        ExprKind::Let(g, body) => {
            let inner = local_depth + 1;
            let defs_ok = g.defs.iter().all(|d| {
                let d_depth = inner + u32::from(!d.params.is_empty());
                closed_walk(input, &d.body, d_depth, seen)
            });
            defs_ok && closed_walk(input, body, inner, seen)
        }
        ExprKind::Quant(_, binds, body)
        | ExprKind::SetMap(body, binds)
        | ExprKind::FuncCons(binds, body) => {
            let sets_ok = binds
                .iter()
                .all(|b| closed_walk(input, &b.set, local_depth, seen));
            sets_ok && closed_walk(input, body, local_depth + binds.len() as u32, seen)
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            closed_walk(input, &b.set, local_depth, seen)
                && closed_walk(input, body, local_depth + 1, seen)
        }
        ExprKind::Lambda(l) => closed_walk(input, &l.body, local_depth + 1, seen),
        ExprKind::Except(f, ups) => {
            closed_walk(input, f, local_depth, seen)
                && ups.iter().all(|(path, x)| {
                    path.iter().all(|el| match el {
                        PathEl::Field(_) => true,
                        PathEl::Idx(ix) => {
                            ix.iter().all(|i| closed_walk(input, i, local_depth, seen))
                        }
                    }) && closed_walk(input, x, local_depth + 1, seen)
                })
        }
        _ => {
            let mut ok = true;
            e.each_child(&mut |c| {
                if ok {
                    ok = closed_walk(input, c, local_depth, seen);
                }
            });
            ok
        }
    }
}

impl<'a> Forms<'a, '_> {
    /// Whether every member of the set `e` is settled, however TLC holds the set itself
    fn settled_parts<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.through_alias(e, body, frames, |s| s.settled_parts(body, &inner, next));
        }
        let of = |x: &'a Expr| self.settled_parts(x, frames, next);
        if matches!(self.asked, Asked::Graph | Asked::WholeKey)
            && !matches!(
                e.kind,
                ExprKind::SetEnum(_)
                    | ExprKind::SetMap(..)
                    | ExprKind::SetFilter(..)
                    | ExprKind::FuncSet(..)
                    | ExprKind::RecordSet(_)
                    | ExprKind::Product(_)
            )
        {
            return self.settled_as(Asked::Built, e, frames, next)
                || matches!(e.kind, ExprKind::Builtin(_, _))
                    && self.query_as(Asked::Built, |forms| forms.settled_parts(e, frames, next));
        }
        match &e.kind {
            ExprKind::SetEnum(xs)
                if matches!(
                    self.asked,
                    Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
                ) =>
            {
                xs.iter().all(|x| self.settled(x, frames, next))
            }
            ExprKind::SetMap(body, binds)
                if matches!(
                    self.asked,
                    Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
                ) =>
            {
                self.settled(body, &bound(frames, binds), next)
            }
            ExprKind::RecordSet(_) | ExprKind::Product(_)
                if matches!(self.asked, Asked::Graph | Asked::WholeKey) =>
            {
                true
            }
            ExprKind::FuncSet(d, r) => {
                let keys = match self.asked {
                    Asked::EmptyReduced => false,
                    // each function in it is built on the distinct members of the domain
                    Asked::Unique | Asked::FewRepeats => of(d),
                    Asked::Computed | Asked::EnumSets => true,
                    Asked::Keyed | Asked::Built => of(d),
                    Asked::Graph | Asked::WholeKey => return true,
                    Asked::Tuples => self.no_sequence(d),
                    Asked::Listed => self.class(d, frames, next) == SetClass::Enumerated && of(d),
                    Asked::Records => false,
                    Asked::NonInterval => {
                        matches!(
                            self.class(d, frames, next),
                            SetClass::Enumerated | SetClass::Lazy(_)
                        ) && of(d)
                    }
                };
                keys && of(r)
            }
            ExprKind::RecordSet(fs) => self.asked != Asked::Listed && fs.iter().all(|(_, x)| of(x)),
            ExprKind::Product(xs) => {
                !matches!(self.asked, Asked::Listed | Asked::Records) && xs.iter().all(of)
            }
            ExprKind::SetFilter(b, _) => of(&b.set),
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Range, _) => {
                    true
                }
                (BuiltinId::Subset, [x]) => of(x),
                (BuiltinId::Seq, [x]) => {
                    !matches!(self.asked, Asked::Listed | Asked::Records) && of(x)
                }
                (BuiltinId::Union, [a, b]) => of(a) && of(b),
                (BuiltinId::Intersect, [a, b]) => {
                    self.intersection_sources(a, b, frames, next).all(of)
                }
                (BuiltinId::SetMinus, [a, _]) => of(a),
                _ => self.settled(e, frames, next),
            },
            _ => self.settled(e, frames, next),
        }
    }
}

impl<'a> Scan<'a, '_> {
    /// The variables and parameters the scan sees everything given to
    fn unasked(&self) -> Holders {
        Holders {
            vars: self.escaped.iter().map(|e| !e).collect(),
            lost: self.hidden.clone(),
            results: HashSet::new(),
        }
    }

    /// Greatest fixed point over all variable and parameter forms. Losing a listed
    /// domain can invalidate an enumeration, and losing reducibility can add another
    /// source of intersection members. Either can affect an earlier question
    fn settle(&self) -> VarForms {
        let mut forms = VarForms::from_fn(|_| self.unasked());
        loop {
            let mut changed = false;
            for asked in [
                Asked::Unique,
                Asked::FewRepeats,
                Asked::EmptyReduced,
                Asked::EnumSets,
                Asked::NonInterval,
                Asked::Listed,
                Asked::Records,
                Asked::Keyed,
                Asked::Built,
                Asked::Graph,
                Asked::WholeKey,
                Asked::Computed,
                Asked::Tuples,
            ] {
                changed |= self.refine(asked, &mut forms);
            }
            if !changed {
                return forms;
            }
        }
    }

    /// Remove claims contradicted by an assignment or argument. Each change removes
    /// at least one of the finite set of claims still held
    fn refine(&self, asked: Asked, all: &mut VarForms) -> bool {
        let held = all.of(asked);
        let settled = |given, e: &'a Expr, scope: &Scope<'a>, shared: bool| {
            let target = match shared && self.recursion.keeps_lazy(e.id()) {
                true => FunctionTarget::KeepLazy,
                false => FunctionTarget::Reduce,
            };
            let forms = Forms::new(
                self.input,
                FormScope::new(all, self.recursion, target),
                None,
                asked,
            );
            match &e.kind {
                ExprKind::FuncCons(..)
                    if asked == Asked::Built && self.recursion.recursive_function(e.id()) =>
                {
                    forms.under_target(FunctionTarget::KeepLazy, |s| s.entries(e, scope, 1, DEPTH))
                }
                _ => forms.given(given, e, scope),
            }
        };
        let vars: Vec<VarId> = (self.sites.iter())
            .filter(|(v, given, e, scope)| {
                held.vars[v.index()] && !settled(*given, e, scope, false)
            })
            .map(|(v, ..)| *v)
            .collect();
        let lost: Vec<_> = (self.passed.iter())
            .filter(|(p, e, scope)| {
                !held.lost.contains(p) && !settled(Given::Value, e, scope, true)
            })
            .map(|(p, ..)| *p)
            .collect();
        let results: Vec<_> = (self.bodies.iter())
            .filter(|_| matches!(asked, Asked::Built | Asked::Graph | Asked::WholeKey))
            .filter(|(e, scope)| {
                !held.results.contains(&e.id()) && !settled(Given::Value, e, scope, true)
            })
            .map(|(e, _)| e.id())
            .collect();
        if vars.is_empty() && lost.is_empty() && results.is_empty() {
            return false;
        }
        let held = match asked {
            Asked::Unique => &mut all.unique,
            Asked::FewRepeats => &mut all.few_repeats,
            Asked::EmptyReduced => &mut all.empty_reduced,
            Asked::Computed => &mut all.computed,
            Asked::Keyed => &mut all.keyed,
            Asked::Built => &mut all.built,
            Asked::Graph => &mut all.graph,
            Asked::WholeKey => &mut all.whole_key,
            Asked::Tuples => &mut all.tuples,
            Asked::Listed => &mut all.listed,
            Asked::Records => &mut all.records,
            Asked::EnumSets => &mut all.enum_sets,
            Asked::NonInterval => &mut all.non_interval,
        };
        vars.iter().for_each(|v| held.vars[v.index()] = false);
        held.lost.extend(lost);
        held.results.extend(results);
        true
    }

    fn assigned(&mut self, lhs: &'a Expr, given: Given, x: &'a Expr, scope: &Scope<'a>) {
        let v = match scan_target(self.input, lhs, self.assignment, scope) {
            AliasTarget::Variable(v) => v,
            AliasTarget::Argument
                if let ExprKind::Prime(arg) = &lhs.kind
                    && let ExprKind::Local(slot) = arg.kind
                    && let Origin::Parameter(body, index) = scope.origin(slot) =>
            {
                self.writes.push(FormalWrite {
                    parameter: (body, index),
                    given,
                    value: x,
                    scope: scope.clone(),
                });
                return;
            }
            AliasTarget::Argument | AliasTarget::Unresolved(_) => {
                self.indirect = true;
                return;
            }
            AliasTarget::Apart(..) | AliasTarget::NotAVariable => return,
        };
        let same = matches!((given, &x.kind), (Given::Value, ExprKind::Var(w)) if *w == v);
        if matches!(self.assignment, Assignment::Next { .. }) && !same {
            self.changed[v.index()] = true;
        }
        self.sites.push((v, given, x, scope.clone()));
    }

    /// A primed formal assigns each variable passed to that parameter. Keep the
    /// right-hand side in the callee's scope, where facts hold for every caller.
    fn resolve_writes(&mut self) {
        for write in self.writes.drain(..) {
            let mut found = false;
            for (_, arg, scope) in self.passed.iter().filter(|(p, ..)| *p == write.parameter) {
                let AliasTarget::Variable(v) =
                    scan_target(self.input, arg, Assignment::Init, scope)
                else {
                    self.indirect = true;
                    return;
                };
                found = true;
                self.changed[v.index()] = true;
                self.sites
                    .push((v, write.given, write.value, write.scope.clone()));
            }
            if !found || self.hidden.contains(&write.parameter) {
                self.indirect = true;
                return;
            }
        }
    }

    /// Notes what a call gives the parameters of the definition with body `body`
    fn passes(&mut self, body: ExprId, args: &'a [Expr], scope: &Scope<'a>) {
        let given = (0..).zip(args);
        self.passed
            .extend(given.map(|(i, a)| ((body, i), a, scope.clone())));
    }

    /// Notes that a definition passed as an operator is called where the scan does not see
    fn hides(&mut self, body: ExprId, params: usize) {
        self.hidden.extend((0..).take(params).map(|i| (body, i)));
    }

    fn operator(&mut self, id: OpId) {
        if std::mem::replace(&mut self.seen[id.index()], true) || kept(self.input, id) {
            return;
        }
        let op = &self.input.program.ops[id];
        let scope = match op.params.is_empty() {
            true => Scope(None),
            false => Scope(None).push(Layer::Parameters(op.body.id())),
        };
        self.bodies.push((&op.body, scope.clone()));
        self.visit(&op.body, &scope);
    }

    /// Visits the definitions of `g`, giving the frames the names inside it are read in
    fn group(&mut self, g: &'a LetGroup, scope: &Scope<'a>) -> Scope<'a> {
        // a name captured from an enclosing action may already have been read
        let inner = scope.push(Layer::Let(g));
        for d in &g.defs {
            match d.params.is_empty() {
                true => {
                    if self.recursion.recursive_function(d.body.id()) {
                        self.bodies.push((&d.body, inner.clone()));
                    }
                    self.visit(&d.body, &inner)
                }
                false => {
                    let at = inner.push(Layer::Parameters(d.body.id()));
                    self.bodies.push((&d.body, at.clone()));
                    self.visit(&d.body, &at);
                }
            }
        }
        inner
    }

    fn visit(&mut self, e: &'a Expr, scope: &Scope<'a>) {
        match &e.kind {
            ExprKind::Eq(l, r) => self.assigned(l, Given::Value, r, scope),
            ExprKind::In(l, r) => self.assigned(l, Given::Part, r, scope),
            ExprKind::Builtin(BuiltinId::Subseteq, args) => {
                if let [l, r] = args.as_slice() {
                    self.assigned(l, Given::Part, r, scope);
                }
            }
            ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) => {
                for a in args {
                    match scan_target(self.input, a, self.assignment, scope) {
                        AliasTarget::Variable(v) => self.escaped[v.index()] = true,
                        AliasTarget::Argument | AliasTarget::Unresolved(_) => self.indirect = true,
                        AliasTarget::Apart(..) | AliasTarget::NotAVariable => {}
                    }
                    if let AliasTarget::Variable(v) =
                        scan_target(self.input, a, Assignment::Init, scope)
                    {
                        self.named.push(v);
                    }
                }
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Call(op, args) => {
                self.passes(self.input.program.ops[*op].body.id(), args, scope);
                self.operator(*op);
            }
            ExprKind::OpRef(op) => {
                let def = &self.input.program.ops[*op];
                self.hides(def.body.id(), def.params.len());
                self.operator(*op);
            }
            ExprKind::CallLocal(slot, args) => {
                if let Some(def) = scope.definition(*slot) {
                    self.passes(def.body.id(), args, scope);
                }
            }
            ExprKind::Local(slot) => {
                if let Some(def) = scope.definition(*slot) {
                    self.hides(def.body.id(), def.params.len());
                }
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Let(g, body) => {
                let inner = self.group(g, scope);
                self.visit(body, &inner);
            }
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                binds.iter().for_each(|b| self.visit(&b.set, scope));
                self.visit(body, &bound(scope, binds));
            }
            ExprKind::FuncCons(binds, body) => {
                binds.iter().for_each(|b| self.visit(&b.set, scope));
                let inner = keyed(scope, binds);
                self.visit(body, &inner);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, scope);
                self.visit(body, &scope.members(b, scope));
            }
            ExprKind::Lambda(l) => {
                self.hides(l.body.id(), l.params as usize);
                self.visit(&l.body, &scope.push(Layer::Parameters(l.body.id())));
            }
            ExprKind::Except(f, ups) => {
                self.visit(f, scope);
                for u in ExceptUpdate::walk(f, ups) {
                    for el in u.path {
                        if let PathEl::Idx(ix) = el {
                            ix.iter().for_each(|i| self.visit(i, scope));
                        }
                    }
                    self.visit(u.value, &scope.updated(u));
                }
            }
            _ => e.each_child(&mut |c| self.visit(c, scope)),
        }
    }
}
