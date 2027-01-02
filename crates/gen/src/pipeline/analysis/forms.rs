//! How TLC holds the sets a model writes, read from syntax and configured value forms
//!
//! TLC computes some sets at once and keeps others lazily, and a set it keeps lists its
//! members in an order of its own, repeats included. A definition, an argument and a LET
//! name are followed to the expression they stand for; a state variable or a value taken out
//! of one is a set TLC computed only where every assignment to it writes such sets. What the
//! syntax does not tell is [`SetClass::Unknown`], never a guess. Domains and intersections
//! link different properties of variables and parameters, so the scan settles all the
//! properties together before specialization reads any of them

mod calls;
mod class;
mod frozen;
mod kinds;
mod scope;
mod settle;
mod sorts;
mod variables;

use std::cell::Cell;
use std::rc::Rc;

use calls::Calls;
use frozen::ConstProps;
pub(super) use frozen::is_closed_const_expr;
use scope::{Holders, Slots};
use warpspec_sema::alias::Local;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, LetGroup, Literal, LocalSlot, OpId, PathEl, VarId,
};
use warpspec_sema::startup::CompilerInput;

use super::super::core_ir::{SetOp, Sort};
use super::callgraph::kept;
use super::effects::EffectFacts;

pub(crate) use calls::same_call;
use class::Operands;
pub(crate) use class::{Basis, SetClass, UnionOrder, ValueClass};
pub(crate) use kinds::{FuncKind, GraphKeys};
pub(crate) use scope::FormScope;
pub(crate) use sorts::{AssignedSorts, SlotSorts};
pub(crate) use variables::{Assignment, Given, scan_target};
pub(super) use variables::{disorders, variables};

/// How many names and calls a form is followed through
const DEPTH: u32 = 256;

/// How many nodes one question about a form may visit, since arguments used more than once
/// are followed at each use
const STEPS: u32 = 1 << 14;

/// Structured set representation resolved through transparent definitions, LET bindings,
/// labels, pure calls, and frozen initial bindings by the single owner in this module
pub(crate) enum SetForm<'a, F> {
    /// A shared function can expose its graph instead of the original bound.
    SharedDomain,
    /// `DOMAIN` of the function startup kept for the definition `op`: `source` until TLC builds
    /// it, and the keys of its graph, the value of `expr`, from then on
    KeptDomain {
        op: OpId,
        expr: &'a Expr,
        frames: F,
        source: Box<SetForm<'a, F>>,
    },
    /// `Nat`
    Nat,
    /// `Int`
    Int,
    /// `STRING`
    Strings,
    /// `lo..hi`
    Interval {
        whole: &'a Expr,
        lo: &'a Expr,
        hi: &'a Expr,
        frames: F,
    },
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
    /// `UNION {S1, ..., Sn}` TLC keeps lazily, as one of the sets is no `SetEnumValue`, with
    /// the form of each. It tests them in the order of the normalized enumeration
    BigUnion {
        sets: &'a [Expr],
        parts: Vec<SetForm<'a, F>>,
        frames: F,
    },
    /// A lazy intersection whose operands are tested in order
    Intersect(Box<SetForm<'a, F>>, Box<SetForm<'a, F>>),
    /// A lazy difference whose operands are tested in order
    Difference(Box<SetForm<'a, F>>, Box<SetForm<'a, F>>),
    /// An operation or filter of operands that may be no set
    IfSets(Box<IfSets<'a, F>>),
    /// `{x \in base : pred}` over a proven lazy base
    Filter {
        base: Box<SetForm<'a, F>>,
        pred: &'a Expr,
        frames: F,
    },
    /// A set read from a state TLC fingerprinted, which listed it where it was a filter: a member
    /// is tested against its members, though the set still combines as TLC built it
    Converted { expr: &'a Expr, frames: F },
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

/// A set TLC holds as `class` says only where the operands that class rests on are sets. It
/// keeps it as `lazy` otherwise
pub(crate) struct IfSets<'a, F> {
    pub lazy: LazySet<'a, F>,
    /// The set, or the name that stands for it
    pub expr: &'a Expr,
    pub frames: F,
    pub class: SetClass,
    /// Whether evaluating it lazily gives it a source of its own
    pub fresh: bool,
}

/// What TLC keeps of a set it does not compute
pub(crate) enum LazySet<'a, F> {
    /// The operands in written order
    Operation(SetOp, [SetForm<'a, F>; 2]),
    /// `{x \in base : pred}`
    Filter {
        base: SetForm<'a, F>,
        pred: &'a Expr,
        frames: F,
    },
    /// `UNION {S1, ..., Sn}`
    BigUnion {
        sets: &'a [Expr],
        parts: Vec<SetForm<'a, F>>,
        frames: F,
    },
}

impl<'a, F> LazySet<'a, F> {
    fn parts(&self) -> &[SetForm<'a, F>] {
        match self {
            Self::Operation(_, parts) => parts,
            Self::Filter { base, .. } => std::slice::from_ref(base),
            Self::BigUnion { parts, .. } => parts,
        }
    }
}

/// The parts of a lazy set. TLC compares two of one class by these alone
pub(crate) enum LazyParts<T> {
    /// A `SubsetValue`
    Subset(T),
    /// A `SetOfFcnsValue`, its domain and range
    Functions([T; 2]),
    /// A `SetOfTuplesValue`
    Tuples(Vec<T>),
    /// A `SetOfRcdsValue`, its fields as written
    Records(Vec<(warpspec_sema::hir::Name, T)>),
}

impl<'a, F> SetForm<'a, F> {
    /// Whether testing membership in this form may enter a powerset or an opaque non-reducible set
    pub(crate) fn tests_subsets(&self) -> bool {
        match self {
            Self::Nat
            | Self::Int
            | Self::Strings
            | Self::Interval { .. }
            | Self::Converted { .. } => false,
            Self::SharedDomain | Self::Subset(_) | Self::BigUnionProduct { .. } => true,
            Self::Sequences(base) | Self::Sourced(base) | Self::KeptDomain { source: base, .. } => {
                base.tests_subsets()
            }
            Self::FuncSet(d, r) | Self::Intersect(d, r) | Self::Difference(d, r) => {
                d.tests_subsets() || r.tests_subsets()
            }
            Self::RecordSet(fields) => fields.iter().any(|(_, s)| s.tests_subsets()),
            Self::Product(parts) | Self::Union { parts, .. } | Self::BigUnion { parts, .. } => {
                parts.iter().any(Self::tests_subsets)
            }
            Self::IfSets(form) => form.lazy.parts().iter().any(Self::tests_subsets),
            Self::Filter { base, .. } => base.tests_subsets(),
            Self::Value { class, .. } => class.reduces() != Some(true),
        }
    }

    /// The parts TLC keeps this set by, where it keeps it lazily as a set of its own class and
    /// each part is a value
    pub(crate) fn lazy_parts(self) -> Option<LazyParts<(&'a Expr, F)>> {
        let value = |form: Self| match form {
            Self::Value { expr, frames, .. } | Self::Converted { expr, frames } => {
                Some((expr, frames))
            }
            Self::Interval { whole, frames, .. } => Some((whole, frames)),
            Self::Sourced(_)
            | Self::SharedDomain
            | Self::KeptDomain { .. }
            | Self::Nat
            | Self::Int
            | Self::Strings
            | Self::Sequences(_)
            | Self::Subset(_)
            | Self::FuncSet(..)
            | Self::RecordSet(_)
            | Self::Product(_)
            | Self::Union { .. }
            | Self::BigUnion { .. }
            | Self::Intersect(..)
            | Self::Difference(..)
            | Self::IfSets(_)
            | Self::Filter { .. }
            | Self::BigUnionProduct { .. } => None,
        };
        match self {
            Self::Sourced(inner) | Self::KeptDomain { source: inner, .. } => inner.lazy_parts(),
            Self::Subset(base) => value(*base).map(LazyParts::Subset),
            Self::FuncSet(d, r) => Some(LazyParts::Functions([value(*d)?, value(*r)?])),
            Self::Product(parts) => (parts.into_iter().map(value))
                .collect::<Option<_>>()
                .map(LazyParts::Tuples),
            Self::RecordSet(fields) => (fields.into_iter())
                .map(|(name, form)| Some((name, value(form)?)))
                .collect::<Option<_>>()
                .map(LazyParts::Records),
            Self::SharedDomain
            | Self::Nat
            | Self::Int
            | Self::Strings
            | Self::Interval { .. }
            | Self::Sequences(_)
            | Self::Union { .. }
            | Self::BigUnion { .. }
            | Self::Intersect(..)
            | Self::Difference(..)
            | Self::IfSets(_)
            | Self::Filter { .. }
            | Self::BigUnionProduct { .. }
            | Self::Converted { .. }
            | Self::Value { .. } => None,
        }
    }

    /// Visits every frame captured by this form so a caller can register untracked frames
    pub(crate) fn for_each_frame(&self, f: &mut impl FnMut(&F)) {
        match self {
            Self::SharedDomain | Self::Nat | Self::Int | Self::Strings => {}
            Self::Interval { frames, .. }
            | Self::BigUnionProduct { frames, .. }
            | Self::Converted { frames, .. }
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
            Self::BigUnion { parts, frames, .. } => {
                for s in parts {
                    s.for_each_frame(f);
                }
                f(frames);
            }
            Self::KeptDomain {
                source: base,
                frames,
                ..
            }
            | Self::Filter { base, frames, .. } => {
                base.for_each_frame(f);
                f(frames);
            }
            Self::IfSets(form) => {
                form.lazy.parts().iter().for_each(|p| p.for_each_frame(f));
                match &form.lazy {
                    LazySet::Operation(..) => {}
                    LazySet::Filter { frames, .. } | LazySet::BigUnion { frames, .. } => f(frames),
                }
                f(&form.frames);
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
    /// `UnionValue`
    BigUnion,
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

/// One EXCEPT clause and the function TLC selects from before it binds `@`
#[derive(Clone, Copy)]
pub(crate) struct ExceptUpdate<'a> {
    pub(crate) base: &'a Expr,
    pub(crate) earlier: &'a [(Vec<PathEl>, Expr)],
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

    /// The function the clause selects from: one value and the clauses already applied to it
    pub(crate) fn before(&self) -> (&'a Expr, &'a [(Vec<PathEl>, Expr)]) {
        (self.base, self.earlier)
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
pub(crate) trait ShapeFrames<'a>: Clone + 'a {
    /// Where the innermost frame is held, which tells it from every other held frame
    fn address(&self) -> usize;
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
    /// [`ShapeFrames::origin`] even where the value holds no set, which settles no question
    /// about the functions in it
    fn source(&self, slot: LocalSlot) -> Origin<'a, Self> {
        self.origin(slot)
    }
    /// Whether the evaluated value's sort admits no function anywhere
    fn functionless(&self, _slot: LocalSlot) -> bool {
        false
    }
    /// How TLC represents the function `slot` was given, where evaluating it proved that
    fn func_kind(&self, _slot: LocalSlot) -> Option<FuncKind> {
        None
    }
    /// The sort of the value `slot` was given
    fn sort(&self, _slot: LocalSlot) -> Option<Sort> {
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
    /// Captured action-split constant values whose shape properties were inspected directly
    Constant(ConstProps),
    /// It is a member of a set, or a part of one
    MemberOf(&'a Expr, F),
    /// It is the value of an expression
    ValueOf(&'a Expr, F),
    /// It is the value selected by an EXCEPT clause
    PartOf(ExceptUpdate<'a>, F),
    /// It is parameter `.1` of the definition with body `.0`
    Parameter(ExprId, u32),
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
    /// [`Asked::Computed`], but for filters, which TLC lists when it fingerprints a state that
    /// holds the value. A read of a state it has not fingerprinted may still find one unlisted
    Listable,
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
    /// TLC holds no function in it, in a key or in an entry, in this class
    Without(HeldClass),
    /// Every function in it converts to the empty record under `toRcd()` when empty (never an
    /// interval-domain function `[i \in a..b |-> ...]`)
    NonInterval,
    /// [`Asked::NonInterval`], and testing a key of the kind of its keys fails for no function in
    /// it, whether TLC has built that function or not
    Alike,
    /// TLC holds no set in it by a predicate it has yet to test, so a test of a member
    /// evaluates nothing the spec says of that member
    Unfiltered,
}

/// A class TLC may hold a function in, which the values do not tell from another
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeldClass {
    /// A `RecordValue`
    Record,
    /// An `FcnRcdValue` on strings
    OnStrings,
    /// An `FcnRcdValue` on `1..n`
    OnIndices,
    /// A `TupleValue`
    Tuple,
    /// An `FcnRcdValue` on a domain that is no interval, and is empty or has an integer
    OnList,
}

/// What the assignments of the search say of each variable, or of a single witness value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VarForms<T = Holders> {
    unique: T,
    few_repeats: T,
    empty_reduced: T,
    computed: T,
    listable: T,
    keyed: T,
    built: T,
    graph: T,
    whole_key: T,
    tuples: T,
    listed: T,
    records: T,
    enum_sets: T,
    non_interval: T,
    alike: T,
    no_record: T,
    not_on_strings: T,
    not_on_indices: T,
    no_tuple: T,
    not_on_list: T,
    /// Whether a function may hold its keys out of order
    disorders: bool,
    unfiltered: T,
}

impl<T> VarForms<T> {
    fn from_fn(f: impl Fn(Asked) -> T) -> Self {
        Self {
            unique: f(Asked::Unique),
            few_repeats: f(Asked::FewRepeats),
            empty_reduced: f(Asked::EmptyReduced),
            computed: f(Asked::Computed),
            listable: f(Asked::Listable),
            keyed: f(Asked::Keyed),
            built: f(Asked::Built),
            graph: f(Asked::Graph),
            whole_key: f(Asked::WholeKey),
            tuples: f(Asked::Tuples),
            listed: f(Asked::Listed),
            records: f(Asked::Records),
            enum_sets: f(Asked::EnumSets),
            non_interval: f(Asked::NonInterval),
            alike: f(Asked::Alike),
            no_record: f(Asked::Without(HeldClass::Record)),
            not_on_strings: f(Asked::Without(HeldClass::OnStrings)),
            not_on_indices: f(Asked::Without(HeldClass::OnIndices)),
            no_tuple: f(Asked::Without(HeldClass::Tuple)),
            not_on_list: f(Asked::Without(HeldClass::OnList)),
            disorders: true,
            unfiltered: f(Asked::Unfiltered),
        }
    }

    fn of(&self, asked: Asked) -> &T {
        match asked {
            Asked::Unique => &self.unique,
            Asked::FewRepeats => &self.few_repeats,
            Asked::EmptyReduced => &self.empty_reduced,
            Asked::Computed => &self.computed,
            Asked::Listable => &self.listable,
            Asked::Keyed => &self.keyed,
            Asked::Built => &self.built,
            Asked::Graph => &self.graph,
            Asked::WholeKey => &self.whole_key,
            Asked::Tuples => &self.tuples,
            Asked::Listed => &self.listed,
            Asked::Records => &self.records,
            Asked::EnumSets => &self.enum_sets,
            Asked::NonInterval => &self.non_interval,
            Asked::Alike => &self.alike,
            Asked::Without(HeldClass::Record) => &self.no_record,
            Asked::Without(HeldClass::OnStrings) => &self.not_on_strings,
            Asked::Without(HeldClass::OnIndices) => &self.not_on_indices,
            Asked::Without(HeldClass::Tuple) => &self.no_tuple,
            Asked::Without(HeldClass::OnList) => &self.not_on_list,
            Asked::Unfiltered => &self.unfiltered,
        }
    }
}

/// Facts about one assigned value, including every set nested inside it
pub(crate) type ValueForm = VarForms<bool>;

/// The primed slots on the current ENABLED path, independent of Init and Next
pub(crate) trait WitnessForms {
    fn assigned_form(&self, v: VarId) -> Option<ValueForm>;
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

/// The class of the value `e` evaluates to in `frames`
pub(crate) fn value_class<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    vars: FormScope<'_>,
    frozen: Option<&FrozenVars<'a>>,
    e: &'a Expr,
    frames: &F,
) -> ValueClass {
    Forms::new(input, vars, frozen, Asked::Computed).value_class(e, frames, DEPTH)
}

/// Whether TLC constructs the constant `function` without computing an entry, as it does where
/// it keeps the set of one of the bounds lazily
pub(super) fn constructed_unbuilt(
    input: &CompilerInput<'_>,
    vars: FormScope<'_>,
    function: &Expr,
) -> bool {
    match &function.kind {
        ExprKind::Label(x) => constructed_unbuilt(input, vars, x),
        ExprKind::FuncCons(binds, _) => binds.iter().any(|b| {
            let forms = Forms::new(input, vars, None, Asked::Computed);
            (forms.class(&b.set, &scope::Scope::global(), DEPTH)).reduces() == Some(false)
        }),
        _ => false,
    }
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
            ExprKind::Fresh(f) if !vars.reads_apart(f) => cur = &f.sub,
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

impl<F> SetForm<'_, F> {
    /// Whether TLC tests a member by another rule once it lists the set: a filter in it that it
    /// can list tests its predicate no more
    fn may_be_listed(&self) -> bool {
        match self {
            // TLC lists the domain once it builds the function
            Self::KeptDomain { .. } => true,
            Self::Filter { base, .. } => !base.endless() || base.may_be_listed(),
            Self::Sequences(s) | Self::Subset(s) | Self::Sourced(s) => s.may_be_listed(),
            Self::FuncSet(a, b) | Self::Intersect(a, b) | Self::Difference(a, b) => {
                a.may_be_listed() || b.may_be_listed()
            }
            Self::RecordSet(fields) => fields.iter().any(|(_, s)| s.may_be_listed()),
            Self::Product(parts) | Self::Union { parts, .. } | Self::BigUnion { parts, .. } => {
                parts.iter().any(Self::may_be_listed)
            }
            Self::IfSets(form) => match &form.lazy {
                LazySet::Operation(_, parts) => parts.iter().any(Self::may_be_listed),
                LazySet::Filter { base, .. } => !base.endless() || base.may_be_listed(),
                LazySet::BigUnion { parts, .. } => parts.iter().any(Self::may_be_listed),
            },
            Self::SharedDomain
            | Self::Nat
            | Self::Int
            | Self::Strings
            | Self::Interval { .. }
            | Self::Converted { .. }
            | Self::BigUnionProduct { .. }
            | Self::Value { .. } => false,
        }
    }

    /// Whether TLC can list no set of this form, and fails wherever it needs the members
    fn endless(&self) -> bool {
        match self {
            Self::Nat | Self::Int | Self::Strings | Self::Sequences(_) => true,
            Self::Filter { base, .. } => base.endless(),
            Self::Subset(s) | Self::Sourced(s) | Self::KeptDomain { source: s, .. } => s.endless(),
            Self::FuncSet(_, range) => range.endless(),
            Self::RecordSet(fields) => fields.iter().any(|(_, s)| s.endless()),
            Self::Product(parts) => parts.iter().any(Self::endless),
            Self::SharedDomain
            | Self::Interval { .. }
            | Self::BigUnion { .. }
            | Self::IfSets(_)
            | Self::Union { .. }
            | Self::Intersect(..)
            | Self::Difference(..)
            | Self::Converted { .. }
            | Self::BigUnionProduct { .. }
            | Self::Value { .. } => false,
        }
    }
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
    calls: Rc<Calls<'a>>,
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
            // an assignment to a frozen variable can give it another value
            frozen: if matches!(vars.slots, Slots::Primed(..)) || vars.walked.is_some() {
                None
            } else {
                frozen
            },
            asked,
            steps: Cell::new(STEPS),
            calls: Rc::default(),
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
            ExprKind::Fresh(f) if !self.vars.reads_apart(f) => Some((&f.sub, frames.clone())),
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
            // Init built the value that a frozen variable keeps, whatever reads it now
            ExprKind::Var(_) => FunctionTarget::Reduce,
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
            calls: self.calls.clone(),
            ..*self
        };
        let result = query(&inner);
        self.steps.set(inner.steps.get());
        result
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
            if class.reduces() != Some(true) && self.vars.lists_kept(self.input, expr, &at) {
                return SetForm::Converted { expr, frames: at };
            }
            SetForm::Value {
                expr,
                frames: at,
                class,
            }
        };
        let Some(next) = self.next(depth) else {
            return value(e, frames.clone());
        };
        // a set TLC computes at once is the value of its name, which is evaluated once
        let named = |form: SetForm<'a, F>| match form {
            SetForm::Value { .. } => value(e, frames.clone()),
            SetForm::IfSets(form) => SetForm::IfSets(Box::new(IfSets {
                expr: e,
                frames: frames.clone(),
                ..*form
            })),
            form => form,
        };
        let sourced = |inner: SetForm<'a, F>| match fresh {
            true => SetForm::Sourced(Box::new(inner)),
            false => inner,
        };
        match &e.kind {
            ExprKind::Label(x) => self.inspect(x, effects, frames, fresh, next),
            ExprKind::Fresh(f) if !self.vars.reads_apart(f) => {
                self.inspect(&f.sub, effects, frames, fresh, next)
            }
            ExprKind::Let(g, body) => {
                let inner = frames.let_group(g);
                named(self.inspect(body, effects, &inner, fresh, next))
            }
            ExprKind::Local(slot) => match frames.alias(*slot) {
                Some((x, at)) if !effects.at(x.id()).any() => {
                    named(self.inspect(x, effects, &at, fresh, next))
                }
                _ => value(e, frames.clone()),
            },
            ExprKind::Var(_) if self.vars.lists_kept(self.input, e, frames) => {
                value(e, frames.clone())
            }
            ExprKind::Var(v) => match self.frozen.and_then(|f| f.init_expr(*v)) {
                Some(rhs) if !effects.at(rhs.id()).any() => {
                    // a frozen state variable was built in Init and carries no replay source
                    named(self.inspect(rhs, effects, &F::global(), false, next))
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
                    // the one value every use shares is listed by whichever use needs its
                    // members first
                    form if kept && form.may_be_listed() => value(e, frames.clone()),
                    form => named(form),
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
            ExprKind::Builtin(B::Range, args) if args.len() == 2 => SetForm::Interval {
                whole: e,
                lo: &args[0],
                hi: &args[1],
                frames: frames.clone(),
            },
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
                self.inspect_operation((SetOp::Union, e), args, effects, frames, fresh, next)
            }
            ExprKind::Builtin(B::Intersect, args) if args.len() == 2 => {
                self.inspect_operation((SetOp::Intersect, e), args, effects, frames, fresh, next)
            }
            ExprKind::Builtin(B::SetMinus, args) if args.len() == 2 => {
                self.inspect_operation((SetOp::Difference, e), args, effects, frames, fresh, next)
            }
            ExprKind::Builtin(B::BigUnion, args) if args.len() == 1 => {
                let listed = self.value_class(e, frames, next);
                if listed.always_reduces() {
                    return SetForm::Value {
                        expr: e,
                        frames: frames.clone(),
                        class: listed.class,
                    };
                }
                if let Some((arg, arg_env)) =
                    unwrap_set(self.input, self.vars, effects, &args[0], frames)
                {
                    if let ExprKind::SetEnum(xs) = &arg.kind
                        && let [single] = xs.as_slice()
                    {
                        let inner = self.inspect(single, effects, &arg_env, false, next);
                        match inner {
                            SetForm::Value { .. } => {}
                            SetForm::IfSets(form) => {
                                return named(SetForm::IfSets(Box::new(IfSets { fresh, ..*form })));
                            }
                            inner => return sourced(inner),
                        }
                    }
                    if let ExprKind::SetEnum(xs) = &arg.kind
                        && xs.len() > 1
                        && !effects.at(e.id()).any()
                    {
                        let parts = |s: &Self| {
                            xs.iter()
                                .map(|x| s.inspect(x, effects, &arg_env, false, next))
                                .collect()
                        };
                        if self.keeps_union(arg, &arg_env, next) {
                            return sourced(SetForm::BigUnion {
                                sets: xs,
                                parts: parts(self),
                                frames: arg_env,
                            });
                        }
                        if self.may_keep_union(xs, &arg_env, next) {
                            return SetForm::IfSets(Box::new(IfSets {
                                lazy: LazySet::BigUnion {
                                    sets: xs,
                                    parts: parts(self),
                                    frames: arg_env,
                                },
                                expr: e,
                                frames: frames.clone(),
                                class: self.class(e, frames, next),
                                fresh,
                            }));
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
            ExprKind::Builtin(B::Domain, args) if args.len() == 1 => {
                let source = match self.domain_source(&args[0], effects, frames, next) {
                    Some(SetForm::IfSets(form)) => {
                        named(SetForm::IfSets(Box::new(IfSets { fresh, ..*form })))
                    }
                    Some(form) => sourced(form),
                    None => return value(e, frames.clone()),
                };
                match self.vars.kept.definition(&args[0]) {
                    Some(op) => SetForm::KeptDomain {
                        op,
                        expr: e,
                        frames: frames.clone(),
                        source: Box::new(source),
                    },
                    None => source,
                }
            }
            ExprKind::SetFilter(b, p)
                if !b.tuple && self.lazy_unless_empty(&b.set, frames, next) =>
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
            ExprKind::SetFilter(b, p) if !b.tuple && !effects.at(e.id()).any() => {
                let base = self.value_class(&b.set, frames, next);
                if base.class.reduces() != Some(true) || base.always_reduces() {
                    return value(e, frames.clone());
                }
                SetForm::IfSets(Box::new(IfSets {
                    lazy: LazySet::Filter {
                        base: self.inspect(&b.set, effects, frames, fresh, next),
                        pred: p,
                        frames: frames.clone(),
                    },
                    expr: e,
                    frames: frames.clone(),
                    class: self.class(e, frames, depth),
                    fresh: false,
                }))
            }
            _ => value(e, frames.clone()),
        }
    }

    /// The form of `args` combined by the set operation `e`
    fn inspect_operation<F: ShapeFrames<'a>>(
        &self,
        (op, e): (SetOp, &'a Expr),
        args: &'a [Expr],
        effects: &EffectFacts,
        frames: &F,
        fresh: bool,
        depth: u32,
    ) -> SetForm<'a, F> {
        let [a, b] = [&args[0], &args[1]];
        let classes = [a, b].map(|x| self.value_class(x, frames, depth));
        let operands = Operands::of(op, classes);
        let class = self.class(e, frames, depth);
        let parts = || [a, b].map(|x| self.inspect(x, effects, frames, false, depth));
        // testing the operands evaluates them once more than computing the operation does
        if operands == Operands::ToTest && !effects.at(e.id()).any() {
            return SetForm::IfSets(Box::new(IfSets {
                lazy: LazySet::Operation(op, parts()),
                expr: e,
                frames: frames.clone(),
                class,
                fresh,
            }));
        }
        let sourced = |inner| match fresh {
            true => SetForm::Sourced(Box::new(inner)),
            false => inner,
        };
        match (op, class.reduces()) {
            (_, Some(true)) | (SetOp::Intersect | SetOp::Difference, None) => SetForm::Value {
                expr: e,
                frames: frames.clone(),
                class,
            },
            (SetOp::Union, known) => {
                let [left, right] = classes.map(|x| x.class.reduces());
                let order = UnionOrder::of(left, right)
                    .filter(|_| known.is_some() && operands == Operands::Settled);
                sourced(SetForm::Union {
                    order,
                    parts: parts().into(),
                })
            }
            (SetOp::Intersect, Some(false)) => {
                let [a, b] = parts().map(Box::new);
                sourced(SetForm::Intersect(a, b))
            }
            (SetOp::Difference, Some(false)) => {
                let [a, b] = parts().map(Box::new);
                sourced(SetForm::Difference(a, b))
            }
        }
    }

    fn holders(&self) -> &Holders {
        self.vars.stored.of(self.asked)
    }
}
