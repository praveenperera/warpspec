//! How TLC holds the function an expression gives

use super::super::{SearchCall, SearchGives};
use warpspec_sema::alias::Local;
use warpspec_sema::evaluation::Constructor;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal, PathEl, VarId};
use warpspec_sema::overrides::BagCheck;
use warpspec_value::canon::{CanonValue, Node};

use super::super::recursion::constant;
use super::calls::{Answer, Question};
use super::class::{Basis, SetClass, ValueClass, bound};
use super::scope::Slots;
use super::{Asked, DEPTH, ExceptUpdate, Forms, HeldClass, Inside, LazyForm, Origin, ShapeFrames};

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
    /// One ordinary bound over sets of one kind, or an enumeration. Testing a key of that kind
    /// against the lazy domain never fails, and agrees with the test of the graph
    LazyAlike,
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
            | Self::LazyAlike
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
            | Self::LazyAlike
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

    /// This once TLC has built the graph of the function
    fn converted(self) -> Self {
        match self {
            Self::Lazy | Self::LazyListed | Self::LazyAlike => Self::Listed,
            Self::LazyInterval => Self::Interval,
            Self::NonInterval => Self::BuiltNonInterval,
            Self::Unknown => Self::Built,
            Self::Tuple
            | Self::Record
            | Self::Listed
            | Self::Interval
            | Self::BuiltNonInterval
            | Self::Built
            | Self::NotFunction => self,
        }
    }

    pub(crate) fn join(self, other: Self) -> Self {
        if self == other || other == Self::NotFunction {
            return self;
        }
        if self == Self::NotFunction {
            return other;
        }
        let alike = |kind| matches!(kind, Self::Listed | Self::LazyListed | Self::LazyAlike);
        if alike(self) && alike(other) {
            return Self::LazyAlike;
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

impl<'a, 'v> Forms<'a, 'v> {
    pub(super) fn func_cons_builds<F: ShapeFrames<'a>>(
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
                .map(|b| self.value_class(&b.set, frames, depth).always_reduces()),
        )
        .builds(self.vars.target)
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
        } else if self.settled_as(Asked::Alike, e, frames, depth) {
            FuncKind::LazyAlike
        } else if self.settled_as(Asked::NonInterval, e, frames, depth) {
            FuncKind::NonInterval
        } else {
            FuncKind::Unknown
        }
    }

    /// Whether `e` reads a variable of a state TLC fingerprinted, whose functions it built
    fn reads_converted(&self, e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Var(_)) && self.vars.reads_fingerprinted(false)
    }

    /// How TLC represents the function `e` evaluates to in `frames`
    pub(super) fn func_kind<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> FuncKind {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return FuncKind::Unknown;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            let ask = || {
                let kind = |s: &Self| s.func_kind(body, &inner, next);
                Answer::Kind(self.through_alias(e, body, frames, kind))
            };
            let kind = match self.remembered(Question::FuncKind, (e, body), frames, next, ask) {
                Answer::Kind(kind) => kind,
                Answer::Class(_) | Answer::Holds(_) => FuncKind::Unknown,
            };
            return match self.reads_converted(e) {
                true => kind.converted(),
                false => kind,
            };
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
                let stays_lazy = self.vars.target
                    == warpspec_sema::evaluation::FunctionTarget::KeepLazy
                    || self.vars.recursion.recursive_function(e.id());
                match binds.as_slice() {
                    [b] => match (built, self.value_class(&b.set, frames, next)) {
                        (
                            true,
                            ValueClass {
                                class: SetClass::Enumerated,
                                ..
                            },
                        ) => FuncKind::Listed,
                        (
                            true,
                            ValueClass {
                                class: SetClass::Interval,
                                ..
                            },
                        ) => FuncKind::Interval,
                        (
                            true,
                            ValueClass {
                                class: SetClass::Reduced,
                                ..
                            },
                        ) => FuncKind::Built,
                        (
                            false,
                            ValueClass {
                                class: SetClass::Interval,
                                basis,
                            },
                        ) if stays_lazy || basis == Basis::Set => FuncKind::LazyInterval,
                        (
                            false,
                            ValueClass {
                                class: SetClass::Enumerated,
                                basis,
                            },
                        ) if !b.tuple && (stays_lazy || basis == Basis::Set) => {
                            FuncKind::LazyListed
                        }
                        (
                            false,
                            ValueClass {
                                class: SetClass::Lazy(_),
                                ..
                            },
                        ) if !b.tuple && self.of_one_kind(&b.set, frames, next) => {
                            FuncKind::LazyAlike
                        }
                        (
                            false,
                            ValueClass {
                                class: SetClass::Lazy(_),
                                ..
                            },
                        ) => FuncKind::Lazy,
                        (
                            false,
                            ValueClass {
                                class: SetClass::Enumerated,
                                basis,
                            },
                        ) if stays_lazy || basis == Basis::Set => FuncKind::Lazy,
                        _ => FuncKind::Unknown,
                    },
                    _ if built => FuncKind::Listed,
                    _ if stays_lazy
                        || binds
                            .iter()
                            .any(|b| self.class(&b.set, frames, next).reduces() == Some(false)) =>
                    {
                        FuncKind::Lazy
                    }
                    _ => FuncKind::Unknown,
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
            ExprKind::Builtin(b, args)
                if SearchCall::of(*b, args).is_some_and(|c| c.gives == SearchGives::Rest) =>
            {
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
            ExprKind::Local(slot) => match frames.source(*slot) {
                Origin::MemberOf(set, at) => self.member_func_kind(set, &at, next),
                Origin::ValueOf(x, at) => self.func_kind(x, &at, next),
                Origin::PartOf(u, at) => {
                    let inside = Inside {
                        depth: u.path.len(),
                        path: u.path,
                    };
                    self.kind_after(u.base, u.earlier, &at, inside, next)
                }
                Origin::Settled | Origin::Constant(_) | Origin::Unknown | Origin::Parameter(..) => {
                    self.fallback_func_kind(e, frames, next)
                }
            },
            _ => self.fallback_func_kind(e, frames, next),
        }
    }

    /// How TLC represents the function reached `path_depth` applications inside `e`
    pub(super) fn func_kind_at<F: ShapeFrames<'a>>(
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
            let kind = self.through_alias(e, body, frames, |s| {
                s.func_kind_at(body, &inner, path_depth, next)
            });
            return match self.reads_converted(e) {
                true => kind.converted(),
                false => kind,
            };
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
    pub(super) fn kind_after<F: ShapeFrames<'a>>(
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
    pub(super) fn intersection_sources<F: ShapeFrames<'a>>(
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
    pub(super) fn member_func_kind<F: ShapeFrames<'a>>(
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
            let ask = || {
                let kind = |s: &Self| s.member_func_kind(body, &inner, next);
                Answer::Kind(self.through_alias(set, body, frames, kind))
            };
            let question = Question::MemberFuncKind;
            return match self.remembered(question, (set, body), frames, next, ask) {
                Answer::Kind(kind) => kind,
                Answer::Class(_) | Answer::Holds(_) => FuncKind::Unknown,
            };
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

    /// The class of a value taken out of another one. What is asked of every set in a value
    /// holds of one that is no set too, so only its sort tells that it is one
    pub(super) fn held<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> ValueClass {
        let class = if self.subset_member(e, frames, depth)
            || self.settled_as(Asked::EnumSets, e, frames, depth)
        {
            SetClass::Enumerated
        } else if self.settled_as(Asked::Computed, e, frames, depth) {
            SetClass::Reduced
        } else {
            SetClass::Unknown
        };
        let basis = match class.reduces().is_some() && self.only_sets(e, frames, depth) {
            true => Basis::Set,
            false => Basis::IfSet,
        };
        ValueClass { class, basis }
    }

    /// Whether `e` is a member TLC takes from a `SUBSET`. It builds each one as a new
    /// enumeration of the base's normalized members, however it holds those members
    fn subset_member<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let class = match &e.kind {
            ExprKind::Choose(b, _) => self.class(&b.set, frames, next),
            ExprKind::Local(slot) => match frames.origin(*slot) {
                Origin::MemberOf(set, at) => self.class(set, &at, next),
                Origin::ValueOf(x, at) => return self.subset_member(x, &at, next),
                Origin::Unknown
                | Origin::Settled
                | Origin::Constant(_)
                | Origin::PartOf(..)
                | Origin::Parameter(..) => return false,
            },
            _ => return false,
        };
        class == SetClass::Lazy(LazyForm::Subset)
    }

    /// The value of a literal or a name for a constant
    pub(super) fn written(&self, x: &'a Expr) -> Option<CanonValue> {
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

    pub(super) fn receiver<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, next: u32) -> bool {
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
            ExprKind::Prime(x) if matches!(self.vars.slots, Slots::Stored) => {
                self.in_successor(|s| s.settled(x, frames, next))
            }
            ExprKind::Local(slot) if frames.functionless(*slot) => true,
            ExprKind::Local(slot) => match frames.source(*slot) {
                Origin::Parameter(body, i) => !self.holders().lost.contains(&(body, i)),
                Origin::MemberOf(set, at) => self.settled_parts(set, &at, next),
                Origin::ValueOf(x, at) => self.settled(x, &at, next),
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

    /// Whether TLC holds no function it builds on the set `keys` in `class`
    pub(super) fn keeps_out_of<F: ShapeFrames<'a>>(
        &self,
        class: HeldClass,
        keys: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        match class {
            HeldClass::Record | HeldClass::Tuple => true,
            HeldClass::OnStrings | HeldClass::OnIndices => {
                self.lacks_keys_of(class, (keys, false), frames, depth)
            }
            HeldClass::OnList => {
                self.class(keys, frames, depth) == SetClass::Interval
                    || self.never_empty(keys, frames, depth)
                        && self.lacks_keys_of(class, (keys, false), frames, depth)
            }
        }
    }

    /// Whether the set `e` has a member
    fn never_empty<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some(set) = constant(self.input, e) {
            return matches!(set.node(), Node::Set(xs) | Node::Unsorted(xs) if !xs.is_empty());
        }
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.never_empty(body, &inner, next);
        }
        match &e.kind {
            ExprKind::SetEnum(xs) => !xs.is_empty(),
            ExprKind::SetMap(_, binds) => {
                binds.iter().all(|b| self.never_empty(&b.set, frames, next))
            }
            ExprKind::Builtin(BuiltinId::Boolean | BuiltinId::Subset, _) => true,
            ExprKind::Builtin(BuiltinId::Union, xs) => {
                xs.iter().any(|x| self.never_empty(x, frames, next))
            }
            _ => false,
        }
    }

    /// Whether a function with this key is none of `class`
    fn is_key_out(class: HeldClass, key: &CanonValue) -> bool {
        match class {
            HeldClass::Record | HeldClass::Tuple => true,
            HeldClass::OnStrings => !matches!(key.node(), Node::Str(_)),
            // a nonempty sequence has the key 1
            HeldClass::OnIndices => !matches!(key.node(), Node::Int(1)),
            HeldClass::OnList => !matches!(key.node(), Node::Int(_)),
        }
    }

    /// Whether the set `keys` has no member that would put a function on it in `class`, nor,
    /// where `split`, a member a name may stand for a part of
    fn lacks_keys_of<F: ShapeFrames<'a>>(
        &self,
        class: HeldClass,
        (keys, split): (&'a Expr, bool),
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        let of = |x: &'a Expr| self.lacks_keys_of(class, (x, split), frames, next);
        if let Some(keys) = constant(self.input, keys) {
            return match keys.node() {
                Node::Set(xs) | Node::Unsorted(xs) => (xs.iter()).all(|x| {
                    Self::is_key_out(class, x)
                        && !(split
                            && matches!(x.node(), Node::Seq(_) | Node::Rec(_) | Node::Fun(_)))
                }),
                _ => true,
            };
        }
        if let Some((body, inner)) = self.follow(keys, frames) {
            return self.lacks_keys_of(class, (body, split), &inner, next);
        }
        let key = |x: &'a Expr, frames: &F| {
            self.key_kept_out(class, x, frames)
                && !(split && self.resolve(x, frames).is_none_or(|(x, _)| !is_atom(x)))
        };
        match &keys.kind {
            ExprKind::SetEnum(xs) => xs.iter().all(|x| key(x, frames)),
            ExprKind::SetMap(body, binds) => key(body, &bound(frames, binds)),
            ExprKind::SetFilter(b, _) => of(&b.set),
            ExprKind::Product(_) | ExprKind::RecordSet(_) | ExprKind::FuncSet(..) => !split,
            ExprKind::If(_, a, b) => of(a) && of(b),
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (BuiltinId::Range | BuiltinId::Nat | BuiltinId::IntSet, _) => {
                    class == HeldClass::OnStrings
                }
                (BuiltinId::Boolean | BuiltinId::Subset, _) => true,
                (BuiltinId::Seq, _) => !split,
                (BuiltinId::Union, [a, b]) => of(a) && of(b),
                (BuiltinId::Intersect, [a, b]) => of(a) || of(b),
                (BuiltinId::SetMinus, [a, _]) => of(a),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether TLC holds no function it builds on the one key `key` in `class`
    pub(super) fn key_kept_out<F: ShapeFrames<'a>>(
        &self,
        class: HeldClass,
        key: &'a Expr,
        frames: &F,
    ) -> bool {
        if matches!(class, HeldClass::Record | HeldClass::Tuple) {
            return true;
        }
        let Some((key, at)) = self.resolve(key, frames) else {
            return false;
        };
        let no_integer = class == HeldClass::OnStrings;
        match &key.kind {
            ExprKind::Lit(Literal::Str(_)) => class != HeldClass::OnStrings,
            ExprKind::Lit(Literal::Int(i)) => {
                no_integer || class == HeldClass::OnIndices && *i != 1
            }
            ExprKind::Lit(Literal::Bool(_))
            | ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::SetEnum(_)
            | ExprKind::SetMap(..)
            | ExprKind::SetFilter(..)
            | ExprKind::FuncCons(..) => true,
            ExprKind::Builtin(
                BuiltinId::Plus
                | BuiltinId::Minus
                | BuiltinId::Times
                | BuiltinId::Div
                | BuiltinId::Mod
                | BuiltinId::Neg
                | BuiltinId::Len
                | BuiltinId::Cardinality,
                _,
            ) => no_integer,
            ExprKind::Const(c) => (self.input.startup.cfg.get(c.index()))
                .and_then(|v| v.as_ref().ok())
                .is_some_and(|v| Self::is_key_out(class, v)),
            ExprKind::Local(slot) => match at.source(*slot) {
                Origin::MemberOf(set, outer) => {
                    self.lacks_keys_of(class, (set, true), &outer, DEPTH)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// The expression the names and calls of `e` stand for
    fn resolve<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F) -> Option<(&'a Expr, F)> {
        let mut at = (e, frames.clone());
        for _ in 0..DEPTH {
            match self.follow(at.0, &at.1) {
                Some(next) => at = next,
                None => return Some(at),
            }
        }
        None
    }

    /// Whether no function on `keys` is one TLA+ calls a sequence
    pub(super) fn no_sequence(&self, keys: &Expr) -> bool {
        let one = |x: &CanonValue| matches!(x.node(), Node::Int(1));
        constant(self.input, keys)
            .is_some_and(|k| matches!(k.node(), Node::Set(xs) if !xs.iter().any(one)))
    }
}

/// Whether the syntax shows that `e` gives no function
fn is_atom(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Lit(_) | ExprKind::SetEnum(_) | ExprKind::SetMap(..) | ExprKind::SetFilter(..)
    )
}
