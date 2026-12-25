//! What later passes may know of a check before any of it is specialized
//!
//! [`analyze`] reads the resolved program, the check plan and the canonical startup values.
//! It gives two kinds of answer that never mix:
//!
//! - [`ProgramFacts`] hold of every run: what the syntax says of effects, set forms,
//!   recursion and variables no step changes. Every later pass may rely on them
//! - [`LayoutHints`] are guesses of what each variable holds, taken by running the program
//!   over shapes. Only the pass that lays out the state reads them, by consuming the
//!   [`PipelineFacts`] that hold them, and every store checks its value against the layout,
//!   so a wrong guess stops a run without an answer
//!
//! It declines, in this order: a check no search makes, a missing initial predicate or
//! next-state action, a construct no engine evaluates, a startup value that is not canonical,
//! a recursive function TLC keeps from a startup without a state, a SYMMETRY that is no
//! group, and any effect the target cannot perform

mod callgraph;
mod effects;
mod forms;
mod infer;
#[cfg(feature = "fixtures")]
mod misguess;
mod recursion;
mod search;
mod shape;

use std::collections::BTreeSet;
use std::fmt;

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal, LocalSlot, OpId, VarId};
use warpspec_sema::overrides::{BagCheck, JavaOverride};
use warpspec_sema::startup::{CompilerInput, StartupMemo, TemporalPlan};
use warpspec_value::canon::{CanonValue, Node};

use self::callgraph::{CallGraph, kept};
pub(crate) use self::effects::EffectFacts;
pub(crate) use self::forms::{
    FrozenVars, LazyForm, Origin, SetClass, ShapeFrames, Target, VarForms, computed, lists_tuples,
    over_interval, set_form, target,
};
pub(crate) use self::recursion::{LoopShape, RecursionPlan, RecursionPlans, Shrink, kept_domain};
use self::search::PreparedPlan;
pub(super) use self::search::{Capture, Scoped, SearchPlan};
pub(crate) use self::shape::{MAX_SET_BITS, Maps, Row, Shape, ShapeId, Shapes, Span, joined};
use crate::pipeline::control::{ControlledError, Polling};
use crate::pipeline::survey::GpuRefusal;
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{
    Bounds, CompileOptions, DeclineReason, EffectGrant, EffectSummary, ModelPurpose, Sort,
};

impl Sort {
    /// Whether a value stored in this layout is an applicable, built function
    pub(super) fn is_function(&self) -> bool {
        matches!(
            self,
            Self::Seq(_)
                | Self::Tuple(_)
                | Self::Record(_)
                | Self::Variants(_)
                | Self::Function { .. }
        )
    }
}

/// Whether CHOOSE takes the first member without inspecting its value
pub(super) fn first_member(bind: &Bind, body: &Expr) -> bool {
    !bind.tuple
        && matches!(
            body.kind,
            ExprKind::Lit(warpspec_sema::hir::Literal::Bool(true))
        )
}

/// How TLC tests membership in a set expression where a record product or a powerset decides
/// the order of its comparisons: `SetOfRcdsValue.member` walks the candidate's fields beside
/// its own, both in their names' rank order, a lazy union tests its operands in
/// [`UnionOrder`] until one holds the candidate, a function set tests each image, and a
/// powerset (`SubsetValue.member`) each member of the candidate in the order TLC lists it,
/// whatever its base
pub(crate) enum MemberShape<'a, F> {
    /// `[a : S, b : T, ...]`, its field sets in written order
    Records(Vec<(warpspec_sema::hir::Name, MemberShape<'a, F>)>),
    /// A union TLC keeps lazily, its operands in written order
    Union(Vec<MemberShape<'a, F>>),
    /// `[domain -> range]`
    Functions(Box<MemberShape<'a, F>>, Box<MemberShape<'a, F>>),
    /// `SUBSET base`
    Subsets(Box<MemberShape<'a, F>>),
    /// Any other set, tested as the value it evaluates to in these frames
    Whole(&'a Expr, F),
}

impl<'a, F> MemberShape<'a, F> {
    /// Whether testing membership walks a record product's fields
    pub(crate) fn walks_fields(&self) -> bool {
        match self {
            MemberShape::Records(_) => true,
            MemberShape::Union(parts) => parts.iter().any(Self::walks_fields),
            MemberShape::Functions(_, range) => range.walks_fields(),
            MemberShape::Subsets(base) => base.walks_fields(),
            MemberShape::Whole(..) => false,
        }
    }

    /// Whether TLC computes the set at once, as [`SetClass::reduces`] says of the class
    /// `class` gives a set tested whole: a record product, a function set, a powerset and a
    /// union of one never are
    pub(crate) fn reduces(&self, class: impl Fn(&'a Expr, &F) -> SetClass) -> Option<bool> {
        match self {
            MemberShape::Whole(e, at) => class(e, at).reduces(),
            MemberShape::Records(_)
            | MemberShape::Union(_)
            | MemberShape::Functions(..)
            | MemberShape::Subsets(_) => Some(false),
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

/// How membership in `e` is tested, following labels, LET groups, aliases and definitions
/// of no arguments. A definition startup kept is followed only where startup performed no
/// effect, since its field sets are evaluated again where they are tested
pub(crate) fn member_shape<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    e: &'a Expr,
    frames: F,
) -> MemberShape<'a, F> {
    shape_at(input, e, frames, 32)
}

fn shape_at<'a, F: ShapeFrames<'a>>(
    input: &'a CompilerInput<'a>,
    e: &'a Expr,
    frames: F,
    depth: u8,
) -> MemberShape<'a, F> {
    let Some(next) = depth.checked_sub(1) else {
        return MemberShape::Whole(e, frames);
    };
    let whole = |frames| MemberShape::Whole(e, frames);
    match &e.kind {
        ExprKind::RecordSet(fields) => MemberShape::Records(
            fields
                .iter()
                .map(|(n, x)| (*n, shape_at(input, x, frames.clone(), next)))
                .collect(),
        ),
        ExprKind::Builtin(BuiltinId::Union, args) if args.len() == 2 => {
            let parts: Vec<_> = args
                .iter()
                .map(|a| shape_at(input, a, frames.clone(), next))
                .collect();
            // a union with no record product tests membership as the value it builds
            match parts.iter().any(MemberShape::walks_fields) {
                true => MemberShape::Union(parts),
                false => whole(frames),
            }
        }
        ExprKind::FuncSet(d, r) => {
            let range = shape_at(input, r, frames.clone(), next);
            match range.walks_fields() {
                true => {
                    MemberShape::Functions(Box::new(MemberShape::Whole(d, frames)), Box::new(range))
                }
                false => whole(frames),
            }
        }
        // a powerset walks the candidate's members in the order TLC lists them, whatever
        // its base
        ExprKind::Builtin(BuiltinId::Subset, args) if args.len() == 1 => {
            MemberShape::Subsets(Box::new(shape_at(input, &args[0], frames, next)))
        }
        ExprKind::Label(x) => shape_at(input, x, frames, next),
        ExprKind::Let(g, body) => {
            let inner = frames.let_group(g);
            match shape_at(input, body, inner, next) {
                MemberShape::Whole(..) => whole(frames),
                shape => shape,
            }
        }
        ExprKind::Local(slot) => match frames.alias(*slot) {
            Some((x, at)) => match shape_at(input, x, at, next) {
                MemberShape::Whole(..) => whole(frames),
                shape => shape,
            },
            None => whole(frames),
        },
        ExprKind::Call(op, args) if args.is_empty() => {
            let def = &input.program.ops[*op];
            let kept = !input.program.as_written.holds(e.id())
                && input
                    .startup
                    .memos
                    .get(op.index())
                    .is_some_and(StartupMemo::is_folded);
            if def.rec_fn || !def.params.is_empty() || (kept && input.startup.had_effects) {
                return whole(frames);
            }
            match shape_at(input, &def.body, F::global(), next) {
                MemberShape::Whole(..) => whole(frames),
                shape => shape,
            }
        }
        _ => whole(frames),
    }
}

/// Operator location and unevaluated actuals in their caller's frame
#[derive(Clone, Copy, Debug)]
pub(crate) enum OperatorCall<'p> {
    /// A module definition
    Global(OpId, &'p [Expr]),
    /// A LET definition, operator parameter or lambda
    Local(LocalSlot, &'p [Expr]),
}

/// How an expression is entered where the walk stands
#[derive(Clone, Copy, Debug)]
pub(crate) enum Application<'p> {
    /// Continue the action walk, allowing assignments
    Walk,
    /// Test once as a Boolean, without forking
    Predicate,
    /// Evaluate as a value
    Value,
    /// Read a value computed by startup
    Kept(&'p CanonValue),
    /// Substitute ordinary arguments at their uses in an operator or lambda
    Operator(OperatorCall<'p>),
    /// Apply a function, its constructor's one entry where the target is written as one
    Function(&'p Expr, &'p [Expr]),
    /// Test the key against the domain startup kept for `owner` and enter only the result
    KeptDomain {
        /// The recursive function's helper
        op: OpId,
        owner: OpId,
        key: &'p Expr,
        body: &'p Expr,
    },
    /// A built-in with eager value operands
    Builtin(BuiltinId, &'p [Expr]),
}

/// Java's fold signatures, including the two that take the base last
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FoldMethod {
    Set,
    Function,
    OnSet,
    Left,
    Right,
    LeftDomain,
    RightDomain,
    Bag,
}

impl FoldMethod {
    pub(super) fn of(b: BuiltinId) -> Option<Self> {
        use BuiltinId as B;
        Some(match b {
            B::FoldSet => Self::Set,
            B::FoldFunction | B::FoldSeq => Self::Function,
            B::FoldFunctionOnSet => Self::OnSet,
            B::FoldLeft => Self::Left,
            B::FoldRight => Self::Right,
            B::FoldLeftDomain => Self::LeftDomain,
            B::FoldRightDomain => Self::RightDomain,
            B::FoldBag => Self::Bag,
            _ => return None,
        })
    }

    /// The arguments in evaluation order are not necessarily in parameter order
    pub(super) fn operands<T>(self, values: &[T]) -> Option<(&T, &T, Option<&T>)> {
        match (self, values) {
            (Self::OnSet, [base, f, keys]) => Some((base, f, Some(keys))),
            (Self::Right | Self::RightDomain, [seq, base]) => Some((base, seq, None)),
            (
                Self::Set | Self::Function | Self::Left | Self::LeftDomain | Self::Bag,
                [base, input],
            ) => Some((base, input, None)),
            _ => None,
        }
    }

    pub(super) fn arguments<T>(self, acc: T, item: T) -> Vec<T> {
        match self {
            Self::Left | Self::LeftDomain | Self::Bag => vec![acc, item],
            Self::Right | Self::RightDomain | Self::Set | Self::Function | Self::OnSet => {
                vec![item, acc]
            }
        }
    }

    pub(super) fn reverse(self) -> bool {
        matches!(self, Self::Right | Self::RightDomain)
    }
}

/// Why a Java method whose operand order and checks are not proven has no application
fn unplanned(java: JavaOverride) -> String {
    let op = java.operator();
    format!(
        "{}!{}, a Java method without a proven operand plan",
        op.module, op.name
    )
}

/// Whether TLC's startup (`SpecProcessor`) is sure to have built the parameterless constant `id`
/// into a concrete value (never leaving an unbuilt `FcnLambdaValue` or dropping an error).
/// Startup admits canonical values for eager definitions; pure constants evaluated lazily on first
/// use are built eagerly whenever their body is a fault-free function over finite reducible sets
pub(crate) fn built_at_startup(input: &CompilerInput<'_>, effects: &EffectFacts, id: OpId) -> bool {
    match input.startup.memos.get(id.index()) {
        Some(StartupMemo::Folded(Ok(_))) => return true,
        Some(StartupMemo::Folded(Err(_)) | StartupMemo::Unfolded) => return false,
        Some(StartupMemo::Pending) | None => {}
    }
    let op = &input.program.ops[id];
    if !op.params.is_empty()
        || !op.startup.keeps_value()
        || op.startup_reads_state
        || op.rec_fn
        || effects.op(id).any()
    {
        return false;
    }
    is_startup_built_value(input, effects, &op.body, 32)
}

/// Whether `e` is guaranteed to evaluate at startup to a concrete, built value with no fault
fn is_startup_built_value(
    input: &CompilerInput<'_>,
    effects: &EffectFacts,
    e: &Expr,
    depth: u32,
) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    match &e.kind {
        ExprKind::Label(x) => is_startup_built_value(input, effects, x, next),
        ExprKind::FuncCons(binds, body) => {
            binds
                .iter()
                .all(|b| b.shares_set || is_reducible_const_set(&b.set, next))
                && is_fault_free_const(input, effects, body, next)
        }
        ExprKind::Tuple(xs) => xs
            .iter()
            .all(|x| is_startup_built_value(input, effects, x, next)),
        ExprKind::Record(fs) => fs
            .iter()
            .all(|(_, x)| is_startup_built_value(input, effects, x, next)),
        ExprKind::Lit(_) => true,
        _ => false,
    }
}

/// Whether `e` is a finite, comparable set expression that TLC reduces on construction
fn is_reducible_const_set(e: &Expr, depth: u32) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    match &e.kind {
        ExprKind::Label(x) => is_reducible_const_set(x, next),
        ExprKind::SetEnum(xs) => xs.len() <= 256
            && (xs.iter().all(
                |x| matches!(x.kind, ExprKind::Lit(Literal::Int(i)) if i32::try_from(i).is_ok()),
            ) || xs
                .iter()
                .all(|x| matches!(x.kind, ExprKind::Lit(Literal::Bool(_))))
                || xs
                    .iter()
                    .all(|x| matches!(x.kind, ExprKind::Lit(Literal::Str(_))))),
        ExprKind::Builtin(BuiltinId::Range, args) => {
            matches!(
                args.as_slice(),
                [lo, hi]
                    if matches!(lo.kind, ExprKind::Lit(Literal::Int(a)) if i32::try_from(a).is_ok())
                    && matches!(hi.kind, ExprKind::Lit(Literal::Int(b)) if i32::try_from(b).is_ok())
                    && match (&lo.kind, &hi.kind) {
                        (ExprKind::Lit(Literal::Int(a)), ExprKind::Lit(Literal::Int(b))) => {
                            b.saturating_sub(*a) <= 256
                        }
                        _ => false,
                    }
            )
        }
        _ => false,
    }
}

/// Whether `e` is a pure constant expression guaranteed not to fault when evaluated as a value
fn is_fault_free_const(
    input: &CompilerInput<'_>,
    effects: &EffectFacts,
    e: &Expr,
    depth: u32,
) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    match &e.kind {
        ExprKind::Label(x) => is_fault_free_const(input, effects, x, next),
        ExprKind::Lit(Literal::Bool(_)) => true,
        ExprKind::Lit(Literal::Int(i)) => i32::try_from(*i).is_ok(),
        ExprKind::Lit(Literal::Str(_)) => true,
        ExprKind::And(xs) | ExprKind::Or(xs) => xs
            .iter()
            .all(|x| is_fault_free_bool(input, effects, x, next)),
        ExprKind::Not(x) => is_fault_free_bool(input, effects, x, next),
        ExprKind::Implies(a, b) | ExprKind::Equiv(a, b) => {
            is_fault_free_bool(input, effects, a, next)
                && is_fault_free_bool(input, effects, b, next)
        }
        ExprKind::If(c, a, b) => {
            is_fault_free_bool(input, effects, c, next)
                && is_fault_free_const(input, effects, a, next)
                && is_fault_free_const(input, effects, b, next)
        }
        ExprKind::Tuple(xs) => xs
            .iter()
            .all(|x| is_fault_free_const(input, effects, x, next)),
        ExprKind::Record(fs) => fs
            .iter()
            .all(|(_, x)| is_fault_free_const(input, effects, x, next)),
        ExprKind::Call(id, args) if args.is_empty() => {
            match input.startup.memos.get(id.index()) {
                Some(StartupMemo::Folded(Ok(_))) => return true,
                Some(StartupMemo::Folded(Err(_)) | StartupMemo::Unfolded) => return false,
                Some(StartupMemo::Pending) | None => {}
            }
            let op = &input.program.ops[*id];
            op.params.is_empty()
                && !op.startup_reads_state
                && !op.rec_fn
                && !effects.op(*id).any()
                && is_fault_free_const(input, effects, &op.body, next)
        }
        _ => false,
    }
}

/// Whether `e` is a pure constant expression guaranteed to evaluate to a Boolean with no fault
fn is_fault_free_bool(
    input: &CompilerInput<'_>,
    effects: &EffectFacts,
    e: &Expr,
    depth: u32,
) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    match &e.kind {
        ExprKind::Label(x) => is_fault_free_bool(input, effects, x, next),
        ExprKind::Lit(Literal::Bool(_)) => true,
        ExprKind::And(xs) | ExprKind::Or(xs) => xs
            .iter()
            .all(|x| is_fault_free_bool(input, effects, x, next)),
        ExprKind::Not(x) => is_fault_free_bool(input, effects, x, next),
        ExprKind::Implies(a, b) | ExprKind::Equiv(a, b) => {
            is_fault_free_bool(input, effects, a, next)
                && is_fault_free_bool(input, effects, b, next)
        }
        ExprKind::If(c, a, b) => {
            is_fault_free_bool(input, effects, c, next)
                && is_fault_free_bool(input, effects, a, next)
                && is_fault_free_bool(input, effects, b, next)
        }
        ExprKind::Call(id, args) if args.is_empty() => {
            match input.startup.memos.get(id.index()) {
                Some(StartupMemo::Folded(Ok(v))) => return matches!(v.node(), Node::Bool(_)),
                Some(StartupMemo::Folded(_) | StartupMemo::Unfolded) => return false,
                Some(StartupMemo::Pending) | None => {}
            }
            let op = &input.program.ops[*id];
            op.params.is_empty()
                && !op.startup_reads_state
                && !op.rec_fn
                && !effects.op(*id).any()
                && is_fault_free_bool(input, effects, &op.body, next)
        }
        _ => false,
    }
}

/// How `e` is entered at `entry`, from its syntax and what startup kept
pub(crate) fn application<'p>(
    input: &'p CompilerInput<'p>,
    effects: &EffectFacts,
    e: &'p Expr,
    entry: Entry,
) -> Result<Application<'p>, DeclineReason> {
    let gap = |why: &str| Err(DeclineReason::UnsupportedFeature { why: why.into() });
    if matches!(entry, Entry::BoundInit | Entry::BoundNext) {
        return Ok(Application::Predicate);
    }
    let ops = &input.program.ops;
    match &e.kind {
        ExprKind::Call(id, args) => {
            let op = &ops[*id];
            let as_written = &input.program.as_written;
            if as_written.repeats_effects(e.id()) {
                return gap("a definition whose effects TLC repeats at each use");
            }
            if args.is_empty() && (entry.evaluates_value() || !as_written.holds(e.id())) {
                match input.startup.memos.get(id.index()) {
                    Some(StartupMemo::Folded(Ok(v))) => return Ok(Application::Kept(v)),
                    Some(StartupMemo::Folded(Err(_))) => {
                        return gap("a definition startup did not admit");
                    }
                    // Startup tried to fold this definition, dropped the error, and kept it
                    // as written; fall through to walk the body as an operator in actions
                    Some(StartupMemo::Unfolded) => {}
                    Some(StartupMemo::Pending) | None => {
                        if !entry.evaluates_value() && op.startup.keeps_value() {
                            if op.startup_reads_state {
                                return gap("a startup-evaluated definition that reads the state");
                            }
                            if !op.rec_fn
                                && !effects.op(*id).any()
                                && is_fault_free_bool(input, effects, &op.body, 32)
                            {
                                return Ok(Application::Predicate);
                            }
                            return gap(
                                "a constant definition whose startup fold is still pending",
                            );
                        }
                    }
                }
            }
            if let Some(owner) = ops.saved_domain_owner(*id) {
                let (Some(body), [key]) = (op.body.function_result(), args.as_slice()) else {
                    return gap("a recursive function without one key and one guarded result");
                };
                return Ok(Application::KeptDomain {
                    op: *id,
                    owner,
                    key,
                    body,
                });
            }
            // the resolver's Java wrapper forwards its own slots unchanged, so the operands
            // of the built-in are the call's
            if entry == Entry::Value
                && let ExprKind::Builtin(b, slots) = &op.body.kind
                && FoldMethod::of(*b).is_some()
                && slots.len() == args.len()
                && slots.iter().enumerate().all(|(i, slot)| {
                    matches!(
                        slot.kind, ExprKind::Local(LocalSlot { depth: 0, idx }) if idx as usize == i
                    )
                })
            {
                return Ok(Application::Builtin(*b, args));
            }
            Ok(Application::Operator(OperatorCall::Global(*id, args)))
        }
        ExprKind::CallLocal(slot, args) => {
            Ok(Application::Operator(OperatorCall::Local(*slot, args)))
        }
        ExprKind::App(f, args) => Ok(Application::Function(f, args)),
        ExprKind::Builtin(BuiltinId::Subseteq, args)
            if !entry.evaluates_value() && args.len() == 2 =>
        {
            Ok(Application::Walk)
        }
        ExprKind::Builtin(..) if !entry.evaluates_value() => Ok(Application::Predicate),
        // the operand's checks precede the source body, which gives the result
        ExprKind::Builtin(b @ BuiltinId::BagMethod(BagCheck::Set | BagCheck::Function), args) => {
            Ok(Application::Builtin(*b, args))
        }
        ExprKind::Builtin(BuiltinId::BagMethod(check), _) => gap(&unplanned(check.method())),
        ExprKind::Builtin(BuiltinId::Java(j), _) => gap(&unplanned(j.id())),
        ExprKind::Builtin(
            BuiltinId::SortSeq
            | BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::RemoveFirstMatch
            | BuiltinId::DotDiGraph,
            _,
        ) => gap("a Java method without a proven operand plan"),
        ExprKind::Builtin(b, args) => Ok(Application::Builtin(*b, args)),
        ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Label(_)
        | ExprKind::Local(_)
        | ExprKind::Implies(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Let(..)
        | ExprKind::Quant(..)
        | ExprKind::Eq(..)
        | ExprKind::In(..)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..) => {
            if entry.evaluates_value() {
                Ok(Application::Value)
            } else {
                Ok(Application::Walk)
            }
        }
        // TLC walks `<<A>>_v` as A followed by the test that v changed, in Next as in ENABLED
        ExprKind::AngleAct(..) => match entry {
            Entry::PartialNext | Entry::EnumerateNext => Ok(Application::Walk),
            Entry::Value | Entry::BoundInit | Entry::BoundNext => Ok(Application::Value),
            Entry::Init => gap("an unsupported action entry"),
        },
        ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..)
        | ExprKind::Fresh(_) => {
            if entry.evaluates_value() {
                Ok(Application::Value)
            } else {
                gap("an unsupported action entry")
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Not(_)
        | ExprKind::Equiv(..)
        | ExprKind::Neq(..)
        | ExprKind::NotIn(..)
        | ExprKind::Choose(..)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Product(_) => {
            if entry.evaluates_value() {
                Ok(Application::Value)
            } else {
                Ok(Application::Predicate)
            }
        }
    }
}

/// What holds of every run of the check, read from its syntax and startup's values
pub struct ProgramFacts<'i, 's> {
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
    pub(super) search: SearchPlan<'i>,
    pub(super) effects: EffectFacts,
    pub(super) recursion: RecursionPlans,
    pub(super) forms: VarForms,
    pub(super) frozen: FrozenVars,
    constrained_sequences: BTreeSet<VarId>,
    symmetry: Option<Group>,
}

impl<'i, 's> ProgramFacts<'i, 's> {
    /// The input the check was read from
    pub fn input(&self) -> &'i CompilerInput<'s> {
        self.input
    }

    /// The layout knobs the check is compiled under
    pub fn options(&self) -> &CompileOptions {
        &self.options
    }

    /// Every effect the search may perform
    pub fn reached_effects(&self) -> EffectSummary {
        self.effects.reached()
    }

    /// Sequence variables whose length a CONSTRAINT inspects
    pub(crate) fn constrained_sequences(&self) -> &BTreeSet<VarId> {
        &self.constrained_sequences
    }

    /// The group of the cfg's SYMMETRY
    pub(crate) fn symmetry(&self) -> Option<&Group> {
        self.symmetry.as_ref()
    }

    /// The facts of `input` under `options`, or why no search compiles the check
    pub(crate) fn read(
        input: &'i CompilerInput<'s>,
        options: CompileOptions,
    ) -> Result<Self, DeclineReason> {
        let prepared = PreparedPlan::prepare(input)?;
        let graph = CallGraph::new(input, prepared.roots(input));
        unsupported(input, &graph)?;
        admission(input, &graph)?;
        startup_functions(input, &graph)?;
        let symmetry = Group::parse(input)?;
        let search = prepared.admit()?;
        let (forms, frozen) = forms::variables(input, &search);
        let constrained_sequences = constrained_sequences(input);
        Ok(ProgramFacts {
            effects: EffectFacts::of(input, &graph),
            recursion: RecursionPlans::of(input),
            forms,
            frozen,
            constrained_sequences,
            input,
            options,
            search,
            symmetry,
        })
    }
}

/// Sequence variables whose `Len(v)` a CONSTRAINT inspects, following zero-argument definitions
fn constrained_sequences(input: &CompilerInput<'_>) -> BTreeSet<VarId> {
    fn walk(
        input: &CompilerInput<'_>,
        e: &Expr,
        seen: &mut BTreeSet<OpId>,
        out: &mut BTreeSet<VarId>,
    ) {
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Len, args) if args.len() == 1 => {
                if let ExprKind::Var(v) = args[0].kind {
                    out.insert(v);
                }
            }
            ExprKind::Call(op, args) if args.is_empty() && seen.insert(*op) => {
                walk(input, &input.program.ops[*op].body, seen, out);
            }
            _ => {}
        }
        e.each_child(&mut |c| walk(input, c, seen, out));
    }
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for c in &input.checks.constraints {
        walk(input, c.expr, &mut seen, &mut out);
    }
    out
}

impl fmt::Debug for ProgramFacts<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProgramFacts")
            .field("effects", &self.effects.reached())
            .finish_non_exhaustive()
    }
}

/// Guesses of the values each state variable takes, which choose its layout and nothing else
pub(super) struct LayoutHints<'i> {
    shapes: Shapes<'i>,
    vars: Vec<ShapeId>,
    /// Pre-widen shapes observed in the initial exact rounds, preserving concrete integer bounds
    /// when a growing side is later left open
    exact_vars: Vec<ShapeId>,
    /// What the VIEW gives on those states, where the cfg names one
    view: Option<ShapeId>,
}

/// The sort and bounds a value is laid out for, none where the hints saw it take no value
pub(super) type Projected = Option<(Sort, Bounds)>;

impl LayoutHints<'_> {
    /// What each variable is laid out for, by [`warpspec_sema::hir::VarId`], the VIEW, and
    /// any finite canonical value set the VIEW shape bounded
    pub(super) fn project(
        mut self,
        maps: Maps,
    ) -> (Vec<Projected>, Option<Projected>, Option<Vec<CanonValue>>) {
        let view_values = self.view.and_then(|v| self.shapes.list(v, MAX_SET_BITS));
        let mut one = |v: ShapeId, exact: Option<ShapeId>, maps: Maps| {
            Some(self.shapes.project_with(v, exact, maps)).filter(|(sort, _)| *sort != Sort::Bottom)
        };
        let vars = self
            .vars
            .iter()
            .enumerate()
            .map(|(i, v)| one(*v, self.exact_vars.get(i).copied(), maps))
            .collect();
        // a map in a VIEW is one the layout refuses by name
        (
            vars,
            self.view.map(|v| one(v, None, Maps::Stored)),
            view_values,
        )
    }
}

/// The facts of a check with the hints its layout is chosen from. The hints leave only by
/// [`Self::into_parts`], which the layout pass calls, so no pass after it can read one
pub struct PipelineFacts<'i, 's> {
    program: ProgramFacts<'i, 's>,
    hints: LayoutHints<'i>,
}

impl<'i, 's> PipelineFacts<'i, 's> {
    /// What holds of every run
    pub fn program(&self) -> &ProgramFacts<'i, 's> {
        &self.program
    }

    pub(super) fn into_parts(self) -> (ProgramFacts<'i, 's>, LayoutHints<'i>) {
        (self.program, self.hints)
    }
}

impl fmt::Debug for PipelineFacts<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.program.fmt(f)
    }
}

/// The facts of `input`, declined when it asks a verdict of a check no pass compiles
pub(super) fn checked_facts<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
) -> Result<ProgramFacts<'i, 's>, DeclineReason> {
    if input.request.purpose() == ModelPurpose::VerdictReady {
        uncompiled_checks(input)?;
    }
    ProgramFacts::read(input, options)
}

/// The facts and hints of `input`, or why the compiler declines it
pub fn analyze<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
) -> Result<PipelineFacts<'i, 's>, super::lower::LowerError> {
    let state = super::control::PollState::default();
    let control = Polling::new(&super::control::Unbounded, &state);
    analyze_under(input, options, control).map_err(ControlledError::unbounded)
}

/// The facts and hints of `input`, checked against `control`
pub(super) fn analyze_under<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
    control: Polling<'_>,
) -> Result<PipelineFacts<'i, 's>, ControlledError> {
    let program = checked_facts(input, options)?;
    with_hints(program, control)
}

fn with_hints<'i, 's>(
    program: ProgramFacts<'i, 's>,
    control: Polling<'_>,
) -> Result<PipelineFacts<'i, 's>, ControlledError> {
    let input = program.input;
    let hints = infer::infer(input, &program.search, program.symmetry(), control)?;
    Ok(PipelineFacts { program, hints })
}

/// A GPU target's facts with every reason its effects give the target to refuse it, where
/// [`analyze`] stops at the first. It leaves the checks no pass compiles ([`uncompiled`]) to
/// the caller, whose package may hold none of them
pub(super) fn survey<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
    control: Polling<'_>,
) -> Result<(PipelineFacts<'i, 's>, Vec<GpuRefusal>), ControlledError> {
    let program = ProgramFacts::read(input, options)?;
    let mut refusals = runtime_operators(&program);
    if let Err(reason) = effects(&program)
        && refusals.is_empty()
    {
        refusals.push(reason.into());
    }
    Ok((with_hints(program, control)?, refusals))
}

/// Each TLC runtime operator the search may perform an effect with, once with every
/// definition that calls it
fn runtime_operators(program: &ProgramFacts<'_, '_>) -> Vec<GpuRefusal> {
    let mut found: Vec<(JavaOverride, Vec<OpId>)> = Vec::new();
    let mut visit = |within: OpId, e: &Expr| {
        let ExprKind::Builtin(b, _) = &e.kind else {
            return;
        };
        let performed = program.effects.at(e.id()).any();
        let Some(source) = b.effect_source().filter(|id| performed && !id.pure()) else {
            return;
        };
        match found.iter_mut().find(|(id, _)| *id == source) {
            Some((_, ops)) if ops.contains(&within) => {}
            Some((_, ops)) => ops.push(within),
            None => found.push((source, vec![within])),
        }
    };
    for (id, op) in program.input.program.ops.iter() {
        each_nested(&op.body, &mut |e| visit(id, e));
    }
    found
        .into_iter()
        .map(|(operator, within)| GpuRefusal::Runtime { operator, within })
        .collect()
}

fn each_nested(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    e.each_child(&mut |c| each_nested(c, f));
}

/// Calls `f` on every expression the search evaluates, with the operator whose body holds it
fn each_reached<'p>(
    input: &'p CompilerInput<'_>,
    graph: &CallGraph<'p>,
    f: &mut dyn FnMut(Option<OpId>, &'p Expr),
) {
    fn walk<'p>(owner: Option<OpId>, e: &'p Expr, f: &mut dyn FnMut(Option<OpId>, &'p Expr)) {
        f(owner, e);
        e.each_child(&mut |c| walk(owner, c, f));
    }
    for root in &graph.roots {
        walk(None, root, f);
    }
    for (id, op) in input.program.ops.iter() {
        if graph.reachable[id.index()] && !kept(input, id) {
            walk(Some(id), &op.body, f);
        }
    }
}

fn unsupported(input: &CompilerInput<'_>, graph: &CallGraph) -> Result<(), DeclineReason> {
    let mut found = None;
    each_reached(input, graph, &mut |_, e| {
        if let (None, ExprKind::Unsupported(why)) = (&found, &e.kind) {
            found = Some(why.to_string());
        }
    });
    match found {
        Some(why) => Err(DeclineReason::UnsupportedFeature { why }),
        None => Ok(()),
    }
}

/// Declines where the search reaches a recursive function that reads the state and that TLC
/// keeps from startup. TLC keeps it unbuilt on startup's empty state, so an entry reading the
/// state fails at every use, where its compiled body would read the state searched. The
/// interpreter owns whether startup kept the function and what a use of it gives
fn startup_functions(input: &CompilerInput<'_>, graph: &CallGraph) -> Result<(), DeclineReason> {
    let ops = &input.program.ops;
    for (id, op) in ops.iter().filter(|(id, _)| graph.reachable[id.index()]) {
        let owner = op.rec_dom_owner.unwrap_or(id);
        let function = &ops[owner];
        if function.startup.keeps_domain() && function.startup_reads_state {
            return Err(DeclineReason::IdentitySensitive {
                op: Some(owner),
                expr: None,
                why: format!(
                    "the recursive function {} reads the state and TLC keeps it from startup",
                    function.name
                ),
            });
        }
    }
    Ok(())
}

/// Declines where a startup value the search reads is not canonical
fn admission(input: &CompilerInput<'_>, graph: &CallGraph) -> Result<(), DeclineReason> {
    let startup = &input.startup;
    let mut consts = std::collections::BTreeSet::new();
    let mut reads_registers = false;
    each_reached(input, graph, &mut |_, e| match &e.kind {
        ExprKind::Const(c) => {
            consts.insert(*c);
        }
        ExprKind::Builtin(BuiltinId::TlcGet, _) => reads_registers = true,
        _ => {}
    });
    for c in consts {
        if let Some(Err(err)) = startup.cfg.get(c.index()) {
            return Err(DeclineReason::StartupAdmission {
                slot: format!("constant {}", input.program.const_name(c)),
                err: err.clone(),
            });
        }
    }
    for (id, op) in input.program.ops.iter() {
        if !graph.reachable[id.index()] {
            continue;
        }
        if let Some(StartupMemo::Folded(Err(err))) = startup.memos.get(id.index()) {
            return Err(DeclineReason::StartupAdmission {
                slot: format!("definition {}", op.name),
                err: err.clone(),
            });
        }
        if let Some(Some(doms)) = startup.rec_doms.get(id.index())
            && let Some(Err(err)) = doms.iter().find(|d| d.is_err())
        {
            return Err(DeclineReason::StartupAdmission {
                slot: format!("domain of recursive function {}", op.name),
                err: err.clone(),
            });
        }
    }
    if reads_registers
        && let Some((key, Err(err))) = startup.registers.iter().find(|(_, v)| v.is_err())
    {
        return Err(DeclineReason::StartupAdmission {
            slot: format!("register {key:?}"),
            err: err.clone(),
        });
    }
    Ok(())
}

/// Declines effects the target cannot perform
fn effects(program: &ProgramFacts<'_, '_>) -> Result<(), DeclineReason> {
    let target = program.input.request.target();
    let why = match (target.is_gpu(), target.effects()) {
        _ if !program.effects.reached().any() => return Ok(()),
        (true, _) => "a GPU target performs no print, register or random effect",
        (false, EffectGrant::Denied) => "the compilation is granted no effects",
        (false, EffectGrant::Runtime) => return Ok(()),
    };
    let ops = &program.input.program.ops;
    Err(DeclineReason::UnsupportedEffect {
        op: (ops.iter().map(|(id, _)| id)).find(|id| program.effects.op(*id).any()),
        why: why.into(),
    })
}

/// The temporal checks startup prepared, none where the compiled search leaves them out: under
/// both a VIEW and a SYMMETRY the liveness pass, which walks single states under a SYMMETRY,
/// would have to tell apart states the VIEW merges
pub(super) fn temporal_plan<'i, 's>(input: &'i CompilerInput<'s>) -> Option<&'i TemporalPlan<'s>> {
    let merged = input.plan.view.is_some() && input.plan.symmetry.is_some();
    input.temporal.as_ref().filter(|_| !merged)
}

/// Whether the compiled search evaluates any PROPERTY, which its liveness tables then state
pub(super) fn has_properties(input: &CompilerInput<'_>) -> bool {
    let checks = &input.checks;
    !checks.init.is_empty() || !checks.action.is_empty() || temporal_plan(input).is_some()
}

/// Declines a check with no compiled evaluator
pub(super) fn uncompiled_checks(input: &CompilerInput<'_>) -> Result<(), DeclineReason> {
    uncompiled(input).next().map_or(Ok(()), Err)
}

/// Every check [`uncompiled_checks`] declines, in the order the check lists them
pub(super) fn uncompiled(input: &CompilerInput<'_>) -> impl Iterator<Item = DeclineReason> {
    let left_out = temporal_plan(input).is_none();
    let temporal = input.checks.temporal.iter().filter(move |_| left_out);
    temporal.map(|check| DeclineReason::UncompiledTemporal {
        name: check.source.name.clone(),
    })
}
