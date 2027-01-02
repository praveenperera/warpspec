//! What later passes may know of a check before any of it is specialized
//!
//! [`analyze`] reads the resolved program, the check plan and the canonical startup values.
//! It gives two kinds of answer that never mix:
//!
//! - [`ProgramFacts`] hold of every run: what the syntax says of effects, set forms,
//!   recursion and variables no step changes. Every later pass may rely on them
//! - `LayoutHints` are guesses of what each variable holds, taken by running the program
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
mod held;
mod infer;
#[cfg(feature = "fixtures")]
mod misguess;
mod recursion;
mod search;
mod shape;

use std::collections::BTreeSet;
use std::fmt;

use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, JavaNative, LocalSlot, OpId, VarId};
use warpspec_sema::overrides::{BagCheck, JavaOverride};
use warpspec_sema::startup::{CompilerInput, TemporalPlan};
use warpspec_value::canon::{AdmissionError, CanonValue, Decline};

use self::callgraph::CallGraph;
pub(super) use self::callgraph::{kept, private_union};
pub(crate) use self::effects::EffectFacts;
pub use self::effects::EffectSummary;
pub(crate) use self::forms::{
    AssignedSorts, Assignment, Basis, ExceptUpdate, FormScope, FrozenVars, FuncKind, Given,
    GraphKeys, IfSets, LazyForm, LazyParts, LazySet, MAX_REPEATS, Origin, SetClass, SetForm,
    ShapeFrames, SlotSorts, UnionOrder, ValueClass, ValueForm, VarForms, WitnessForms, computed,
    enumerates_distinct, func_kind, func_kind_at, inspect_set, lists_tuples, member_func_kind,
    over_interval, same_call, scan_target, unwrap_set, value_class,
};
pub(crate) use self::held::{HeldFunctions, KeptAs, KeptFunctions};
pub use self::infer::BoundProof;
pub(crate) use self::recursion::{
    LoopShape, RecursionPlan, RecursionPlans, Shrink, TailCalls, kept_domain,
};
use self::search::PreparedPlan;
pub(super) use self::search::{Capture, CaptureSlot, PassedOperator, Scoped, SearchPlan};
use self::shape::{Guessed, GuessedShape, Seen};
// every pass after the layout reads proven shapes alone, so there a shape means one of those
pub(crate) use self::shape::{
    MAX_SET_BITS, Maps, ProvenShape, ProvenShape as ShapeId, ProvenShapes, ProvenShapes as Shapes,
    Row, Shape, Span, joined,
};
use crate::pipeline::control::{ControlledError, Polling};
use crate::pipeline::survey::{GpuRefusal, RuntimeUse};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{
    BitOp, Bounds, CompileOptions, CompilePlan, CompileTarget, DeclineReason, DeclineRule,
    EffectGrant, ModelPurpose, Sort,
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

/// The Java methods behind Bitwise, not the source operators that compare their arguments
#[derive(Clone, Copy)]
pub(super) enum BitCall<'a, T> {
    Not(&'a T),
    Binary(BitOp, &'a T, &'a T),
}

impl<'a, T> BitCall<'a, T> {
    pub(super) fn of(b: BuiltinId, args: &'a [T]) -> Option<Self> {
        use JavaNative as J;
        let BuiltinId::Java(method) = b else {
            return None;
        };
        Some(match (method, args) {
            (J::BitNot, [x]) => Self::Not(x),
            (J::BitShiftR, [x, y]) => Self::Binary(BitOp::ShiftRight, x, y),
            (J::And, [x, y, _, _]) => Self::Binary(BitOp::And, x, y),
            (J::Or, [x, y, _, _]) => Self::Binary(BitOp::Or, x, y),
            (J::Xor, [x, y, _, _]) => Self::Binary(BitOp::Xor, x, y),
            _ => return None,
        })
    }
}

/// The Java queries that read a function as a bag, with the key evaluated first
#[derive(Clone, Copy)]
pub(super) enum BagQuery<T> {
    Scan(BagScan),
    CopiesIn(T),
    BagIn(T),
}

/// Queries that read every count, including repeated values
#[derive(Clone, Copy)]
pub(super) enum BagScan {
    Valid,
    Cardinality,
}

/// A resolved Java call with its arguments in evaluation order
pub(super) struct BagCall<'a> {
    method: JavaOverride,
    pub query: BagQuery<&'a Expr>,
    pub receiver: &'a Expr,
}

impl<'a> BagCall<'a> {
    pub(super) fn of(b: BuiltinId, args: &'a [Expr]) -> Option<Self> {
        use BagQuery as Q;
        use JavaNative as J;
        let BuiltinId::Java(method) = b else {
            return None;
        };
        let (query, receiver) = match (method, args) {
            (J::IsABag, [bag]) => (Q::Scan(BagScan::Valid), bag),
            (J::BagCardinality, [bag]) => (Q::Scan(BagScan::Cardinality), bag),
            (J::CopiesIn, [key, bag]) => (Q::CopiesIn(key), bag),
            (J::BagIn, [key, bag]) => (Q::BagIn(key), bag),
            _ => return None,
        };
        Some(Self {
            method: method.id(),
            query,
            receiver,
        })
    }

    /// Keep the call and the failed operand together without changing the kind of refusal
    pub(super) fn operand_declined(&self, reason: &mut DeclineReason) {
        if let DeclineReason::UnsupportedFeature { why, .. }
        | DeclineReason::IdentitySensitive { why, .. } = reason
        {
            *why = format!("{} ({why})", unplanned(self.method));
        }
    }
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

/// A Java method that tests the elements of a sequence in order up to the first that passes
pub(super) struct SearchCall<'a> {
    method: JavaOverride,
    pub sequence: &'a Expr,
    /// The first and the last position tested, where the method takes them
    pub bounds: Option<[&'a Expr; 2]>,
    pub test: SearchTest<'a>,
    pub order: SearchOrder,
    pub gives: SearchGives,
}

/// What an element has to pass
#[derive(Clone, Copy)]
pub(super) enum SearchTest<'a> {
    /// The element's `equals` of this value
    Equals(&'a Expr),
    /// This operator gives `TRUE` of it
    Holds(&'a Expr),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SearchOrder {
    Forward,
    Backward,
}

/// What the search gives
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SearchGives {
    /// Whether an element passed
    Found,
    /// The position of the element that passed, 0 where none did
    Position,
    /// The sequence without the element that passed
    Rest,
}

impl<'a> SearchCall<'a> {
    pub(super) fn of(b: BuiltinId, args: &'a [Expr]) -> Option<Self> {
        use BuiltinId as B;
        use JavaNative as J;
        use JavaOverride as O;
        use SearchGives as G;
        use SearchOrder::{Backward, Forward};
        use SearchTest::{Equals, Holds};
        let (method, sequence, bounds, test, order, gives) = match (b, args) {
            (B::Java(J::Contains), [s, x]) => (O::Contains, s, None, Equals(x), Forward, G::Found),
            (B::Java(J::RemoveFirst), [s, x]) => {
                (O::RemoveFirst, s, None, Equals(x), Forward, G::Rest)
            }
            (B::RemoveFirstMatch, [s, t]) => {
                (O::RemoveFirstMatch, s, None, Holds(t), Forward, G::Rest)
            }
            (B::SelectInSeq, [s, t]) => (O::SelectInSeq, s, None, Holds(t), Forward, G::Position),
            (B::SelectLastInSeq, [s, t]) => {
                (O::SelectLastInSeq, s, None, Holds(t), Backward, G::Position)
            }
            (B::SelectInSubSeq, [s, from, to, t]) => (
                O::SelectInSubSeq,
                s,
                Some([from, to]),
                Holds(t),
                Forward,
                G::Position,
            ),
            (B::SelectLastInSubSeq, [s, from, to, t]) => (
                O::SelectLastInSubSeq,
                s,
                Some([from, to]),
                Holds(t),
                Backward,
                G::Position,
            ),
            _ => return None,
        };
        Some(Self {
            method,
            sequence,
            bounds,
            test,
            order,
            gives,
        })
    }

    pub(super) fn name(&self) -> &'static str {
        self.method.operator().name
    }

    /// The value operands in evaluation order. Java casts the operator after all of them
    pub(super) fn operands(&self) -> Vec<&'a Expr> {
        let sought = match self.test {
            SearchTest::Equals(x) => Some(x),
            SearchTest::Holds(_) => None,
        };
        (std::iter::once(self.sequence))
            .chain(self.bounds.into_iter().flatten())
            .chain(sought)
            .collect()
    }
}

/// The operator of the Java method that makes `check` before its definition is evaluated
fn bag_method(check: BagCheck) -> JavaOverride {
    match check {
        BagCheck::Image => JavaOverride::BagOfAll,
        BagCheck::Difference => JavaOverride::BagDiff,
        BagCheck::Subset => JavaOverride::SubBagEq,
        BagCheck::Union => JavaOverride::BagUnion,
        BagCheck::Set => JavaOverride::SetToBag,
        BagCheck::Function => JavaOverride::BagToSet,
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

/// Why an application of `b` has no compiled plan
pub(super) fn unplanned_builtin(b: BuiltinId) -> String {
    match b {
        BuiltinId::Java(method) => unplanned(method.id()),
        BuiltinId::BagMethod(check) => unplanned(bag_method(check)),
        BuiltinId::Nat
        | BuiltinId::IntSet
        | BuiltinId::Real
        | BuiltinId::Strings
        | BuiltinId::Seq => "an infinite set as a value".into(),
        BuiltinId::SortSeq | BuiltinId::Quantify | BuiltinId::DotDiGraph => {
            "a Java method without a proven operand plan".into()
        }
        BuiltinId::Permutations => "the module operator Permutations".into(),
        b => format!("the operator {b:?}"),
    }
}

/// How `e` is entered at `entry`, from its syntax and what startup kept
pub(crate) fn application<'p>(
    input: &'p CompilerInput<'p>,
    e: &'p Expr,
    entry: Entry,
) -> Result<Application<'p>, DeclineReason> {
    if matches!(entry, Entry::BoundInit | Entry::BoundNext) {
        return Ok(Application::Predicate);
    }
    let ops = &input.program.ops;
    match &e.kind {
        ExprKind::Call(id, args) => {
            let op = &ops[*id];
            if args.is_empty() {
                // Admission proves when the body can stand in for a noncanonical memo.
                if let Some(Some(Ok(v))) = input.startup.memos.get(id.index()) {
                    return Ok(Application::Kept(v));
                }
                // startup can leave a constant definition for its first use. TLC tests its
                // value once, even when the body would fork the current action walk
                if !entry.evaluates_value() && op.startup.keeps_value() && !op.startup_reads_state {
                    return Ok(Application::Predicate);
                }
            }
            if let Some(owner) = ops.saved_domain_owner(*id) {
                let (Some(body), [key]) = (op.body.function_result(), args.as_slice()) else {
                    return Err(DeclineRule::UnsupportedSyntax.with_detail(
                        "a recursive function without one key and one guarded result",
                    ));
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
                && (FoldMethod::of(*b).is_some()
                    || BagCall::of(*b, args).is_some()
                    || SearchCall::of(*b, args).is_some()
                    || matches!(
                        b,
                        BuiltinId::Java(JavaNative::BagCup) | BuiltinId::AtAt | BuiltinId::ColonGt
                    )
                    || BitCall::of(*b, args).is_some())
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
        // Specialization records unplanned methods at their call site before
        // evaluating any operands, including higher-order arguments.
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
        // TLC walks `<<A>>_v` as A followed by the test that v changed, and `A \cdot B` as B
        // from each state A reaches, in Next as in ENABLED
        ExprKind::AngleAct(..) | ExprKind::Compose(..) => match entry {
            Entry::PartialNext | Entry::EnumerateNext => Ok(Application::Walk),
            Entry::Value | Entry::BoundInit | Entry::BoundNext => Ok(Application::Value),
            Entry::Init => Err(DeclineRule::UnsupportedActionEntry.into_reason()),
        },
        ExprKind::Temporal(..) => {
            if entry.evaluates_value() {
                Ok(Application::Value)
            } else {
                Err(DeclineRule::UnsupportedActionEntry.into_reason())
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Var(_)
        | ExprKind::Fresh(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Enabled(_)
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
    pub(super) compilation: CompilePlan,
    pub(super) search: SearchPlan<'i>,
    pub(super) effects: EffectFacts,
    pub(super) recursion: RecursionPlans,
    pub(super) held_functions: HeldFunctions,
    pub(super) forms: VarForms,
    pub(super) frozen: FrozenVars<'i>,
    constrained_sequences: BTreeSet<VarId>,
    symmetry: Option<Group>,
    /// The check reaches an action composition
    composes: bool,
}

impl<'i, 's> ProgramFacts<'i, 's> {
    /// The input the check was read from
    pub fn input(&self) -> &'i CompilerInput<'s> {
        self.input
    }

    /// The layout knobs the check is compiled under
    pub fn options(&self) -> &CompileOptions {
        &self.compilation.options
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
        compilation: CompilePlan,
    ) -> Result<Self, DeclineReason> {
        let prepared = PreparedPlan::prepare(input)?;
        let graph = CallGraph::new(input, prepared.roots(input));
        unsupported(input, &graph)?;
        let effects = EffectFacts::of(input, &graph);
        admission(input, &graph, &effects)?;
        startup_functions(input, &graph)?;
        let symmetry = Group::parse(input)?;
        let steps = prepared.steps();
        let composes = composes(input, &graph);
        let mut disordered = false;
        each_reached(input, &graph, &mut |_, e| {
            disordered = disordered || forms::disorders(input, e);
        });
        let search = prepared.admit()?;
        if composes {
            // A pure operand can be replayed to visit its paths in order. Include
            // effects in actual arguments and captured definitions in this proof.
            if effects.reached().any() {
                return Err(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "effects during action composition".into(),
                });
            }
        }
        let recursion = RecursionPlans::of(input);
        let kept = KeptFunctions::of(input);
        let (forms, frozen) = forms::variables(input, &recursion, &kept, &search, disordered);
        let constants = FormScope::new(&forms, &recursion, &kept, FunctionTarget::Reduce);
        let points = kept.points(input, &steps, &graph, constants);
        let held_functions = HeldFunctions::new(kept, points);
        let constrained_sequences = constrained_sequences(input);
        Ok(ProgramFacts {
            effects,
            recursion,
            held_functions,
            forms,
            frozen,
            constrained_sequences,
            input,
            compilation,
            search,
            symmetry,
            composes,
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
    shapes: shape::Shapes<'i, Guessed>,
    vars: Vec<GuessedShape>,
    /// How each of `vars` was arrived at
    proofs: Vec<BoundProof>,
    /// What each of `vars` held before it was widened
    seen: Vec<Seen>,
    /// What the VIEW gives on those states, where the cfg names one
    view: Option<GuessedShape>,
    /// What the VIEW gives on those values
    seen_view: Seen,
}

/// What one variable or the VIEW is laid out for
pub(super) struct Hint {
    pub sort: Sort,
    pub bounds: Bounds,
    pub proof: BoundProof,
}

/// Every [`Hint`] of a check, each none where the rounds saw the value take no form
pub(super) struct Projection {
    /// By [`VarId`]
    pub vars: Vec<Option<Hint>>,
    /// None where the cfg names no VIEW
    pub view: Option<Option<Hint>>,
    /// The values of a VIEW whose shape bounds them
    pub view_values: Option<Vec<CanonValue>>,
}

impl LayoutHints<'_> {
    /// What each variable and the VIEW are laid out for
    pub(super) fn project(mut self, maps: Maps, symbols: bool) -> Projection {
        self.shapes.symbols = symbols;
        let view_values = self.view.and_then(|v| self.shapes.list(v, MAX_SET_BITS));
        let mut one = |v: GuessedShape, seen: Seen, maps: Maps, proof| {
            let (sort, bounds) = self.shapes.project_with(v, seen, maps);
            (sort != Sort::Bottom).then_some(Hint {
                sort,
                bounds,
                proof,
            })
        };
        let vars = (self.vars.iter().zip(&self.proofs).enumerate())
            .map(|(i, (v, proof))| {
                one(
                    *v,
                    self.seen.get(i).copied().unwrap_or(Seen::NOTHING),
                    maps,
                    *proof,
                )
            })
            .collect();
        // the VIEW is read off the variables' shapes, so it is known no better than the worst
        let worst = (self.proofs.iter().copied())
            .max_by_key(|proof| match proof {
                BoundProof::Stated | BoundProof::Settled => 0,
                BoundProof::Widened => 1,
                BoundProof::CutOff => 2,
            })
            .unwrap_or(BoundProof::Settled);
        // a map in a VIEW is one the layout refuses by name
        let view = (self.view).map(|v| one(v, self.seen_view, Maps::Stored, worst));
        Projection {
            vars,
            view,
            view_values,
        }
    }
}

/// The facts of a check with the hints its layout is chosen from. The hints leave only by
/// `into_parts`, which the layout pass calls, so no pass after it can read one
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
    options: CompilePlan,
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
) -> Result<PipelineFacts<'i, 's>, super::types::LowerError> {
    let state = super::control::PollState::default();
    let control = Polling::new(&super::control::Unbounded, &state);
    analyze_under(input, options.into(), control).map_err(ControlledError::unbounded)
}

/// The facts and hints of `input`, checked against `control`
pub(super) fn analyze_under<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompilePlan,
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
    let hints = infer::infer(
        input,
        &program.search,
        program.symmetry(),
        program.composes,
        control,
    )?;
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
    let program = ProgramFacts::read(input, options.into())?;
    let mut refusals: Vec<GpuRefusal> = runtime_operators(&program)
        .into_iter()
        .map(GpuRefusal::Runtime)
        .collect();
    if let Err(reason) = effects(&program)
        && refusals.is_empty()
    {
        refusals.push(reason.into());
    }
    Ok((with_hints(program, control)?, refusals))
}

/// What [`RuntimeUse::all`] gives
pub(super) fn runtime_uses(input: &CompilerInput<'_>, options: CompileOptions) -> Vec<RuntimeUse> {
    ProgramFacts::read(input, options.into())
        .map(|program| runtime_operators(&program))
        .unwrap_or_default()
}

/// Each TLC runtime operator the search may perform an effect with, once with every
/// definition that calls it
fn runtime_operators(program: &ProgramFacts<'_, '_>) -> Vec<RuntimeUse> {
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
        .map(|(operator, within)| RuntimeUse { operator, within })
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

/// Whether the check reaches an action composition from the roots of `graph`
fn composes(input: &CompilerInput<'_>, graph: &CallGraph) -> bool {
    let mut found = false;
    each_reached(input, graph, &mut |_, e| {
        found |= matches!(e.kind, ExprKind::Compose(..));
    });
    found
}

fn unsupported(input: &CompilerInput<'_>, graph: &CallGraph) -> Result<(), DeclineReason> {
    let mut found = None;
    each_reached(input, graph, &mut |_, e| {
        if let (None, ExprKind::Unsupported(why)) = (&found, &e.kind) {
            found = Some(why.to_string());
        }
    });
    match found {
        Some(why) => Err(DeclineRule::UnsupportedSyntax.with_detail(why)),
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

/// Whether the search can evaluate again the set a kept function is over. TLC tests a member of an
/// intersection or difference by its operands, whether it has listed the set or not
fn startup_bound(input: &CompilerInput<'_>, e: &Expr) -> bool {
    use BuiltinId as B;
    match &e.kind {
        ExprKind::Label(x) => startup_bound(input, x),
        ExprKind::Builtin(B::Union | B::Intersect | B::SetMinus, sets) => {
            sets.iter().all(|s| startup_bound(input, s))
        }
        _ => startup_constructor(input, e),
    }
}

/// Constructors whose source still describes the value startup kept. Leave membership,
/// enumeration and whole-value demands to their respective specializers. A filter among them is
/// one TLC may have listed since, so `SetForm` names no form for it that a later use could end.
fn startup_constructor(input: &CompilerInput<'_>, e: &Expr) -> bool {
    use BuiltinId as B;
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Const(_) => return true,
        // Admission checks each referenced memo separately, including through aliases.
        ExprKind::Call(id, args) if args.is_empty() => {
            return input.program.ops[*id].body.is_bare_literal()
                || matches!(input.startup.memos.get(id.index()), Some(Some(_)));
        }
        // TLC evaluates the bounds once and an entry at each use, as the search does
        ExprKind::FuncCons(binds, _) => {
            return binds.iter().all(|b| startup_bound(input, &b.set));
        }
        ExprKind::Label(_)
        | ExprKind::RecordSet(_)
        | ExprKind::FuncSet(..)
        | ExprKind::Product(_)
        | ExprKind::Tuple(_)
        | ExprKind::Record(_)
        | ExprKind::SetEnum(_)
        | ExprKind::Builtin(
            B::Subset
            | B::Union
            | B::ColonGt
            | B::AtAt
            | B::Range
            | B::Minus
            | B::Plus
            | B::Neg
            | B::Boolean
            | B::Nat
            | B::IntSet
            | B::Strings,
            _,
        ) => {}
        ExprKind::SetFilter(b, _) => return startup_constructor(input, &b.set),
        _ => return false,
    }
    let mut safe = true;
    e.each_child(&mut |child| safe = safe && startup_constructor(input, child));
    safe
}

/// A startup slot needs either a canonical value or a pure constructor the search can compile.
/// The specializer admits the registers, each where the search reads it.
fn admission(
    input: &CompilerInput<'_>,
    graph: &CallGraph,
    effects: &EffectFacts,
) -> Result<(), DeclineReason> {
    let startup = &input.startup;
    let mut consts = std::collections::BTreeSet::new();
    each_reached(input, graph, &mut |_, e| {
        if let ExprKind::Const(c) = &e.kind {
            consts.insert(*c);
        }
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
        if let Some(Some(Err(err))) = startup.memos.get(id.index()) {
            let replay = matches!(
                err,
                AdmissionError::Decline(Decline::Identity(_) | Decline::Lazy(_))
            ) && op.startup.keeps_value()
                && !op.startup_reads_state
                && !op.recursive
                && !effects.op(id).any()
                && startup_constructor(input, &op.body);
            if !replay {
                return Err(DeclineReason::StartupAdmission {
                    slot: format!("definition {}", op.name),
                    err: err.clone(),
                });
            }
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
    Ok(())
}

/// Declines effects the target cannot perform
fn effects(program: &ProgramFacts<'_, '_>) -> Result<(), DeclineReason> {
    if !program.effects.reached().any() {
        return Ok(());
    }
    let why = match program.input.request.target() {
        CompileTarget::Gpu => "a GPU target performs no print, register or random effect",
        CompileTarget::Cpu(EffectGrant::Denied) => "the compilation is granted no effects",
        CompileTarget::Cpu(EffectGrant::Runtime) => return Ok(()),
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
    let merged = input.temporal.is_some();
    let temporal = input.checks.temporal.iter().filter(move |_| left_out);
    temporal.map(move |check| {
        let name = check.source.name.clone();
        if merged {
            DeclineReason::UncompiledTemporal { name }
        } else {
            DeclineRule::MissingLivenessPlan.with_detail(format!(
                "the temporal property {name}, which startup gave no liveness plan"
            ))
        }
    })
}
