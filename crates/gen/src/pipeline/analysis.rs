//! Static semantic analysis pass (Class A/B/C/D, SCCs, effect summaries) and the one solve of
//! the reachable states every later pass reads
//!
//! [`analyze`] reads the resolved program, the check plan and the canonical startup values,
//! and either returns the [`Solved`] check or declines with one typed reason, checked in this
//! order:
//!
//! 1. An active check the verdict model cannot make, a missing initial predicate, a
//!    capture the compiler cannot represent or a construct no engine evaluates
//! 2. [`DeclineReason::StartupAdmission`]: a reachable cfg constant, kept definition,
//!    captured action/invariant value, recursive function domain or (when the search reads
//!    registers) register that startup could not admit as a canonical value
//! 3. [`DeclineReason::UnsupportedFeature`] or [`DeclineReason::IdentitySensitive`]: a SYMMETRY
//!    that is no group of permutations of model values within their TLC types
//! 4. [`DeclineReason::UnboundedRecursion`]: a reachable call cycle with no proven
//!    termination measure, or a recursive LET definition
//! 5. The solve, which halts on the first construct it cannot follow exactly:
//!    [`DeclineReason::UnsupportedFeature`] for a form or value it has no rule for,
//!    [`DeclineReason::IdentitySensitive`] where TLC's answer depends on a value's Java class,
//!    heap order or lazy form, [`DeclineReason::UnsupportedEffect`] for an effect whose order
//!    no compiled search fixes (the clock, TLC's registers and statistics, named registers)
//!    Under a SYMMETRY it closes every cover over the group's images, and evaluates a VIEW on
//!    each state's least image; a VIEW whose value may tell which image TLC picks, where more
//!    than one variable moves, is [`DeclineReason::IdentitySensitive`]
//! 6. [`DeclineReason::UnsupportedEffect`]: any effect on a GPU target or where the options
//!    grant none
//!
//! The solve evaluates what the PROPERTIES read as well: an initial-state conjunct on every
//! initial state, a `[][A]_v` conjunct on every step Next generates, and the liveness atoms
//! on every state the search keeps, its stuttering step and its kept steps. None of them may
//! perform an effect, whose order against the liveness pass no compiled search fixes. A
//! SPECIFICATION's fairness is read through its atoms alone, so where no temporal PROPERTY
//! asks for a liveness pass TLC never evaluates it and neither does the solve
//!
//! An expression's class is projected from its proof and never assumed. The solve records a
//! proof for an expression only where it evaluated it, joining what every evaluation did:
//! Class D where one performed an effect, B where one may stop with TLC's error, A where
//! none did either. An expression the solve never evaluated has no proof
//! ([`Proof::Unreached`]) and no class; an operator it never evaluated is Class B, since
//! nothing about it is proven. The application proof is keyed separately by expression and
//! entry: walking an operator in a partial successor never proves it safe as a predicate

mod callgraph;
mod domain;
mod facts;
pub(super) mod fixed;
mod proof;
mod recursion;
mod rules;
mod solve;
mod transfer;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;

use warpspec_sema::evaluation::{Entry, JavaOperator, OperatorSource};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, LetGroup, LocalSlot, OpId, VarId,
};
use warpspec_sema::overrides::{BagCheck, JavaOverride};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::startup::{
    ActiveCheck, CapturedBinding, CapturedScope, CompilerInput, DeferredBinding, StartupAction,
    TemporalAtom, TemporalPlan, TemporalTest,
};
use warpspec_value::canon::CanonValue;

use self::callgraph::{CallGraph, kept};
pub(crate) use self::domain::{Cover, Iv, Keyed, Keys};
pub(crate) use self::facts::{Count, LazyForm, Listing, SetClass, SetFacts};
pub(crate) use self::proof::{Unproven, constructed};
use self::transfer::{Halt, Summary};
use crate::pipeline::survey::GpuRefusal;
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{
    Analysis, CompileOptions, DeclineReason, EffectGrant, EffectSummary, ExprClass, ModelPurpose,
    OpFacts, RecursionKind, Sort,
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

/// The frames a membership shape's set expressions are evaluated in, as one pass lays them
/// out
pub(crate) trait ShapeFrames<'a>: Clone {
    /// The frames of a global operator's body, which reads no local name
    fn global() -> Self;
    /// These frames with LET group `g`'s frame pushed
    fn let_group(&self, g: &'a LetGroup) -> Self;
    /// The expression a local name aliases with the frames it is written in: a LET
    /// definition of no arguments or an operator argument; none for an evaluated value or
    /// an operator
    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)>;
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
    pub(crate) fn reduces(&self, class: impl Fn(&'a Expr) -> SetClass) -> Option<bool> {
        match self {
            MemberShape::Whole(e, _) => class(e).reduces(),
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
            let kept = matches!(input.startup.memos.get(op.index()), Some(Some(_)));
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
pub enum OperatorCall<'p> {
    /// A module definition
    Global(OpId, &'p [Expr]),
    /// A LET definition, operator parameter or lambda
    Local(LocalSlot, &'p [Expr]),
}

/// How a reached expression is entered in one evaluation context
#[derive(Clone, Debug)]
pub enum Application<'p> {
    /// Continue the action walk, allowing assignments
    Walk,
    /// Test once as a Boolean, without forking
    Predicate,
    /// Evaluate a non-call expression as a value
    Value,
    /// Read a value computed by startup
    Kept(&'p CanonValue),
    /// Substitute ordinary arguments at their uses in an operator or lambda
    LazyOperator(OperatorCall<'p>),
    /// Evaluate the function value before evaluating the key
    EagerFunction(&'p Expr, &'p [Expr]),
    /// Enter one function body, with the eager key bound
    Selected(Selection<'p>),
    /// A built-in with eager value operands and a separate operator proof for folds
    EagerOperands(BuiltinId, &'p [Expr]),
    /// Read an unbuilt constructor's domain without materializing its entries
    LazyDomain(&'p Expr),
    /// SelectSeq takes an eager sequence and a separately resolved operator
    SelectSeq(&'p Expr, JavaOperator, &'p Expr),
}

/// The frame a function constructor's bound and body are evaluated in
#[derive(Clone, Copy, Debug)]
pub enum ConstructorScope {
    /// The caller's own, for a constructor written where it is applied
    Caller,
    /// The LET that defines the function
    Let(LocalSlot),
    /// None, for the body of a module definition
    Module,
    /// None, for a module definition whose function TLC built at startup, evaluating every entry
    /// outside any target
    Startup,
}

/// The domain and entry of an unbuilt function
#[derive(Clone, Debug)]
pub enum Selection<'p> {
    /// Evaluate the domain, then the key, then only the selected entry
    Constructor {
        /// Where the constructor's own frame is
        scope: ConstructorScope,
        /// Function target whose domain evaluation is recorded
        target: &'p Expr,
        /// Eager key evaluated in the caller
        key: &'p Expr,
        /// Domain of the one bound
        bind: &'p Bind,
        /// Body evaluated in the enclosing scope extended with the key
        body: &'p Expr,
    },
    /// Check the eager key against startup's domain and enter only the result
    SavedDomain {
        /// Eager key evaluated in the caller
        key: &'p Expr,
        /// Definition whose domain startup retained
        owner: OpId,
        /// Canonical domain, not its defining expression
        domain: CanonValue,
        /// Body entered with the key already bound
        body: &'p Expr,
        /// Definition to which the solver attributes the entry's effects
        root: &'p Expr,
    },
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
    fn of(b: BuiltinId) -> Option<Self> {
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

/// One loop shape across all reachable states and every prefix, including the seed
pub(super) struct FoldProof {
    pub method: FoldMethod,
    pub operator: JavaOperator,
    pub walk: FoldWalk,
}

/// Empty input has positive evidence, unlike a call whose conversion always failed
pub(super) enum FoldWalk {
    NotEntered,
    Empty,
    Iterates(Cover),
}

/// Entry and application facts are separate from the joined effect summary
#[derive(Default)]
pub(super) struct Applications<'p> {
    pub(super) folds: HashMap<ExprId, FoldProof>,
    /// Whether the operands of each Bags operator pass the checks of its Java method wherever
    /// it was evaluated, or fail them everywhere, none where some uses pass and others fail
    pub(super) bags: HashMap<ExprId, Option<bool>>,
    /// Maximum number of elements reached by each eager sequence walk
    pub(super) sequence_walks: HashMap<ExprId, u32>,
    /// The least and the greatest member each `lo..hi` may have, joined over every evaluation:
    /// the members an interval whose bounds a run computes is chosen from
    pub(super) interval_spans: HashMap<ExprId, (i64, i64)>,
    /// Every key each function constructor's bound sets gave it, joined over every evaluation:
    /// the keys a constructor whose domain a run computes unrolls over
    pub(super) constructor_keys: HashMap<ExprId, HashSet<CanonValue>>,
    /// Longest intermediate sequence reached by an append or concatenation
    pub(super) sequence_room: u32,
    /// How TLC holds the set each expression evaluates to and what building it charges,
    /// joined over every evaluation; an expression the solve never evaluated has none
    pub(super) set_facts: HashMap<ExprId, SetFacts>,
    /// Whether some value each expression evaluates to, of any kind, is or holds a set TLC
    /// lists in an order of its own ([`SetFacts::holds_unordered`]), joined over every
    /// evaluation; an expression the solve never evaluated has no entry
    pub(super) unordered: HashMap<ExprId, bool>,
    /// Largest set each variable needs after constraints, which `--set-cap` bounds under
    /// `--no-auto-widen`
    pub(super) kept_sets: HashMap<VarId, u32>,
    /// Sequence lengths read by a constraint, resolved through deferred calls
    pub(super) constrained_sequences: BTreeSet<VarId>,
    /// Current-state reads needed to enumerate a domain, by action root
    pub(super) domain_reads: HashMap<ExprId, BTreeSet<VarId>>,
    /// Variables whose current values a successor action reads
    pub(super) value_reads: HashMap<ExprId, BTreeSet<VarId>>,
    /// The arguments of each call into a recursive definition, none where some evaluation could
    /// not list them
    tables: HashMap<ExprId, Tabulated>,
    sites: HashMap<(ExprId, Entry), Application<'p>>,
    domains: HashMap<OpId, CanonValue>,
    pub(super) operators: HashMap<ExprId, OperatorSource<'p>>,
}

/// How many ways one evaluation of a call into a recursive definition may be told apart by its
/// arguments, each followed with those values known, which is what bounds the recursion
pub(super) const TABLE_LIMIT: usize = 64;

/// How many rows every evaluation of one call may give together. The specializer follows those
/// its known arguments leave, up to [`TABLE_LIMIT`] of them
const ROW_LIMIT: usize = 4096;

/// Every combination of values the arguments known before the call bind may take
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Table {
    /// Which arguments the rows give, each evaluated without an error or effect
    pub known: Vec<bool>,
    /// The values of the known arguments, all distinct, in the order the analysis met them
    pub rows: Vec<Vec<CanonValue>>,
}

/// The rows of every evaluation of one call, none where one of them had no table or they are
/// too many
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Tabulated {
    table: Option<Table>,
    seen: HashSet<Vec<CanonValue>>,
}

impl<'p> Applications<'p> {
    /// Joins the rows one evaluation of the call `id` gave its known arguments
    fn tabulate(&mut self, id: ExprId, new: Option<Table>) {
        let first = !self.tables.contains_key(&id);
        let Tabulated { table, seen } = self.tables.entry(id).or_default();
        let joined = match (table.take(), new) {
            (None, Some(new)) if first => Some((new.known, Vec::new(), new.rows)),
            (Some(old), Some(new)) if old.known == new.known => {
                Some((old.known, old.rows, new.rows))
            }
            (None | Some(_), _) => None,
        };
        *table = joined.and_then(|(known, mut rows, new)| {
            rows.extend(new.into_iter().filter(|row| seen.insert(row.clone())));
            (rows.len() <= ROW_LIMIT).then_some(Table { known, rows })
        });
    }

    /// The rows of the call `id`, where every evaluation of it had some
    pub(super) fn table(&self, id: ExprId) -> Option<&Table> {
        self.tables.get(&id)?.table.as_ref()
    }

    /// An argument never entered in any mode can have no deferred effects
    pub(super) fn demanded(&self, id: ExprId) -> bool {
        Entry::ALL.iter().any(|&entry| self.entered(id, entry))
    }

    /// Whether the analysis entered `id` at `entry`
    pub(super) fn entered(&self, id: ExprId, entry: Entry) -> bool {
        self.sites.contains_key(&(id, entry))
    }

    pub(super) fn get(&self, id: ExprId, entry: Entry) -> Result<&Application<'p>, DeclineReason> {
        self.sites
            .get(&(id, entry))
            .ok_or_else(|| DeclineReason::UnsupportedFeature {
                why: format!("no application proof for {id:?} at {entry:?}"),
            })
    }

    /// A fixture supplies state sorts even for reads in unreachable branches.
    /// In `FixtureMode::Solved`, all other function applications need evidence from the state
    /// walk, so a solve that declines declines the fixture too rather than leaving it no proof
    /// to read. `FixtureMode::Unsolved` skips the state walk so direct specializer/lowering
    /// tests can exercise constructs that analysis still declines.
    #[cfg(feature = "fixtures")]
    fn fixture(
        input: &'p CompilerInput<'p>,
        search: &SearchPlan<'p>,
        symmetry: Option<&Group>,
        layout: &super::types::StateSchema,
        mode: FixtureMode,
    ) -> Result<Self, DeclineReason> {
        fn visit<'p>(
            apps: &mut Applications<'p>,
            input: &'p CompilerInput<'p>,
            layout: &super::types::StateSchema,
            e: &'p Expr,
        ) {
            if let Some(plan) = rules::Rules::stored_target(e, layout) {
                apps.sites.entry((e.id(), Entry::Value)).or_insert(plan);
            }
            for entry in Entry::ALL {
                if let Ok(plan) = application(input, &mut apps.domains, e, entry) {
                    apps.sites.entry((e.id(), entry)).or_insert(plan);
                }
            }
            if let Some(source) = OperatorSource::of(e) {
                apps.operators.entry(e.id()).or_insert(source);
            }
            e.each_child(&mut |child| visit(apps, input, layout, child));
        }
        let mut apps = match mode {
            FixtureMode::Solved => solve::solve(input, search, symmetry)
                .map(|reach| reach.applications)
                .map_err(|h| halted(input, h))?,
            FixtureMode::Unsolved => Self::default(),
        };
        for e in input
            .program
            .ops
            .iter()
            .map(|(_, op)| &op.body)
            .chain([search.init])
            .chain(search.actions.iter().map(|a| a.root.expr))
            .chain(search.invariants.iter().map(|i| i.root.expr))
            .chain(search.properties().map(|c| c.root.expr))
            .chain(search.atoms().flat_map(|a| tested(&a.root.test)))
            .chain(input.checks.constraints.iter().map(|c| c.expr))
            .chain(input.checks.action_constraints.iter().map(|c| c.expr))
            .chain(&input.plan.view)
        {
            visit(&mut apps, input, layout, e);
        }
        Ok(apps)
    }
}

fn saved<'p>(
    input: &'p CompilerInput<'p>,
    domains: &mut HashMap<OpId, CanonValue>,
    e: &'p Expr,
    args: &'p [Expr],
    owner: OpId,
    root: &'p Expr,
    body: &'p Expr,
) -> transfer::R<Application<'p>> {
    use transfer::gap;
    let [key] = args else {
        return gap(e, "a saved function without one key");
    };
    let domain = match domains.entry(owner) {
        std::collections::hash_map::Entry::Occupied(value) => value.get().clone(),
        std::collections::hash_map::Entry::Vacant(slot) => {
            let Some(value) = rules::kept_domain(input, owner) else {
                return gap(e, "a recursive function without a proven saved domain");
            };
            slot.insert(value).clone()
        }
    };
    Ok(Application::Selected(Selection::SavedDomain {
        key,
        owner,
        domain,
        body,
        root,
    }))
}

/// Why a Java method whose operand order and checks are not proven has no application
fn unplanned(java: JavaOverride) -> String {
    let op = java.operator();
    format!(
        "{}!{}, a Java method without a proven operand plan",
        op.module, op.name
    )
}

/// Resolve the target before evaluating any arguments. Dynamic function targets whose
/// entry could assign or defer effects must not fall back to building all entries
fn application<'p>(
    input: &'p CompilerInput<'p>,
    domains: &mut HashMap<OpId, CanonValue>,
    e: &'p Expr,
    entry: Entry,
) -> transfer::R<Application<'p>> {
    use transfer::gap;
    if matches!(entry, Entry::BoundInit | Entry::BoundNext) {
        return Ok(Application::Predicate);
    }
    let ops = &input.program.ops;
    match &e.kind {
        ExprKind::Call(id, args) => {
            let op = &ops[*id];
            let as_written = &input.program.as_written;
            if as_written.repeats_effects(e.id()) {
                return gap(e, "a definition whose effects TLC repeats at each use");
            }
            if args.is_empty() && (entry.evaluates_value() || !as_written.holds(e.id())) {
                match input.startup.memos.get(id.index()) {
                    Some(Some(Ok(v))) => return Ok(Application::Kept(v)),
                    Some(Some(Err(_))) => return gap(e, "a definition startup did not admit"),
                    // TLC replaces a definition startup computes with its value before it
                    // walks any action, so a use tests that value and never forks, even where
                    // startup left the computation to the first use. A body that reads the
                    // state has been tried already and has none
                    Some(None) | None
                        if !entry.evaluates_value()
                            && op.startup.keeps_value()
                            && !op.startup_reads_state =>
                    {
                        return Ok(Application::Predicate);
                    }
                    Some(None) | None => {}
                }
            }
            if let Some(owner) = ops.saved_domain_owner(*id) {
                let Some(body) = op.body.function_result() else {
                    return gap(e, "a recursive entry without one guarded result");
                };
                return saved(input, domains, e, args, owner, &op.body, body);
            }
            if op.rec_fn || op.rec_dom_owner.is_some() {
                return gap(e, "a recursive function without a saved application");
            }
            // the resolver's Java wrapper forwards its own slots unchanged. Key a fold
            // by the actual call, not the shared wrapper: two calls can have unrelated
            // operators, accumulator sorts and effects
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
                return Ok(Application::EagerOperands(*b, args));
            }
            Ok(Application::LazyOperator(OperatorCall::Global(*id, args)))
        }
        ExprKind::CallLocal(slot, args) => {
            Ok(Application::LazyOperator(OperatorCall::Local(*slot, args)))
        }
        ExprKind::App(..) => gap(e, "a function application needs an evaluated target"),
        ExprKind::Builtin(BuiltinId::Subseteq, args)
            if !entry.evaluates_value() && args.len() == 2 =>
        {
            Ok(Application::Walk)
        }
        ExprKind::Builtin(..) if !entry.evaluates_value() => Ok(Application::Predicate),
        // the operand's checks precede the source body, which gives the result
        ExprKind::Builtin(
            b @ BuiltinId::BagMethod(
                BagCheck::Set
                | BagCheck::Function
                | BagCheck::Sum
                | BagCheck::Difference
                | BagCheck::Member
                | BagCheck::Copies,
            ),
            args,
        ) => Ok(Application::EagerOperands(*b, args)),
        ExprKind::Builtin(
            BuiltinId::BagMethod(check @ (BagCheck::Image | BagCheck::Subset | BagCheck::Union)),
            _,
        ) => gap(e, unplanned(check.method())),
        ExprKind::Builtin(BuiltinId::Java(j), _) => gap(e, unplanned(j.id())),
        ExprKind::Builtin(
            BuiltinId::SelectSeq
            | BuiltinId::SortSeq
            | BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::RemoveFirstMatch
            | BuiltinId::DotDiGraph,
            _,
        ) => gap(e, "a Java method without a proven operand plan"),
        ExprKind::Builtin(b, args) => Ok(Application::EagerOperands(*b, args)),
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
            Entry::Init => gap(e, "an unsupported action entry"),
        },
        ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..)
        | ExprKind::Fresh(_) => {
            if entry.evaluates_value() {
                Ok(Application::Value)
            } else {
                gap(e, "an unsupported action entry")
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

/// What the solve proved of one expression
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Proof {
    /// The search never evaluates it, so nothing about it is proven
    Unreached,
    /// Every evaluation the search makes of it, joined
    Proven {
        /// Some evaluation may stop with TLC's error
        may_fault: bool,
        /// The effects some evaluation may perform
        effects: EffectSummary,
    },
}

/// One lexical frame, with no deferred argument or failed admission left to interpret
pub(super) enum Capture<'a> {
    Values(Vec<&'a CanonValue>),
    Definitions(&'a LetGroup),
}

/// The predicate and its frames, in the order in which to push them
pub(super) struct Scoped<'a, T> {
    pub root: &'a T,
    pub frames: Vec<Capture<'a>>,
}

/// The executable part of startup, shared by the solver and the specializer
pub(super) struct SearchPlan<'a> {
    pub init: &'a Expr,
    pub next: &'a Expr,
    pub actions: Vec<Scoped<'a, StartupAction<'a>>>,
    pub invariants: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// PROPERTY conjuncts checked on every initial state
    pub init_properties: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// `[][A]_v` PROPERTY conjuncts checked on every step Next generates
    pub action_properties: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// The liveness pass's state atoms, in schedule order
    pub state_atoms: Vec<Scoped<'a, TemporalAtom<'a>>>,
    /// The liveness pass's step atoms, in schedule order
    pub step_atoms: Vec<Scoped<'a, TemporalAtom<'a>>>,
}

/// The expressions a liveness atom evaluates
pub(super) fn tested<'a>(test: &TemporalTest<&'a Expr>) -> Vec<&'a Expr> {
    match *test {
        TemporalTest::Pred(p) => vec![p],
        TemporalTest::Enabled { act, sub }
        | TemporalTest::Angle { act, sub, .. }
        | TemporalTest::Square { act, sub }
        | TemporalTest::Implied { act, sub } => vec![act, sub],
    }
}

/// A frame whose deferred LET definitions are resolved, before value admission runs
enum PreparedFrame<'a> {
    Values {
        depth: usize,
        bindings: Vec<&'a Result<CanonValue, warpspec_value::canon::AdmissionError>>,
    },
    Definitions(&'a LetGroup),
}

/// Startup actions and invariants with deferred bindings resolved, ready for call-graph
/// construction and step-2 admission
struct PreparedPlan<'a> {
    init: &'a Expr,
    next: &'a Expr,
    actions: Vec<Prepared<'a, StartupAction<'a>>>,
    invariants: Vec<Prepared<'a, ActiveCheck<'a>>>,
    init_properties: Vec<Prepared<'a, ActiveCheck<'a>>>,
    action_properties: Vec<Prepared<'a, ActiveCheck<'a>>>,
    state_atoms: Vec<Prepared<'a, TemporalAtom<'a>>>,
    step_atoms: Vec<Prepared<'a, TemporalAtom<'a>>>,
}

/// One startup predicate and its frames, innermost last
type Prepared<'a, T> = (&'a T, Vec<PreparedFrame<'a>>);

/// `roots` with the deferred bindings of each one's scope resolved
fn resolved<'a, T>(
    input: &'a CompilerInput<'_>,
    roots: &'a [T],
    scope: impl Fn(&'a T) -> &'a CapturedScope,
    label: impl Fn(&T) -> String,
) -> Result<Vec<Prepared<'a, T>>, DeclineReason> {
    roots
        .iter()
        .map(|r| Ok((r, resolve_deferred(input, scope(r), || label(r))?)))
        .collect()
}

/// `roots` with every value their frames hold admitted
fn admitted<'a, T>(
    roots: Vec<Prepared<'a, T>>,
    label: impl Fn(&T) -> String,
) -> Result<Vec<Scoped<'a, T>>, DeclineReason> {
    roots
        .into_iter()
        .map(|(root, frames)| {
            let frames = admit_frames(frames, || label(root))?;
            Ok(Scoped { root, frames })
        })
        .collect()
}

fn action_label(a: &StartupAction<'_>) -> String {
    format!("action {} at split {}", a.name, a.split)
}

fn invariant_label(c: &ActiveCheck<'_>) -> String {
    format!("invariant {}", c.source.name)
}

fn property_label(c: &ActiveCheck<'_>) -> String {
    format!("property {}", c.source.name)
}

fn atom_label(a: &TemporalAtom<'_>) -> String {
    format!("the liveness atom {}", a.label)
}

impl<'a> PreparedPlan<'a> {
    fn prepare(input: &'a CompilerInput<'_>) -> Result<Self, DeclineReason> {
        let Some(init) = &input.plan.init else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the specification states no initial predicate".into(),
            });
        };
        let Some(next) = &input.plan.next else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the specification states no next-state action".into(),
            });
        };
        let checks = &input.checks;
        let (state, step) =
            temporal_plan(input).map_or((&[][..], &[][..]), |p| (&p.state, &p.step));
        Ok(Self {
            init,
            next,
            actions: resolved(input, &input.actions, |a| &a.scope, action_label)?,
            invariants: resolved(input, &checks.invariants, |c| &c.scope, invariant_label)?,
            init_properties: resolved(input, &checks.init, |c| &c.scope, property_label)?,
            action_properties: resolved(input, &checks.action, |c| &c.scope, property_label)?,
            state_atoms: resolved(input, state, |a| &a.scope, atom_label)?,
            step_atoms: resolved(input, step, |a| &a.scope, atom_label)?,
        })
    }

    fn roots(&self, input: &'a CompilerInput<'_>) -> Vec<&'a Expr> {
        let plan = input.plan;
        let mut roots = vec![self.init];
        let checks = self
            .invariants
            .iter()
            .chain(&self.init_properties)
            .chain(&self.action_properties)
            .map(|(c, fs)| (vec![c.expr], fs));
        let atoms = self
            .state_atoms
            .iter()
            .chain(&self.step_atoms)
            .map(|(a, fs)| (tested(&a.test), fs));
        for (exprs, frames) in self
            .actions
            .iter()
            .map(|(a, fs)| (vec![a.expr], fs))
            .chain(checks)
            .chain(atoms)
        {
            roots.extend(exprs);
            for frame in frames {
                if let PreparedFrame::Definitions(group) = frame {
                    roots.extend(group.defs.iter().map(|d| &d.body));
                }
            }
        }
        roots.extend(input.checks.constraints.iter().map(|c| c.expr));
        roots.extend(input.checks.action_constraints.iter().map(|c| c.expr));
        // startup supplies the evaluated group, only ordinary reads need the definition
        roots.extend(&plan.view);
        roots
    }

    fn admit(self) -> Result<SearchPlan<'a>, DeclineReason> {
        Ok(SearchPlan {
            init: self.init,
            next: self.next,
            actions: admitted(self.actions, action_label)?,
            invariants: admitted(self.invariants, invariant_label)?,
            init_properties: admitted(self.init_properties, property_label)?,
            action_properties: admitted(self.action_properties, property_label)?,
            state_atoms: admitted(self.state_atoms, atom_label)?,
            step_atoms: admitted(self.step_atoms, atom_label)?,
        })
    }
}

impl<'a> SearchPlan<'a> {
    /// The PROPERTY conjuncts checked as the search meets each state or step
    pub fn properties(&self) -> impl Iterator<Item = &Scoped<'a, ActiveCheck<'a>>> {
        self.init_properties.iter().chain(&self.action_properties)
    }

    /// Every liveness atom, state atoms first
    pub fn atoms(&self) -> impl Iterator<Item = &Scoped<'a, TemporalAtom<'a>>> {
        self.state_atoms.iter().chain(&self.step_atoms)
    }

    #[cfg(feature = "fixtures")]
    fn new(input: &'a CompilerInput<'_>) -> Result<Self, DeclineReason> {
        let plan = PreparedPlan::prepare(input)?.admit()?;
        plan.check_nonrecursive_captures()?;
        Ok(plan)
    }

    fn check_nonrecursive_captures(&self) -> Result<(), DeclineReason> {
        for frames in self
            .actions
            .iter()
            .map(|a| &a.frames)
            .chain(self.invariants.iter().map(|c| &c.frames))
            .chain(self.properties().map(|c| &c.frames))
            .chain(self.atoms().map(|a| &a.frames))
        {
            for frame in frames {
                if let Capture::Definitions(group) = frame {
                    nonrecursive(group)?;
                }
            }
        }
        Ok(())
    }
}

/// Resolve each captured frame's deferred bindings against the frozen program's LET groups
/// without inspecting startup value admission yet
fn resolve_deferred<'a>(
    input: &'a CompilerInput<'_>,
    scope: &'a CapturedScope,
    label: impl Fn() -> String,
) -> Result<Vec<PreparedFrame<'a>>, DeclineReason> {
    let mut frames = Vec::with_capacity(scope.frames.len());
    for (depth, frame) in scope.frames.iter().enumerate() {
        if let Some(CapturedBinding::Deferred(DeferredBinding::Definition(first_id))) =
            frame.first()
            && let Some(&group) = input.let_groups.get(first_id)
            && group.defs.len() == frame.len()
            && frame.iter().zip(&group.defs).all(|(binding, def)| {
                matches!(
                    binding,
                    CapturedBinding::Deferred(DeferredBinding::Definition(id))
                        if *id == def.body.id()
                )
            })
        {
            frames.push(PreparedFrame::Definitions(group));
            continue;
        }
        let mut values = Vec::with_capacity(frame.len());
        for (index, binding) in frame.iter().enumerate() {
            match binding {
                CapturedBinding::Value(value) => values.push(value),
                CapturedBinding::Deferred(kind) => {
                    return Err(DeclineReason::UnsupportedFeature {
                        why: format!("{} capture {depth}:{index} is a deferred {kind:?}", label()),
                    });
                }
            }
        }
        frames.push(PreparedFrame::Values {
            depth,
            bindings: values,
        });
    }
    frames.reverse();
    Ok(frames)
}

fn admit_frames<'a>(
    prepared: Vec<PreparedFrame<'a>>,
    label: impl Fn() -> String,
) -> Result<Vec<Capture<'a>>, DeclineReason> {
    let mut frames = Vec::with_capacity(prepared.len());
    for frame in prepared {
        match frame {
            PreparedFrame::Definitions(group) => frames.push(Capture::Definitions(group)),
            PreparedFrame::Values { depth, bindings } => {
                let mut values = Vec::with_capacity(bindings.len());
                for (index, binding) in bindings.into_iter().enumerate() {
                    match binding {
                        Ok(value) => values.push(value),
                        Err(err) => {
                            return Err(DeclineReason::StartupAdmission {
                                slot: format!("{} capture {depth}:{index}", label()),
                                err: err.clone(),
                            });
                        }
                    }
                }
                frames.push(Capture::Values(values));
            }
        }
    }
    Ok(frames)
}

#[cfg(feature = "fixtures")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FixtureMode {
    Solved,
    Unsolved,
}

/// A check the analysis accepted: its classes and the reachable states, solved once
///
/// Only [`analyze`] builds one, and [`crate::pipeline::schema::infer_schema`] encodes its
/// covers without evaluating anything again
pub struct Solved<'i, 's> {
    input: &'i CompilerInput<'s>,
    pub(super) search: SearchPlan<'i>,
    opts: CompileOptions,
    analysis: Analysis,
    proofs: HashMap<ExprId, Summary>,
    pub(super) applications: Applications<'i>,
    #[cfg(feature = "fixtures")]
    fixture: Option<FixtureMode>,
    generated: Vec<Option<Cover>>,
    view: Option<Cover>,
    symmetry: Option<Group>,
}

impl<'i, 's> Solved<'i, 's> {
    /// The classes, recursion kinds and effects of the program
    pub fn analysis(&self) -> &Analysis {
        &self.analysis
    }

    /// The input the check was solved for
    pub fn input(&self) -> &'i CompilerInput<'s> {
        self.input
    }

    /// The layout knobs the check was solved under
    pub fn options(&self) -> &CompileOptions {
        &self.opts
    }

    /// The application rule proved at this site and entry, never another entry's rule
    pub fn application(&self, id: ExprId, entry: Entry) -> Result<&Application<'i>, DeclineReason> {
        self.applications.get(id, entry)
    }

    /// What the solve proved of the expression `id`
    pub fn proof(&self, id: ExprId) -> Proof {
        match self.proofs.get(&id) {
            Some(s) => Proof::Proven {
                may_fault: s.may_fault,
                effects: s.effects,
            },
            None => Proof::Unreached,
        }
    }

    /// Every value each state variable takes in a state the search generates, none for a
    /// variable no generated state gives a value
    pub(crate) fn generated(&self) -> &[Option<Cover>] {
        &self.generated
    }

    /// Every value the VIEW takes in a state the search keeps, where the check has one
    pub(crate) fn view(&self) -> Option<&Cover> {
        self.view.as_ref()
    }

    /// The group of the cfg's SYMMETRY, over whose images the generated covers are closed
    pub(crate) fn symmetry(&self) -> Option<&Group> {
        self.symmetry.as_ref()
    }
}

#[cfg(feature = "fixtures")]
impl<'i, 's> Solved<'i, 's> {
    pub(super) fn fixture_applications(
        &self,
        layout: &super::types::StateSchema,
    ) -> Option<Result<Applications<'i>, DeclineReason>> {
        self.fixture.map(|mode| {
            Applications::fixture(
                self.input,
                &self.search,
                self.symmetry.as_ref(),
                layout,
                mode,
            )
        })
    }

    /// A solved check of `input` a test states: the classes `analysis` gives, with no solve
    /// behind them, so nothing is proven and no state is generated
    pub(crate) fn from_parts(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: Analysis,
    ) -> Result<Self, DeclineReason> {
        Self::fixture_with(input, opts, analysis, FixtureMode::Solved)
    }

    /// A fixture check that skips the analysis state walk so later-pass tests can exercise
    /// constructs analysis still declines
    pub(crate) fn from_parts_unsolved(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: Analysis,
    ) -> Result<Self, DeclineReason> {
        Self::fixture_with(input, opts, analysis, FixtureMode::Unsolved)
    }

    fn fixture_with(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: Analysis,
        mode: FixtureMode,
    ) -> Result<Self, DeclineReason> {
        let search = SearchPlan::new(input)?;
        Ok(Solved {
            input,
            applications: Applications::default(),
            fixture: Some(mode),
            search,
            opts,
            analysis,
            proofs: HashMap::new(),
            generated: Vec::new(),
            view: None,
            symmetry: Group::parse(input)?,
        })
    }
}

impl fmt::Debug for Solved<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Solved")
            .field("analysis", &self.analysis)
            .field("proven", &self.proofs.len())
            .finish_non_exhaustive()
    }
}

/// The solved check of `input`, or why the compiler declines it
pub fn analyze<'i, 's>(
    input: &'i CompilerInput<'s>,
    opts: CompileOptions,
) -> Result<Solved<'i, 's>, DeclineReason> {
    if input.request.purpose() == ModelPurpose::VerdictReady {
        uncompiled_checks(input)?;
    }
    let (solved, reached) = solve_check(input, opts).map_err(|e| match e {
        Unsolved::Declined(reason) => reason,
        Unsolved::Halted(h) => halted(input, h),
    })?;
    effects(input, &solved.analysis.op_facts, reached)?;
    Ok(solved)
}

/// Why a check has no solve
enum Unsolved {
    /// A check before the solve declined
    Declined(DeclineReason),
    /// The solve halted at one expression
    Halted(Halt),
}

impl From<DeclineReason> for Unsolved {
    fn from(reason: DeclineReason) -> Self {
        Self::Declined(reason)
    }
}

/// A GPU target's solved check with every reason its effects give the target to refuse it,
/// where [`analyze`] stops at the first. It leaves the checks no pass compiles
/// ([`uncompiled`]) to the caller, whose package may hold none of them
pub(super) fn survey<'i, 's>(
    input: &'i CompilerInput<'s>,
    opts: CompileOptions,
) -> Result<(Solved<'i, 's>, Vec<GpuRefusal>), GpuRefusal> {
    let (solved, reached) = solve_check(input, opts).map_err(|e| match e {
        Unsolved::Declined(reason) => reason.into(),
        Unsolved::Halted(h) => {
            let runtime = match &h {
                Halt::Effect { expr, why: _ } => runtime_at(input, *expr),
                Halt::Expansion(_)
                | Halt::IntegerWidth
                | Halt::Gap { .. }
                | Halt::Identity { .. }
                | Halt::Resource { .. }
                | Halt::Unproven { .. }
                | Halt::Symmetry(_)
                | Halt::Recursion { .. } => None,
            };
            runtime.unwrap_or_else(|| halted(input, h).into())
        }
    })?;
    let mut refusals = runtime_operators(input, &solved);
    if let Err(reason) = effects(input, &solved.analysis.op_facts, reached)
        && refusals.is_empty()
    {
        refusals.push(reason.into());
    }
    Ok((solved, refusals))
}

/// Each TLC runtime operator the solve reached performing an effect, once with every
/// definition that calls it
fn runtime_operators(input: &CompilerInput<'_>, solved: &Solved<'_, '_>) -> Vec<GpuRefusal> {
    let mut found: Vec<(JavaOverride, Vec<OpId>)> = Vec::new();
    let mut visit = |within: OpId, e: &Expr| {
        let ExprKind::Builtin(b, _) = &e.kind else {
            return;
        };
        let performed =
            matches!(solved.proof(e.id()), Proof::Proven { effects, .. } if effects.any());
        let Some(source) = b.effect_source().filter(|id| performed && !id.pure()) else {
            return;
        };
        match found.iter_mut().find(|(id, _)| *id == source) {
            Some((_, ops)) if ops.contains(&within) => {}
            Some((_, ops)) => ops.push(within),
            None => found.push((source, vec![within])),
        }
    };
    for (id, op) in input.program.ops.iter() {
        each_nested(&op.body, &mut |e| visit(id, e));
    }
    found
        .into_iter()
        .map(|(operator, within)| GpuRefusal::Runtime { operator, within })
        .collect()
}

/// The TLC runtime operator applied at `id`, none where another construct performs the effect
fn runtime_at(input: &CompilerInput<'_>, id: ExprId) -> Option<GpuRefusal> {
    let within = owner(input, id)?;
    let mut operator = None;
    each_nested(&input.program.ops[within].body, &mut |e| {
        if e.id() == id
            && let ExprKind::Builtin(b, _) = &e.kind
        {
            operator = b.effect_source();
        }
    });
    Some(GpuRefusal::Runtime {
        operator: operator?,
        within: vec![within],
    })
}

fn each_nested(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    e.each_child(&mut |c| each_nested(c, f));
}

/// The solve of `input` before its target judges the effects it reached, with those effects
fn solve_check<'i, 's>(
    input: &'i CompilerInput<'s>,
    opts: CompileOptions,
) -> Result<(Solved<'i, 's>, EffectSummary), Unsolved> {
    let plan = input.plan;
    let prepared = PreparedPlan::prepare(input)?;
    let graph = CallGraph::new(input, prepared.roots(input));
    unsupported(input, &graph)?;
    admission(input, &graph)?;
    startup_functions(input, &graph)?;
    let symmetry = Group::parse(input)?;
    let search = prepared.admit()?;

    let sccs = graph.sccs();
    let mut op_recursion = vec![RecursionKind::NonRecursive; input.program.ops.len()];
    let mut unbounded = None;
    for scc in &sccs {
        let kind = recursion::classify(input, &graph, scc);
        for id in scc {
            op_recursion[id.index()] = kind;
        }
        // an operator's calls are followed argument by argument, while nothing follows a
        // recursive function's
        if kind == RecursionKind::Unsupported
            && scc.iter().any(|id| {
                let op = &input.program.ops[*id];
                op.rec_fn || op.rec_dom_owner.is_some()
            })
            && unbounded.is_none()
            && scc.iter().any(|id| graph.reachable[id.index()])
        {
            unbounded = Some(scc.clone());
        }
    }
    if let Some(scc) = unbounded {
        let names: Vec<&str> = scc
            .iter()
            .map(|id| input.program.ops[*id].name.as_str())
            .collect();
        return Err(unbounded_recursion(scc, &names.join(", ")).into());
    }
    recursive_methods(input, &graph, &search)?;

    let reach = solve::solve(input, &search, symmetry.as_ref()).map_err(Unsolved::Halted)?;
    if let (Some(group), Some(view)) = (&symmetry, &plan.view) {
        view_order(input, group, view, &reach.generated)?;
    }

    let class_of = |s: Summary| match (s.effects.any(), s.may_fault) {
        (true, _) => ExprClass::Effectful,
        (false, true) => ExprClass::ValueFault,
        (false, false) => ExprClass::ValuePure,
    };
    let op_facts: Vec<OpFacts> = input
        .program
        .ops
        .iter()
        .map(
            |(id, op)| match (kept(input, id), reach.proofs.get(&op.body.id())) {
                (true, _) => OpFacts::Kept,
                (false, Some(s)) => OpFacts::Solved {
                    class: class_of(*s),
                    effects: s.effects,
                },
                (false, None) => OpFacts::Unsolved,
            },
        )
        .collect();
    let expr_classes: BTreeMap<ExprId, ExprClass> = reach
        .proofs
        .iter()
        .map(|(id, s)| (*id, class_of(*s)))
        .collect();
    let reached = graph
        .roots
        .iter()
        .filter_map(|e| reach.proofs.get(&e.id()))
        .fold(EffectSummary::default(), |acc, s| acc.join(s.effects));
    let solved = Solved {
        input,
        search,
        opts,
        analysis: Analysis {
            op_facts,
            op_recursion,
            sccs,
            expr_classes,
            uses_runtime_effects: reached.any(),
            gpu_eligible: !reached.any(),
        },
        proofs: reach.proofs,
        applications: reach.applications,
        #[cfg(feature = "fixtures")]
        fixture: None,
        generated: reach.generated,
        view: reach.view,
        symmetry,
    };
    Ok((solved, reached))
}

/// Declines a VIEW whose value may tell which of a state's images it is evaluated on. TLC
/// takes the least image comparing the variables in the order of SANY's symbol table, so with
/// two variables that move, the image the compiled code takes may be another. The variables
/// that may move are read from the covers of every generated state, which hold each state the
/// search meets
fn view_order(
    input: &CompilerInput<'_>,
    group: &Group,
    view: &Expr,
    generated: &[Option<Cover>],
) -> Result<(), DeclineReason> {
    let tree = &input.startup.tree;
    let moved = generated
        .iter()
        .map(|c| c.as_ref().map_or(Ok(false), |c| c.moved(group, tree)))
        .collect::<Result<Vec<bool>, _>>()?;
    if moved.iter().filter(|&&m| m).count() < 2 {
        return Ok(());
    }
    let program = input.program;
    let reads = ViewProjection::analyze(view, program.ops.as_slice(), program.vars.len());
    if reads.order_independent(&moved) {
        return Ok(());
    }
    Err(DeclineReason::IdentitySensitive {
        op: owner(input, view.id()),
        expr: Some(view.id()),
        why: "a VIEW with SYMMETRY that may tell which image TLC picks by the order of SANY's \
              symbol table"
            .into(),
    })
}

/// The decline a halted solve stands for, naming the operator whose body holds the site
fn halted(input: &CompilerInput<'_>, h: Halt) -> DeclineReason {
    match h {
        Halt::Expansion(e) => e.into(),
        Halt::IntegerWidth => DeclineReason::IntegerWidth,
        Halt::Gap { expr, why } => DeclineReason::UnsupportedFeature {
            why: format!("the analysis does not follow expression {expr:?}: {why}"),
        },
        Halt::Identity { expr, why } => DeclineReason::IdentitySensitive {
            op: owner(input, expr),
            expr: Some(expr),
            why,
        },
        Halt::Effect { expr, why } => DeclineReason::UnsupportedEffect {
            op: owner(input, expr),
            why,
        },
        Halt::Resource { expr, stop } => DeclineReason::ResourceLimit {
            expr: Some(expr),
            stop,
        },
        Halt::Unproven { expr, why } => unproven(input, Some(expr), why),
        Halt::Symmetry(why) => why,
        Halt::Recursion { name } => {
            let ops = input.program.ops.iter();
            let scc = ops.filter(|(_, op)| op.recursive && op.name == name);
            unbounded_recursion(scc.map(|(id, _)| id).collect(), &name)
        }
    }
}

/// The decline an operation [`require`] could not prove stands for at `expr`
pub(crate) fn unproven(
    input: &CompilerInput<'_>,
    expr: Option<ExprId>,
    why: Unproven,
) -> DeclineReason {
    match why {
        Unproven::Size { entries, limit } => DeclineReason::UnboundedSet {
            expr,
            entries,
            limit,
        },
        Unproven::Form(why) => DeclineReason::IdentitySensitive {
            op: expr.and_then(|e| owner(input, e)),
            expr,
            why: why.into(),
        },
    }
}

/// The operator whose body holds the expression `id`
fn owner(input: &CompilerInput<'_>, id: ExprId) -> Option<OpId> {
    fn holds(e: &Expr, id: ExprId) -> bool {
        if e.id() == id {
            return true;
        }
        let mut found = false;
        e.each_child(&mut |c| found = found || holds(c, id));
        found
    }
    input
        .program
        .ops
        .iter()
        .find(|(_, op)| holds(&op.body, id))
        .map(|(id, _)| id)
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
        if let Some(Some(Err(err))) = startup.memos.get(id.index()) {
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

fn unbounded_recursion(scc: Vec<OpId>, names: &str) -> DeclineReason {
    DeclineReason::UnboundedRecursion {
        scc,
        why: format!(
            "{names} recurse with no proven measure that decreases on every recursive call"
        ),
    }
}

/// Declines a recursive definition of `group`
fn nonrecursive(group: &LetGroup) -> Result<(), DeclineReason> {
    match group.defs.iter().find(|d| d.recursive) {
        Some(d) => Err(unbounded_recursion(Vec::new(), &d.name)),
        None => Ok(()),
    }
}

/// Declines a Bags operator TLC computes in Java, whose definition recurses in helpers it never
/// evaluates: the operator is what the model uses, so the decline names it
fn recursive_methods(
    input: &CompilerInput<'_>,
    graph: &CallGraph,
    search: &SearchPlan<'_>,
) -> Result<(), DeclineReason> {
    search.check_nonrecursive_captures()?;
    let mut recursive = false;
    let mut method = None;
    each_reached(input, graph, &mut |_, e| match &e.kind {
        ExprKind::Let(g, _) => recursive |= nonrecursive(g).is_err(),
        ExprKind::Builtin(BuiltinId::BagMethod(check @ (BagCheck::Image | BagCheck::Union)), _)
            if method.is_none() =>
        {
            method = Some(unplanned(check.method()));
        }
        _ => {}
    });
    match method {
        Some(why) if recursive => Err(DeclineReason::UnsupportedFeature { why }),
        Some(_) | None => Ok(()),
    }
}

/// Declines effects the target cannot perform
fn effects(
    input: &CompilerInput<'_>,
    op_facts: &[OpFacts],
    reached: EffectSummary,
) -> Result<(), DeclineReason> {
    let target = input.request.target();
    let denied = target.effects() == EffectGrant::Denied;
    // the operator to name: the first solver-proven one whose own effects show the problem
    let owner = |bad: &dyn Fn(EffectSummary) -> bool| {
        input
            .program
            .ops
            .iter()
            .find(|(id, _)| op_facts[id.index()].effects().is_some_and(&bad))
            .map(|(id, _)| id)
    };
    if reached.any() && target.is_gpu() {
        return Err(DeclineReason::UnsupportedEffect {
            op: owner(&|e: EffectSummary| e.any()),
            why: "a GPU target performs no print, register or random effect".into(),
        });
    }
    if reached.any() && denied {
        return Err(DeclineReason::UnsupportedEffect {
            op: owner(&|e: EffectSummary| e.any()),
            why: "the compilation is granted no effects".into(),
        });
    }
    Ok(())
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
