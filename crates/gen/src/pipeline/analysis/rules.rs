//! The evaluation rule of every expression form, in value mode and in action mode
//!
//! [`Rules::eval`] evaluates an expression to the values it may take and [`Rules::act`] walks
//! an action (or `Init`) as TLC's successor walk does: conjunctions in order, every disjunct,
//! `x' = e`, `x' \in S` and `x' \subseteq S` assigning a variable the path has not assigned
//! yet, every other part tested as a guard. An assignment's target and an `UNCHANGED` part
//! name their variable through operator parameters, parameterless definitions, LET
//! definitions and labels as TLC resolves them; `UNCHANGED` compares any other value in both
//! states. Both are the only wrappers that record what an expression does:
//! each evaluation's [`Summary`] joins into the expression's proof, so an expression the
//! search never evaluates has no proof at all, and one it evaluates is proven to do exactly
//! what its flows did.
//!
//! The rules compose flows from [`super::transfer`]'s primitives and never make an outcome
//! up. Operator arguments and LET definitions are evaluated where they are used, in their
//! own frames and the state of the use, so `P(x)` with `P(a) == a'` reads `x` in the next
//! state as TLC does. A value quantifier answers every order the set may be enumerated in;
//! an action `\A` follows TLC's order, the first member of the normalized set and then the
//! rest from the last. Every form the rules do not follow exactly halts the analysis

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_lir::budget::NodeBudget;
use warpspec_sema::evaluation::{AfterAssigned, Constructor, Entry, FunctionTarget, JavaOperator};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, LetGroup, Literal, LocalSlot, OpId, PathEl, VarId,
};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::plan::ResolvedProgram;
use warpspec_sema::startup::{CompilerInput, TemporalTest};
use warpspec_value::canon::{CanonValue, Node, Sorts, Store, ops};

use super::callgraph::kept;
use super::domain::{Iv, Keys, Lazy, Limits, Val};
use super::facts::{Listing, SetFacts};
use super::fixed::{self, Get, Setting};
use super::proof::{Operation, converted};
use super::transfer::{
    AsSequence, Binding, BooleanResult, Closure, Cx, Env, Flow, Halt, IntCmp, IntOp, Kit,
    MEMBER_LIMIT, NormalizedMembers, Operand, PossibleMembers, R, Selected, SetOp, SetUnary, Spot,
    Summary, Target, Tested, Update, Uses, gap, identity, proven, too_large,
};
use super::{
    Application, Applications, ConstructorScope, Cover, FoldMethod, FoldProof, FoldWalk,
    MemberShape, OperatorCall, OperatorSource, Selection, ShapeFrames, TABLE_LIMIT, Table,
    UnionOrder, application, member_shape, saved,
};
use crate::pipeline::types::EffectSummary;

/// Calls nested in one another before the analysis stops following a recursion
const CALL_DEPTH: usize = 200;

/// Expressions one analysis evaluates before it stops
const STEP_LIMIT: u64 = 50_000_000;

/// Paths one expression may end on before the analysis stops
const FLOW_LIMIT: usize = 1 << 14;

/// A built-in operator the rules compute from its evaluated operands
#[derive(Clone, Debug)]
enum Prim {
    Arith(IntOp),
    Neg,
    Cmp(IntCmp),
    Range,
    Infinite(Lazy),
    Booleans,
    Sets(SetOp),
    Subseteq,
    Unary(SetUnary),
    SeqOf,
    Len,
    Head,
    Tail,
    Append,
    Concat,
    SubSeq,
    IsFinite,
    Cardinality,
    Print,
    PrintT,
    Assert,
    TlcSet,
    ColonGt,
    AtAt,
    ToString,
    TlcEval,
}

/// When TLC enumerates a bound's set: as it evaluates the construct (a quantifier, a CHOOSE,
/// a set map, an action `\E` or `\A`), or only where the value it builds is used (a set
/// filter, a function constructor), which checks that the set is one only then
#[derive(Clone, Copy)]
enum Demand {
    Eager,
    Lazy,
}

/// Resolving a built target already evaluated it, so do not enter it a second time
enum Step<'p> {
    Enter(Application<'p>),
    Applied(Flow<'p, Val>),
}

/// The `KeepLazy` flag of TLC's `EvalControl`, which decides whether a constructor over sets
/// TLC computes at once builds its function. `Tool` hands the control it was given to every
/// operand of every form, and sets the flag in one place, on the function an application
/// applies. An application's key and the body it enters take the control of the application
#[derive(Clone, Copy, PartialEq, Eq)]
enum Control {
    /// The flag is clear, as at the start of every action, predicate and constant
    Build,
    /// The flag is set
    KeepLazy,
    /// A value read with the flag clear that TLC keeps from its first use (`LazyValue`). TLC
    /// ignores the flag when it reuses one, so an earlier use may have set it
    Cached,
    /// The flag is set, and of the function the expression ends on only the domain is read
    Domain,
}

impl From<FunctionTarget> for Control {
    fn from(target: FunctionTarget) -> Self {
        match target {
            FunctionTarget::Reduce => Control::Build,
            FunctionTarget::KeepLazy => Control::KeepLazy,
        }
    }
}

#[derive(Clone, Copy)]
enum Reads {
    Value,
    Successor(ExprId),
    /// The current state's variables a check of one state reads, by the check's root
    State(ExprId),
    Domain(ExprId),
    Constraint,
    Length,
}

/// What TLC's constant processing makes of a definition
#[derive(Clone, Copy)]
enum ConstantEnd {
    /// A value, which `built` says is sure to be no function TLC still keeps unbuilt
    Value {
        built: bool,
    },
    Error,
}

#[derive(Clone, Copy)]
enum SetUse {
    Value,
    Membership,
}

/// A value with how TLC holds it
type Facted = (Val, SetFacts);

struct FoldCall<'p> {
    at: &'p Expr,
    method: FoldMethod,
    op: Closure<'p>,
}

/// The function constructors whose errors depend on whether TLC built the function
#[derive(Default)]
struct Constructors {
    /// Read without evaluating every entry, for one entry or for the domain
    entered: HashSet<ExprId>,
    /// Built with an entry that may fail, in a value TLC keeps from its first use
    failing: HashSet<ExprId>,
}

/// How the values TLC keeps from their first use (`LazyValue`), an operator's arguments and
/// the definitions of a LET it evaluates for a value, were read, each by its expression
#[derive(Default)]
struct KeptReads {
    /// Read where `KeepLazy` may be set, which leaves a function TLC makes in it unbuilt
    lazily: HashSet<ExprId>,
    /// Read with the flag clear, making a function whose form the flag decides
    built: HashSet<ExprId>,
    /// Those of both kinds an earlier walk met. Any use of one may find the other's value
    shared: HashSet<ExprId>,
    /// Those being evaluated now, outermost first
    open: Vec<ExprId>,
    /// Whether an entry of a function made unbuilt is being evaluated, which TLC evaluates
    /// under the control of a later use
    entry: bool,
}

/// The evaluator, and the proof of every expression it has evaluated
pub(crate) struct Rules<'p> {
    pub kit: Kit<'p>,
    input: &'p CompilerInput<'p>,
    program: &'p ResolvedProgram,
    proofs: HashMap<ExprId, Summary>,
    applications: Applications<'p>,
    control: Control,
    constructors: Constructors,
    kept_reads: KeptReads,
    reads: Reads,
    /// How the walk takes the conjuncts after the last assignment
    after_assigned: AfterAssigned,
    depth: usize,
    /// The bodies whose calls are followed with known arguments, as they reach a recursive
    /// definition
    unrolled: Rc<HashSet<ExprId>>,
    /// The bodies of the LET definitions whose calls give one value for one state and arguments
    settled: Rc<HashSet<ExprId>>,
    /// The calls of recursive definitions being followed, innermost last
    recursing: Vec<Recursing>,
    steps: u64,
    expansion: NodeBudget,
    /// How TLC holds each kept definition's value, read once from the value startup admitted
    kept_facts: HashMap<OpId, SetFacts>,
    /// How TLC's constant processing ends on each definition used as a function target
    constant_ends: HashMap<OpId, ConstantEnd>,
    /// Whether startup is sure to build the function each definition asked for names
    startup_built: HashMap<OpId, bool>,
    /// The integers a comparison held against one known only by its bounds
    pub(super) limits: Limits,
}

/// A call of a recursive definition
struct Recursing {
    body: ExprId,
    name: String,
    /// Which arguments are known, and their values
    known: Vec<bool>,
    row: Vec<CanonValue>,
}

impl Recursing {
    /// Whether a call inside this one is on nothing new, so no call it makes ends either
    fn repeated_by(&self, o: &Recursing) -> bool {
        self.body == o.body
            && self.known == o.known
            && self.row == o.row
            && (self.known.iter().all(|k| *k) || !self.known.contains(&true))
    }
}

/// Follows an operator applied to its bound arguments
type Apply<'p, T> =
    fn(&mut Rules<'p>, &'p Expr, Closure<'p>, Vec<Binding<'p>>, Cx<'p>) -> R<Flow<'p, T>>;

impl<'p> ShapeFrames<'p> for Env<'p> {
    fn global() -> Self {
        Env::default()
    }

    fn let_group(&self, g: &'p LetGroup) -> Self {
        let_frame(g, self, Uses::Shared, &HashSet::new())
    }

    fn alias(&self, slot: LocalSlot) -> Option<(&'p Expr, Self)> {
        match self.lookup(slot)? {
            (Binding::Def { group, idx, .. }, frame) => {
                let def = &group.defs[idx];
                def.params.is_empty().then_some((&def.body, frame))
            }
            (Binding::Deferred { e, env }, _) => Some((e, env)),
            (Binding::Val(..) | Binding::Op(_), _) => None,
        }
    }
}

impl<'p> Rules<'p> {
    pub fn new(input: &'p CompilerInput<'p>) -> Self {
        Rules {
            kit: Kit {
                integers: input.config.integers,
                tree: &input.startup.tree,
                program: input.program,
            },
            input,
            program: input.program,
            proofs: HashMap::new(),
            applications: Applications::default(),
            control: Control::Build,
            constructors: Constructors::default(),
            kept_reads: KeptReads::default(),
            reads: Reads::Value,
            after_assigned: input.config.after_assigned,
            depth: 0,
            unrolled: Rc::new(super::recursion::unrolled(input)),
            settled: Rc::new(super::recursion::settled(input)),
            recursing: Vec::new(),
            steps: 0,
            expansion: NodeBudget::default(),
            kept_facts: HashMap::new(),
            constant_ends: HashMap::new(),
            startup_built: HashMap::new(),
            limits: Limits::default(),
        }
    }

    /// Reads the values TLC keeps from their first use as either use of one in `shared` left it
    pub fn sharing(mut self, shared: HashSet<ExprId>) -> Self {
        self.kept_reads.shared = shared;
        self
    }

    /// The kept values some use may read as another use left them, where this walk met one it
    /// did not know of and so may have taken an unbuilt function for a built one
    pub fn newly_shared(&self) -> Option<HashSet<ExprId>> {
        let KeptReads {
            lazily,
            built,
            shared,
            ..
        } = &self.kept_reads;
        let met: HashSet<ExprId> = lazily.intersection(built).copied().collect();
        (!met.is_subset(shared)).then(|| met.union(shared).copied().collect())
    }

    /// Joins `s` into `e`'s proof, for a step the caller completed past `e` itself
    pub fn prove(&mut self, e: &Expr, s: Summary) {
        self.record(e, s);
    }

    /// What every evaluated expression was proven to do
    pub fn into_proofs(self) -> (HashMap<ExprId, Summary>, Applications<'p>) {
        (self.proofs, self.applications)
    }

    fn plan(&mut self, e: &'p Expr, entry: Entry, cx: &Cx<'p>) -> R<Step<'p>> {
        if entry == Entry::Value
            && let ExprKind::Builtin(BuiltinId::Domain, args) = &e.kind
            && let [operand] = args.as_slice()
        {
            // a slot that holds a value has no constructor left to read the domain from, so every
            // use of it takes one plan
            let held = matches!(operand.kind, ExprKind::Local(slot)
                if matches!(cx.env.lookup(slot), Some((Binding::Val(..), _))));
            let plan = if self.control == Control::KeepLazy && !held {
                Application::LazyDomain(operand)
            } else {
                Application::EagerOperands(BuiltinId::Domain, args)
            };
            self.prove_application(e, entry, plan.clone())?;
            return Ok(Step::Enter(plan));
        }
        if let ExprKind::App(f, args) = &e.kind
            && !matches!(entry, Entry::BoundInit | Entry::BoundNext)
        {
            return self.function(e, entry, f, args, cx);
        }
        let slot = self.applications.sites.entry((e.id(), entry));
        Ok(Step::Enter(match slot {
            std::collections::hash_map::Entry::Occupied(p) => p.get().clone(),
            std::collections::hash_map::Entry::Vacant(p) => p
                .insert(application(
                    self.input,
                    &mut self.applications.domains,
                    e,
                    entry,
                )?)
                .clone(),
        }))
    }

    #[cfg(feature = "fixtures")]
    pub(super) fn stored_target(
        at: &'p Expr,
        layout: &super::super::types::StateSchema,
    ) -> Option<Application<'p>> {
        let ExprKind::App(f, args) = &at.kind else {
            return None;
        };
        let ExprKind::Var(id) = f.kind else {
            return None;
        };
        let slot = layout.vars.get(id.index())?;
        (slot.var == id && slot.sort.is_function()).then_some(Application::EagerFunction(f, args))
    }

    /// Resolve each call in its own frames, never from a previous caller's proof
    fn function(
        &mut self,
        at: &'p Expr,
        entry: Entry,
        f: &'p Expr,
        args: &'p [Expr],
        cx: &Cx<'p>,
    ) -> R<Step<'p>> {
        let control = entry.function_target();
        let ops = &self.program.ops;
        let plan = if let ExprKind::Call(id, xs) = &f.kind
            && xs.is_empty()
            && ops[*id].rec_fn
        {
            let op = &ops[*id];
            if op.startup.keeps_domain()
                && let ExprKind::FuncCons(binds, body) = &op.body.kind
                && matches!(binds.as_slice(), [b] if b.n == 1 && !b.tuple)
            {
                saved(
                    self.input,
                    &mut self.applications.domains,
                    at,
                    args,
                    *id,
                    &op.body,
                    body,
                )?
            } else {
                return gap(at, "a recursive function without one saved bound");
            }
        } else if control == FunctionTarget::KeepLazy
            && let Some(ResolvedConstructor {
                scope,
                target,
                binds,
                body,
            }) = constructor(self.input, f, entry, &cx.env)
        {
            let ([bind], [key]) = (binds, args) else {
                return gap(at, "a constructor without one key");
            };
            if bind.tuple || bind.n != 1 {
                return gap(at, "a constructor without one scalar bound");
            }
            let scope = match (scope, &f.kind) {
                (ConstructorScope::Module, ExprKind::Call(id, _))
                    if !self.program.as_written.holds(f.id()) && self.built_at_startup(at, *id) =>
                {
                    ConstructorScope::Startup
                }
                (scope, _) => scope,
            };
            if matches!(scope, ConstructorScope::Let(_)) {
                self.kept_reads.lazily.insert(target.id());
            }
            Application::Selected(Selection::Constructor {
                scope,
                target,
                key,
                bind,
                body,
            })
        } else {
            let values = self
                .controlled(control.into(), |this| this.eval(f, cx.clone()))?
                .proven_function(at)?;
            self.prove_application(at, entry, Application::EagerFunction(f, args))?;
            return values
                .bind_with(|fv, facts, c| {
                    if entry != Entry::Value && facts.may_be_unbuilt(&fv) {
                        return identity(
                            at,
                            "an action applies a function TLC may keep unbuilt, whose body it \
                             walks as an action until something has built the function",
                        );
                    }
                    let taken = facts.taken();
                    // an unbuilt function evaluates its entry under the control of this use
                    let unbuilt = facts.may_be_unbuilt(&fv);
                    if unbuilt {
                        self.makes_function();
                    }
                    let entered = unbuilt && self.control != Control::Build;
                    let ks = self.operand(|this| this.each_with(args, c))?;
                    let ks = ks.bind(|ks, c| {
                        Self::key_compared(at, &fv, facts, &ks)?;
                        let ks: Vec<Val> = ks.into_iter().map(|(k, _)| k).collect();
                        Ok(self.kit.pass(c).map(|()| ks.clone()))
                    })?;
                    let applied = ks.bind(|ks: Vec<Val>, c| match <[Val; 1]>::try_from(ks) {
                        Ok([k]) => self.kit.apply(at, &fv, &k, c),
                        Err(ks) => {
                            let key = self.kit.tuple(at, ks, c)?;
                            key.bind(|k, c| self.kit.apply(at, &fv, &k, c))
                        }
                    })?;
                    Ok(applied.with_facts(|v| match entered {
                        true => taken.kept_unbuilt(v),
                        false => taken,
                    }))
                })
                .map(Step::Applied);
        };
        self.prove_application(at, entry, plan.clone())?;
        Ok(Step::Enter(plan))
    }

    /// Evaluate an operand of an expression whose domain alone may be read, which passes that
    /// demand only to the expression it ends on
    fn operand<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let control = match self.control {
            Control::Domain => Control::KeepLazy,
            Control::Build | Control::KeepLazy | Control::Cached => self.control,
        };
        self.controlled(control, f)
    }

    /// Evaluate with the flag clear whatever the use, as startup computes a constant and a
    /// Java method runs an operator (`EvalControl.Clear`)
    fn cleared<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let open = std::mem::take(&mut self.kept_reads.open);
        let entry = std::mem::replace(&mut self.kept_reads.entry, false);
        let result = self.controlled(Control::Build, f);
        self.kept_reads.open = open;
        self.kept_reads.entry = entry;
        result
    }

    /// Reads the value `e` TLC keeps from its first use, under the control `f` evaluates it
    fn kept_value<T>(&mut self, e: &Expr, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let reads = &mut self.kept_reads;
        // under `Cached` the flag may be set, by the use that left the value being read
        if self.control != Control::Build || reads.entry {
            reads.lazily.insert(e.id());
        }
        let control = match self.control {
            Control::Build if reads.shared.contains(&e.id()) => Control::Cached,
            Control::Build | Control::Cached | Control::KeepLazy | Control::Domain => self.control,
        };
        reads.open.push(e.id());
        let result = self.controlled(control, f);
        self.kept_reads.open.pop();
        result
    }

    /// Evaluates an entry of a function TLC makes, `unbuilt` where it evaluates the entry only
    /// as a use asks for it
    fn entry<T>(&mut self, unbuilt: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = self.kept_reads.entry;
        self.kept_reads.entry = outer || unbuilt;
        let result = f(self);
        self.kept_reads.entry = outer;
        result
    }

    /// Records that the flag decides how TLC makes a function here, where it may be clear
    fn makes_function(&mut self) {
        if self.control == Control::Build {
            let KeptReads { built, open, .. } = &mut self.kept_reads;
            built.extend(open.iter().copied());
        }
    }

    /// Records the kept values whose text a membership test in the set `e` reads in place of
    /// their value ([`member_shape`])
    fn reads_shape(&mut self, e: &'p Expr, env: &Env<'p>) {
        if self.control == Control::Build && !self.kept_reads.entry {
            return;
        }
        if let ExprKind::Local(s) = &e.kind {
            if let Some((x, at)) = env.alias(*s) {
                self.kept_reads.lazily.insert(x.id());
                self.reads_shape(x, &at);
            }
        } else if let ExprKind::Let(g, body) = &e.kind {
            self.reads_shape(body, &let_frame(g, env, Uses::Shared, &self.settled));
        } else if matches!(
            e.kind,
            ExprKind::Label(_)
                | ExprKind::RecordSet(_)
                | ExprKind::FuncSet(..)
                | ExprKind::Builtin(BuiltinId::Union | BuiltinId::Subset, _)
        ) {
            e.each_child(&mut |x| self.reads_shape(x, env));
        }
    }

    /// Records that `target` is read without evaluating every entry
    fn enter_constructor(&mut self, target: &Expr) -> R<()> {
        self.constructors.entered.insert(target.id());
        self.one_failure(target)
    }

    /// TLC raises the error of a failing entry where it builds the function, which it need not
    /// where a use of the same kept value entered it unbuilt first
    fn one_failure(&self, target: &Expr) -> R<()> {
        let Constructors { entered, failing } = &self.constructors;
        match entered.contains(&target.id()) && failing.contains(&target.id()) {
            true => gap(
                target,
                "a function TLC may keep unbuilt from its first use, with an entry that may fail",
            ),
            false => Ok(()),
        }
    }

    fn controlled<T>(&mut self, control: Control, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = std::mem::replace(&mut self.control, control);
        let result = f(self);
        self.control = outer;
        result
    }

    fn prove_application(&mut self, at: &Expr, entry: Entry, plan: Application<'p>) -> R<()> {
        let prior = self
            .applications
            .sites
            .entry((at.id(), entry))
            .or_insert_with(|| plan.clone());
        let same = match (&*prior, &plan) {
            (Application::Walk, Application::Walk)
            | (Application::Predicate, Application::Predicate)
            | (Application::Value, Application::Value) => true,
            (Application::Kept(a), Application::Kept(b)) => a == b,
            (
                Application::LazyOperator(OperatorCall::Global(a, _)),
                Application::LazyOperator(OperatorCall::Global(b, _)),
            ) => a == b,
            (
                Application::LazyOperator(OperatorCall::Local(a, _)),
                Application::LazyOperator(OperatorCall::Local(b, _)),
            ) => a == b,
            (Application::EagerOperands(a, _), Application::EagerOperands(b, _)) => a == b,
            (Application::LazyDomain(a), Application::LazyDomain(b)) => a.id() == b.id(),
            (Application::SelectSeq(_, a, _), Application::SelectSeq(_, b, _)) => a == b,
            (Application::EagerFunction(a, _), Application::EagerFunction(b, _)) => {
                a.id() == b.id()
            }
            (
                Application::Selected(Selection::Constructor { target: a, .. }),
                Application::Selected(Selection::Constructor { target: b, .. }),
            ) => a.id() == b.id(),
            (
                Application::Selected(Selection::SavedDomain { owner: a, .. }),
                Application::Selected(Selection::SavedDomain { owner: b, .. }),
            ) => a == b,
            (
                Application::Walk
                | Application::Predicate
                | Application::Value
                | Application::Kept(_)
                | Application::LazyOperator(_)
                | Application::EagerOperands(..)
                | Application::LazyDomain(_)
                | Application::SelectSeq(..)
                | Application::EagerFunction(..)
                | Application::Selected(_),
                _,
            ) => false,
        };
        if !same {
            return gap(at, "conflicting application contexts at one site");
        }
        Ok(())
    }

    fn record(&mut self, e: &Expr, s: Summary) {
        let p = self.proofs.entry(e.id()).or_default();
        *p = p.join(s);
    }

    /// Bound one expansion separately from the solve across all reachable states
    pub(super) fn root(&mut self) -> &mut Self {
        self.expansion = NodeBudget::default();
        self
    }

    /// How many expressions the analysis has evaluated
    pub(super) fn steps(&self) -> u64 {
        self.steps
    }

    fn tick(&mut self, e: &Expr) -> R<()> {
        self.expansion.charge(1).map_err(Halt::Expansion)?;
        self.steps += 1;
        match self.steps > STEP_LIMIT {
            true => gap(e, "the analysis evaluates more than its step budget"),
            false => Ok(()),
        }
    }

    fn bounded<T>(e: &Expr, f: &Flow<'p, T>) -> R<()> {
        match f.len() > FLOW_LIMIT {
            true => gap(
                e,
                format!("an expression ends on more than {FLOW_LIMIT} paths"),
            ),
            false => Ok(()),
        }
    }

    fn enter(&mut self, e: &Expr) -> R<()> {
        self.depth += 1;
        match (self.depth > CALL_DEPTH, self.recursing.last()) {
            (false, _) => Ok(()),
            (true, Some(call)) => Err(Halt::Recursion {
                name: call.name.clone(),
            }),
            (true, None) => gap(e, format!("calls nested more than {CALL_DEPTH} deep")),
        }
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// Every value `e` may take on the path `cx`, recorded as `e`'s proof
    pub fn eval(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        self.eval_as(e, cx, SetUse::Value)
    }

    fn eval_as(&mut self, e: &'p Expr, cx: Cx<'p>, usage: SetUse) -> R<Flow<'p, Val>> {
        if self.control == Control::Domain
            && !matches!(
                e.kind,
                ExprKind::Local(_)
                    | ExprKind::Call(..)
                    | ExprKind::CallLocal(..)
                    | ExprKind::App(..)
                    | ExprKind::If(..)
                    | ExprKind::Case(..)
                    | ExprKind::Let(..)
                    | ExprKind::Label(_)
                    | ExprKind::FuncCons(..)
            )
        {
            let values = self.operand(|this| this.eval(e, cx))?;
            return self.materialized(e, values);
        }
        self.tick(e)?;
        let guards = cx.guards();
        let (cx, before) = cx.split();
        let f = if let ExprKind::Builtin(BuiltinId::SelectSeq, args) = &e.kind {
            self.select_seq(e, args, cx)?
        } else {
            match self.plan(e, Entry::Value, &cx)? {
                Step::Enter(plan) => self.value(e, cx, plan, usage)?,
                Step::Applied(f) => self.materialized(e, f)?,
            }
        };
        Self::bounded(e, &f)?;
        self.record_facts(e, &f);
        if matches!(
            e.kind,
            ExprKind::Builtin(BuiltinId::Append | BuiltinId::Concat, _) | ExprKind::FuncCons(..)
        ) {
            let n = f.sequence_room();
            if n as usize > MEMBER_LIMIT {
                return too_large(e, "a sequence temporary", n as usize);
            }
            self.applications.sequence_room = self.applications.sequence_room.max(n);
            if matches!(e.kind, ExprKind::FuncCons(..)) {
                let bound = self.applications.sequence_walks.entry(e.id()).or_default();
                *bound = (*bound).max(n);
            }
        }
        if matches!(e.kind, ExprKind::Builtin(BuiltinId::SubSeq, _)) {
            let bound = self.applications.sequence_walks.entry(e.id()).or_default();
            *bound = (*bound).max(f.sequence_room());
        }
        self.record(e, f.summary());
        let f = match keeps_guards(e) {
            true => f,
            false => f.guarded_by(&guards),
        };
        Ok(f.distinct().after(before))
    }

    /// Joins how every path holds the set `e` evaluates to into `e`'s facts, and whether its
    /// value of any kind holds a set TLC lists in an order of its own
    fn record_facts(&mut self, e: &Expr, values: &Flow<'p, Val>) {
        let sorts = self.sorts();
        if let Some(f) = values.set_facts(sorts) {
            self.applications
                .set_facts
                .entry(e.id())
                .and_modify(|g| *g = g.join(&f, sorts))
                .or_insert(f);
        }
        if let Some(u) = values.holds_unordered() {
            *self.applications.unordered.entry(e.id()).or_default() |= u;
        }
    }

    /// The sorts of the store every value of the check is built in
    fn sorts(&self) -> &'p Sorts {
        self.kit.tree.sorts()
    }

    /// The facts joined so far of the set each bound ranges over, which its evaluation just
    /// recorded; a bound sharing the set before it reads that set's
    fn bound_facts(&self, binds: &[Bind]) -> Vec<SetFacts> {
        let mut out: Vec<SetFacts> = Vec::with_capacity(binds.len());
        for b in binds {
            let facts = match (b.shares_set, out.last()) {
                (true, Some(prev)) => *prev,
                (true, None) | (false, _) => self.facts_of(&b.set),
            };
            out.push(facts);
        }
        out
    }

    /// The facts joined so far of the set `e` evaluated to
    fn facts_of(&self, e: &Expr) -> SetFacts {
        self.applications
            .set_facts
            .get(&e.id())
            .copied()
            .unwrap_or(SetFacts::UNKNOWN)
    }

    /// A comparison TLC makes between values held as `facts` say: `SetOfRcdsValue.equals`,
    /// `compareTo` and `member` walk a record product's fields in their names' rank order,
    /// which canonical comparison does not follow, wherever a compared value is one or holds
    /// one
    fn fields_compared(at: &Expr, facts: &[SetFacts]) -> R<()> {
        Self::declines_fields(at, facts.iter().any(SetFacts::compares_record_fields))
    }

    fn declines_fields(at: &Expr, walks: bool) -> R<()> {
        match walks {
            true => identity(
                at,
                "a comparison with a record product, which TLC makes field by field in its \
                 names' rank order",
            ),
            false => Ok(()),
        }
    }

    /// TLC's test of the members of sets held as `members` say against one another, which
    /// compares them as [`Self::fields_compared`] says, in a set held as `tested` says,
    /// whose membership may walk a record product's fields
    fn members_compared(at: &Expr, members: &[SetFacts], tested: Option<SetFacts>) -> R<()> {
        let walks = tested.is_some_and(|t| t.compares_record_fields());
        Self::declines_fields(at, walks || members.iter().any(|m| m.deep_record_fields))
    }

    /// TLC looks the key `ks` (one argument, or a tuple of several) up among the keys of a
    /// function held as `f` says by comparing it with them (`FcnRcdValue.lookupIndex`,
    /// membership in an unbuilt function's bound set): a key that is or holds a record
    /// product, or a function that holds one anywhere, compares as
    /// [`Self::fields_compared`] says. A string key of a record only matches its names, and
    /// an atom among the atoms `f` is defined on meets no record
    fn key_compared(at: &Expr, f: &Val, facts: SetFacts, ks: &[Facted]) -> R<()> {
        let named = matches!(ks, [(Val::Canon(c), _)] if matches!(c.node(), Node::Str(_)));
        let plain = matches!(ks, [(k, _)] if is_atom(k)) && is_keyed_by_atoms(f);
        let keyed = ks
            .iter()
            .any(|(k, f)| f.of_value(k).compares_record_fields());
        Self::declines_fields(at, keyed || (facts.deep_record_fields && !named && !plain))
    }

    /// How TLC holds a definition startup kept, read from the value startup admitted
    /// ([`SetFacts::admitted`]), never from evaluating the definition again
    fn kept(&mut self, at: &'p Expr, v: &CanonValue) -> SetFacts {
        let ExprKind::Call(op, _) = &at.kind else {
            return SetFacts::admitted(self.sorts(), v);
        };
        let sorts = self.sorts();
        *self
            .kept_facts
            .entry(*op)
            .or_insert_with(|| SetFacts::admitted(sorts, v))
    }

    /// A stored function has no constructor left to defer, and its domain is held as the
    /// function's own facts say
    fn materialized(&self, at: &Expr, values: Flow<'p, Val>) -> R<Flow<'p, Val>> {
        if self.control == Control::Domain {
            values.bind_with(|v, facts, c| {
                let domain = self.kit.set_unary(at, SetUnary::Domain, &v, c)?;
                Ok(domain.with_facts(|d| facts.domain(d)))
            })
        } else {
            Ok(values)
        }
    }

    /// Remember which current-state variables an action needs for static enumeration,
    /// following deferred arguments in their original frames
    pub fn successor(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        self.reading(Reads::Successor(e.id()), |this| this.act(e, cx))
    }

    /// Run an invariant, remembering which variables it reads as [`Rules::successor`] does
    pub fn invariant(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, BooleanResult>> {
        self.reading(Reads::State(e.id()), |this| this.predicate(e, cx))
    }

    /// Run a constraint with the caller's frame, including indirect length tests
    pub fn constraint(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, BooleanResult>> {
        self.reading(Reads::Constraint, |this| this.predicate(e, cx))
    }

    /// The state `cx` reads within what its comparisons proved
    pub fn narrowed(&self, cx: &Cx<'p>) -> Vec<Option<Val>> {
        self.kit.narrowed_state(cx)
    }

    fn enumerating<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        match self.reads {
            Reads::Successor(root) => self.reading(Reads::Domain(root), f),
            Reads::Domain(_)
            | Reads::State(_)
            | Reads::Value
            | Reads::Constraint
            | Reads::Length => f(self),
        }
    }

    fn reading<T>(&mut self, reads: Reads, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = std::mem::replace(&mut self.reads, reads);
        let result = f(self);
        self.reads = outer;
        result
    }

    /// Every path the action `e` may take from `cx`, recorded as `e`'s proof
    pub fn act(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        self.tick(e)?;
        let guards = cx.guards();
        let (cx, before) = cx.split();
        let entry = cx.entry(self.after_assigned);
        let f = match self.plan(e, entry, &cx)? {
            Step::Applied(f) => f
                .bind(|v, c| Ok(self.kit.as_bool(e, &v, c)))?
                .bind(|t, c| Ok(self.kit.guard(t, c)))?,
            Step::Enter(plan) => match plan {
                Application::Predicate | Application::Kept(_) => self.test(e, cx)?,
                Application::Selected(selection) => self.selected(e, selection, cx, Self::act)?,
                Application::Walk => self.action(e, cx)?,
                Application::LazyOperator(OperatorCall::Global(id, args)) => {
                    self.applied_to(e, Closure::Global(id), args, cx, Self::apply_action)?
                }
                Application::LazyOperator(OperatorCall::Local(slot, args)) => {
                    self.call_local_action(e, slot, args, cx)?
                }
                Application::Value
                | Application::EagerFunction(..)
                | Application::EagerOperands(..)
                | Application::LazyDomain(_)
                | Application::SelectSeq(..) => {
                    return gap(e, "value in an action walk");
                }
            },
        };
        Self::bounded(e, &f)?;
        self.record(e, f.summary());
        let f = match keeps_guards(e) {
            true => f,
            false => f.guarded_by(&guards),
        };
        Ok(f.after(before))
    }

    /// The Boolean a checked predicate (an invariant, a constraint) takes, its error where it
    /// takes another value recorded as `e`'s
    pub fn predicate(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, BooleanResult>> {
        let (cx, before) = cx.split();
        let f = self.truth(e, cx)?;
        self.record(e, f.summary());
        Ok(f.after(before))
    }

    fn truth(&mut self, x: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, BooleanResult>> {
        // only a selected arm inherits the domain demand, not its guard
        let f = self.operand(|this| this.eval(x, cx))?;
        f.bind(|v, c| Ok(self.kit.as_bool(x, &v, c)))
    }

    /// `xs` evaluated left to right
    fn each(&mut self, xs: &'p [Expr], cx: Cx<'p>) -> R<Flow<'p, Vec<Val>>> {
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for x in xs {
            f = f.bind(|vs, c| {
                Ok(self.eval(x, c)?.map(|v| {
                    let mut vs = vs.clone();
                    vs.push(v);
                    vs
                }))
            })?;
        }
        Ok(f)
    }

    /// `xs` evaluated left to right, each with how it is held
    fn each_with(&mut self, xs: &'p [Expr], cx: Cx<'p>) -> R<Flow<'p, Vec<Facted>>> {
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for x in xs {
            f = f.bind(|vs, c| {
                Ok(self.eval(x, c)?.map_with(|v, facts| {
                    let mut vs = vs.clone();
                    vs.push((v, facts));
                    vs
                }))
            })?;
        }
        Ok(f)
    }

    /// `a`'s value and then `b`'s, each with how it is held
    fn pair_with(&mut self, a: &'p Expr, b: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, (Facted, Facted)>> {
        let fa = self.eval(a, cx)?;
        fa.bind_with(|x, fx, c| {
            Ok(self
                .eval(b, c)?
                .map_with(|y, fy| ((x.clone(), fx), (y, fy))))
        })
    }

    /// `x \in b`, with `x` held as `fx` says and `b` tested as `shape` says. A powerset
    /// (`SubsetValue.member`) walks an exact `x` in the order TLC lists it, each member tested
    /// in its base, until the first outside; the shape's own sets are checked as they are
    /// tested
    fn membership(
        &mut self,
        at: &'p Expr,
        b: &'p Expr,
        shape: &MemberShape<'p, Env<'p>>,
        x: &Val,
        fx: SetFacts,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        if let (MemberShape::Subsets(base), Val::Canon(_) | Val::Set { .. }) = (shape, x) {
            Self::fields_compared(at, &[fx.of_value(x)])?;
            let listing = fx.settle(x).listing;
            return self.tested(b, base, cx)?.bind(|base, c| {
                // each member is tested canonically, which follows TLC only where no set
                // inside it lists in an order of its own
                Self::unordered_tested(at, fx.deep_unordered && base.has_subset())?;
                self.kit.powerset_member(at, x, listing, &base, c)
            });
        }
        if shape.walks_fields() {
            Self::fields_compared(at, &[fx.of_value(x)])?;
            self.tested(b, shape, cx)?.bind(|s, c| {
                Self::unordered_tested(at, fx.holds_unordered(x) && s.has_subset())?;
                self.kit.shape_member(at, x, &s, c)
            })
        } else {
            self.eval_as(b, cx, SetUse::Membership)?
                .bind_with(|s, fs, c| {
                    // each part of a set written here is tested as TLC tests it, so the parts hide
                    // nothing the set's own listing does; a powerset keeps its own rule
                    if fs.has_subset() || !self.tested_by_parts(b) {
                        self.kit.lazily_tested(at, x, &s, &fs)?;
                    }
                    Self::fields_compared(at, &[fx.of_value(x), fs])?;
                    Self::unordered_tested(at, fx.holds_unordered(x) && fs.has_subset())?;
                    self.kit.member(at, x, &s, c)
                })
        }
    }

    /// Whether a test of the set `e` is compiled as a test of its written parts, each of which
    /// lists every member the test compares its candidate with. A definition or a stored set is
    /// a value here, whatever it was built from
    fn tested_by_parts(&self, e: &Expr) -> bool {
        let part =
            |p: &Expr| self.facts_of(p).delegated_test().is_none() || self.tested_by_parts(p);
        if let ExprKind::Product(xs) | ExprKind::Builtin(BuiltinId::Union, xs) = &e.kind {
            xs.iter().all(part)
        } else if let ExprKind::FuncSet(domain, range) = &e.kind {
            part(domain) && part(range)
        } else if let ExprKind::SetFilter(b, _) = &e.kind {
            !b.tuple && part(&b.set)
        } else {
            false
        }
    }

    /// A test that enters a powerset with a value that is or holds a set TLC lists in an order
    /// of its own: `SubsetValue.member` walks that set's members in its order, which the
    /// canonical test does not follow
    fn unordered_tested(at: &Expr, unordered: bool) -> R<()> {
        match unordered {
            true => identity(
                at,
                "a powerset test of a value holding a set TLC lists in an order of its own, \
                 whose members it walks in that order",
            ),
            false => Ok(()),
        }
    }

    /// The sets a membership shape tests, evaluated in written order. A definition or
    /// argument the shape aliases is evaluated again here, where TLC evaluates it once, so
    /// no part may perform an effect
    fn tested(
        &mut self,
        at: &'p Expr,
        shape: &MemberShape<'p, Env<'p>>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Tested>> {
        let (inner, before) = cx.split();
        let f = self.shape_parts(at, shape, inner)?;
        if f.summary().effects != EffectSummary::default() {
            return identity(
                at,
                "a record product test whose sets perform effects TLC performs once",
            );
        }
        Ok(f.after(before))
    }

    fn shape_parts(
        &mut self,
        at: &'p Expr,
        shape: &MemberShape<'p, Env<'p>>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Tested>> {
        match shape {
            MemberShape::Whole(e, env) => {
                let caller = cx.env.clone();
                let f = self
                    .eval_as(e, cx.with_env(env.clone()), SetUse::Membership)?
                    .rescope(&caller);
                f.bind_with(|v, facts, c| {
                    Self::fields_compared(e, &[facts])?;
                    Ok(self.kit.pass(c).map(|()| Tested::Whole {
                        set: v.clone(),
                        facts,
                    }))
                })
            }
            MemberShape::Records(fields) => {
                let program = self.program;
                let mut f = self.kit.pass(cx).map(|()| Vec::new());
                for (n, x) in fields {
                    let name = program.names.text(*n);
                    f = f.bind(|done: Vec<(&'p str, Tested)>, c| {
                        Ok(self.shape_parts(at, x, c)?.map(|t| {
                            let mut done = done.clone();
                            done.push((name, t));
                            done
                        }))
                    })?;
                }
                f.bind(|fs, c| {
                    let ranked = self.kit.ranked(at, fs)?;
                    Ok(self.kit.pass(c).map(|()| Tested::Records(ranked.clone())))
                })
            }
            MemberShape::Union(parts) => {
                let mut f = self.kit.pass(cx).map(|()| Vec::new());
                for p in parts {
                    f = f.bind(|done: Vec<Tested>, c| {
                        Ok(self.shape_parts(at, p, c)?.map(|t| {
                            let mut done = done.clone();
                            done.push(t);
                            done
                        }))
                    })?;
                }
                let class = |e: &Expr| self.facts_of(e).class;
                let order = match parts.as_slice() {
                    [a, b] => UnionOrder::of(a.reduces(class), b.reduces(class)),
                    _ => None,
                };
                let Some(order) = order else {
                    return identity(
                        at,
                        "membership in a union whose operand TLC tests first the analysis \
                         cannot tell",
                    );
                };
                Ok(f.map(|parts| Tested::Union(order.arrange(parts))))
            }
            MemberShape::Functions(domain, range) => {
                let d = self.shape_parts(at, domain, cx)?;
                d.bind(|d, c| {
                    if !matches!(d, Tested::Whole { .. }) {
                        return gap(at, "a function set over a domain tested by its parts");
                    }
                    Ok(self
                        .shape_parts(at, range, c)?
                        .map(|r| Tested::Functions(Box::new(d.clone()), Box::new(r))))
                })
            }
            MemberShape::Subsets(base) => Ok(self
                .shape_parts(at, base, cx)?
                .map(|b| Tested::Subsets(Box::new(b)))),
        }
    }

    fn negate(&self, f: Flow<'p, Val>, at: &'p Expr) -> R<Flow<'p, Val>> {
        f.bind(|v, c| {
            self.kit
                .as_bool(at, &v, c)
                .bind(|b, c| Ok(self.kit.bool_lit(!b.holds(), c)))
        })
    }

    // ---- value mode ----

    fn value(
        &mut self,
        e: &'p Expr,
        cx: Cx<'p>,
        plan: Application<'p>,
        usage: SetUse,
    ) -> R<Flow<'p, Val>> {
        match plan {
            Application::LazyDomain(operand) => {
                return self.controlled(Control::Domain, |this| this.eval(operand, cx));
            }
            // TLC evaluates the body here, which may leave a function in it unbuilt
            Application::Kept(_)
                if self.control != Control::Build
                    && self.program.as_written.holds(e.id())
                    && let ExprKind::Call(id, _) = &e.kind =>
            {
                return self.call(e, *id, &[], cx);
            }
            Application::Kept(v) => {
                let facts = self.kept(e, v);
                return self.materialized(e, self.kit.startup(v, facts, cx));
            }
            Application::Selected(
                selection @ Selection::Constructor {
                    scope: ConstructorScope::Startup,
                    ..
                },
            ) if self.control == Control::Domain => {
                let values = self.controlled(Control::KeepLazy, |this| {
                    this.selected(e, selection, cx, Self::eval)
                })?;
                return self.materialized(e, values);
            }
            Application::Selected(selection) => return self.selected(e, selection, cx, Self::eval),
            Application::LazyOperator(OperatorCall::Global(id, args)) => {
                if args.is_empty()
                    && self.program.ops[id].startup.keeps_value()
                    && self.control != Control::Build
                    && !self.program.as_written.holds(e.id())
                {
                    return self.computed_constant(e, id, cx);
                }
                return self.call(e, id, args, cx);
            }
            Application::LazyOperator(OperatorCall::Local(slot, args)) => {
                return self.call_local(e, slot, args, cx);
            }
            Application::EagerOperands(b, args) => return self.builtin(e, b, args, cx),
            Application::Value => {}
            Application::EagerFunction(..)
            | Application::Walk
            | Application::Predicate
            | Application::SelectSeq(..) => {
                return gap(e, "invalid value entry");
            }
        }
        // the forms definitions nest through keep a small frame of their own, so a deep chain
        // of them reaches the analysis's budgets before it runs out of stack
        match &e.kind {
            ExprKind::Local(s) => self.local(e, *s, cx),
            ExprKind::Label(x) => self.eval_as(x, cx, usage),
            ExprKind::If(c, a, b) => self.branch(c, a, b, cx),
            ExprKind::Let(g, body) => self.scoped(g, body, cx),
            ExprKind::Eq(a, b) => self.equality(e, a, b, cx),
            ExprKind::Neq(a, b) => {
                let eq = self.equality(e, a, b, cx)?;
                self.negate(eq, e)
            }
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Case(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => self.form(e, cx, usage),
        }
    }

    fn branch(&mut self, c: &'p Expr, a: &'p Expr, b: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        self.truth(c, cx)?.bind(|t, c| match t.holds() {
            true => self.eval(a, c),
            false => self.eval(b, c),
        })
    }

    fn scoped(&mut self, g: &'p LetGroup, body: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let caller = cx.env.clone();
        let env = let_frame(g, &caller, Uses::Shared, &self.settled);
        Ok(self.eval(body, cx.with_env(env))?.rescope(&caller))
    }

    fn equality(&mut self, e: &'p Expr, a: &'p Expr, b: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        self.pair_with(a, b, cx)?.bind(|((x, fx), (y, fy)), c| {
            Self::fields_compared(e, &[fx.of_value(&x), fy.of_value(&y)])?;
            let (p, q) = (self.spot(a, &c.env), self.spot(b, &c.env));
            let equal = self.kit.equal(e, &x, &y, c)?;
            Ok(Kit::guarded_equal(equal, (p, &x), (q, &y)))
        })
    }

    /// The part of the state `e` reads by applying a variable to keys fixed before the state
    /// is known, or its size, none for any other expression
    fn spot(&self, e: &Expr, env: &Env<'p>) -> Option<Spot> {
        let part = |x: &Expr, k: CanonValue| {
            let mut spot = self.spot(x, env).filter(|s| !s.size)?;
            spot.keys.push(k);
            Some(spot)
        };
        if let ExprKind::Var(var) = e.kind {
            Some(Spot {
                var,
                keys: Vec::new(),
                size: false,
            })
        } else if let ExprKind::Label(x) = &e.kind {
            self.spot(x, env)
        } else if let ExprKind::Local(slot) = &e.kind {
            match env.lookup(*slot)? {
                (Binding::Deferred { e, env }, _) => self.spot(e, &env),
                (Binding::Val(..) | Binding::Def { .. } | Binding::Op(_), _) => None,
            }
        } else if let ExprKind::App(f, args) = &e.kind {
            let [k] = args.as_slice() else {
                return None;
            };
            part(f, self.fixed_key(k, env)?)
        } else if let ExprKind::Field(r, n) = &e.kind {
            let name = self.tree().names().get(self.program.names.text(*n))?;
            part(r, self.tree().str(name).ok()?)
        } else if let ExprKind::Builtin(BuiltinId::Len | BuiltinId::Cardinality, args) = &e.kind {
            let [x] = args.as_slice() else {
                return None;
            };
            let spot = self.spot(x, env).filter(|s| !s.size)?;
            Some(Spot { size: true, ..spot })
        } else if let ExprKind::Call(op, args) = &e.kind
            && let ExprKind::Builtin(BuiltinId::BagMethod(BagCheck::Copies), _) =
                self.program.ops[*op].body.kind
            && let [key, bag] = args.as_slice()
        {
            // the count at the key, or 0 where the bag has none, which bounds no other count
            part(bag, self.fixed_key(key, env)?)
        } else {
            None
        }
    }

    /// The one value the key `e` has whatever the state is, none where the analysis does not
    /// see one
    fn fixed_key(&self, e: &Expr, env: &Env<'p>) -> Option<CanonValue> {
        if let ExprKind::Label(x) = &e.kind {
            self.fixed_key(x, env)
        } else if let ExprKind::Lit(Literal::Int(i)) = &e.kind {
            Some(self.tree().int(i32::try_from(*i).ok()?))
        } else if let ExprKind::Lit(Literal::Str(n)) = &e.kind {
            let name = self.tree().names().get(self.program.names.text(*n))?;
            self.tree().str(name).ok()
        } else if let ExprKind::Const(c) = &e.kind {
            match self.input.startup.cfg.get(c.index()) {
                Some(Ok(v)) => Some(v.clone()),
                Some(Err(_)) | None => None,
            }
        } else if let ExprKind::Local(slot) = &e.kind {
            match env.lookup(*slot)? {
                (Binding::Val(Val::Canon(v), _), _) => Some(v),
                (Binding::Deferred { e, env }, _) => self.fixed_key(e, &env),
                (Binding::Val(..) | Binding::Def { .. } | Binding::Op(_), _) => None,
            }
        } else {
            None
        }
    }

    fn tree(&self) -> &'p warpspec_value::canon::Tree {
        &self.input.startup.tree
    }

    /// Every other form [`Self::value`] evaluates in place
    fn form(&mut self, e: &'p Expr, cx: Cx<'p>, usage: SetUse) -> R<Flow<'p, Val>> {
        let program = self.program;
        match &e.kind {
            ExprKind::Local(_)
            | ExprKind::Label(_)
            | ExprKind::If(..)
            | ExprKind::Let(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..) => gap(e, "a form its own rule evaluates"),
            ExprKind::Lit(Literal::Int(i)) => self.kit.int_lit(e, *i, cx),
            ExprKind::Lit(Literal::Bool(b)) => Ok(self.kit.bool_lit(*b, cx)),
            ExprKind::Lit(Literal::Str(n)) => self.kit.str_lit(e, program.names.text(*n), cx),
            ExprKind::Const(c) => match self.input.startup.cfg.get(c.index()) {
                // a configured value is held as startup admitted it: a set is an enumeration
                // TLC normalized, and a record, tuple or function is built over listed keys
                Some(Ok(v)) => Ok(self.kit.startup(v, SetFacts::admitted(self.sorts(), v), cx)),
                Some(Err(_)) | None => gap(e, "a constant startup did not admit"),
            },
            ExprKind::EvalError(_) => Ok(self.kit.eval_error(e, cx)),
            ExprKind::Unsupported(why) => gap(e, why.to_string()),
            ExprKind::Var(v) => {
                match self.reads {
                    Reads::Successor(root) if cx.target() == Target::Next => {
                        self.applications
                            .value_reads
                            .entry(root)
                            .or_default()
                            .insert(*v);
                    }
                    Reads::State(root) => {
                        self.applications
                            .value_reads
                            .entry(root)
                            .or_default()
                            .insert(*v);
                    }
                    Reads::Domain(root) if cx.target() == Target::Next => {
                        self.applications
                            .domain_reads
                            .entry(root)
                            .or_default()
                            .insert(*v);
                    }
                    Reads::Length => {
                        self.applications.constrained_sequences.insert(*v);
                    }
                    Reads::Domain(_) | Reads::Value | Reads::Constraint | Reads::Successor(_) => {}
                }
                self.kit.read_var(e, *v, cx)
            }
            ExprKind::Primed(v) => self.kit.read_primed(e, *v, cx),
            ExprKind::Prime(x) => {
                let next = cx.primed(e)?;
                Ok(self.eval(x, next)?.unprime(&cx))
            }
            ExprKind::Fresh(_) => gap(e, "a variable an ENABLED primes apart"),
            ExprKind::Call(..) | ExprKind::CallLocal(..) | ExprKind::Builtin(..) => {
                gap(e, "missing call proof")
            }
            ExprKind::Lambda(_) | ExprKind::OpRef(_) => {
                gap(e, "an operator where a value is needed")
            }
            ExprKind::And(xs) => self.junction(xs, true, cx),
            ExprKind::Or(xs) => self.junction(xs, false, cx),
            ExprKind::Not(x) => {
                let f = self.eval(x, cx)?;
                self.negate(f, x)
            }
            ExprKind::Implies(a, b) => {
                let fa = self.truth(a, cx)?;
                fa.bind(|t, c| match t.holds() {
                    false => Ok(self.kit.bool_lit(true, c)),
                    true => {
                        let fb = self.truth(b, c)?;
                        fb.bind(|u, c| Ok(self.kit.bool_lit(u.holds(), c)))
                    }
                })
            }
            ExprKind::Equiv(a, b) => {
                // TLC evaluates both sides before it checks either is a Boolean
                let sides = self.operand(|this| this.pair_with(a, b, cx))?;
                sides.bind(|((x, _), (y, _)), c| {
                    self.kit.as_bool(a, &x, c).bind(|t, c| {
                        self.kit
                            .as_bool(b, &y, c)
                            .bind(|u, c| Ok(self.kit.bool_lit(t.holds() == u.holds(), c)))
                    })
                })
            }
            ExprKind::In(a, b) | ExprKind::NotIn(a, b) => {
                let shape = member_shape(self.input, b, cx.env.clone());
                self.reads_shape(b, &cx.env);
                let m = self
                    .eval(a, cx)?
                    .bind_with(|x, fx, c| self.membership(e, b, &shape, &x, fx, c))?;
                if matches!(e.kind, ExprKind::NotIn(..)) {
                    self.negate(m, e)
                } else {
                    Ok(m)
                }
            }
            ExprKind::Case(arms, other) => self.case_value(e, arms, other.as_deref(), cx),
            ExprKind::Quant(forall, binds, body) => self.quant_value(e, *forall, binds, body, cx),
            ExprKind::Choose(b, body) => self.choose(e, b, body, cx),
            ExprKind::SetEnum(xs) => {
                let f = self.each_with(xs, cx)?;
                f.bind(|vs, c| {
                    let n = vs.len();
                    // normalizing compares the members (`SetEnumValue.normalize`)
                    if n > 1 {
                        let held: Vec<SetFacts> = vs.iter().map(|(v, f)| f.of_value(v)).collect();
                        Self::fields_compared(e, &held)?;
                    }
                    let elems: Vec<SetFacts> =
                        vs.iter().filter_map(|(v, f)| f.element(v)).collect();
                    let vals = vs.into_iter().map(|(v, _)| v).collect();
                    Ok(self
                        .kit
                        .set_enum(e, vals, c)?
                        .with_facts(|v| SetFacts::listed(self.sorts(), n, &elems, v)))
                })
            }
            ExprKind::SetFilter(b, body) => self.filter(e, b, body, cx),
            ExprKind::SetMap(body, binds) => self.set_map(e, body, binds, cx),
            ExprKind::FuncCons(binds, _) if self.control == Control::Domain => {
                let [b] = binds.as_slice() else {
                    return gap(e, "a lazy domain of several bounds");
                };
                self.enter_constructor(e)?;
                self.operand(|this| this.eval(&b.set, cx))
            }
            ExprKind::FuncCons(binds, body) => self.func_cons(e, binds, body, cx),
            ExprKind::FuncSet(a, b) => {
                // membership lists the keys but tests the range at run time
                let keys = self.enumerating(|this| this.eval(a, cx))?;
                keys.bind(|s, c| {
                    let range = match usage {
                        SetUse::Membership => self.eval_as(b, c, SetUse::Membership)?,
                        SetUse::Value => self.enumerating(|this| this.eval(b, c))?,
                    };
                    range.bind(|t, c| {
                        let (d, r) = (self.facts_of(a), self.facts_of(b));
                        let tested = self.kit.tested_functions(&s, &t, &r);
                        Ok(self.kit.func_set(e, &s, &t, c)?.with_facts(|v| {
                            SetFacts::function_set(self.sorts(), &d, &r, tested, v)
                        }))
                    })
                })
            }
            ExprKind::Record(fields) => {
                let f = self.fields_with(fields, cx)?;
                f.bind(|fs, c| {
                    let parts: Vec<SetFacts> =
                        fs.iter().filter_map(|(_, (v, f))| f.element(v)).collect();
                    let fs = fs.into_iter().map(|(n, (v, _))| (n, v)).collect();
                    let facts = SetFacts::built(self.sorts(), &parts);
                    Ok(self.kit.record(e, fs, c)?.with_facts(|_| facts))
                })
            }
            ExprKind::RecordSet(fields) => {
                let f = self.fields(fields, cx)?;
                f.bind(|fs, c| {
                    let parts: Vec<SetFacts> =
                        fields.iter().map(|(_, x)| self.facts_of(x)).collect();
                    Ok(self
                        .kit
                        .record_set(e, fs, c)?
                        .with_facts(|v| SetFacts::record_product(self.sorts(), &parts, v)))
                })
            }
            ExprKind::Except(f, ups) => {
                let mut flow = self.eval(f, cx)?;
                for (path, rhs) in ups {
                    flow = flow.bind_with(|v, fv, c| self.except_one(e, v, fv, path, rhs, c))?;
                }
                Ok(flow)
            }
            ExprKind::App(..) => gap(e, "function without a call proof"),
            ExprKind::Field(r, n) if let Some(v) = fixed::setting(self.input, r, *n) => match v {
                Setting::Text(text) => self.kit.str_lit(e, text, cx),
                Setting::Bool(b) => Ok(self.kit.bool_lit(b, cx)),
                Setting::Int(i) => self.kit.int_lit(e, i.into(), cx),
            },
            ExprKind::Field(r, n) => {
                let f = self.eval(r, cx)?;
                f.bind_with(|v, facts, c| {
                    let taken = facts.taken();
                    Ok(self
                        .kit
                        .field(e, &v, program.names.text(*n), c)?
                        .with_facts(|_| taken))
                })
            }
            ExprKind::Tuple(xs) => {
                let f = self.each_with(xs, cx)?;
                f.bind(|vs, c| {
                    let parts: Vec<SetFacts> =
                        vs.iter().filter_map(|(v, f)| f.element(v)).collect();
                    let vs = vs.into_iter().map(|(v, _)| v).collect();
                    let facts = SetFacts::built(self.sorts(), &parts);
                    Ok(self.kit.tuple(e, vs, c)?.with_facts(|_| facts))
                })
            }
            ExprKind::Product(xs) => {
                let f = self.each(xs, cx)?;
                f.bind(|vs, c| {
                    let parts: Vec<SetFacts> = xs.iter().map(|x| self.facts_of(x)).collect();
                    let factors: Vec<_> = vs.iter().zip(parts.iter().copied()).collect();
                    let tested = self.kit.tested_product(&factors);
                    Ok(self
                        .kit
                        .product(e, vs, c)?
                        .with_facts(|v| SetFacts::product(self.sorts(), &parts, tested, v)))
                })
            }
            ExprKind::Unchanged(x) => self.same_value(e, x, cx),
            ExprKind::SquareAct(a, v) => {
                let fa = self.truth(a, cx)?;
                fa.bind(|t, c| match t.holds() {
                    true => Ok(self.kit.bool_lit(true, c)),
                    false => self.same_value(e, v, c),
                })
            }
            ExprKind::AngleAct(a, v) => {
                let fa = self.truth(a, cx)?;
                fa.bind(|t, c| match t.holds() {
                    true => {
                        let same = self.same_value(e, v, c)?;
                        self.negate(same, e)
                    }
                    false => Ok(self.kit.bool_lit(false, c)),
                })
            }
            // a predicate over one state, where TLC searches from the state it reads. Inside
            // an action, a prime or Init the search would read a state still being built
            ExprKind::Enabled(a) if cx.target() == Target::Neither && cx.fixed() => {
                self.enabled(a, None, cx)
            }
            ExprKind::Compose(..) | ExprKind::Enabled(_) | ExprKind::Temporal(..) => {
                gap(e, "a temporal or ENABLED form in a value")
            }
        }
    }

    /// Whether `ENABLED act` holds on the path's state, or `ENABLED <<act>>_sub`, as
    /// `Tool.enabled` searches it: the walk of an action that keeps enumerating after the last
    /// assignment, a path that ends being a witness however many variables it assigned
    pub fn enabled(
        &mut self,
        act: &'p Expr,
        sub: Option<&'p Expr>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let after = std::mem::replace(&mut self.after_assigned, AfterAssigned::Walk);
        let search = cx.searching();
        let found = self.cleared(|this| {
            this.reading(Reads::Successor(act.id()), |this| {
                let f = this.act(act, search)?;
                match sub {
                    Some(v) => f.bind(|(), c| this.changed(v, c)),
                    None => Ok(f),
                }
            })
        });
        self.after_assigned = after;
        Ok(self.kit.witnessed(found?, &cx))
    }

    /// The part of `<<A>>_v` that runs after A: the path goes on where `v` has another value
    /// in the successor as far as the path assigned it
    fn changed(&mut self, v: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        let same = self.same_value(v, v, cx)?;
        same.bind(|s, c| {
            self.kit
                .as_bool(v, &s, c)
                .bind(|s, c| Ok(self.kit.guard(s.negated(), c)))
        })
    }

    /// The Boolean the liveness atom `test` takes, on one state or on a step, in the order
    /// TLC evaluates its parts: `<<A>>_v` compares v first, so a step that leaves it unchanged
    /// never evaluates A, while `[A]_v` compares it only where A is false
    pub fn atom(&mut self, test: TemporalTest<&'p Expr>, cx: Cx<'p>) -> R<Flow<'p, BooleanResult>> {
        match test {
            TemporalTest::Pred(p) => self.predicate(p, cx),
            TemporalTest::Enabled { act, sub } => {
                let f = self.enabled(act, Some(sub), cx)?;
                f.bind(|v, c| Ok(self.kit.as_bool(act, &v, c)))
            }
            TemporalTest::Angle { act, sub, .. } => {
                let same = self.same_value(sub, sub, cx)?;
                let same = same.bind(|v, c| Ok(self.kit.as_bool(sub, &v, c)))?;
                same.bind(|same, c| match same.holds() {
                    true => Ok(self.kit.pass(c).map(|()| same.negated())),
                    false => self.truth(act, c),
                })
            }
            TemporalTest::Square { act, sub } | TemporalTest::Implied { act, sub } => {
                let taken = self.truth(act, cx)?;
                taken.bind(|t, c| match t.holds() {
                    true => Ok(self.kit.pass(c).map(|()| t)),
                    false => {
                        let same = self.same_value(sub, sub, c)?;
                        same.bind(|v, c| Ok(self.kit.as_bool(sub, &v, c)))
                    }
                })
            }
        }
    }

    /// `/\` (where `conj`) or `\/` of `xs`, left to right, stopping where one decides it
    fn junction(&mut self, xs: &'p [Expr], conj: bool, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Some((x, rest)) = xs.split_first() else {
            return Ok(self.kit.bool_lit(conj, cx));
        };
        let f = self.truth(x, cx)?;
        f.bind(|t, c| match t.holds() == conj {
            true => self.junction(rest, conj, c),
            false => Ok(self.kit.bool_lit(!conj, c)),
        })
    }

    fn case_value(
        &mut self,
        at: &'p Expr,
        arms: &'p [(Expr, Expr)],
        other: Option<&'p Expr>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let Some(((guard, body), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.eval(o, cx),
                None => Ok(self.kit.case_exhausted(at, &cx)),
            };
        };
        let f = self.truth(guard, cx)?;
        f.bind(|t, c| match t.holds() {
            true => self.eval(body, c),
            false => self.case_value(at, rest, other, c),
        })
    }

    /// `v = v'`, as UNCHANGED or the stuttering half of `[A]_v` reads where it assigns nothing
    fn same_value(&mut self, at: &'p Expr, x: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let now = self.eval(x, cx)?;
        now.bind(|a, c| {
            let next = c.primed(at)?;
            let then = self.eval(x, next)?.unprime(&c);
            then.bind(|b, c| self.kit.equal(at, &a, &b, c))
        })
    }

    fn fields(
        &mut self,
        fields: &'p [(warpspec_sema::hir::Name, Expr)],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Vec<(&'p str, Val)>>> {
        let program = self.program;
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for (n, x) in fields {
            let name = program.names.text(*n);
            f = f.bind(|fs, c| {
                Ok(self.eval(x, c)?.map(|v| {
                    let mut fs = fs.clone();
                    fs.push((name, v));
                    fs
                }))
            })?;
        }
        Ok(f)
    }

    /// [`Self::fields`], each value with how it is held
    fn fields_with(
        &mut self,
        fields: &'p [(warpspec_sema::hir::Name, Expr)],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Vec<(&'p str, Facted)>>> {
        let program = self.program;
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for (n, x) in fields {
            let name = program.names.text(*n);
            f = f.bind(|fs, c| {
                Ok(self.eval(x, c)?.map_with(|v, facts| {
                    let mut fs = fs.clone();
                    fs.push((name, (v, facts)));
                    fs
                }))
            })?;
        }
        Ok(f)
    }

    // ---- locals and calls ----

    fn local(&mut self, at: &'p Expr, s: LocalSlot, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let Some((b, frame)) = cx.env.lookup(s) else {
            return gap(at, "a local outside its frame");
        };
        match b {
            Binding::Val(v, facts) => self.materialized(at, self.kit.bound(&v, facts, cx)),
            Binding::Deferred { e, env } => {
                let caller = cx.env.clone();
                let f = self.kept_value(e, |this| this.eval(e, cx.with_env(env)))?;
                Ok(f.rescope(&caller))
            }
            Binding::Def {
                group, idx, uses, ..
            } => match uses {
                Uses::Own => self.def_value(at, s, group, frame, cx),
                Uses::Shared => self.kept_value(&group.defs[idx].body, |this| {
                    this.def_value(at, s, group, frame, cx)
                }),
            },
            Binding::Op(c) => {
                let c = self.applied(at, c, 0)?;
                self.apply_value(at, c, Vec::new(), cx)
            }
        }
    }

    /// A zero-argument LET definition's value, kept in its frame where it reads one state and
    /// every use finds it made alike
    fn def_value(
        &mut self,
        at: &'p Expr,
        s: LocalSlot,
        group: &'p LetGroup,
        frame: Env<'p>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let idx = s.idx as usize;
        let d = &group.defs[idx];
        if !d.params.is_empty() {
            return gap(at, "a LET operator used as a value");
        }
        let caller = cx.env.clone();
        if frame.stable(idx)
            && cx.fixed()
            && (self.control == Control::Build
                || self.control == Control::Cached && self.kept_reads.shared.contains(&d.body.id()))
        {
            if let Some(m) = frame.memo(idx) {
                return Ok(Flow::replay(&m, s, &cx));
            }
            self.enter(at)?;
            // every path that uses the frame reads the value kept here
            let (inner, _) = cx.unguarded().with_env(frame.clone()).split();
            let f = self.eval(&d.body, inner)?;
            self.leave();
            let m = Rc::new(f.memo());
            frame.keep(idx, m.clone());
            return Ok(Flow::replay(&m, s, &cx));
        }
        self.enter(at)?;
        let f = self.eval(&d.body, cx.with_env(frame))?;
        self.leave();
        Ok(f.rescope(&caller))
    }

    /// `id(args)` for a global operator
    fn call(&mut self, at: &'p Expr, id: OpId, args: &'p [Expr], cx: Cx<'p>) -> R<Flow<'p, Val>> {
        self.applied_to(at, Closure::Global(id), args, cx, Self::apply_value)
    }

    /// A constant definition read where TLC may keep a function unbuilt, whose value startup has
    /// yet to compute: TLC computes it once in its constant processing, outside any target, and
    /// hands each use that one value, whose facts say whether TLC may keep a function
    /// in it unbuilt. Where that computation fails, TLC keeps the definition's body instead
    /// and evaluates it on each use
    fn computed_constant(&mut self, at: &'p Expr, id: OpId, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        match self.constant_ends(at, id)? {
            ConstantEnd::Value { .. } => {
                let values = self.cleared(|this| this.call(at, id, &[], cx))?;
                self.materialized(at, values)
            }
            ConstantEnd::Error => self.call(at, id, &[], cx),
        }
    }

    /// Whether TLC's constant processing is sure to build the function the definition `id`
    /// names, which evaluates every entry outside any target. One over a set TLC does not
    /// reduce, such as a powerset, stays unbuilt, so a later use evaluates its entries. Where
    /// the analysis cannot tell, TLC may not have built it
    fn built_at_startup(&mut self, at: &'p Expr, id: OpId) -> bool {
        if !self.program.ops[id].startup.keeps_value() {
            return false;
        }
        if let Some(built) = self.startup_built.get(&id) {
            return *built;
        }
        let built = matches!(
            self.constant_ends(at, id),
            Ok(ConstantEnd::Value { built: true })
        );
        self.startup_built.insert(id, built);
        built
    }

    /// How TLC's constant processing ends on the definition `id`. TLC drops a computation
    /// that fails, so an evaluator of its own makes it and proves nothing of the uses here
    fn constant_ends(&mut self, at: &'p Expr, id: OpId) -> R<ConstantEnd> {
        if let Some(end) = self.constant_ends.get(&id) {
            return Ok(*end);
        }
        // a definition that names itself stays within this evaluator's bounds
        let mut trial = Rules {
            depth: self.depth,
            steps: self.steps,
            ..Rules::new(self.input)
        };
        trial.enter(at)?;
        let f = trial.call(at, id, &[], Cx::state(Vec::new()))?;
        self.steps = trial.steps;
        let s = f.summary();
        let end = match (s.effects.any(), f.len(), s.may_fault) {
            (false, 1, false) => ConstantEnd::Value {
                built: f.all_built(),
            },
            // its one outcome is the error
            (false, 1, true) => ConstantEnd::Error,
            (true, _, _) | (false, _, _) => {
                return gap(
                    at,
                    "a constant function whose computation at startup may fail or act",
                );
            }
        };
        self.constant_ends.insert(id, end);
        Ok(end)
    }

    /// A function's key is a value even when the selected body is an action
    fn selected<T>(
        &mut self,
        at: &'p Expr,
        plan: Selection<'p>,
        cx: Cx<'p>,
        run: fn(&mut Self, &'p Expr, Cx<'p>) -> R<Flow<'p, T>>,
    ) -> R<Flow<'p, T>> {
        let built = matches!(
            plan,
            Selection::Constructor {
                scope: ConstructorScope::Startup,
                ..
            }
        );
        let (domains, arg, body, base, root) = match plan {
            Selection::Constructor {
                scope,
                target,
                key,
                bind,
                body,
            } => {
                let base = match scope {
                    ConstructorScope::Module | ConstructorScope::Startup => Env::default(),
                    ConstructorScope::Let(slot) => {
                        let Some((_, frame)) = cx.env.lookup(slot) else {
                            return gap(at, "a constructor outside its LET frame");
                        };
                        frame
                    }
                    ConstructorScope::Caller => cx.env.clone(),
                };
                self.enter_constructor(target)?;
                let domains = self
                    .controlled(Control::KeepLazy, |this| {
                        this.eval(&bind.set, cx.with_env(base.clone()))
                    })?
                    .rescope(&cx.env);
                self.record(target, domains.summary());
                (domains, key, body, base, None)
            }
            Selection::SavedDomain {
                key,
                domain,
                body,
                root,
                ..
            } => {
                if let ExprKind::App(f, _) = &at.kind {
                    self.record(f, Summary::default());
                }
                (
                    // startup lists a recursive function's saved domain
                    self.kit.startup(
                        &domain,
                        SetFacts::normalized(&Val::Canon(domain.clone())),
                        cx,
                    ),
                    key,
                    body,
                    Env::default(),
                    Some(root),
                )
            }
        };
        domains.bind_with(|dom, fdom, c| {
            if !matches!(&dom, Val::Set { .. })
                && !matches!(&dom, Val::Canon(v) if matches!(v.node(), Node::Set(_)))
            {
                return gap(at, "an application without a finite set domain");
            }
            self.operand(|this| this.eval(arg, c))?
                .bind_with(|a, fa, c| {
                    // the key is tested in the bound set as `\in` tests it, record fields and
                    // powerset walks alike
                    Self::fields_compared(at, &[fa.of_value(&a), fdom])?;
                    self.kit.lazily_tested(at, &a, &dom, &fdom)?;
                    Self::unordered_tested(at, fa.holds_unordered(&a) && fdom.has_subset())?;
                    let (c, before) = c.split();
                    let inside = self.kit.member(at, &a, &dom, c)?;
                    let f = inside.bind(|t, c| {
                        self.kit.as_bool(at, &t, c).bind(|t, c| {
                            if !t.holds() {
                                return Ok(self.kit.case_exhausted(at, &c));
                            }
                            self.enter(at)?;
                            let caller = c.env.clone();
                            let env = base.push(vec![Binding::Val(a.clone(), fa)]);
                            let c = c.with_env(env);
                            // startup built the entry outside any target
                            let f = match built {
                                true => self.cleared(|this| run(this, body, c))?,
                                false => run(self, body, c)?,
                            };
                            self.leave();
                            Ok(f.rescope(&caller))
                        })
                    })?;
                    if let Some(root) = root {
                        self.record(root, f.summary());
                    }
                    Ok(f.after(before))
                })
        })
    }

    fn call_local(
        &mut self,
        at: &'p Expr,
        s: LocalSlot,
        args: &'p [Expr],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let Some((b, frame)) = cx.env.lookup(s) else {
            return gap(at, "a local operator outside its frame");
        };
        match b {
            Binding::Op(c) => {
                let c = self.applied(at, c, args.len())?;
                self.applied_to(at, c, args, cx, Self::apply_value)
            }
            Binding::Def { group, idx, .. } => {
                if args.is_empty() {
                    return self.local(at, s, cx);
                }
                let c = Closure::Def { group, idx, frame };
                self.applied_to(at, c, args, cx, Self::apply_value)
            }
            Binding::Val(..) | Binding::Deferred { .. } => match args.is_empty() {
                true => self.local(at, s, cx),
                false => gap(at, "a value applied as an operator"),
            },
        }
    }

    /// Ordinary operator substitution does not perform Java's literal conversion
    fn applied(&self, at: &Expr, c: Closure<'p>, n: usize) -> R<Closure<'p>> {
        if self.params_of(&c).len() != n {
            return gap(at, "an operator parameter applied at the wrong arity");
        }
        Ok(c)
    }

    fn params_of(&self, c: &Closure<'p>) -> Vec<u32> {
        match c {
            Closure::Global(id) => self.program.ops[*id].params.clone(),
            Closure::Lambda(l, _) => vec![0; l.params as usize],
            Closure::Def { group, idx, .. } => group.defs[*idx].params.clone(),
        }
    }

    /// `c` applied to `args`. A call that may recurse is followed once for each combination of
    /// the values its arguments may have, where those are few: only known values tell the calls
    /// it makes apart, and so show that they end. Such an argument has no error or effect, so
    /// evaluating it before the body asks for it is not seen
    fn applied_to<T>(
        &mut self,
        at: &'p Expr,
        c: Closure<'p>,
        args: &'p [Expr],
        cx: Cx<'p>,
        run: Apply<'p, T>,
    ) -> R<Flow<'p, T>> {
        let (body, recursive, name) = match &c {
            Closure::Global(id) => {
                let op = &self.program.ops[*id];
                (op.body.id(), op.recursive, op.name.clone())
            }
            Closure::Def { group, idx, .. } => {
                let def = &group.defs[*idx];
                (def.body.id(), def.recursive, def.name.clone())
            }
            Closure::Lambda(l, _) => (l.body.id(), false, String::new()),
        };
        let params = self.params_of(&c);
        let mut binds = self.bind_args(at, &params, args, &cx)?;
        if !self.unrolled.contains(&body) {
            return run(self, at, c, binds, cx);
        }

        let mut known = vec![false; args.len()];
        let mut rows: Vec<Vec<(CanonValue, SetFacts)>> = vec![Vec::new()];
        for (i, a) in args.iter().enumerate().filter(|(i, _)| params[*i] == 0) {
            let Some(values) = self.known_values(a, &cx, TABLE_LIMIT / rows.len())? else {
                continue;
            };
            known[i] = true;
            rows = rows
                .iter()
                .flat_map(|row| {
                    let with = |v: &(CanonValue, SetFacts)| {
                        row.iter().chain([v]).cloned().collect::<Vec<_>>()
                    };
                    values.iter().map(with).collect::<Vec<_>>()
                })
                .collect();
        }
        let values = |row: &[(CanonValue, SetFacts)]| -> Vec<CanonValue> {
            row.iter().map(|(v, _)| v.clone()).collect()
        };
        self.applications.tabulate(
            at.id(),
            known.contains(&true).then(|| Table {
                known: known.clone(),
                rows: rows.iter().map(|row| values(row)).collect(),
            }),
        );

        let mut out: Option<Flow<'p, T>> = None;
        for row in rows {
            if recursive {
                let call = Recursing {
                    body,
                    name: name.clone(),
                    known: known.clone(),
                    row: values(&row),
                };
                if self.recursing.iter().any(|outer| outer.repeated_by(&call)) {
                    return Err(Halt::Recursion { name });
                }
                self.recursing.push(call);
            }
            let mut row = row.into_iter();
            for (b, known) in binds.iter_mut().zip(&known) {
                if *known {
                    let Some((v, facts)) = row.next() else {
                        return gap(at, "a table row without a value for a known argument");
                    };
                    *b = Binding::Val(Val::Canon(v), facts);
                }
            }
            let f = run(self, at, c.clone(), binds.clone(), cx.clone())?;
            if recursive {
                self.recursing.pop();
            }
            out = Some(match out {
                Some(all) => all.union(f),
                None => f,
            });
        }
        match out {
            Some(f) => Ok(f),
            None => gap(at, "a call whose arguments have no value"),
        }
    }

    /// Every value the argument `a` may have, none where they are not known to be at most
    /// `limit` or evaluating it may fail or act
    fn known_values(
        &mut self,
        a: &'p Expr,
        cx: &Cx<'p>,
        limit: usize,
    ) -> R<Option<Vec<(CanonValue, SetFacts)>>> {
        let (depth, open) = (self.depth, self.recursing.len());
        let inner = cx.clone().split().0;
        let f = match self.operand(|this| this.kept_value(a, |this| this.eval(a, inner))) {
            Ok(f) => f,
            Err(h @ Halt::Expansion(_)) => return Err(h),
            // the body may never use it, and stops the analysis where it does
            Err(_) => {
                self.depth = depth;
                self.recursing.truncate(open);
                return Ok(None);
            }
        };
        let s = f.summary();
        if s.may_fault || s.effects.any() {
            return Ok(None);
        }
        let mut out: Vec<(CanonValue, SetFacts)> = Vec::new();
        for (v, facts) in f.held() {
            let listed = Cover::of_val(v).ok();
            let Some(values) = listed.and_then(|c| c.listed(self.kit.tree, limit)) else {
                return Ok(None);
            };
            for v in values {
                if !out.contains(&(v.clone(), facts)) {
                    out.push((v, facts));
                }
            }
            if out.len() > limit {
                return Ok(None);
            }
        }
        Ok((!out.is_empty()).then_some(out))
    }

    /// The bindings of `args` for parameters of arities `params`: a value argument evaluated
    /// where it is used, an operator argument as the operator it names
    fn bind_args(
        &mut self,
        at: &Expr,
        params: &[u32],
        args: &'p [Expr],
        cx: &Cx<'p>,
    ) -> R<Vec<Binding<'p>>> {
        if params.len() != args.len() {
            return gap(at, "an operator applied to another number of arguments");
        }
        params
            .iter()
            .zip(args)
            .map(|(&arity, a)| match arity {
                0 => Ok(Binding::Deferred {
                    e: a,
                    env: cx.env.clone(),
                }),
                _ => Ok(Binding::Op(self.operator(a, cx)?)),
            })
            .collect()
    }

    /// The operator an argument for an operator parameter names
    fn operator(&mut self, a: &'p Expr, cx: &Cx<'p>) -> R<Closure<'p>> {
        let Some(source) = OperatorSource::of(a) else {
            return gap(a, "an argument without an operator binding");
        };
        self.applications.operators.insert(a.id(), source);
        let slot = match source {
            OperatorSource::Global(id) => return Ok(Closure::Global(id)),
            OperatorSource::Lambda(l) => return Ok(Closure::Lambda(l, cx.env.clone())),
            OperatorSource::Local(s) => s,
        };
        match cx.env.lookup(slot) {
            Some((Binding::Op(c), _)) => Ok(c),
            Some((Binding::Def { group, idx, .. }, frame)) => {
                Ok(Closure::Def { group, idx, frame })
            }
            Some((Binding::Val(..) | Binding::Deferred { .. }, _)) | None => {
                gap(a, "a value passed where an operator is needed")
            }
        }
    }

    /// The body an operator runs and the frames it runs in, given its arguments' bindings
    fn body_of(&self, at: &Expr, c: Closure<'p>, args: Vec<Binding<'p>>) -> R<(&'p Expr, Env<'p>)> {
        match c {
            Closure::Global(id) => {
                let op = &self.program.ops[id];
                if kept(self.input, id) || op.rec_fn || op.rec_dom_owner.is_some() {
                    return gap(
                        at,
                        "a kept or recursive function definition passed as an operator",
                    );
                }
                let env = match args.is_empty() {
                    true => Env::default(),
                    false => Env::default().push(args),
                };
                Ok((&op.body, env))
            }
            Closure::Lambda(l, env) => Ok((&l.body, env.push(args))),
            Closure::Def { group, idx, frame } => {
                let env = match args.is_empty() {
                    true => frame,
                    false => frame.push(args),
                };
                Ok((&group.defs[idx].body, env))
            }
        }
    }

    fn apply_value(
        &mut self,
        at: &'p Expr,
        c: Closure<'p>,
        args: Vec<Binding<'p>>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let (body, env) = self.body_of(at, c, args)?;
        self.enter(at)?;
        let caller = cx.env.clone();
        let f = self.eval(body, cx.with_env(env))?;
        self.leave();
        Ok(f.rescope(&caller))
    }

    fn apply_action(
        &mut self,
        at: &'p Expr,
        c: Closure<'p>,
        args: Vec<Binding<'p>>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let (body, env) = self.body_of(at, c, args)?;
        self.enter(at)?;
        let caller = cx.env.clone();
        let f = self.act(body, cx.with_env(env))?;
        self.leave();
        Ok(f.rescope(&caller))
    }

    // ---- bounds ----

    /// The sets of `binds`, each evaluated in the enclosing frames, a shared one once
    fn bind_sets(&mut self, binds: &'p [Bind], cx: Cx<'p>) -> R<Flow<'p, Vec<Val>>> {
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for b in binds {
            f = f.bind(
                |sets: Vec<Val>, c| match (b.shares_set, sets.last().cloned()) {
                    (true, Some(prev)) => Ok(self.kit.pass(c).map(|()| {
                        let mut s = sets.clone();
                        s.push(prev.clone());
                        s
                    })),
                    (true, None) | (false, _) => Ok(self.eval(&b.set, c)?.map(|v| {
                        let mut s = sets.clone();
                        s.push(v);
                        s
                    })),
                },
            )?;
        }
        Ok(f)
    }

    /// The members of each bound's set in TLC's normalized order, for a construct TLC
    /// evaluates as it meets it or, where `demand` is lazy, only where it is used
    fn bind_members(
        &mut self,
        at: &'p Expr,
        binds: &'p [Bind],
        demand: Demand,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Vec<Rc<NormalizedMembers>>>> {
        for b in binds {
            if b.tuple {
                tuple_proven(b)?;
            }
        }
        let sets = self.bind_sets(binds, cx)?;
        sets.bind(|sets, c| self.members_of(at, &sets, demand, c))
    }

    /// The members each bound's set may have, for a construct that evaluates its body once
    /// for each
    fn bind_possible(
        &mut self,
        at: &'p Expr,
        binds: &'p [Bind],
        demand: Demand,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Rc<PossibleRows>>> {
        for b in binds {
            if b.tuple {
                tuple_proven(b)?;
            }
        }
        let sets = self.bind_sets(binds, cx)?;
        sets.bind(|sets, c| self.possible(at, &sets, demand, c))
    }

    /// Every choice of one member from each of `sets`
    fn possible(
        &self,
        at: &'p Expr,
        sets: &[Val],
        demand: Demand,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Rc<PossibleRows>>> {
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for s in sets {
            let some = match s {
                Val::Set { card, elem } => self.kit.possible_members(*card, elem.as_deref()),
                Val::Canon(_)
                | Val::Int(_)
                | Val::Seq { .. }
                | Val::Keyed(_)
                | Val::Atoms(_)
                | Val::Lazy(_) => None,
            }
            .map(Rc::new);
            f = f.bind(|ms: Vec<Rc<PossibleMembers>>, c| {
                let members = match (&some, demand) {
                    (Some(some), Demand::Eager | Demand::Lazy) => {
                        self.kit.pass(c).map(|()| some.clone())
                    }
                    (None, Demand::Eager) => {
                        (self.kit.members(at, s, c)?).map(|m| Rc::new(m.into()))
                    }
                    (None, Demand::Lazy) => {
                        (self.kit.lazy_members(at, s, c)?).map(|m| Rc::new(m.into()))
                    }
                };
                Ok(members.map(|m| ms.iter().cloned().chain([m]).collect()))
            })?;
        }
        f.bind(|ms, c| {
            let possible = Rc::new(PossibleRows {
                rows: combos(at, ms.iter().map(|m| m.all()).collect())?,
                certain: ms.iter().all(|m| m.certain),
            });
            Ok(self.kit.pass(c).map(|()| possible.clone()))
        })
    }

    /// The members of each of `sets` in TLC's normalized order
    fn members_of(
        &self,
        at: &'p Expr,
        sets: &[Val],
        demand: Demand,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Vec<Rc<NormalizedMembers>>>> {
        let mut f = self.kit.pass(cx).map(|()| Vec::new());
        for s in sets {
            f = f.bind(|ms: Vec<Rc<NormalizedMembers>>, c| {
                let members = match demand {
                    Demand::Eager => self.kit.members(at, s, c)?,
                    Demand::Lazy => self.kit.lazy_members(at, s, c)?,
                };
                Ok(members.map(|m| {
                    let mut ms = ms.clone();
                    ms.push(m);
                    ms
                }))
            })?;
        }
        Ok(f)
    }

    /// The frames one choice of members binds, one frame a bound, each member held as its
    /// set holds its members
    fn frames(
        &self,
        at: &'p Expr,
        binds: &'p [Bind],
        combo: &[CanonValue],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Env<'p>>> {
        let base = cx.env.clone();
        let sets = self.bound_facts(binds);
        let mut f = self.kit.pass(cx).map(|()| base.clone());
        for ((b, m), set) in binds.iter().zip(combo).zip(sets) {
            let member = set.taken();
            f = f.bind(|env, c| match b.tuple {
                true => Ok(self.kit.untuple(at, m, b.n, c).map(|parts| {
                    // a product's member holds each part as that factor holds its members
                    let factors: Vec<SetFacts> = if let ExprKind::Product(xs) = &b.set.kind
                        && xs.len() == parts.len()
                    {
                        xs.iter().map(|x| self.facts_of(x).taken()).collect()
                    } else {
                        vec![member.taken(); parts.len()]
                    };
                    env.push(
                        parts
                            .into_iter()
                            .zip(factors)
                            .map(|(p, f)| Binding::Val(p, f))
                            .collect(),
                    )
                })),
                false => Ok(self
                    .kit
                    .pass(c)
                    .map(|()| env.push(vec![Binding::Val(Val::Canon(m.clone()), member)]))),
            })?;
        }
        Ok(f)
    }

    fn quant_value(
        &mut self,
        at: &'p Expr,
        forall: bool,
        binds: &'p [Bind],
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        for b in binds {
            if b.tuple {
                tuple_proven(b)?;
            }
        }
        let sets = self.bind_sets(binds, cx)?;
        sets.bind(|sets, c| {
            if let Some(spreads) = spreads(binds, &sets) {
                return self.quant_spread(at, forall, (binds, spreads), body, c);
            }
            let doms = self.possible(at, &sets, Demand::Eager, c)?;
            doms.bind(|ms, c| {
                let mut bodies = Vec::new();
                for combo in &ms.rows {
                    let envs = self.frames(at, binds, combo, c.clone())?;
                    bodies.push(envs.bind(|env, c| self.truth(body, c.with_env(env)))?);
                }
                Ok(self.kit.quantify(at, forall, bodies, ms.certain, c))
            })
        })
    }

    /// A quantifier over sets of integers one of which is known only by its bounds. The body
    /// is evaluated once with every member of each set at a time, so what it may give for some
    /// member it gives here, and where every set may be empty so is the answer without one
    fn quant_spread(
        &mut self,
        at: &'p Expr,
        forall: bool,
        (binds, spreads): (&'p [Bind], Vec<Spread>),
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let without = self.kit.quantify(at, forall, Vec::new(), true, cx.clone());
        let Some(members) = (spreads.iter().map(|s| s.members)).collect::<Option<Vec<_>>>() else {
            return Ok(without);
        };
        let mut env = cx.env.clone();
        for (set, members) in self.bound_facts(binds).into_iter().zip(members) {
            env = env.push(vec![Binding::Val(self.kit.int_val(members), set.taken())]);
        }
        let truth = self.truth(body, cx.clone().with_env(env))?;
        let some = self.kit.quantify(at, forall, vec![truth], true, cx);
        Ok(match spreads.iter().any(|s| s.may_be_empty) {
            true => some.union(without),
            false => some,
        })
    }

    fn choose(
        &mut self,
        at: &'p Expr,
        b: &'p Bind,
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let binds = std::slice::from_ref(b);
        let doms = if super::first_member(b, body) {
            self.bind_possible(at, binds, Demand::Eager, cx)?
        } else {
            self.enumerating(|this| this.bind_possible(at, binds, Demand::Eager, cx))?
        };
        doms.bind(|ms, c| {
            let mut bodies = Vec::new();
            for combo in &ms.rows {
                let envs = self.frames(at, binds, combo, c.clone())?;
                let t = envs.bind(|env, c| self.truth(body, c.with_env(env)))?;
                if let [m] = combo.as_slice() {
                    bodies.push((m.clone(), t));
                }
            }
            let member = self.facts_of(&b.set).taken();
            Ok(self
                .kit
                .choose(at, bodies, ms.certain, c)
                .with_facts(|_| member))
        })
    }

    fn filter(
        &mut self,
        at: &'p Expr,
        b: &'p Bind,
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let binds = std::slice::from_ref(b);
        let doms = self.bind_possible(at, binds, Demand::Lazy, cx)?;
        doms.bind(|ms, c| {
            let members: Vec<_> = (ms.rows.iter())
                .filter_map(|row| row.first().cloned())
                .collect();
            let base = self.facts_of(&b.set);
            let tested = self.kit.tested_members(&members, &base);
            let mut parts = Vec::new();
            for combo in &ms.rows {
                let envs = self.frames(at, binds, combo, c.clone())?;
                parts.push(envs.bind(|env, c| self.truth(body, c.with_env(env)))?);
            }
            Ok(self
                .kit
                .kept(at, members, parts, ms.certain, c)?
                .with_facts(|v| SetFacts::filter(self.sorts(), &base, tested, v)))
        })
    }

    fn set_map(
        &mut self,
        at: &'p Expr,
        body: &'p Expr,
        binds: &'p [Bind],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let doms = self.bind_possible(at, binds, Demand::Eager, cx)?;
        doms.bind(|ms, c| {
            let domains = self.bound_facts(binds);
            let mut parts = Vec::new();
            for combo in &ms.rows {
                let envs = self.frames(at, binds, combo, c.clone())?;
                parts.push(envs.bind(|env, c| self.eval(body, c.with_env(env)))?);
            }
            let elems: Vec<SetFacts> = parts.iter().flat_map(Flow::elements).collect();
            // normalizing compares the members, as a set enumeration's
            if parts.len() > 1 {
                Self::fields_compared(at, &elems)?;
            }
            // a member held only by its bounds makes a set known by its size
            self.kit
                .each_member(at, false, parts, ms.certain, c, |vals, c| {
                    if vals.len() > MEMBER_LIMIT {
                        return too_large(at, "a set", vals.len());
                    }
                    let set = match ms.certain {
                        true => self.kit.set_enum(at, vals, c)?,
                        false => self.kit.some_of(at, &vals, c)?,
                    };
                    Ok(set.with_facts(|v| SetFacts::map(self.sorts(), &domains, &elems, v)))
                })
        })
    }

    fn func_cons(
        &mut self,
        at: &'p Expr,
        binds: &'p [Bind],
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        for b in binds {
            if b.tuple {
                tuple_proven(b)?;
            }
        }
        self.makes_function();
        let control = self.control;
        if control == Control::Domain {
            return gap(at, "a domain used as a function");
        }
        let (sets, reduced) = if let [bind] = binds {
            let domain = self.eval(&bind.set, cx)?;
            let reduced = domain.builds_entries();
            let domain = domain.map_with(|set, facts| {
                let facts = facts.settle(&set);
                (vec![set], Some(facts))
            });
            (domain, Some(reduced))
        } else {
            (self.bind_sets(binds, cx)?.map(|sets| (sets, None)), None)
        };
        // an entry TLC may never evaluate must not fail
        let lazy = control == Control::KeepLazy || reduced != Some(true);
        sets.bind(|(sets, own), c| {
            if sets.iter().any(matches_lazy) {
                return identity(
                    at,
                    "a function over an infinite domain, which TLC holds as its definition",
                );
            }
            let mut ms = self.kit.pass(c).map(|()| Vec::new());
            for s in &sets {
                ms = ms.bind(|acc: Vec<Rc<NormalizedMembers>>, c| {
                    Ok(self.kit.lazy_members(at, s, c)?.map(|m| {
                        let mut acc = acc.clone();
                        acc.push(m);
                        acc
                    }))
                })?;
            }
            ms.bind(|ms, c| {
                let all = combos(at, ms.iter().map(|m| m.members()).collect())?;
                let keys = all
                    .iter()
                    .map(|combo| match combo.as_slice() {
                        [k] => Ok(k.clone()),
                        parts => self.kit.key(at, parts.to_vec()),
                    })
                    .collect::<R<Vec<_>>>()?;
                self.applications
                    .constructor_keys
                    .entry(at.id())
                    .or_default()
                    .extend(keys.iter().cloned());
                let bounds = self.bound_facts(binds);
                let reduced = reduced.unwrap_or_else(|| {
                    let bounds = bounds.iter().map(|b| b.class.reduces() == Some(true));
                    Constructor::of(false, bounds).builds(FunctionTarget::Reduce)
                });
                let mut parts = Vec::new();
                for combo in &all {
                    let envs = self.frames(at, binds, combo, c.clone())?;
                    parts.push(envs.bind(|env, c| {
                        self.entry(!reduced, |this| this.eval(body, c.with_env(env)))
                    })?);
                }
                // TLC's domain of the unbuilt function is its one bound set itself, held as
                // this evaluation made it: facts joined over every evaluation no longer say
                // that each listed its members once
                let body: Vec<SetFacts> = parts.iter().flat_map(Flow::elements).collect();
                let bound = match binds {
                    [b] if b.n == 1 && !b.tuple => own.as_ref(),
                    _ => None,
                };
                let facts = SetFacts::lambda(self.sorts(), bound, &bounds, &body);
                let f = self.kit.each_entry(at, lazy, parts, c, |vals, c| {
                    let graph = keys.iter().cloned().zip(vals).collect();
                    self.kit.function(at, graph, c)
                })?;
                if control == Control::Cached && f.summary().may_fault {
                    self.constructors.failing.insert(at.id());
                    self.one_failure(at)?;
                }
                Ok(f.with_facts(|f| match (control, reduced) {
                    (Control::Build, true) => facts,
                    (Control::Build, false) => facts.unbuilt_itself(f),
                    (Control::KeepLazy | Control::Cached | Control::Domain, _) => {
                        facts.kept_unbuilt(f)
                    }
                }))
            })
        })
    }

    // ---- EXCEPT ----

    fn except_one(
        &mut self,
        at: &'p Expr,
        f: Val,
        facts: SetFacts,
        path: &'p [PathEl],
        rhs: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let program = self.program;
        let mut keys = self.kit.pass(cx).map(|()| Vec::new());
        for el in path {
            keys = keys.bind(|ks: Vec<Val>, c| {
                let k = match el {
                    PathEl::Field(n) => self.kit.str_lit(at, program.names.text(*n), c)?,
                    PathEl::Idx(ix) => {
                        let vs = self.each_with(ix, c)?;
                        vs.bind(|vs, c| {
                            Self::key_compared(at, &f, facts, &vs)?;
                            let vs: Vec<Val> = vs.into_iter().map(|(k, _)| k).collect();
                            Ok(self.kit.pass(c).map(|()| vs.clone()))
                        })?
                        .bind(|vs: Vec<Val>, c| {
                            match <[Val; 1]>::try_from(vs) {
                                // a key only selects
                                Ok([k]) => Ok(self.kit.bound(&k, SetFacts::UNKNOWN, c)),
                                Err(vs) => self.kit.tuple(at, vs, c),
                            }
                        })?
                    }
                };
                Ok(k.map(|k| {
                    let mut ks = ks.clone();
                    ks.push(k);
                    ks
                }))
            })?;
        }
        keys.bind(|ks, c| self.except_at(at, &f, facts, &ks, rhs, c))
    }

    /// `v`, held as `facts` say, with the value at `keys` replaced by `rhs`, evaluated with
    /// `@` the value there; `v` itself where a key is outside its domain, with `rhs` never
    /// evaluated
    fn except_at(
        &mut self,
        at: &'p Expr,
        v: &Val,
        facts: SetFacts,
        keys: &[Val],
        rhs: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let Some((k, rest)) = keys.split_first() else {
            let caller = cx.env.clone();
            let env = caller.push(vec![Binding::Val(v.clone(), facts)]);
            return Ok(self.eval(rhs, cx.with_env(env))?.rescope(&caller));
        };
        let sel = self.kit.select(at, v, k, cx)?;
        let news = sel.bind(|old, c| match old {
            None => Ok(self.kit.pass(c).map(|()| None).with_facts(|_| facts)),
            Some(Selected { place, old }) => {
                let inner = self.except_at(at, &old, facts.taken(), rest, rhs, c)?;
                inner.bind_with(|new, held, c| {
                    let rebuilt = facts.excepted(self.sorts(), held.element(&new).as_ref());
                    let new = Update::new(at, place, &new)?;
                    Ok(self
                        .kit
                        .pass(c)
                        .map(|()| Some(new.clone()))
                        .with_facts(|_| rebuilt))
                })
            }
        })?;
        self.kit.except(at, v, news)
    }

    // ---- built-in operators ----

    fn builtin(
        &mut self,
        at: &'p Expr,
        b: BuiltinId,
        args: &'p [Expr],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        if let (BuiltinId::Subseteq, [left, right]) = (b, args) {
            let shape = member_shape(self.input, right, cx.env.clone());
            self.reads_shape(right, &cx.env);
            // TLC walks the left set in the order it lists it, each member tested by the
            // parts of a set tested by its parts: a powerset walks each member in turn
            if shape.walks_fields() || matches!(shape, MemberShape::Subsets(_)) {
                let values = self.eval(left, cx)?;
                return values.bind_with(|xs, fx, c| {
                    Self::members_compared(at, &[fx], None)?;
                    let listing = fx.settle(&xs).listing;
                    self.tested(right, &shape, c)?.bind(|s, c| {
                        Self::unordered_tested(at, fx.deep_unordered && s.has_subset())?;
                        self.kit.shape_subset(at, &xs, listing, &s, c)
                    })
                });
            }
        }
        let prim = match b {
            BuiltinId::Plus => Prim::Arith(IntOp::Add),
            BuiltinId::Minus => Prim::Arith(IntOp::Sub),
            BuiltinId::Times => Prim::Arith(IntOp::Mul),
            BuiltinId::Div => Prim::Arith(IntOp::Div),
            BuiltinId::Mod => Prim::Arith(IntOp::Mod),
            BuiltinId::Pow => Prim::Arith(IntOp::Pow),
            BuiltinId::Lt => Prim::Cmp(IntCmp::Lt),
            BuiltinId::Gt => Prim::Cmp(IntCmp::Gt),
            BuiltinId::Le => Prim::Cmp(IntCmp::Le),
            BuiltinId::Ge => Prim::Cmp(IntCmp::Ge),
            BuiltinId::Range => Prim::Range,
            BuiltinId::Neg => Prim::Neg,
            BuiltinId::Nat => Prim::Infinite(Lazy::Nat),
            BuiltinId::IntSet => Prim::Infinite(Lazy::Int),
            BuiltinId::Strings => Prim::Infinite(Lazy::Strings),
            BuiltinId::Boolean => Prim::Booleans,
            BuiltinId::Union => Prim::Sets(SetOp::Union),
            BuiltinId::Intersect => Prim::Sets(SetOp::Intersect),
            BuiltinId::SetMinus => Prim::Sets(SetOp::Minus),
            BuiltinId::Subseteq => Prim::Subseteq,
            BuiltinId::Subset => Prim::Unary(SetUnary::Subset),
            BuiltinId::BigUnion => Prim::Unary(SetUnary::Union),
            BuiltinId::Domain => Prim::Unary(SetUnary::Domain),
            BuiltinId::Seq => Prim::SeqOf,
            BuiltinId::Len => Prim::Len,
            BuiltinId::Concat => Prim::Concat,
            BuiltinId::Append => Prim::Append,
            BuiltinId::Head => Prim::Head,
            BuiltinId::Tail => Prim::Tail,
            BuiltinId::SubSeq => Prim::SubSeq,
            BuiltinId::SelectSeq => return gap(at, "SelectSeq without an operand proof"),
            BuiltinId::IsFiniteSet => Prim::IsFinite,
            BuiltinId::Cardinality => Prim::Cardinality,
            BuiltinId::Print => Prim::Print,
            BuiltinId::PrintT => Prim::PrintT,
            BuiltinId::Assert => Prim::Assert,
            BuiltinId::TlcSet => Prim::TlcSet,
            BuiltinId::ColonGt => Prim::ColonGt,
            BuiltinId::AtAt => Prim::AtAt,
            BuiltinId::ToString => Prim::ToString,
            BuiltinId::TlcEval => Prim::TlcEval,
            BuiltinId::JavaTime => {
                return Err(Halt::Effect {
                    expr: at.id(),
                    why: "JavaTime reads the clock".into(),
                });
            }
            BuiltinId::TlcGet => {
                let [key] = args else {
                    return gap(at, "TLCGet applied to several arguments");
                };
                return self.eval(key, cx)?.bind(|v, c| self.tlc_get(at, &v, c));
            }
            BuiltinId::Any => return identity(at, "TLC's Any compares by its Java class"),
            BuiltinId::Real => return gap(at, "the reals"),
            BuiltinId::BagMethod(check) => return self.bag_method(at, check, args, cx),
            BuiltinId::Permutations | BuiltinId::SortSeq | BuiltinId::RandomElement => {
                return gap(at, "a TLC module operator the analysis does not follow");
            }
            BuiltinId::FoldSet
            | BuiltinId::FoldFunction
            | BuiltinId::FoldSeq
            | BuiltinId::FoldFunctionOnSet
            | BuiltinId::FoldLeft
            | BuiltinId::FoldRight
            | BuiltinId::FoldLeftDomain
            | BuiltinId::FoldRightDomain
            | BuiltinId::FoldBag => {
                let method = FoldMethod::of(b).expect("fold method");
                let f = self.fold(at, method, args, cx)?;
                if let ExprKind::Call(op, _) = at.kind {
                    self.record(&self.program.ops[op].body, f.summary());
                }
                return Ok(f);
            }
            BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::RemoveFirstMatch
            | BuiltinId::DotDiGraph => {
                return gap(
                    at,
                    "a CommunityModules operator TLC computes in Java with an operator argument",
                );
            }
            BuiltinId::Java(_) => return gap(at, "an operator TLC computes in Java"),
        };
        let vals = if matches!((&prim, self.reads), (Prim::Len, Reads::Constraint)) {
            self.reading(Reads::Length, |this| this.each_with(args, cx))?
        } else {
            self.each_with(args, cx)?
        };
        vals.bind(|vs, c| {
            let (vals, facts): (Vec<Val>, Vec<SetFacts>) = vs
                .into_iter()
                .map(|(v, f)| {
                    let f = f.settle(&v);
                    (v, f)
                })
                .unzip();
            self.tested_operands(at, &prim, &vals, &facts)?;
            if let (Prim::TlcEval, [a]) = (&prim, facts.as_slice()) {
                // TLC converts the operand before it hands it back, which the compiled value
                // follows only where the conversion leaves it as the analysis holds it
                proven(
                    at,
                    Operation::Convert,
                    Some(a),
                    self.input.config.max_set_size,
                )?;
            }
            if let (Prim::Range, [lo, hi]) = (&prim, vals.as_slice())
                && let Some((lo, hi)) = Kit::span(lo, hi)
            {
                let spans = self.applications.interval_spans.entry(at.id());
                let span = spans.or_insert((lo, hi));
                *span = (span.0.min(lo), span.1.max(hi));
            }
            let env = c.env.clone();
            let out = self.prim(at, &prim, &vals, &facts, c)?;
            if let (Prim::Cmp(op), [a, b], [x, y]) = (&prim, args, vals.as_slice()) {
                if let Some(n) = Kit::limit(x, y).or_else(|| Kit::limit(y, x)) {
                    self.limits.compared(n);
                }
                let (a, b) = (self.spot(a, &env), self.spot(b, &env));
                return Ok(Kit::guarded(out, *op, (a, x), (b, y)));
            }
            Ok(self.built(&prim, &vals, &facts, out))
        })
    }

    /// `TLCGet(key)`, where it gives the same wherever the search calls it
    fn tlc_get(&self, at: &'p Expr, key: &Val, cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let get = match key {
            Val::Canon(c) => fixed::get(&self.input.config.jvm, c),
            Val::Int(iv) if iv.max() < 0 => Get::Invalid,
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) => Get::Invalid,
            Val::Int(_) | Val::Atoms(_) | Val::Lazy(_) => Get::Varies,
        };
        match get {
            Get::Invalid => Ok(self.kit.failed(at, cx)),
            Get::Property(text) => self.kit.str_lit(at, &text, cx),
            Get::Unknown(why) => gap(at, why),
            Get::Varies => Err(Halt::Effect {
                expr: at.id(),
                why: "TLCGet reads TLC's registers or statistics, whose order no compiled search \
                      fixes"
                    .into(),
            }),
        }
    }

    /// A Bags operator TLC computes in Java: the method evaluates every operand and checks them
    /// before the source body gives the result, which reads each operand's one value
    fn bag_method(
        &mut self,
        at: &'p Expr,
        check: BagCheck,
        args: &'p [Expr],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let Some((body, operands)) = args.split_last() else {
            return gap(at, "a Bags operator without a body");
        };
        let env = cx.env.clone();
        let results = self.each_with(operands, cx)?.bind(|vs, c| {
            let passes = self.kit.bag_operands(at, check, &vs)?;
            let outcome = self.applications.bags.entry(at.id());
            let outcome = outcome.or_insert(Some(passes));
            if *outcome != Some(passes) {
                *outcome = None;
            }
            if !passes {
                return Ok(self.kit.failed(at, c));
            }
            let slots = vs.into_iter().map(|(v, facts)| Binding::Val(v, facts));
            let frame = env.replaced(slots.collect());
            // the method builds its result whatever the caller asks of it
            self.cleared(|this| this.eval(body, c.with_env(frame)))
        })?;
        results
            .bind_with(|v, facts, c| self.kit.bag_result(at, check, v, facts, c))
            .map(|f| f.rescope(&env))
    }

    /// TLC's comparisons of operands' members a record product decides: `\cap` tests one
    /// operand's members in the other, `\` and `\subseteq` their left operand's in their
    /// right, an eager `\cup` the right operand's in its left, and `@@` compares both
    /// functions' keys
    fn tested_operands(&self, at: &Expr, p: &Prim, vals: &[Val], facts: &[SetFacts]) -> R<()> {
        // each comparison, with the operand whose membership it tests
        let tested: &[Option<usize>] = match p {
            Prim::Sets(SetOp::Intersect) => &[Some(0), Some(1)],
            Prim::Sets(SetOp::Minus) | Prim::Subseteq => &[Some(1)],
            Prim::Sets(SetOp::Union) | Prim::AtAt => &[None],
            Prim::Arith(_)
            | Prim::Neg
            | Prim::Cmp(_)
            | Prim::Range
            | Prim::Infinite(_)
            | Prim::Booleans
            | Prim::Unary(_)
            | Prim::SeqOf
            | Prim::Len
            | Prim::Head
            | Prim::Tail
            | Prim::Append
            | Prim::Concat
            | Prim::SubSeq
            | Prim::IsFinite
            | Prim::Cardinality
            | Prim::Print
            | Prim::PrintT
            | Prim::Assert
            | Prim::TlcSet
            | Prim::ColonGt
            | Prim::ToString
            | Prim::TlcEval => &[],
        };
        for t in tested {
            Self::members_compared(at, facts, t.and_then(|i| facts.get(i).copied()))?;
        }
        // each test of one operand's members in another, which may delegate to other sets
        let walks: &[(usize, usize)] = match p {
            Prim::Sets(SetOp::Intersect) => &[(0, 1), (1, 0)],
            Prim::Sets(SetOp::Minus) | Prim::Subseteq => &[(0, 1)],
            Prim::Sets(SetOp::Union)
            | Prim::AtAt
            | Prim::Arith(_)
            | Prim::Neg
            | Prim::Cmp(_)
            | Prim::Range
            | Prim::Infinite(_)
            | Prim::Booleans
            | Prim::Unary(_)
            | Prim::SeqOf
            | Prim::Len
            | Prim::Head
            | Prim::Tail
            | Prim::Append
            | Prim::Concat
            | Prim::SubSeq
            | Prim::IsFinite
            | Prim::Cardinality
            | Prim::Print
            | Prim::PrintT
            | Prim::Assert
            | Prim::TlcSet
            | Prim::ColonGt
            | Prim::ToString
            | Prim::TlcEval => &[],
        };
        for &(m, t) in walks {
            if let (Some(members), Some(target)) = (facts.get(m), facts.get(t)) {
                if let (Some(xs), Some(s)) = (vals.get(m), vals.get(t)) {
                    self.kit.lazily_walked(at, xs, s, target)?;
                }
                Self::unordered_tested(at, members.tests_unordered_in(target))?;
            }
        }
        Ok(())
    }

    /// How TLC holds the set or sequence a built-in operator builds, or the element it takes,
    /// from operands held as `facts` say
    fn built(
        &self,
        p: &Prim,
        vals: &[Val],
        facts: &[SetFacts],
        out: Flow<'p, Val>,
    ) -> Flow<'p, Val> {
        // what a test of a lazy set built from operand `i` compares with there
        let tested = |i: usize| self.kit.tested_sort(vals.get(i)?, facts.get(i)?);
        let either = || self.kit.tested_either(tested(0), tested(1));
        // an operand as a part of the value built from it, none where it holds no set
        let part = |i: usize| -> Vec<SetFacts> {
            match (vals.get(i), facts.get(i)) {
                (Some(v), Some(f)) => f.element(v).into_iter().collect(),
                (Some(_) | None, _) => Vec::new(),
            }
        };
        match (p, facts) {
            (Prim::Range, _) => out.with_facts(SetFacts::interval),
            (Prim::Sets(SetOp::Union), [a, b]) => {
                let tested = either();
                out.with_facts(|v| SetFacts::union(self.sorts(), a, b, tested, v))
            }
            (Prim::Sets(SetOp::Intersect), [a, b]) => {
                let tested = either();
                out.with_facts(|v| SetFacts::intersect(self.sorts(), a, b, tested, v))
            }
            (Prim::Sets(SetOp::Minus), [a, b]) => {
                let tested = either();
                out.with_facts(|v| SetFacts::difference(self.sorts(), a, b, tested, v))
            }
            (Prim::Unary(SetUnary::Subset), [a]) => {
                let tested = self.kit.tested_subsets(tested(0));
                out.with_facts(|v| SetFacts::subset(a, tested, v))
            }
            (Prim::Unary(SetUnary::Union), [a]) => {
                out.with_facts(|v| SetFacts::flatten(self.sorts(), a, v))
            }
            (Prim::Unary(SetUnary::Domain), [f]) => out.with_facts(|v| f.domain(v)),
            (Prim::Head, [s]) => {
                let taken = s.taken();
                out.with_facts(|_| taken)
            }
            // TLCEval and Print hand back their operand as it is
            (Prim::TlcEval, [a]) => out.with_facts(|_| converted(a)),
            (Prim::Print, [_, a]) => out.with_facts(|_| *a),
            (Prim::SeqOf, [a]) => out.with_facts(|_| SetFacts::infinite(Some(a))),
            (Prim::Tail | Prim::SubSeq, [s, ..]) => {
                let facts = SetFacts::rebuilt(self.sorts(), std::slice::from_ref(s), &[]);
                out.with_facts(|_| facts)
            }
            (Prim::Append, [s, _]) => {
                let facts = SetFacts::rebuilt(self.sorts(), std::slice::from_ref(s), &part(1));
                out.with_facts(|_| facts)
            }
            (Prim::Concat | Prim::AtAt, [a, b]) => {
                let facts = SetFacts::rebuilt(self.sorts(), &[*a, *b], &[]);
                out.with_facts(|_| facts)
            }
            (Prim::ColonGt, [_, _]) => {
                let facts = SetFacts::single(self.sorts(), part(0).first(), &part(1));
                out.with_facts(|_| facts)
            }
            (
                Prim::Tail
                | Prim::Append
                | Prim::Concat
                | Prim::SubSeq
                | Prim::ColonGt
                | Prim::AtAt,
                _,
            ) => out.with_facts(|_| SetFacts::UNKNOWN),
            (
                Prim::Arith(_)
                | Prim::Neg
                | Prim::Cmp(_)
                | Prim::Infinite(_)
                | Prim::Booleans
                | Prim::Sets(_)
                | Prim::Subseteq
                | Prim::Unary(_)
                | Prim::SeqOf
                | Prim::Len
                | Prim::Head
                | Prim::IsFinite
                | Prim::Cardinality
                | Prim::Print
                | Prim::PrintT
                | Prim::Assert
                | Prim::TlcSet
                | Prim::ToString
                | Prim::TlcEval,
                _,
            ) => out,
        }
    }

    fn prim(
        &self,
        at: &'p Expr,
        p: &Prim,
        vs: &[Val],
        facts: &[SetFacts],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let k = &self.kit;
        let arity = |n: usize| -> R<()> {
            match vs.len() == n {
                true => Ok(()),
                false => gap(
                    at,
                    "a built-in operator applied to another number of operands",
                ),
            }
        };
        match p {
            Prim::Arith(op) => {
                arity(2)?;
                k.arith(at, *op, &vs[0], &vs[1], cx)
            }
            Prim::Neg => {
                arity(1)?;
                k.neg(at, &vs[0], cx)
            }
            Prim::Cmp(op) => {
                arity(2)?;
                Ok(k.compare(at, *op, &vs[0], &vs[1], cx))
            }
            Prim::Range => {
                arity(2)?;
                k.range(at, &vs[0], &vs[1], cx)
            }
            Prim::Infinite(l) => {
                arity(0)?;
                Ok(k.lazy(l.clone(), cx))
            }
            Prim::Booleans => {
                arity(0)?;
                k.booleans(at, cx)
            }
            Prim::Sets(op) => {
                arity(2)?;
                k.set_op(at, *op, &vs[0], &vs[1], cx)
            }
            Prim::Subseteq => {
                arity(2)?;
                // TLC walks the left set in the order it lists it
                let listing = facts.first().map_or(Listing::Unordered, |f| f.listing);
                k.subseteq(at, &vs[0], listing, &vs[1], cx)
            }
            Prim::Unary(op) => {
                arity(1)?;
                k.set_unary(at, *op, &vs[0], cx)
            }
            Prim::SeqOf => {
                arity(1)?;
                k.seq_set(at, &vs[0], cx)
            }
            Prim::Len => {
                arity(1)?;
                k.as_seq(at, &vs[0], cx)?.bind(|s, c| Ok(k.len(&s, c)))
            }
            Prim::Head => {
                arity(1)?;
                k.as_seq(at, &vs[0], cx)?.bind(|s, c| k.head(at, &s, c))
            }
            Prim::Tail => {
                arity(1)?;
                k.as_seq(at, &vs[0], cx)?.bind(|s, c| k.tail(at, &s, c))
            }
            Prim::Append => {
                arity(2)?;
                k.as_seq(at, &vs[0], cx)?
                    .bind(|s, c| k.append(at, &s, &vs[1], c))
            }
            Prim::Concat => {
                arity(2)?;
                k.as_seq(at, &vs[0], cx)?.bind(|s, c| {
                    k.as_seq(at, &vs[1], c)?
                        .bind(|t, c| k.concat(at, &s, &t, c))
                })
            }
            Prim::SubSeq => {
                arity(3)?;
                k.as_seq(at, &vs[0], cx)?
                    .bind(|s, c| k.subseq(at, &s, &vs[1], &vs[2], c))
            }
            Prim::IsFinite => {
                arity(1)?;
                k.is_finite(at, &vs[0], cx)
            }
            Prim::Cardinality => {
                arity(1)?;
                k.cardinality(at, &vs[0], cx)
            }
            Prim::Print => {
                arity(2)?;
                let (out, val) = (k.renderable(at, &vs[0])?, k.renderable(at, &vs[1])?);
                Ok(k.print(out, val, cx))
            }
            Prim::PrintT => {
                arity(1)?;
                Ok(k.print_t(k.renderable(at, &vs[0])?, cx))
            }
            Prim::Assert => {
                arity(2)?;
                k.assert(at, &vs[0], &vs[1], cx)
            }
            Prim::TlcSet => {
                arity(2)?;
                k.tlc_set(at, &vs[0], cx)
            }
            Prim::ColonGt => {
                arity(2)?;
                k.colon_gt(at, &vs[0], &vs[1], cx)
            }
            Prim::AtAt => {
                arity(2)?;
                k.at_at(at, &vs[0], &vs[1], self.input.config.max_set_size, cx)
            }
            Prim::ToString => {
                arity(1)?;
                k.to_string(at, k.renderable(at, &vs[0])?, cx)
            }
            Prim::TlcEval => {
                arity(1)?;
                Ok(k.bound(&vs[0], SetFacts::UNKNOWN, cx))
            }
        }
    }

    /// Evaluate the eager arguments first, then thread each returning path through the
    /// next application. Faults retain their prefix and never reach the next key
    fn fold(
        &mut self,
        at: &'p Expr,
        method: FoldMethod,
        args: &'p [Expr],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let [op, rest @ ..] = args else {
            return gap(at, "a fold without an operator");
        };
        let Some((_, source, _)) = method.operands(rest) else {
            return gap(at, "invalid fold arity");
        };
        let (source, _) = self.alias(at, source, cx.env.clone())?;
        let op = self.operator(op, &cx)?;
        let operand = self.kit.operand::<2>(at, op)?;
        let operator = match operand {
            Operand::Applicable(_) => JavaOperator::Callable,
            Operand::Literal => JavaOperator::Literal,
        };
        let proof = self.applications.folds.entry(at.id()).or_insert(FoldProof {
            method,
            operator,
            walk: FoldWalk::NotEntered,
        });
        if proof.operator != operator {
            return gap(at, "one fold receiving both literal and callable operators");
        }
        self.each_with(rest, cx)?.bind(|values, c| {
            let (base, input, keys) = method.operands(&values).expect("checked fold signature");
            self.kit.apply_operand(at, &operand, c).bind(|op, c| {
                let members = self.kit.fold_keys(at, method, input, keys, c)?;
                members.bind(|members, c| {
                    let keys = members.members();
                    let call = FoldCall {
                        at,
                        method,
                        op: op.clone(),
                    };
                    if method == FoldMethod::Bag && keys.len() > 1 {
                        self.bag_order(&call, source, &base.0, &input.0, keys)?;
                    }
                    self.fold_members(&call, base, input, keys, c)
                })
            })
        })
    }

    /// Only the source establishes interval order: a graph built with @@ can have the
    /// same canonical sequence value but visit its keys in the opposite order
    fn bag_order(
        &self,
        call: &FoldCall<'p>,
        source: &Expr,
        base: &Val,
        bag: &Val,
        keys: &[CanonValue],
    ) -> R<()> {
        let interval = matches!(source.kind, ExprKind::Tuple(_))
            || matches!(&source.kind, ExprKind::FuncCons(binds, _)
                if matches!(binds.as_slice(), [bind] if !bind.tuple && bind.n == 1
                    && matches!(bind.set.kind, ExprKind::Builtin(BuiltinId::Range, _))));
        let (body, _) = self.body_of(call.at, call.op.clone(), Vec::new())?;
        if interval || self.kit.independent_bag(body, base, bag, keys) {
            Ok(())
        } else {
            identity(
                call.at,
                "FoldBag with unproven construction order, counts or intermediate arithmetic",
            )
        }
    }

    fn fold_members(
        &mut self,
        call: &FoldCall<'p>,
        base: &Facted,
        input: &Facted,
        keys: &[CanonValue],
        cx: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let at = call.at;
        let method = call.method;
        let mut acc = self.kit.bound(&base.0, base.1, cx);
        let walk = &mut self
            .applications
            .folds
            .get_mut(&at.id())
            .expect("fold proof")
            .walk;
        if keys.is_empty() {
            if matches!(walk, FoldWalk::NotEntered) {
                *walk = FoldWalk::Empty;
            }
            return Ok(acc);
        }
        let mut cover = Cover::of_val(&base.0).map_err(|lost| Halt::Gap {
            expr: at.id(),
            why: lost.0,
        })?;
        for i in 0..keys.len() {
            let j = if method.reverse() {
                keys.len() - 1 - i
            } else {
                i
            };
            let key = Val::Canon(keys[j].clone());
            acc = acc.bind_with(|a, fa, c| {
                let next = self.kit.fold_item(at, method, input, key.clone(), c)?;
                next.bind(|(item, copies), c| {
                    let mut flow = self.kit.bound(&a, fa, c);
                    for _ in 0..copies {
                        flow = flow.bind_with(|a, fa, c| {
                            let args = method.arguments(Binding::Val(a, fa), item.clone());
                            self.cleared(|this| this.apply_value(at, call.op.clone(), args, c))
                        })?;
                        Self::bounded(at, &flow)?;
                        flow.join_accumulator(at, &mut cover)?;
                    }
                    Ok(flow)
                })
            })?;
            Self::bounded(at, &acc)?;
        }
        let walk = &mut self
            .applications
            .folds
            .get_mut(&at.id())
            .expect("fold proof")
            .walk;
        if let FoldWalk::Iterates(old) = walk {
            cover = old.join(&cover).map_err(|lost| Halt::Gap {
                expr: at.id(),
                why: lost.0,
            })?;
        }
        *walk = FoldWalk::Iterates(cover);
        Ok(acc)
    }
    /// `SelectSeq(s, Test)`, as TLC's Java method runs it: `Test` on each element in order,
    /// TLC's error where it gives no Boolean
    fn select_seq(&mut self, at: &'p Expr, args: &'p [Expr], cx: Cx<'p>) -> R<Flow<'p, Val>> {
        let [s, test] = args else {
            return gap(at, "SelectSeq of another number of operands");
        };
        let source = test;
        let op = self.operator(test, &cx)?;
        let test = self.kit.operand::<1>(at, op)?;
        let kind = match test {
            Operand::Applicable(_) => JavaOperator::Callable,
            Operand::Literal => JavaOperator::Literal,
        };
        self.prove_application(at, Entry::Value, Application::SelectSeq(s, kind, source))?;
        let fs = self.eval(s, cx)?;
        fs.bind_with(|sv, facts, c| {
            let rebuilt = SetFacts::rebuilt(self.sorts(), &[facts.settle(&sv)], &[]);
            let seq = self.kit.as_seq(at, &sv, c)?;
            let kept = seq.bind(|seq, c| match seq {
                // TLC returns the empty sequence before it looks at the test
                AsSequence::Exact(xs) if xs.is_empty() => self.kit.tuple(at, Vec::new(), c),
                AsSequence::Exact(xs) => {
                    let n = u32::try_from(xs.len()).unwrap_or(u32::MAX);
                    let bound = self.applications.sequence_walks.entry(at.id()).or_default();
                    *bound = (*bound).max(n);
                    let applied = self.kit.apply_operand(at, &test, c);
                    applied.bind(|test, c| self.select_each(at, &xs, facts.taken(), test, c))
                }
                AsSequence::Positions(xs) => {
                    let one = Iv::closed(1, 1);
                    let runs = xs.into_iter().map(|x| (x, one)).collect();
                    self.select_covered(at, runs, facts.taken(), &test, c)
                }
                AsSequence::Abstract { elem: None, .. } => self.kit.tuple(at, Vec::new(), c),
                AsSequence::Abstract {
                    len,
                    elem: Some(elem),
                } => {
                    let runs = vec![((*elem).clone(), len)];
                    self.select_covered(at, runs, facts.taken(), &test, c)
                }
            })?;
            Ok(kept.with_facts(|_| rebuilt))
        })
    }

    /// The elements of `xs`, each held as `facts` say, the test keeps, in order, each test
    /// a Boolean
    fn select_each(
        &mut self,
        at: &'p Expr,
        xs: &[CanonValue],
        facts: SetFacts,
        test: Closure<'p>,
        c: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let max_set_size = self.input.config.max_set_size;
        let mut kept = self.kit.pass(c).map(|()| Vec::new());
        for x in xs {
            kept = kept.bind(|ks: Vec<Val>, c| {
                let arg = vec![Binding::Val(Val::Canon(x.clone()), facts)];
                let r = self.cleared(|this| this.apply_value(at, test.clone(), arg, c))?;
                let t = r.bind(|v, c| Ok(self.kit.as_bool(at, &v, c)))?;
                t.bind(|t, c| {
                    let mut ks = ks.clone();
                    if t.holds() {
                        ks.push(Val::Canon(x.clone()));
                        // TLC keeps the selected elements in a vector it grows, and raises its
                        // size error at the element that passes the limit, before later tests
                        proven(at, Operation::Grow(ks.len() as u64), None, max_set_size)?;
                    }
                    Ok(self.kit.pass(c).map(move |()| ks.clone()))
                })
            })?;
        }
        kept.bind(|ks, c| self.kit.tuple(at, ks, c))
    }

    /// `SelectSeq` of a sequence made of `runs`, each cover holding every element of as many
    /// positions as its interval says: a cover whose test may go either way keeps from none
    /// to all of them
    fn select_covered(
        &mut self,
        at: &'p Expr,
        runs: Vec<(Cover, Iv)>,
        facts: SetFacts,
        test: &Operand<'p, 1>,
        c: Cx<'p>,
    ) -> R<Flow<'p, Val>> {
        let longest = runs
            .iter()
            .fold(0i64, |n, (_, times)| n.saturating_add(times.max()));
        let walked = u32::try_from(longest).ok();
        let Some(walked) = walked.filter(|n| *n as usize <= MEMBER_LIMIT) else {
            return gap(at, "SelectSeq of a sequence of no known greatest length");
        };
        let bound = self.applications.sequence_walks.entry(at.id()).or_default();
        *bound = (*bound).max(walked);
        // TLC raises its size error at the element that passes the limit
        let max_set_size = self.input.config.max_set_size;
        proven(at, Operation::Grow(walked.into()), None, max_set_size)?;
        let mut tested = Vec::with_capacity(runs.len());
        for (cover, times) in runs {
            let answers = self.kit.held(&cover, c.clone()).bind(|x, c| {
                self.kit.apply_operand(at, test, c).bind(|test, c| {
                    let arg = vec![Binding::Val(x.clone(), facts)];
                    let r = self.cleared(|this| this.apply_value(at, test, arg, c))?;
                    let t = r.bind(|v, c| Ok(self.kit.as_bool(at, &v, c)))?;
                    Ok(t.map(|t| (x.clone(), t)))
                })
            })?;
            tested.push((times, answers));
        }
        self.kit.selected(at, tested, c)
    }

    // ---- action mode ----

    fn action(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        match &e.kind {
            ExprKind::Label(x) => self.act(x, cx),
            ExprKind::Local(s) => self.local_action(e, *s, cx),
            ExprKind::Call(..) | ExprKind::CallLocal(..) => gap(e, "operator without a call proof"),
            ExprKind::And(xs) => {
                let mut f = self.kit.pass(cx);
                for x in xs {
                    f = f.bind(|(), c| self.act(x, c))?;
                }
                Ok(f)
            }
            ExprKind::Or(xs) => {
                let Some((first, rest)) = xs.split_first() else {
                    return self.test(e, cx);
                };
                let mut f = self.act(first, cx.clone())?;
                for x in rest {
                    f = f.union(self.act(x, cx.clone())?);
                }
                Ok(f)
            }
            ExprKind::Implies(a, b) => {
                let fa = self.truth(a, cx)?;
                fa.bind(|t, c| match t.holds() {
                    true => self.act(b, c),
                    false => Ok(self.kit.pass(c)),
                })
            }
            ExprKind::If(c, a, b) => {
                let f = self.truth(c, cx)?;
                f.bind(|t, c| match t.holds() {
                    true => self.act(a, c),
                    false => self.act(b, c),
                })
            }
            ExprKind::Case(arms, other) => self.case_action(e, arms, other.as_deref(), cx),
            ExprKind::Let(g, body) => {
                let caller = cx.env.clone();
                // TLC walks a LET an action holds without keeping its definitions' values
                let env = let_frame(g, &caller, Uses::Own, &self.settled);
                Ok(self.act(body, cx.with_env(env))?.rescope(&caller))
            }
            ExprKind::Quant(false, binds, body) => self.exists_action(e, binds, body, cx),
            ExprKind::Quant(true, binds, body) => self.forall_action(e, binds, body, cx),
            ExprKind::Eq(a, b) => match self.target_var(e, a, &cx)? {
                Some(v) => {
                    let f = self.eval(b, cx)?;
                    f.bind_with(|x, facts, c| self.kit.assign(e, v, x, facts, c))
                }
                None => self.test(e, cx),
            },
            ExprKind::In(a, b) => match self.target_var(e, a, &cx)? {
                // the member is held as the set holds it until the step ends
                Some(v) => {
                    let f = self.eval(b, cx)?;
                    f.bind_with(|s, facts, c| {
                        let member = facts.settle(&s).taken();
                        self.kit.assign_in(e, v, &s, member, c)
                    })
                }
                None => self.test(e, cx),
            },
            // TLC assigns an unassigned `x \subseteq S` each member of `SUBSET S`, as it does
            // `x \in SUBSET S`, and tests an assigned one
            ExprKind::Builtin(BuiltinId::Subseteq, xs) => match xs.as_slice() {
                [lhs, set] => match self.target_var(e, lhs, &cx)? {
                    Some(v) => {
                        let f = self.eval(set, cx)?;
                        f.bind_with(|s, facts, c| {
                            let base = facts.settle(&s);
                            let tested = self.kit.tested_subsets(self.kit.tested_sort(&s, &base));
                            let all = self
                                .kit
                                .set_unary(e, SetUnary::Subset, &s, c)?
                                .with_facts(|v| SetFacts::subset(&base, tested, v));
                            self.record_facts(e, &all);
                            all.bind_with(|all, facts, c| {
                                let member = facts.settle(&all).taken();
                                self.kit.assign_in(e, v, &all, member, c)
                            })
                        })
                    }
                    None => self.test(e, cx),
                },
                _ => self.test(e, cx),
            },
            ExprKind::Unchanged(x) => self.unchanged(e, x, cx),
            ExprKind::SquareAct(a, v) => {
                let step = self.act(a, cx.clone())?;
                Ok(step.union(self.unchanged(e, v, cx)?))
            }
            ExprKind::AngleAct(a, v) => {
                let step = self.act(a, cx)?;
                step.bind(|(), c| self.changed(v, c))
            }
            ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..)
            | ExprKind::Fresh(_) => gap(e, "an action form the analysis does not follow"),
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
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
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_) => gap(e, "a predicate without a value entry"),
        }
    }

    /// An action part that assigns nothing: the path continues where it is `TRUE`
    fn test(&mut self, e: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        let f = self.truth(e, cx)?;
        f.bind(|t, c| Ok(self.kit.guard(t, c)))
    }

    fn local_action(&mut self, at: &'p Expr, s: LocalSlot, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        let Some((b, frame)) = cx.env.lookup(s) else {
            return gap(at, "a local outside its frame");
        };
        match b {
            Binding::Deferred { e, env } => {
                let caller = cx.env.clone();
                Ok(self.act(e, cx.with_env(env))?.rescope(&caller))
            }
            Binding::Def { group, idx, .. } => {
                if !group.defs[idx].params.is_empty() {
                    return gap(at, "a LET operator used as an action");
                }
                self.apply_action(at, Closure::Def { group, idx, frame }, Vec::new(), cx)
            }
            Binding::Op(c) => {
                let c = self.applied(at, c, 0)?;
                self.apply_action(at, c, Vec::new(), cx)
            }
            Binding::Val(..) => self.test(at, cx),
        }
    }

    fn call_local_action(
        &mut self,
        at: &'p Expr,
        s: LocalSlot,
        args: &'p [Expr],
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let Some((b, frame)) = cx.env.lookup(s) else {
            return gap(at, "a local operator outside its frame");
        };
        match b {
            Binding::Op(c) => {
                let c = self.applied(at, c, args.len())?;
                self.applied_to(at, c, args, cx, Self::apply_action)
            }
            Binding::Def { group, idx, .. } => {
                let c = Closure::Def { group, idx, frame };
                self.applied_to(at, c, args, cx, Self::apply_action)
            }
            Binding::Val(..) | Binding::Deferred { .. } => match args.is_empty() {
                true => self.local_action(at, s, cx),
                false => gap(at, "a value applied as an operator"),
            },
        }
    }

    fn case_action(
        &mut self,
        at: &'p Expr,
        arms: &'p [(Expr, Expr)],
        other: Option<&'p Expr>,
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let Some(((guard, body), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.act(o, cx),
                None => Ok(self.kit.case_exhausted(at, &cx)),
            };
        };
        let f = self.truth(guard, cx)?;
        f.bind(|t, c| match t.holds() {
            true => self.act(body, c),
            false => self.case_action(at, rest, other, c),
        })
    }

    /// `\E` in an action: every member's paths
    fn exists_action(
        &mut self,
        at: &'p Expr,
        binds: &'p [Bind],
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let doms = self.bind_possible(at, binds, Demand::Eager, cx)?;
        doms.bind(|ms, c| {
            let mut paths: Option<Flow<'p, ()>> = None;
            for combo in &ms.rows {
                let envs = self.frames(at, binds, combo, c.clone())?;
                let caller = c.env.clone();
                let f =
                    envs.bind(|env, c| Ok(self.act(body, c.with_env(env))?.rescope(&caller)))?;
                paths = Some(match paths {
                    Some(p) => p.union(f),
                    None => f,
                });
            }
            match paths {
                Some(p) => Ok(p),
                None => Ok(self.kit.no_choice(c)),
            }
        })
    }

    /// `\A` in an action, as TLC's walk takes the members: the first of the normalized set,
    /// then the rest from the last
    fn forall_action(
        &mut self,
        at: &'p Expr,
        binds: &'p [Bind],
        body: &'p Expr,
        cx: Cx<'p>,
    ) -> R<Flow<'p, ()>> {
        let doms = self.bind_members(at, binds, Demand::Eager, cx)?;
        doms.bind(|ms, c| {
            let all = combos(at, ms.iter().map(|m| m.members()).collect())?;
            let mut order: Vec<&Vec<CanonValue>> = Vec::with_capacity(all.len());
            if let Some((first, rest)) = all.split_first() {
                order.push(first);
                order.extend(rest.iter().rev());
            }
            let caller = c.env.clone();
            let mut f = self.kit.pass(c);
            for combo in order {
                f = f.bind(|(), c| {
                    let envs = self.frames(at, binds, combo, c)?;
                    envs.bind(|env, c| Ok(self.act(body, c.with_env(env))?.rescope(&caller)))
                })?;
            }
            Ok(f)
        })
    }

    /// `UNCHANGED x`, as TLC's walk takes it: a variable the step has not assigned is
    /// assigned its value, a tuple part by part, a definition through its body, and any other
    /// expression compared with its value in the next state
    fn unchanged(&mut self, at: &'p Expr, x: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        self.tick(x)?;
        let (cx, before) = cx.split();
        let f = self.unchanged_node(at, x, cx)?;
        Self::bounded(x, &f)?;
        self.record(x, f.summary());
        Ok(f.after(before))
    }

    /// One part of an `UNCHANGED`, as TLC takes it once it follows the part's aliases: a
    /// variable the step has not assigned is assigned its value, a tuple is taken part by
    /// part, and anything else, an operator applied to arguments included, is compared with
    /// its value in the next state
    fn unchanged_node(&mut self, at: &'p Expr, x: &'p Expr, cx: Cx<'p>) -> R<Flow<'p, ()>> {
        let caller = cx.env.clone();
        let (e, env) = self.alias(at, x, caller.clone())?;
        let cx = cx.with_env(env);
        let f = match &e.kind {
            ExprKind::Var(v) if cx.target() == Target::Next && cx.unassigned_target(*v) => {
                let now = self.eval(e, cx)?;
                now.bind_with(|val, facts, c| self.kit.assign(at, *v, val, facts, c))?
            }
            ExprKind::Tuple(xs) => {
                self.enter(at)?;
                let mut f = self.kit.pass(cx);
                for y in xs {
                    f = f.bind(|(), c| self.unchanged(at, y, c))?;
                }
                self.leave();
                f
            }
            ExprKind::Fresh(_) => {
                return gap(at, "UNCHANGED of a variable ENABLED primes apart");
            }
            ExprKind::Var(_)
            | ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Label(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => {
                let same = self.same_value(at, e, cx)?;
                same.bind(|v, c| {
                    self.kit
                        .as_bool(at, &v, c)
                        .bind(|t, c| Ok(self.kit.guard(t, c)))
                })?
            }
        };
        Ok(f.rescope(&caller))
    }

    // ---- names ----

    /// `e` as TLC reads it to find the variable an assignment or an `UNCHANGED` names: a
    /// label, a LET, a zero-argument definition it does not hold as a value, an operator
    /// argument and a zero-argument LET definition each stand for their text in its own
    /// frame
    fn alias(&self, at: &Expr, e: &'p Expr, env: Env<'p>) -> R<(&'p Expr, Env<'p>)> {
        let (mut e, mut env) = (e, env);
        for _ in 0..CALL_DEPTH {
            let next = match &e.kind {
                ExprKind::Label(x) => Some((&**x, env.clone())),
                ExprKind::Let(g, body) => {
                    Some((&**body, let_frame(g, &env, Uses::Shared, &self.settled)))
                }
                ExprKind::Call(id, args) if args.is_empty() => self.aliased_op(*id),
                ExprKind::Local(s) => self.aliased_slot(*s, &env),
                ExprKind::CallLocal(s, args) if args.is_empty() => self.aliased_slot(*s, &env),
                ExprKind::Call(..)
                | ExprKind::CallLocal(..)
                | ExprKind::Lit(_)
                | ExprKind::Const(_)
                | ExprKind::EvalError(_)
                | ExprKind::Unsupported(_)
                | ExprKind::Var(_)
                | ExprKind::Primed(_)
                | ExprKind::Prime(_)
                | ExprKind::Fresh(_)
                | ExprKind::Lambda(_)
                | ExprKind::OpRef(_)
                | ExprKind::Builtin(..)
                | ExprKind::And(_)
                | ExprKind::Or(_)
                | ExprKind::Not(_)
                | ExprKind::Implies(..)
                | ExprKind::Equiv(..)
                | ExprKind::Eq(..)
                | ExprKind::Neq(..)
                | ExprKind::In(..)
                | ExprKind::NotIn(..)
                | ExprKind::If(..)
                | ExprKind::Case(..)
                | ExprKind::Quant(..)
                | ExprKind::Choose(..)
                | ExprKind::SetEnum(_)
                | ExprKind::SetFilter(..)
                | ExprKind::SetMap(..)
                | ExprKind::FuncCons(..)
                | ExprKind::FuncSet(..)
                | ExprKind::Record(_)
                | ExprKind::RecordSet(_)
                | ExprKind::Except(..)
                | ExprKind::App(..)
                | ExprKind::Field(..)
                | ExprKind::Tuple(_)
                | ExprKind::Product(_)
                | ExprKind::Unchanged(_)
                | ExprKind::SquareAct(..)
                | ExprKind::AngleAct(..)
                | ExprKind::Compose(..)
                | ExprKind::Enabled(_)
                | ExprKind::Temporal(..) => None,
            };
            match next {
                Some((x, en)) => (e, env) = (x, en),
                None => return Ok((e, env)),
            }
        }
        gap(at, format!("names aliased more than {CALL_DEPTH} deep"))
    }

    /// The text a zero-argument global definition stands for, unless TLC holds it as a value
    fn aliased_op(&self, id: OpId) -> Option<(&'p Expr, Env<'p>)> {
        let op = &self.program.ops[id];
        let text = op.params.is_empty()
            && !kept(self.input, id)
            && !op.rec_fn
            && op.rec_dom_owner.is_none();
        text.then(|| (&op.body, Env::default()))
    }

    /// The text a local slot stands for: an operator argument, or a zero-argument definition
    fn aliased_slot(&self, s: LocalSlot, env: &Env<'p>) -> Option<(&'p Expr, Env<'p>)> {
        let (b, frame) = env.lookup(s)?;
        match b {
            Binding::Deferred { e, env } => Some((e, env)),
            Binding::Def { group, idx, .. } => {
                let d = &group.defs[idx];
                d.params.is_empty().then_some((&d.body, frame))
            }
            Binding::Op(Closure::Global(id)) => self.aliased_op(id),
            Binding::Op(Closure::Def { group, idx, frame }) => {
                let d = &group.defs[idx];
                d.params.is_empty().then_some((&d.body, frame))
            }
            Binding::Op(Closure::Lambda(..)) | Binding::Val(..) => None,
        }
    }

    /// The variable `e` names once its aliases are followed, and whether primed
    fn var_of(
        &self,
        at: &Expr,
        e: &'p Expr,
        env: Env<'p>,
        primed: bool,
    ) -> R<Option<(VarId, bool)>> {
        let (e, env) = self.alias(at, e, env)?;
        match &e.kind {
            ExprKind::Var(v) => Ok(Some((*v, primed))),
            ExprKind::Primed(v) => match primed {
                true => gap(at, "a primed expression inside a prime"),
                false => Ok(Some((*v, true))),
            },
            ExprKind::Prime(x) => match primed {
                true => gap(at, "a primed expression inside a prime"),
                false => self.var_of(at, x, env, true),
            },
            ExprKind::Fresh(_) => gap(at, "a variable ENABLED primes apart"),
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Label(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => Ok(None),
        }
    }

    /// The variable `a` assigns on the path `cx`: one it names primed in `Next`, unprimed in
    /// `Init`, which the path has not assigned yet; any other `a` makes its part a test
    fn target_var(&self, at: &Expr, a: &'p Expr, cx: &Cx<'p>) -> R<Option<VarId>> {
        Ok(match self.var_of(at, a, cx.env.clone(), false)? {
            Some((v, primed)) => {
                let wanted = match primed {
                    true => Target::Next,
                    false => Target::Init,
                };
                (cx.target() == wanted && cx.unassigned_target(v)).then_some(v)
            }
            None => None,
        })
    }
}

/// The one domain TLC keeps for the recursive function `owner`: the set startup kept, or,
/// where startup never applied the function, the set its constant bound evaluates to with no
/// error, pruned path or effect, as TLC's constant processing would keep it
pub(crate) fn kept_domain<'p>(input: &'p CompilerInput<'p>, owner: OpId) -> Option<CanonValue> {
    match input.startup.rec_doms.get(owner.index()) {
        Some(Some(sets)) => {
            return match sets.as_slice() {
                [Ok(s)] => Some(s.clone()),
                _ => None,
            };
        }
        Some(None) => {}
        None => return None,
    }
    let op = &input.program.ops[owner];
    if !op.startup.keeps_domain() || !op.params.is_empty() {
        return None;
    }
    let set = match &op.body.kind {
        ExprKind::FuncCons(binds, _) => match binds.as_slice() {
            [b] if b.n == 1 && !b.tuple => &b.set,
            _ => return None,
        },
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Local(_)
        | ExprKind::Label(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Builtin(..)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(..)
        | ExprKind::Equiv(..)
        | ExprKind::Eq(..)
        | ExprKind::Neq(..)
        | ExprKind::In(..)
        | ExprKind::NotIn(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Let(..)
        | ExprKind::Quant(..)
        | ExprKind::Choose(..)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::App(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Product(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => return None,
    };
    let flow = Rules::new(input).eval(set, Cx::state(Vec::new())).ok()?;
    let ends = flow.len();
    let s = flow.summary();
    if s.may_fault || s.effects.any() || ends != 1 {
        return None;
    }
    let (v, _) = flow.returns().next()?;
    match v {
        Val::Canon(c) => match c.node() {
            Node::Set(_) => Some(c),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        },
        Val::Int(_)
        | Val::Seq { .. }
        | Val::Set { .. }
        | Val::Keyed(_)
        | Val::Atoms(_)
        | Val::Lazy(_) => None,
    }
}

/// The frame of a LET's definitions, whose values TLC keeps as `uses` says, with the bodies
/// of those whose calls are `settled`
fn let_frame<'p>(g: &'p LetGroup, env: &Env<'p>, uses: Uses, settled: &HashSet<ExprId>) -> Env<'p> {
    env.push(
        (g.defs.iter().enumerate())
            .map(|(idx, def)| Binding::Def {
                group: g,
                idx,
                uses,
                settled: settled.contains(&def.body.id()),
            })
            .collect(),
    )
}

/// A tuple bound is followed only over a set whose every member is proven a tuple by its
/// text: a product, or an enumeration of tuples
fn tuple_proven(b: &Bind) -> R<()> {
    let proven = match &b.set.kind {
        ExprKind::Product(_) => true,
        ExprKind::SetEnum(xs) => xs.iter().all(|x| match &x.kind {
            ExprKind::Tuple(_) => true,
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Label(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => false,
        }),
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Local(_)
        | ExprKind::Label(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Builtin(..)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(..)
        | ExprKind::Equiv(..)
        | ExprKind::Eq(..)
        | ExprKind::Neq(..)
        | ExprKind::In(..)
        | ExprKind::NotIn(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Let(..)
        | ExprKind::Quant(..)
        | ExprKind::Choose(..)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::App(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
    };
    match proven {
        true => Ok(()),
        false => gap(
            &b.set,
            "a tuple bound over a set whose members are not proven tuples by its text",
        ),
    }
}

/// A Boolean, integer, string or model value
fn is_atom(v: &Val) -> bool {
    match v {
        Val::Canon(c) => match c.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => true,
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => false,
        },
        Val::Int(_) | Val::Atoms(_) => true,
        Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => false,
    }
}

/// A function on at least one key, every key an atom
fn is_keyed_by_atoms(f: &Val) -> bool {
    match f {
        Val::Canon(c) => match c.node() {
            Node::Seq(xs) => !xs.is_empty(),
            Node::Rec(fs) => !fs.is_empty(),
            Node::Fun(kv) => {
                !kv.is_empty() && kv.iter().all(|(k, _)| is_atom(&Val::Canon(k.clone())))
            }
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => false,
        },
        Val::Seq { len, .. } => len.lo > 0,
        Val::Keyed(k) => match k.keys() {
            Keys::Positions(n) => *n > 0,
            Keys::Fields(_) => true,
            Keys::Points(keys) => keys.iter().all(|k| is_atom(&Val::Canon(k.clone()))),
        },
        Val::Int(_) | Val::Set { .. } | Val::Atoms(_) | Val::Lazy(_) => false,
    }
}

/// Whether what a path through `e` compared still bounds the variables read after `e`: a
/// comparison itself, or a connective, branch or definition whose every path evaluated the
/// comparisons it took. A quantifier keeps what every member's evaluation proved where all of
/// them ran ([`Kit::quantify`]), and an equality what it says of two integers
fn keeps_guards(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(op, _) => matches!(
            op,
            BuiltinId::Lt | BuiltinId::Le | BuiltinId::Gt | BuiltinId::Ge
        ),
        ExprKind::Label(_)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(..)
        | ExprKind::If(..)
        | ExprKind::Eq(..)
        | ExprKind::Neq(..)
        | ExprKind::Quant(..)
        | ExprKind::Let(..) => true,
        ExprKind::Var(_)
        | ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Local(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Equiv(..)
        | ExprKind::In(..)
        | ExprKind::NotIn(..)
        | ExprKind::Case(..)
        | ExprKind::Choose(..)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::App(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Product(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
    }
}

fn matches_lazy(v: &Val) -> bool {
    match v {
        Val::Lazy(_) => true,
        Val::Canon(_)
        | Val::Int(_)
        | Val::Seq { .. }
        | Val::Set { .. }
        | Val::Keyed(_)
        | Val::Atoms(_) => false,
    }
}

/// A set of integers by the bounds of its members
struct Spread {
    /// The least interval holding every member, none for the empty set
    members: Option<Iv>,
    may_be_empty: bool,
}

/// The sets of `binds` by their bounds, where one is an interval the analysis does not list
/// and each of the others is one too or an exact set of integers
fn spreads(binds: &[Bind], sets: &[Val]) -> Option<Vec<Spread>> {
    if binds.iter().any(|b| b.tuple) || !sets.iter().any(|s| matches!(s, Val::Set { .. })) {
        return None;
    }
    let spread = |set: &Val| match set {
        Val::Set { card, elem } => match elem.as_deref() {
            Some(Cover::Int(members)) => Some(Spread {
                members: Some(*members),
                may_be_empty: card.min() <= 0,
            }),
            None => Some(Spread {
                members: None,
                may_be_empty: true,
            }),
            Some(_) => None,
        },
        Val::Canon(c) => {
            let Node::Set(xs) = c.node() else {
                return None;
            };
            let ints = xs.iter().map(|x| match x.node() {
                Node::Int(i) => Some(i64::from(i)),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            });
            let members = Iv::enclosing(ints.collect::<Option<Vec<_>>>()?.into_iter());
            Some(Spread {
                may_be_empty: members.is_none(),
                members,
            })
        }
        Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) | Val::Lazy(_) => None,
    };
    sets.iter().map(spread).collect()
}

/// Every choice of one member from each of the sets a construct binds
struct PossibleRows {
    rows: Vec<Vec<CanonValue>>,
    /// Whether every state has every one of them
    certain: bool,
}

/// Every choice of one member from each list, in the order TLC's enumerator gives them, none
/// past [`MEMBER_LIMIT`]
fn combos(at: &Expr, factors: Vec<&[CanonValue]>) -> R<Vec<Vec<CanonValue>>> {
    match ops::product_rows(factors, MEMBER_LIMIT, "the contexts of a bound") {
        Ok(rows) => Ok(rows.collect()),
        Err(stop) => Err(Halt::Resource {
            expr: at.id(),
            stop,
        }),
    }
}

struct ResolvedConstructor<'p> {
    scope: ConstructorScope,
    target: &'p Expr,
    binds: &'p [Bind],
    body: &'p Expr,
}

/// Resolve a constructor in its defining frame. The private application helper
/// already had its domain checked at selection, so only its result remains
fn constructor<'p>(
    input: &'p CompilerInput<'p>,
    f: &'p Expr,
    entry: Entry,
    env: &Env<'p>,
) -> Option<ResolvedConstructor<'p>> {
    if let ExprKind::FuncCons(binds, body) = &f.kind {
        return Some(ResolvedConstructor {
            scope: ConstructorScope::Caller,
            target: f,
            binds,
            body,
        });
    }
    // one entry of a function startup computed gives, and fails with, what computing that
    // entry alone does, so a definition whose value it did not keep is entered the same way.
    // An action walks the entry only where that computation failed, so it is no such read, or
    // where TLC reads the definition as written
    if (entry == Entry::Value || input.program.as_written.holds(f.id()))
        && let ExprKind::Call(id, args) = &f.kind
        && args.is_empty()
        && !kept(input, *id)
    {
        let op = &input.program.ops[*id];
        let ExprKind::FuncCons(binds, body) = &op.body.kind else {
            return None;
        };
        if op.rec_dom_owner.is_some() {
            return None;
        }
        return Some(ResolvedConstructor {
            scope: ConstructorScope::Module,
            target: &op.body,
            binds,
            body,
        });
    }
    let ExprKind::Local(slot) = f.kind else {
        return None;
    };
    let (Binding::Def { group, idx, .. }, _) = env.lookup(slot)? else {
        return None;
    };
    let def = &group.defs[idx];
    if !def.params.is_empty() {
        return None;
    }
    let ExprKind::FuncCons(binds, body) = &def.body.kind else {
        return None;
    };
    let mut result = body.as_ref();
    if let ExprKind::CallLocal(helper, _) = &body.kind
        && helper.depth == 1
        && let Some(app) = group.defs.get(helper.idx as usize)
        && app.name.strip_suffix("!app") == Some(&def.name)
    {
        result = app.body.function_result()?;
    }
    Some(ResolvedConstructor {
        scope: ConstructorScope::Let(slot),
        target: &def.body,
        binds,
        body: result,
    })
}
