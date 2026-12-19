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
//!    recursive function domain or (when the search reads registers) register that startup
//!    could not admit as a canonical value
//! 3. [`DeclineReason::UnsupportedFeature`]: a SYMMETRY, whose permuted states the solve does
//!    not follow
//! 4. [`DeclineReason::UnboundedRecursion`]: a reachable call cycle with no proven
//!    termination measure, or a recursive LET definition
//! 5. The solve, which halts on the first construct it cannot follow exactly:
//!    [`DeclineReason::UnsupportedFeature`] for a form or value it has no rule for,
//!    [`DeclineReason::IdentitySensitive`] where TLC's answer depends on a value's Java class,
//!    heap order or lazy form, [`DeclineReason::UnsupportedEffect`] for an effect whose order
//!    no compiled search fixes (the clock, TLC's registers and statistics, named registers)
//! 6. [`DeclineReason::UnsupportedEffect`]: any effect on a GPU target or where the options
//!    grant none, and on those a SPECIFICATION's fairness, which TLC evaluates in its
//!    liveness pass the solve does not follow; elsewhere fairness counts as an effect the
//!    search may perform
//!
//! An expression's class is projected from its proof and never assumed. The solve records a
//! proof for an expression only where it evaluated it, joining what every evaluation did:
//! Class D where one performed an effect, B where one may stop with TLC's error, A where
//! none did either. An expression the solve never evaluated has no proof
//! ([`Proof::Unreached`]) and no class; an operator it never evaluated is Class B, since
//! nothing about it is proven

mod callgraph;
mod domain;
mod recursion;
mod rules;
mod solve;
mod transfer;

use std::collections::{BTreeMap, HashMap};
use std::fmt;

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LetGroup, OpId};
use warpspec_sema::startup::{
    ActiveCheck, CapturedBinding, CapturedScope, CompilerInput, DeferredBinding, StartupAction,
};
use warpspec_value::canon::CanonValue;

use self::callgraph::{CallGraph, kept};
pub(crate) use self::domain::{Cover, Iv};
use self::transfer::{Halt, Summary};
use crate::pipeline::types::{
    Analysis, CheckKind, CompileOptions, DeclineReason, EffectGrant, EffectSummary, ExprClass,
    ModelPurpose, RecursionKind,
};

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
    pub actions: Vec<Scoped<'a, StartupAction<'a>>>,
    pub invariants: Vec<Scoped<'a, ActiveCheck<'a>>>,
}

/// A frame whose deferred LET definitions are resolved, before value admission runs
enum PreparedFrame<'a> {
    Values {
        depth: usize,
        bindings: &'a [CapturedBinding],
    },
    Definitions(&'a LetGroup),
}

/// Startup actions and invariants with deferred bindings resolved, ready for call-graph
/// construction and step-2 admission
struct PreparedPlan<'a> {
    init: &'a Expr,
    actions: Vec<(&'a StartupAction<'a>, Vec<PreparedFrame<'a>>)>,
    invariants: Vec<(&'a ActiveCheck<'a>, Vec<PreparedFrame<'a>>)>,
}

impl<'a> PreparedPlan<'a> {
    fn prepare(input: &'a CompilerInput<'_>) -> Result<Self, DeclineReason> {
        if input.request.purpose() == ModelPurpose::VerdictReady {
            uncompiled_checks(input)?;
        }
        let Some(init) = &input.plan.init else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the specification states no initial predicate".into(),
            });
        };
        let mut actions = Vec::with_capacity(input.actions.len());
        for a in &input.actions {
            let frames = resolve_deferred(input, &a.scope, || {
                format!("action {} at split {}", a.name, a.split)
            })?;
            actions.push((a, frames));
        }
        let mut invariants = Vec::with_capacity(input.checks.invariants.len());
        for c in &input.checks.invariants {
            let frames =
                resolve_deferred(input, &c.scope, || format!("invariant {}", c.source.name))?;
            invariants.push((c, frames));
        }
        Ok(Self {
            init,
            actions,
            invariants,
        })
    }

    fn roots(&self, input: &'a CompilerInput<'_>) -> Vec<&'a Expr> {
        let plan = input.plan;
        let mut roots = vec![self.init];
        for (expr, frames) in self
            .actions
            .iter()
            .map(|(a, fs)| (a.expr, fs))
            .chain(self.invariants.iter().map(|(c, fs)| (c.expr, fs)))
        {
            roots.push(expr);
            for frame in frames {
                if let PreparedFrame::Definitions(group) = frame {
                    roots.extend(group.defs.iter().map(|d| &d.body));
                }
            }
        }
        roots.extend(&plan.constraints);
        roots.extend(&plan.action_constraints);
        roots.extend(&plan.view);
        roots.extend(&plan.symmetry);
        roots.extend(&plan.fairness);
        roots
    }

    fn admit(self) -> Result<SearchPlan<'a>, DeclineReason> {
        let mut actions = Vec::with_capacity(self.actions.len());
        for (a, frames) in self.actions {
            let frames =
                admit_frames(frames, || format!("action {} at split {}", a.name, a.split))?;
            actions.push(Scoped { root: a, frames });
        }
        let mut invariants = Vec::with_capacity(self.invariants.len());
        for (c, frames) in self.invariants {
            let frames = admit_frames(frames, || format!("invariant {}", c.source.name))?;
            invariants.push(Scoped { root: c, frames });
        }
        Ok(SearchPlan {
            init: self.init,
            actions,
            invariants,
        })
    }
}

impl<'a> SearchPlan<'a> {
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
        for (index, binding) in frame.iter().enumerate() {
            if let CapturedBinding::Deferred(kind) = binding {
                return Err(DeclineReason::UnsupportedFeature {
                    why: format!("{} capture {depth}:{index} is a deferred {kind:?}", label()),
                });
            }
        }
        frames.push(PreparedFrame::Values {
            depth,
            bindings: frame,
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
                for (index, binding) in bindings.iter().enumerate() {
                    match binding {
                        CapturedBinding::Value(Ok(value)) => values.push(value),
                        CapturedBinding::Value(Err(err)) => {
                            return Err(DeclineReason::StartupAdmission {
                                slot: format!("{} capture {depth}:{index}", label()),
                                err: err.clone(),
                            });
                        }
                        CapturedBinding::Deferred(kind) => {
                            return Err(DeclineReason::UnsupportedFeature {
                                why: format!(
                                    "{} capture {depth}:{index} is a deferred {kind:?}",
                                    label()
                                ),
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
    generated: Vec<Option<Cover>>,
    view: Option<Cover>,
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
}

#[cfg(feature = "fixtures")]
impl<'i, 's> Solved<'i, 's> {
    /// A solved check of `input` a test states: the classes `analysis` gives, with no solve
    /// behind them, so nothing is proven and no state is generated
    pub(crate) fn from_parts(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: Analysis,
    ) -> Result<Self, DeclineReason> {
        Ok(Solved {
            input,
            search: SearchPlan::new(input)?,
            opts,
            analysis,
            proofs: HashMap::new(),
            generated: Vec::new(),
            view: None,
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
    let plan = input.plan;
    let prepared = PreparedPlan::prepare(input)?;
    let graph = CallGraph::new(input, prepared.roots(input));
    unsupported(input, &graph)?;
    admission(input, &graph)?;
    let search = prepared.admit()?;
    if plan.symmetry.is_some() {
        return Err(DeclineReason::UnsupportedFeature {
            why: "SYMMETRY keeps permuted states the analysis does not follow".into(),
        });
    }

    let sccs = graph.sccs();
    let mut op_recursion = vec![RecursionKind::NonRecursive; input.program.ops.len()];
    let mut unbounded = None;
    for scc in &sccs {
        let kind = recursion::classify(input, &graph, scc);
        for id in scc {
            op_recursion[id.index()] = kind;
        }
        if kind == RecursionKind::Unsupported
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
        return Err(DeclineReason::UnboundedRecursion {
            why: format!(
                "{} recurse with no proven measure that decreases on every recursive call",
                names.join(", ")
            ),
            scc,
        });
    }
    recursive_lets(input, &graph, &search)?;

    let reach = solve::solve(input, &search).map_err(|h| halted(input, h))?;

    let class_of = |s: Summary| match (s.effects.any(), s.may_fault) {
        (true, _) => ExprClass::Effectful,
        (false, true) => ExprClass::ValueFault,
        (false, false) => ExprClass::ValuePure,
    };
    let mut op_classes = Vec::with_capacity(input.program.ops.len());
    let mut op_effects = Vec::with_capacity(input.program.ops.len());
    for (id, op) in input.program.ops.iter() {
        // startup computed a kept definition, so the search only reads its value
        let (c, e) = match (kept(input, id), reach.proofs.get(&op.body.id())) {
            (true, _) => (ExprClass::ValuePure, EffectSummary::default()),
            (false, Some(s)) => (class_of(*s), s.effects),
            (false, None) => (ExprClass::ValueFault, EffectSummary::default()),
        };
        op_classes.push(c);
        op_effects.push(e);
    }
    let expr_classes: BTreeMap<ExprId, ExprClass> = reach
        .proofs
        .iter()
        .map(|(id, s)| (*id, class_of(*s)))
        .collect();
    // TLC evaluates the fairness conjuncts in its liveness pass, which the solve does not
    // follow, so whatever they may do is unproven rather than absent
    let unfollowed = EffectSummary {
        unknown_call: !plan.fairness.is_empty(),
        ..EffectSummary::default()
    };
    let reached = graph
        .roots
        .iter()
        .filter_map(|e| reach.proofs.get(&e.id()))
        .fold(unfollowed, |acc, s| acc.join(s.effects));
    effects(input, &op_effects, reached)?;
    Ok(Solved {
        input,
        search,
        opts,
        analysis: Analysis {
            op_classes,
            op_effects,
            op_recursion,
            sccs,
            expr_classes,
            uses_runtime_effects: reached.any(),
            gpu_eligible: !reached.any(),
        },
        proofs: reach.proofs,
        generated: reach.generated,
        view: reach.view,
    })
}

/// The decline a halted solve stands for, naming the operator whose body holds the site
fn halted(input: &CompilerInput<'_>, h: Halt) -> DeclineReason {
    match h {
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

fn nonrecursive(group: &LetGroup) -> Result<(), DeclineReason> {
    if let Some(d) = group.defs.iter().find(|d| d.recursive) {
        return Err(DeclineReason::UnboundedRecursion {
            scc: Vec::new(),
            why: format!("LET definition {} is recursive", d.name),
        });
    }
    Ok(())
}

fn recursive_lets(
    input: &CompilerInput<'_>,
    graph: &CallGraph,
    search: &SearchPlan<'_>,
) -> Result<(), DeclineReason> {
    search.check_nonrecursive_captures()?;
    let mut result = Ok(());
    each_reached(input, graph, &mut |_, e| {
        if result.is_ok()
            && let ExprKind::Let(g, _) = &e.kind
        {
            result = nonrecursive(g);
        }
    });
    result
}

/// Declines effects the target cannot perform
fn effects(
    input: &CompilerInput<'_>,
    op_effects: &[EffectSummary],
    reached: EffectSummary,
) -> Result<(), DeclineReason> {
    let target = input.request.target();
    let denied = target.effects() == EffectGrant::Denied;
    // the operator to name: the first reachable one whose own effects show the problem
    let owner = |bad: &dyn Fn(EffectSummary) -> bool| {
        input
            .program
            .ops
            .iter()
            .find(|(id, _)| bad(op_effects[id.index()]))
            .map(|(id, _)| id)
    };
    if !input.plan.fairness.is_empty() && denied {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "TLC evaluates the fairness conjuncts in its liveness pass, which the \
                  analysis does not follow, so no proof shows they perform no effect"
                .into(),
        });
    }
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

/// Only state invariants have a compiled evaluator
pub(super) fn uncompiled_checks(input: &CompilerInput<'_>) -> Result<(), DeclineReason> {
    if let Some((kind, check)) = input
        .checks
        .all()
        .find(|(kind, _)| *kind != CheckKind::Invariant)
    {
        return Err(DeclineReason::UncompiledCheck {
            kind,
            name: check.source.name.clone(),
        });
    }
    Ok(())
}
