//! Static semantic analysis pass (Class A/B/C/D, SCCs, effect summaries) and the one solve of
//! the reachable states every later pass reads
//!
//! [`analyze`] reads the resolved program, the check plan and the canonical startup values,
//! and either returns the [`Solved`] check or declines with one typed reason, checked in this
//! order:
//!
//! 1. [`DeclineReason::UnsupportedFeature`]: a verdict-bearing compilation, which needs the
//!    checks startup made active that the compiler input does not carry yet; no initial
//!    predicate; or a reachable construct no engine evaluates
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

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, OpId};
use warpspec_sema::startup::CompilerInput;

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

/// A check the analysis accepted: its classes and the reachable states, solved once
///
/// Only [`analyze`] builds one, and [`crate::pipeline::schema::infer_schema`] encodes its
/// covers without evaluating anything again
pub struct Solved<'i, 's> {
    input: &'i CompilerInput<'s>,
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
    ) -> Self {
        Solved {
            input,
            opts,
            analysis,
            proofs: HashMap::new(),
            generated: Vec::new(),
            view: None,
        }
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
    match input.request.purpose() {
        ModelPurpose::VerdictReady => uncompiled_checks(input)?,
        // a probe reports no verdict, so the checks it leaves out change no answer
        ModelPurpose::Probe => {}
    }
    let Some(init) = &plan.init else {
        return Err(DeclineReason::UnsupportedFeature {
            why: "the specification states no initial predicate".into(),
        });
    };
    let graph = CallGraph::new(input);
    unsupported(input, &graph)?;
    admission(input, &graph)?;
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
    recursive_lets(input, &graph)?;

    let reach = solve::solve(input, init).map_err(|h| halted(input, h))?;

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
    let reached = plan
        .checked_exprs()
        .filter_map(|e| reach.proofs.get(&e.id()))
        .fold(unfollowed, |acc, s| acc.join(s.effects));
    effects(input, &graph, &op_effects, reached)?;
    Ok(Solved {
        input,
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
    graph: &CallGraph,
    f: &mut dyn FnMut(Option<OpId>, &'p Expr),
) {
    fn walk<'p>(owner: Option<OpId>, e: &'p Expr, f: &mut dyn FnMut(Option<OpId>, &'p Expr)) {
        f(owner, e);
        e.each_child(&mut |c| walk(owner, c, f));
    }
    for root in input.plan.checked_exprs() {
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

fn recursive_lets(input: &CompilerInput<'_>, graph: &CallGraph) -> Result<(), DeclineReason> {
    let mut found = None;
    each_reached(input, graph, &mut |_, e| {
        if found.is_none()
            && let ExprKind::Let(g, _) = &e.kind
            && let Some(d) = g.defs.iter().find(|d| d.recursive)
        {
            found = Some(d.name.clone());
        }
    });
    match found {
        Some(name) => Err(DeclineReason::UnboundedRecursion {
            scc: Vec::new(),
            why: format!("LET definition {name} is recursive"),
        }),
        None => Ok(()),
    }
}

/// Declines effects the target cannot perform
fn effects(
    input: &CompilerInput<'_>,
    graph: &CallGraph,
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
            .find(|(id, _)| graph.reachable[id.index()] && bad(op_effects[id.index()]))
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

/// Declines a verdict-bearing compile of a check with an active check the compiled search does
/// not make yet: a `[]P` a PROPERTY promotes to an invariant, a PROPERTY on the initial states
/// or on every transition, or a temporal PROPERTY. The compiled search checks the plan's
/// INVARIANTs, so the active invariants must be exactly those, in order, each resolved with no
/// captured scope. A verdict without one of them could differ from TLC's, so the check runs
/// where every active check is made
fn uncompiled_checks(input: &CompilerInput<'_>) -> Result<(), DeclineReason> {
    let checks = &input.checks;
    let compiled = &input.plan.invariants;
    let unmatched = (checks.invariants.iter().enumerate()).find(|(at, active)| {
        compiled.get(*at).is_none_or(|(name, expr)| {
            active.source.name != *name
                || active.expr.id() != expr.id()
                || !active.scope.frames.is_empty()
        })
    });
    if let Some((_, active)) = unmatched {
        return Err(DeclineReason::UncompiledCheck {
            kind: CheckKind::Invariant,
            name: active.source.name.clone(),
        });
    }
    if let Some((name, _)) = compiled.get(checks.invariants.len()) {
        return Err(DeclineReason::UncompiledCheck {
            kind: CheckKind::Invariant,
            name: name.clone(),
        });
    }
    match checks.all().find(|(kind, _)| *kind != CheckKind::Invariant) {
        Some((kind, check)) => Err(DeclineReason::UncompiledCheck {
            kind,
            name: check.source.name.clone(),
        }),
        None => Ok(()),
    }
}
