//! Partial-evaluation specializer from `CompilerInput` to `CoreModel`
//!
//! The specializer walks the resolved program once per part of the check (Init, Next, each
//! invariant, the VIEW) over values that are either known at compile time
//! ([`CoreVal::Static`], computed by `warpspec_value::canon::ops`, the one implementation of
//! TLC's value operations) or only at run time ([`CoreVal::Dynamic`], an ANF temporary). It
//! writes ordered ANF statements through [`CoreBuilder`]:
//!
//! - every TLC runtime error the walk can reach is an explicit [`CoreStmt::Check`] at the
//!   point TLC raises it, never folded away or reordered;
//! - every Class D operation (`Print`, `PrintT`, `TLCSet`, `TLCGet`, `RandomElement`) is an
//!   explicit [`CoreStmt::Effect`] in evaluation order;
//! - every disjunction and existential of an action is an explicit [`CoreStmt::Fork`] (or a
//!   [`CoreStmt::Loop`] over a set known only at run time) in TLC's branch order, in Init as in
//!   Next.
//!
//! Actions are walked in continuation-passing style ([`action`]): the conjuncts after a branch
//! point are specialized inside each branch, so which primed variables a path has assigned is
//! always known statically. Value expressions ([`value`]) never branch statements: a condition
//! known only at run time evaluates each arm inside a [`CoreStmt::If`] on its path condition, so
//! nothing in the arm TLC does not take runs, and joins their values with a `Select`.
//!
//! Whatever the walk cannot compile exactly is a [`DeclineReason`] for the whole check, which
//! `warpspec-interp` then runs: a value whose TLC behavior depends on its Java form (a
//! `canon::Decline`), an argument or LET definition with effects that TLC's call-by-need would
//! run a different number of times, recursion with no static bound, or a construct this pass
//! does not lower. The per-walk state is small and explicit: the environment of local names
//! ([`Env`]), the successor under construction ([`St`]) and how many conditional arms enclose
//! the point; there is no ambient mode flag and no shared mutable cache

mod action;
mod builtin;
mod env;
pub(crate) mod sorts;
mod value;

use std::collections::{BTreeMap, BTreeSet};

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_sema::hir::{ExprId, VarId};
use warpspec_sema::startup::{CompilerInput, StartupRegister};
use warpspec_value::canon::{AdmissionError, CanonValue, Decline, Node, OpError, Tree, model_type};

use super::core_ir::{CoreBuilder, CoreParts, needs_runtime};
use super::types::{
    Analysis, CompileOptions, CoreModel, CoreSlot, CoreStmt, CoreVal, DeclineReason, FaultSiteId,
    LayoutPlan, Sort,
};

pub use env::Env;

/// How deep the specializer unfolds operator calls before it declines: recursion whose depth
/// static arguments do not bound is no loop this pass can lower
const MAX_UNFOLD: u32 = 256;

/// How many members a set known at compile time may have for the specializer to unroll a
/// quantifier, filter or map over it
const MAX_UNROLL: usize = 4096;

/// Specializes the check `input` describes into an ordered ANF model, or declines it
///
/// `layout` gives the sort of each state variable, which a read of it carries; `analysis` and
/// `opts` gate what may be compiled (effects, GPU targets)
pub fn specialize(
    input: &CompilerInput<'_>,
    analysis: &Analysis,
    layout: &LayoutPlan,
    opts: &CompileOptions,
) -> Result<CoreModel, DeclineReason> {
    let vars = input.program.vars.len();
    if layout.schema.vars.len() != vars {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "the layout places {} variables, the program declares {vars}",
                layout.schema.vars.len()
            ),
        });
    }
    if (analysis.uses_runtime_effects && !opts.allow_effects)
        || (opts.gpu_target && !analysis.gpu_eligible)
    {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "the search performs effects this target does not allow".into(),
        });
    }
    let mut s = Spec::new(input, analysis, layout, opts);
    let init = s.init()?;
    let slots = s.next()?;
    let invariants = s.invariants()?;
    let view = s.view()?;
    let parts = CoreParts {
        init,
        slots,
        invariants,
        // CONSTRAINT and ACTION_CONSTRAINT are specialized into each path that emits a state, as
        // ordered `Prune`s over the successor the path built, so no standalone form is needed
        constraints: Vec::new(),
        action_constraints: Vec::new(),
        view,
    };
    let init_reads = s.init_reads;
    let model = s.b.finish(parts);
    // a run replays Init's effects, and recovering a trace replays them again from the
    // registers startup left, which an Init that reads one would see differently
    if init_reads && needs_runtime(&model) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "an Init that reads a register, with effects the run replays".into(),
        });
    }
    Ok(model)
}

/// Splits a slot body at a leading disjunction or static existential into one body per
/// branch, recursively, in branch order: the slots then emit what the one body would, in the
/// same order. Only pure bindings may stand before the branch point, as every branch repeats
/// them; a check or effect there keeps the body whole
fn split_actions(mut body: Vec<CoreStmt>, out: &mut Vec<Vec<CoreStmt>>) {
    let branch_point = matches!(body.last(), Some(CoreStmt::Fork { .. }))
        && body[..body.len() - 1]
            .iter()
            .all(|s| matches!(s, CoreStmt::Let { .. }));
    if !branch_point {
        out.push(body);
        return;
    }
    let Some(CoreStmt::Fork { branches }) = body.pop() else {
        unreachable!("a body ending in a fork")
    };
    for br in branches {
        let mut b = body.clone();
        b.extend(br);
        split_actions(b, out);
    }
}

fn unsupported_reason(why: &str) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

/// Why a walk stopped before giving a value
#[derive(Debug)]
pub(crate) enum Halt {
    /// The path reached a check that certainly fails: the failing `Check` is the last statement
    /// it wrote, and nothing after it on this path runs
    Fault,
    /// The whole check is declined
    Decline(DeclineReason),
}

impl From<DeclineReason> for Halt {
    fn from(d: DeclineReason) -> Self {
        Halt::Decline(d)
    }
}

type R<T> = Result<T, Halt>;

/// The VIEW's statements and the values that key a state
type View = (Vec<CoreStmt>, Vec<CoreVal>);

/// Each invariant's name, statements and value
type Invariants = Vec<(String, Vec<CoreStmt>, CoreVal)>;

/// What a walk evaluates against, which decides what a variable read means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Init: an unprimed variable is the one being assigned
    Init,
    /// Next: an unprimed variable is the current state's, a primed one the successor's
    Next,
    /// An invariant or VIEW over one state
    State,
    /// A CONSTRAINT over a successor whose every variable is assigned
    Successor,
    /// An ACTION_CONSTRAINT over the current state and a complete successor
    Step,
}

/// The successor a path is building: the value it gave each variable it assigned
#[derive(Clone, Debug)]
pub(crate) struct St {
    pub mode: Mode,
    pub primed: Vec<Option<CoreVal>>,
}

/// One specialization run: the immutable input, the builder it writes and the small state of
/// the current walk
pub(crate) struct Spec<'a> {
    input: &'a CompilerInput<'a>,
    analysis: &'a Analysis,
    tree: &'a Tree,
    layout: &'a LayoutPlan,
    opts: &'a CompileOptions,
    b: CoreBuilder,
    /// How many conditional arms enclose the current point: each is a [`CoreStmt::If`] that
    /// runs only where TLC evaluates it, so what it writes happens only there
    arms: u32,
    /// The check stage faults are raised in now
    stage: FaultStage,
    /// Operator calls unfolded around the current point
    depth: u32,
    /// Whether startup holds a name a typed model value (`A_1`) could have, which compares
    /// with model values of another type only to fail
    typed_models: bool,
    /// The registers as Init's walk, which runs in TLC's order, has left them; none outside
    /// Init, where registers are read at run time
    regs: Option<BTreeMap<StartupRegister, Result<CanonValue, AdmissionError>>>,
    /// The registers that hold an integer once Init is done, which Next may read at run time:
    /// Next writes only integers, so a read of one of these is an integer
    int_registers: BTreeSet<StartupRegister>,
    /// Whether Init read a register, which a run replaying Init would have to read from the
    /// registers startup left
    init_reads: bool,
}

impl<'a> Spec<'a> {
    fn new(
        input: &'a CompilerInput<'a>,
        analysis: &'a Analysis,
        layout: &'a LayoutPlan,
        opts: &'a CompileOptions,
    ) -> Self {
        Spec {
            input,
            analysis,
            tree: &input.startup.tree,
            layout,
            opts,
            b: CoreBuilder::new(),
            arms: 0,
            stage: FaultStage::Next,
            depth: 0,
            typed_models: input
                .names
                .iter()
                .chain(input.made_models)
                .any(|n| model_type(n).is_some()),
            regs: None,
            int_registers: BTreeSet::new(),
            init_reads: false,
        }
    }

    /// Runs `f` in a nested statement scope and gives the statements it wrote with its result
    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<CoreStmt>, T) {
        self.b.open();
        let r = f(self);
        (self.b.close(), r)
    }

    /// The number of state variables
    fn vars(&self) -> usize {
        self.input.program.vars.len()
    }

    /// The sort the layout gives variable `v`
    fn var_sort(&self, v: VarId) -> Sort {
        self.layout.schema.vars[v.index()].sort.clone()
    }

    fn init(&mut self) -> Result<Vec<CoreStmt>, DeclineReason> {
        let Some(init) = &self.input.plan.init else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the SPECIFICATION has no initial predicate".into(),
            });
        };
        self.regs = Some(self.input.startup.registers.iter().cloned().collect());
        let st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let r = self.action_root(init, st);
        let left = self.regs.take().unwrap_or_default();
        self.int_registers = left
            .into_iter()
            .filter(|(_, v)| matches!(v, Ok(c) if matches!(c.node(), Node::Int(_))))
            .map(|(k, _)| k)
            .collect();
        r?;
        Ok(self.b.take_root())
    }

    /// Next as TLC's actions, one slot each in TLC's order
    fn next(&mut self) -> Result<Vec<CoreSlot>, DeclineReason> {
        let st = St {
            mode: Mode::Next,
            primed: vec![None; self.vars()],
        };
        self.action_root(&self.input.plan.next, st)?;
        let mut bodies = Vec::new();
        split_actions(self.b.take_root(), &mut bodies);
        let one = bodies.len() == 1;
        bodies
            .into_iter()
            .enumerate()
            .map(|(i, body)| {
                Ok(CoreSlot {
                    index: u32::try_from(i).map_err(|_| unsupported_reason("too many actions"))?,
                    name: if one {
                        "Next".into()
                    } else {
                        format!("Next[{i}]")
                    },
                    guard: Vec::new(),
                    guard_val: CoreVal::Static(self.tree.bool(true)),
                    body,
                })
            })
            .collect()
    }

    fn invariants(&mut self) -> Result<Invariants, DeclineReason> {
        let plan = self.input.plan;
        let mut out = Vec::with_capacity(plan.invariants.len());
        for (name, e) in &plan.invariants {
            let st = St {
                mode: Mode::State,
                primed: vec![None; self.vars()],
            };
            let v = match self.value(e, &None, &st) {
                Ok(v) => v,
                Err(Halt::Fault) => CoreVal::Static(self.tree.bool(true)),
                Err(Halt::Decline(d)) => return Err(d),
            };
            out.push((name.clone(), self.b.take_root(), v));
        }
        Ok(out)
    }

    fn view(&mut self) -> Result<Option<View>, DeclineReason> {
        let Some(e) = &self.input.plan.view else {
            return Ok(None);
        };
        let st = St {
            mode: Mode::State,
            primed: vec![None; self.vars()],
        };
        let v = match self.value(e, &None, &st) {
            Ok(v) => vec![v],
            Err(Halt::Fault) => Vec::new(),
            Err(Halt::Decline(d)) => return Err(d),
        };
        Ok(Some((self.b.take_root(), v)))
    }

    // checks, faults and declines

    /// Records a fault site of `cause` in the current stage
    fn site(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> FaultSiteId {
        self.b.site(FaultKind::new(cause, self.stage), label, expr)
    }

    /// Writes a check that `ok` holds where the current point is reached, which the enclosing
    /// statements decide; a check that certainly fails ends the path
    fn check(
        &mut self,
        ok: CoreVal,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> R<()> {
        let known = self.static_bool(&ok);
        if known == Some(true) {
            return Ok(());
        }
        let site = self.site(cause, label, expr);
        let cond = ok;
        self.b.check(cond, site);
        if known == Some(false) {
            return Err(Halt::Fault);
        }
        Ok(())
    }

    /// Raises TLC's error `cause` here: the path ends at a check that certainly fails
    fn fail<T>(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> R<T> {
        let f = CoreVal::Static(self.tree.bool(false));
        self.check(f, cause, label, expr)?;
        Err(Halt::Fault)
    }

    /// The Boolean `v` certainly is, if known
    fn static_bool(&self, v: &CoreVal) -> Option<bool> {
        match v {
            CoreVal::Static(c) => match c.node() {
                Node::Bool(b) => Some(b),
                _ => None,
            },
            CoreVal::Dynamic(..) => None,
        }
    }

    /// The outcome of a static operator: its value, TLC's error raised here as `cause`, or the
    /// whole check declined
    fn op<T>(&mut self, r: Result<T, OpError>, cause: FaultCause, expr: Option<ExprId>) -> R<T> {
        match r {
            Ok(v) => Ok(v),
            Err(OpError::Tlc(f)) => self.fail(cause, f.to_string(), expr),
            Err(OpError::Decline(d)) => Err(decline(d, expr).into()),
            Err(OpError::Stop(s)) => Err(DeclineReason::LayoutLimit {
                var: None,
                why: s.to_string(),
            }
            .into()),
        }
    }

    fn bool(&self, b: bool) -> CoreVal {
        CoreVal::Static(self.tree.bool(b))
    }
}

/// A canonical-value decline as the compiler's: TLC's answer depends on how its heap holds the
/// value, so the check runs in the interpreter
fn decline(d: Decline, expr: Option<ExprId>) -> DeclineReason {
    DeclineReason::IdentitySensitive {
        op: None,
        expr,
        why: d.to_string(),
    }
}

/// A construct this pass does not compile
fn unsupported<T>(why: impl Into<String>) -> R<T> {
    Err(Halt::Decline(DeclineReason::UnsupportedFeature {
        why: why.into(),
    }))
}

/// A startup value that did not admit as canonical, named by `slot`
fn admission(slot: String, err: &AdmissionError) -> Halt {
    Halt::Decline(DeclineReason::StartupAdmission {
        slot,
        err: err.clone(),
    })
}
