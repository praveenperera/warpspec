//! Partial-evaluation specializer from `CompilerInput` to the region-based [`CoreProgram`]
//!
//! The specializer walks the resolved program once per part of the check (Init, Next, each
//! invariant, the VIEW, each atom the PROPERTIES read) over values that are either known at compile time
//! ([`CoreVal::Static`], computed by `warpspec_value::canon::ops`, the one implementation of
//! TLC's value operations) or only at run time ([`CoreVal::Dynamic`], a temporary). It writes
//! regions through [`CoreBuilder`]:
//!
//! - every TLC runtime error the walk can reach is an explicit [`Stmt::Check`] at the point
//!   TLC raises it, or a raise that ends its region, never folded away or reordered;
//! - every effect (`Print`, `PrintT`, `TLCSet`, `TLCGet`) is an explicit statement in
//!   evaluation order, tagged with its phase and numbered by the builder;
//! - every disjunction and existential of an action is an [`Action::Choose`] (or an
//!   [`Action::ForEach`] over sets known only at run time) in TLC's order, in Init as in Next,
//!   and every generated successor an [`Action::Generate`] judged by the constraints in order.
//!
//! Actions are walked in continuation-passing style (`action`): the conjuncts after a branch
//! point are specialized inside each branch, so which primed variables a path has assigned is
//! known statically and a path ends exactly where its region says. Value expressions (`value`)
//! never branch actions: a condition known only at run time evaluates each arm as a block of
//! its own, joined by the one temporary its [`Stmt::If`] defines, and a walk that certainly
//! fails hands back the regions that raise (`Fails`) instead of a value.
//!
//! Whatever the walk cannot compile exactly is a [`DeclineReason`] for the whole check, which
//! `warpspec-interp` then runs: a value whose TLC behavior depends on its Java form, an
//! argument or LET definition with effects, recursion with no static bound, a choice TLC makes
//! by an option `CompilerInput` does not carry, or a construct this pass does not lower

mod action;
mod builtin;
mod env;
mod sets;
pub(crate) mod sorts;
mod value;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::budget::NodeBudget;
use warpspec_sema::evaluation::AfterAssigned;
use warpspec_sema::hir::{Expr, ExprId, VarId};
use warpspec_sema::startup::{
    ActiveCheck, CompilerInput, StartupRegister, TemporalAtom, TemporalTest,
};
use warpspec_value::ResourceStop;
use warpspec_value::canon::{
    AdmissionError, CanonValue, Decline, Node, OpError, Read, Reader, Tree, model_type,
};

use super::analysis::{self, Applications, Capture, Cover, Scoped, SearchPlan, SetFacts};
use super::core_ir::{
    Action, AtomEval, AtomSource, Block, CoreBinOp, CoreBuilder, CoreExpr, CoreParts, CoreProgram,
    Domains, EffectPhase, End, Invariant, Judge, KnownDomains, LiveProgram, Slot, StateAtom,
    StateValue, StepAtom, Stmt, needs_runtime,
};
use super::schema::Layout;
use super::types::{Analysis, CoreVal, DeclineReason, EffectGrant, FaultSiteId, LayoutPlan, Sort};

pub use env::Env;

/// How deep the specializer unfolds operator calls before it declines: recursion whose depth
/// static arguments do not bound is no loop this pass can lower
const MAX_UNFOLD: u32 = 256;

/// How many members a set known at compile time may have for the specializer to unroll a
/// quantifier, filter or map over it
const MAX_UNROLL: usize = 4096;

/// How many states, told apart by the variables whose values share no shape, an action or a
/// check may be specialized for one at a time
const STATE_CASES: usize = 64;

/// How many contexts an existential over sets the layout bounds is unrolled into. Every
/// context copies the body and the conjuncts after it, where a loop writes them once but
/// reaches each part of the state through an index known only at run time
const STATE_CONTEXTS: usize = 8;

/// The same limit where the members of a set share no shape, so a loop could name none of
/// their fields while a member known at compile time names all of its own
const MIXED_CONTEXTS: usize = 256;

/// A check specialized for its layout: the region program and the layout it was written for,
/// which only [`specialize`] pairs and [`verify_core`](super::core_ir::verify_core) checks
pub struct Specialized<'i, 's> {
    budget: NodeBudget,
    layout: Layout<'i, 's>,
    program: CoreProgram,
}

impl<'i, 's> Specialized<'i, 's> {
    /// The layout the program was specialized for
    pub fn layout(&self) -> &Layout<'i, 's> {
        &self.layout
    }

    /// The region program
    pub fn program(&self) -> &CoreProgram {
        &self.program
    }

    /// The layout and the program, for the verifier
    pub(crate) fn into_parts(self) -> (Layout<'i, 's>, CoreProgram, NodeBudget) {
        (self.layout, self.program, self.budget)
    }
}

/// Specializes the check `layout` was solved and laid out for into a region program, or
/// declines it
///
/// The layout gives the sort of each state variable, which a read of it carries; its solve's
/// classes and the input's request gate what may be compiled (effects, GPU targets). The
/// program still has to pass [`verify_core`](super::core_ir::verify_core) before lowering
pub fn specialize<'i, 's>(layout: Layout<'i, 's>) -> Result<Specialized<'i, 's>, DeclineReason> {
    let input = layout.input();
    let analysis = layout.solved().analysis();
    let plan = layout.plan();
    let target = input.request.target();
    let vars = input.program.vars.len();
    if plan.schema.vars.len() != vars {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "the layout places {} variables, the program declares {vars}",
                plan.schema.vars.len()
            ),
        });
    }
    if (analysis.uses_runtime_effects && target.effects() == EffectGrant::Denied)
        || (target.is_gpu() && !analysis.gpu_eligible)
    {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "the search performs effects this target does not allow".into(),
        });
    }
    let search = &layout.solved().search;
    let applications = &layout.solved().applications;
    #[cfg(feature = "fixtures")]
    let fixture = layout
        .solved()
        .fixture_applications(&plan.schema)
        .transpose()?;
    #[cfg(feature = "fixtures")]
    let applications = fixture.as_ref().unwrap_or(applications);
    let mut s = Spec::new(
        input,
        analysis,
        applications,
        plan,
        layout.solved().generated(),
    );
    let init = s.init(search.init)?;
    // with no possible projected key, Init can only prune every row or stop
    let can_expand = input.plan.view.is_none() || plan.view.is_some();
    let next = s.next(search, can_expand)?;
    let invariants = s.invariants(search)?;
    let view = if !can_expand && super::core_ir::all_pruned(&init)? {
        None
    } else {
        s.view()?
    };
    let live = s.live(search)?;
    let init_reads = s.init_reads;
    let program = s.b.finish(CoreParts {
        vars,
        init,
        next,
        invariants,
        view,
        live,
    });
    // a run replays Init's effects, and recovering a trace replays them again from the
    // registers startup left, which an Init that reads one would see differently
    if init_reads && needs_runtime(&program) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "an Init that reads a register, with effects the run replays".into(),
        });
    }
    let budget = s.budget;
    Ok(Specialized {
        layout,
        program,
        budget,
    })
}

/// The regions a walk that certainly fails ends with: a raise, or a choice known only at run
/// time between two such regions. Nothing here yields a value, which [`Halt`] relies on
#[derive(Clone, Debug)]
pub(crate) enum Fails {
    Raise(FaultSiteId),
    If {
        cond: CoreVal,
        then: Box<Failing>,
        els: Box<Failing>,
    },
}

/// Statements, then the regions that end them by failing
#[derive(Clone, Debug)]
pub(crate) struct Failing {
    pub stmts: Vec<Stmt>,
    pub fails: Fails,
}

impl Fails {
    /// The end of a value block
    pub fn end(self) -> End {
        match self {
            Fails::Raise(s) => End::Raise(s),
            Fails::If { cond, then, els } => End::If {
                cond,
                then: Box::new(then.block()),
                els: Box::new(els.block()),
            },
        }
    }

    /// The end of an action region
    pub fn action(self) -> Action {
        match self {
            Fails::Raise(s) => Action::Raise(s),
            Fails::If { cond, then, els } => Action::If {
                cond,
                then: Box::new(then.action()),
                els: Box::new(els.action()),
            },
        }
    }

    /// The end of a judge
    pub fn judge(self) -> Judge {
        match self {
            Fails::Raise(s) => Judge::Raise(s),
            Fails::If { cond, then, els } => Judge::If {
                cond,
                then: Box::new(then.judge()),
                els: Box::new(els.judge()),
            },
        }
    }
}

impl Failing {
    fn block(self) -> Block {
        Block {
            stmts: self.stmts,
            end: self.fails.end(),
        }
    }

    fn action(self) -> Action {
        prefix(self.stmts, self.fails.action())
    }

    fn judge(self) -> Judge {
        judge_prefix(self.stmts, self.fails.judge())
    }
}

/// `a` after `stmts`
pub(crate) fn prefix(stmts: Vec<Stmt>, a: Action) -> Action {
    if stmts.is_empty() {
        a
    } else {
        Action::Do(stmts, Box::new(a))
    }
}

/// `j` after `stmts`
pub(crate) fn judge_prefix(stmts: Vec<Stmt>, j: Judge) -> Judge {
    if stmts.is_empty() {
        j
    } else {
        Judge::Do(stmts, Box::new(j))
    }
}

/// Why a walk stopped before giving a value
#[derive(Debug)]
pub(crate) enum Halt {
    /// Every path from here fails: the regions that raise, which close the enclosing one
    Fails(Fails),
    /// The walk reached this expression, which the analysis evaluated on no state the search
    /// meets. No run takes the path that holds it, so the path stops a run that would with no
    /// answer ([`Spec::fails`])
    Unreached(ExprId),
    /// The whole check is declined
    Decline(DeclineReason),
}

impl From<DeclineReason> for Halt {
    fn from(d: DeclineReason) -> Self {
        Halt::Decline(d)
    }
}

type R<T> = Result<T, Halt>;

/// What a walk evaluates against, which decides what a variable read means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Init: an unprimed variable is the one being assigned
    Init,
    /// Next: an unprimed variable is the current state's, a primed one the successor's
    Next,
    /// An invariant or VIEW over one state
    State,
    /// A CONSTRAINT over a complete candidate: an unprimed variable is the candidate's, and
    /// a primed one names nothing, as TLC evaluates it with no next state
    Candidate,
    /// An ACTION_CONSTRAINT over the current state and a complete candidate
    Step,
    /// `e'` inside an action: an unprimed variable is the successor's
    Primed,
    /// An atom over one state the search keeps, or an initial one
    Atom,
    /// An atom over a step between two stored states: an unprimed variable is the first's, a
    /// primed one the second's
    Edge,
    /// `e'` inside an atom over a step: an unprimed variable is the second state's
    Post,
}

/// The successor a path is building: the value it gave each variable it assigned
#[derive(Clone, Debug)]
pub(crate) struct St {
    pub mode: Mode,
    pub primed: Vec<Option<CoreVal>>,
}

/// The class TLC reports an error in, by where it is raised
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Raising {
    /// The error's own class
    Own,
    /// In an entry of a function TLC builds, whose conversion wraps any exception of an entry
    /// in one of its evaluator's
    Entry,
    /// In a VIEW, which TLC evaluates to fingerprint a state: a function built there has no
    /// source to wrap with, so an error in an entry keeps its class
    Fingerprint,
    /// In an operator TLC runs in Java on values it has: the function the operator returns is
    /// no constructor, so an error computing an entry keeps its class
    Method,
}

impl Raising {
    /// Inside an entry of a function TLC builds here
    fn entry(self) -> Self {
        match self {
            Self::Own | Self::Entry => Self::Entry,
            Self::Fingerprint => Self::Fingerprint,
            Self::Method => Self::Method,
        }
    }

    /// Inside an operator TLC runs in Java, called here
    fn method(self) -> Self {
        match self {
            Self::Own | Self::Method => Self::Method,
            Self::Entry | Self::Fingerprint => self,
        }
    }

    /// The cause TLC reports for an error of `cause`
    fn reported(self, cause: FaultCause) -> FaultCause {
        match (self, cause) {
            (
                Self::Entry,
                FaultCause::EvalError
                | FaultCause::AssertFalse
                | FaultCause::ModuleError
                | FaultCause::UndefinedIdent,
            ) => FaultCause::EvalError,
            (Self::Entry, FaultCause::EncodingLimit | FaultCause::UnknownError)
            | (Self::Own | Self::Fingerprint | Self::Method, _) => cause,
        }
    }
}

impl St {
    /// Where `e'` is evaluated from here
    fn successor(&self) -> R<St> {
        let mode = match self.mode {
            Mode::Next | Mode::Step => Mode::Primed,
            Mode::Edge => Mode::Post,
            Mode::Primed | Mode::Post => return unsupported("a doubly primed expression"),
            Mode::Candidate => return unsupported("a primed expression in a CONSTRAINT"),
            Mode::Init | Mode::State | Mode::Atom => {
                return unsupported("a primed expression outside an action");
            }
        };
        Ok(St {
            mode,
            primed: self.primed.clone(),
        })
    }
}

/// One specialization run: the immutable input, the builder it writes and the small state of
/// the current walk
pub(crate) struct Spec<'a> {
    budget: NodeBudget,
    input: &'a CompilerInput<'a>,
    analysis: &'a Analysis,
    applications: &'a Applications<'a>,
    generated: &'a [Option<Cover>],
    current: BTreeMap<VarId, CanonValue>,
    tree: &'a Tree,
    layout: &'a LayoutPlan,
    /// The effects the target grants, from the input's request
    effects: EffectGrant,
    b: CoreBuilder,
    /// The check stage faults are raised in now
    stage: FaultStage,
    /// How TLC reports an error raised now
    raising: Raising,
    /// The phase of the effects written now
    phase: EffectPhase,
    /// How the walk of an action takes the conjuncts after the last assignment
    after_assigned: AfterAssigned,
    /// Whether the walk searches for a witness of an ENABLED
    searching: bool,
    /// Whether the walk reads `v` in the successor for the `<<A>>_v` of an ENABLED, where TLC
    /// names a variable A left unassigned with an error of its own
    changing: bool,
    /// How many run-time loops enclose the current point, inside which an effect has no
    /// number
    loops: u32,
    /// Operator calls unfolded around the current point
    depth: u32,
    /// Whether startup holds a name a typed model value (`A_1`) could have, which compares
    /// with model values of another type only to fail
    typed_models: bool,
    /// The registers as Init's walk, which runs in TLC's order, has left them; none outside
    /// Init and its constraints, where registers are read at run time
    regs: Option<BTreeMap<StartupRegister, Result<CanonValue, AdmissionError>>>,
    /// The registers that hold an integer once Init is done, which Next may read at run time:
    /// Next writes only integers, so a read of one of these is an integer
    int_registers: BTreeSet<StartupRegister>,
    /// Whether Init read a register, which a run replaying Init would have to read from the
    /// registers startup left
    init_reads: bool,
    /// What constant definitions give for known arguments, by body
    constant_calls: HashMap<(ExprId, Vec<CanonValue>), CanonValue>,
}

impl<'a> Spec<'a> {
    fn new(
        input: &'a CompilerInput<'a>,
        analysis: &'a Analysis,
        applications: &'a Applications<'a>,
        layout: &'a LayoutPlan,
        generated: &'a [Option<Cover>],
    ) -> Self {
        Spec {
            budget: NodeBudget::default(),
            input,
            analysis,
            applications,
            generated,
            current: BTreeMap::new(),
            tree: &input.startup.tree,
            layout,
            effects: input.request.target().effects(),
            b: CoreBuilder::with_domains(KnownDomains::new(Domains::of_layout(layout))),
            stage: FaultStage::Next,
            raising: Raising::Own,
            phase: EffectPhase::Init,
            after_assigned: input.config.after_assigned,
            searching: false,
            changing: false,
            loops: 0,
            depth: 0,
            typed_models: input
                .names
                .iter()
                .chain(input.made_models)
                .any(|n| model_type(n).is_some()),
            regs: None,
            int_registers: BTreeSet::new(),
            init_reads: false,
            constant_calls: HashMap::new(),
        }
    }

    fn charge(&mut self, n: usize) -> Result<(), DeclineReason> {
        self.budget
            .charge(u64::try_from(n).unwrap_or(u64::MAX))
            .map_err(DeclineReason::from)
    }

    /// The number of state variables
    fn vars(&self) -> usize {
        self.input.program.vars.len()
    }

    /// The sort the layout gives variable `v`
    fn var_sort(&self, v: VarId) -> Sort {
        self.layout.schema.vars[v.index()].sort.clone()
    }

    fn init(&mut self, init: &'a Expr) -> Result<Action, DeclineReason> {
        self.regs = Some(self.input.startup.registers.iter().cloned().collect());
        self.phase = EffectPhase::Init;
        let st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let r = self.action_root(init, &None, st);
        let left = self.regs.take().unwrap_or_default();
        self.int_registers = left
            .into_iter()
            .filter(|(_, v)| matches!(v, Ok(c) if matches!(c.node(), Node::Int(_))))
            .map(|(k, _)| k)
            .collect();
        r
    }

    fn next(
        &mut self,
        search: &SearchPlan<'a>,
        can_expand: bool,
    ) -> Result<Vec<Slot>, DeclineReason> {
        self.phase = EffectPhase::Successor;
        let mut slots = Vec::with_capacity(search.actions.len());
        for action in &search.actions {
            let a = action.root;
            let tlc_action_id = u32::try_from(a.split).map_err(|_| DeclineReason::LayoutLimit {
                var: None,
                why: "a TLC action index past the ABI's range".into(),
            })?;
            let st = St {
                mode: Mode::Next,
                primed: vec![None; self.vars()],
            };
            let env = environment(&action.frames);
            slots.push(Slot {
                tlc_action_id,
                split: a.split,
                source: a.expr.id(),
                name: a.name.clone(),
                args: a.args.clone(),
                scope: a.scope.clone(),
                body: if can_expand {
                    self.action_root(a.expr, &env, st)?
                } else {
                    Action::Disabled
                },
            });
        }
        Ok(slots)
    }

    fn invariants(&mut self, search: &SearchPlan<'a>) -> Result<Vec<Invariant>, DeclineReason> {
        self.phase = EffectPhase::State;
        let mut out = Vec::with_capacity(search.invariants.len());
        for (index, check) in search.invariants.iter().enumerate() {
            let c = check.root;
            let env = environment(&check.frames);
            let cases = self.varying_reads(c.expr);
            let body = self.atom(Mode::State, |s, st| {
                s.split_state(&cases, &|s| s.truth(c.expr, &env, st, "an invariant"))
            })?;
            out.push(Invariant {
                index,
                name: c.source.name.clone(),
                property: c.source.property.clone(),
                source: c.expr.id(),
                scope: c.scope.clone(),
                body,
            });
        }
        Ok(out)
    }

    /// The variables the check `e` reads whose values have no common shape, each with every
    /// value a state gives it, where those are few enough to check one at a time
    fn varying_reads(&self, e: &Expr) -> Vec<(VarId, Vec<CanonValue>)> {
        let Some(reads) = self.applications.value_reads.get(&e.id()) else {
            return Vec::new();
        };
        let mut count = 1usize;
        let mut cases = Vec::new();
        for &v in reads {
            if self.var_sort(v) == Sort::Dynamic
                && let Some(Some(Cover::Exact(values))) = self.generated.get(v.index())
                && !values.is_empty()
            {
                count = count.saturating_mul(values.len());
                cases.push((v, values.clone()));
            }
        }
        match count <= STATE_CASES {
            true => cases,
            false => Vec::new(),
        }
    }

    /// `f`'s value over each combination of the values `cases` lists, told apart by canonical
    /// identity, never by TLC's partial equality on values of different shapes
    fn split_state(
        &mut self,
        cases: &[(VarId, Vec<CanonValue>)],
        f: &dyn Fn(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let Some(((v, values), rest)) = cases.split_first() else {
            return f(self);
        };
        let read = self.b.bind(CoreExpr::ReadVar(*v), Sort::Dynamic);
        self.split_values(*v, &read, values, &|s| s.split_state(rest, f))
    }

    fn split_values(
        &mut self,
        v: VarId,
        read: &CoreVal,
        values: &[CanonValue],
        f: &dyn Fn(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let Some((value, rest)) = values.split_first() else {
            return unsupported("a variable without a value");
        };
        let branch = |s: &mut Self| {
            s.current.insert(v, value.clone());
            let result = f(s);
            s.current.remove(&v);
            result
        };
        // the exact cover is exhaustive, so its last value needs no test
        if rest.is_empty() {
            return branch(self);
        }
        let value = CoreVal::Static(value.clone());
        let same = CoreExpr::Binary(CoreBinOp::Eq, read.clone(), value);
        let same = self.b.bind(same, Sort::Bool);
        self.cond(same, branch, |s| s.split_values(v, read, rest, f))
    }

    /// The atoms the PROPERTIES read, in startup's numbering: the temporal checks' own, then
    /// one per initial-state PROPERTY among the state atoms and one per `[][A]_v` PROPERTY
    /// among the step atoms
    fn live(&mut self, search: &SearchPlan<'a>) -> Result<Option<LiveProgram>, DeclineReason> {
        if !analysis::has_properties(self.input) {
            return Ok(None);
        }
        self.phase = EffectPhase::State;
        let mut state = Vec::new();
        for atom in &search.state_atoms {
            state.push(StateAtom {
                name: atom.root.label.to_owned(),
                value: StateValue::Eval(self.test(atom, Mode::Atom)?),
            });
        }
        let compounds =
            analysis::temporal_plan(self.input).map_or(&[][..], |p| &p.schedule.compounds);
        state.extend(compounds.iter().enumerate().map(|(i, c)| StateAtom {
            name: format!("tableau node predicate {i}"),
            value: StateValue::Compound(*c),
        }));
        let first_init = state.len();
        for check in &search.init_properties {
            state.push(StateAtom {
                name: check.root.source.name.clone(),
                value: StateValue::Eval(self.property(check, Mode::Atom)?),
            });
        }
        let mut step = Vec::new();
        for atom in &search.step_atoms {
            step.push(StepAtom {
                name: atom.root.label.to_owned(),
                eval: self.test(atom, Mode::Edge)?,
                guard: match atom.root.test {
                    TemporalTest::Angle { enabled, .. } => enabled,
                    TemporalTest::Pred(_)
                    | TemporalTest::Enabled { .. }
                    | TemporalTest::Square { .. }
                    | TemporalTest::Implied { .. } => None,
                },
            });
        }
        let first_action = step.len();
        for check in &search.action_properties {
            step.push(StepAtom {
                name: check.root.source.name.clone(),
                eval: self.property(check, Mode::Edge)?,
                guard: None,
            });
        }
        Ok(Some(LiveProgram {
            state,
            step,
            first_init,
            first_action,
        }))
    }

    /// One PROPERTY conjunct TLC checks on each initial state or generated step
    fn property(
        &mut self,
        check: &Scoped<'a, ActiveCheck<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, DeclineReason> {
        let e = check.root.expr;
        let env = environment(&check.frames);
        Ok(AtomEval {
            source: AtomSource::Property(e.id()),
            body: self.atom(mode, |s, st| s.truth(e, &env, st, "a property"))?,
        })
    }

    /// One atom of the temporal checks, its parts in the order TLC evaluates them: `<<A>>_v`
    /// compares v first, so a step that leaves it unchanged never evaluates A, while `[A]_v`
    /// compares it only where A is false
    fn test(
        &mut self,
        atom: &Scoped<'a, TemporalAtom<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, DeclineReason> {
        let env = environment(&atom.frames);
        let (source, body) = match atom.root.test {
            TemporalTest::Pred(p) => (
                TemporalTest::Pred(p.id()),
                self.atom(mode, |s, st| s.truth(p, &env, st, "a state predicate"))?,
            ),
            TemporalTest::Enabled { act, sub } => (
                TemporalTest::Enabled {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, _| s.enabled(act, Some(sub), &env))?,
            ),
            TemporalTest::Angle { act, sub, enabled } => (
                TemporalTest::Angle {
                    act: act.id(),
                    sub: sub.id(),
                    enabled,
                },
                self.atom(mode, |s, st| {
                    let same = s.unchanged_value(sub, &env, st)?;
                    let changed = s.not(same);
                    s.short(true, changed, |s| s.truth(act, &env, st, "an action"))
                })?,
            ),
            TemporalTest::Square { act, sub } => (
                TemporalTest::Square {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
            TemporalTest::Implied { act, sub } => (
                TemporalTest::Implied {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
        };
        Ok(AtomEval {
            source: AtomSource::Test(source),
            body,
        })
    }

    /// The block of an invariant or atom `f` evaluates in `mode`. One the analysis evaluated
    /// on no state, as a step whose guard holds nowhere, stops a run that would evaluate it
    fn atom(
        &mut self,
        mode: Mode,
        f: impl FnOnce(&mut Self, &St) -> R<CoreVal>,
    ) -> Result<Block, DeclineReason> {
        let st = St {
            mode,
            primed: vec![None; self.vars()],
        };
        self.block(|s| f(s, &st))
    }

    fn view(&mut self) -> Result<Option<Block>, DeclineReason> {
        let Some(e) = &self.input.plan.view else {
            return Ok(None);
        };
        self.phase = EffectPhase::State;
        let st = St {
            mode: Mode::State,
            primed: vec![None; self.vars()],
        };
        let block = self.raising(Raising::Fingerprint, |s| {
            s.block(|s| s.value(e, &None, &st))
        })?;
        if super::core_ir::block_needs_runtime(&block) {
            return Err(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a VIEW key cannot use the checker's runtime".into(),
            });
        }
        Ok(Some(block))
    }

    /// Runs `f` in a scope of its own, giving the block of what it wrote and how it ended
    fn block(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> Result<Block, DeclineReason> {
        self.b.open();
        let r = f(self);
        let stmts = self.b.close();
        match r {
            Ok(v) => Ok(Block {
                stmts,
                end: End::Yield(v),
            }),
            Err(h) => self.fails(h).map(|f| Block {
                stmts,
                end: f.end(),
            }),
        }
    }

    // checks, faults and declines

    /// The regions a halted walk ends its path with, or why the check is declined. A path the
    /// analysis found no state to take raises the engine's own limit, which stops a run that
    /// takes it without an answer, never as TLC's error
    fn fails(&mut self, h: Halt) -> Result<Fails, DeclineReason> {
        match h {
            Halt::Fails(f) => Ok(f),
            Halt::Unreached(at) => Ok(Fails::Raise(self.site(
                FaultCause::EncodingLimit,
                "an expression the analysis found no state to evaluate".into(),
                Some(at),
            ))),
            Halt::Decline(d) => Err(d),
        }
    }

    /// Runs `f` with its errors reported as `raising` says
    fn raising<T>(&mut self, raising: Raising, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.raising, raising);
        let result = f(self);
        self.raising = outer;
        result
    }

    /// Records a fault site of `cause` in the current stage
    fn site(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> FaultSiteId {
        let cause = self.raising.reported(cause);
        self.b.site(FaultKind::new(cause, self.stage), label, expr)
    }

    /// Writes a check that `ok` holds where the current point is reached; a check that
    /// certainly fails ends the path as a raise instead
    fn check(
        &mut self,
        ok: CoreVal,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> R<()> {
        match static_bool(&ok) {
            Some(true) => Ok(()),
            Some(false) => self.fail(cause, label, expr),
            None => {
                let site = self.site(cause, label, expr);
                self.b.check(ok, site);
                Ok(())
            }
        }
    }

    /// Raises TLC's error `cause` here: the path ends
    fn fail<T>(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> R<T> {
        Err(self.raise(cause, label, expr))
    }

    /// Only TLC faults become executable raises. Preserve a refusal or a resource stop
    /// as a distinct reason to stop compilation, even in a conditional arm
    fn op<T>(
        &mut self,
        r: Result<T, impl Into<OpError>>,
        cause: FaultCause,
        expr: Option<ExprId>,
    ) -> R<T> {
        match r.map_err(Into::into) {
            Ok(v) => Ok(v),
            Err(OpError::Tlc(f)) => self.fail(cause, f.to_string(), expr),
            Err(OpError::Decline(d)) => Err(decline(d, expr).into()),
            Err(OpError::Stop(stop)) => Err(DeclineReason::ResourceLimit { expr, stop }.into()),
        }
    }

    fn bool(&self, b: bool) -> CoreVal {
        CoreVal::Static(self.tree.bool(b))
    }

    /// How TLC holds the set `e` evaluates to, as the analysis joined it over every
    /// evaluation; nothing is known of an expression the solve never evaluated
    fn set_facts(&self, e: &Expr) -> SetFacts {
        self.facts_at(Some(e.id())).unwrap_or(SetFacts::UNKNOWN)
    }

    /// Whether some value `e` evaluates to is or holds a set TLC lists in an order of its own,
    /// as the analysis joined it over every evaluation; one the solve never evaluated may
    fn contains_unordered(&self, e: &Expr) -> bool {
        self.applications
            .unordered
            .get(&e.id())
            .copied()
            .unwrap_or(true)
    }

    fn facts_at(&self, id: Option<ExprId>) -> Option<SetFacts> {
        id.and_then(|i| self.applications.set_facts.get(&i).copied())
    }

    /// The facts of the set built at `id`, or a decline where TLC may raise its
    /// `-maxSetSize` error building it: the one check of every set construction, against the
    /// entries the analysis proved TLC's growing vectors hold
    fn built(&self, id: Option<ExprId>) -> R<SetFacts> {
        analysis::constructed(self.facts_at(id).as_ref(), self.input.config.max_set_size)
            .map_err(|why| Halt::Decline(analysis::unproven(self.input, id, why)))
    }

    /// Declines where the analysis proved no bound within TLC's `-maxSetSize` on building the
    /// set at `id`, before a set known at compile time is computed, so TLC's error is not
    /// passed by one the computation raises later; an expression the solve never evaluated
    /// has no bound and declines
    fn bounded(&self, id: Option<ExprId>) -> R<()> {
        self.built(id).map(drop)
    }
}

/// Bind the same frames the solver used, without evaluating startup expressions again
fn environment<'a>(frames: &[Capture<'a>]) -> Env<'a> {
    frames.iter().fold(None, |env, frame| match frame {
        Capture::Values(values) => env::push(
            &env,
            values
                .iter()
                .map(|&v| env::Bound::Val(CoreVal::Static(v.clone())))
                .collect(),
        ),
        Capture::Definitions(group) => env::let_frame(group, &env),
    })
}

/// The Boolean `v` certainly is, if known
pub(crate) fn static_bool(v: &CoreVal) -> Option<bool> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Bool(b) => Some(b),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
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

/// A value larger than this pass lists, of `size` members (none past `usize`) at `expr`: a
/// limit of the engine, never a TLC error
fn too_large<T>(what: &'static str, size: Option<usize>, expr: Option<ExprId>) -> R<T> {
    let size = size.and_then(|n| u64::try_from(n).ok()).unwrap_or(u64::MAX);
    Err(Halt::Decline(DeclineReason::ResourceLimit {
        expr,
        stop: ResourceStop::TooLarge { what, size },
    }))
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

/// The members of a static set, or none for a value that is no set
pub(crate) fn members(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Set(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

/// The parts of a static tuple, or none for a value that is no tuple
pub(crate) fn tuple_parts(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Seq(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

/// The integer `v` is, when known
pub(crate) fn static_int(v: &CoreVal) -> Option<i32> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Int(i) => Some(i),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// Whether the model value `x` is typed (`A_1`), which TLC compares with a value of another
/// kind only to fail: none where that is known only at run time
pub(crate) fn model_member(x: &CoreVal, typed_models: bool) -> Option<bool> {
    match x {
        CoreVal::Static(c) => match c.node() {
            Node::Model(m) => Some(m.model_type().is_some()),
            _ => None,
        },
        CoreVal::Dynamic(..) if typed_models => None,
        CoreVal::Dynamic(..) => Some(false),
    }
}

impl Spec<'_> {
    /// TLC's error `cause` raised here, as the halt that ends the path
    fn raise(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> Halt {
        let site = self.site(cause, label, expr);
        Halt::Fails(Fails::Raise(site))
    }
}

/// The text of a static string, or none for a value that is no string
pub(crate) fn static_str(v: &CanonValue) -> Option<String> {
    match v.node() {
        Node::Str(s) => Some(Reader.str_text(s).to_owned()),
        _ => None,
    }
}
