//! One dependency analysis for every decision that depends on what an evaluation may do beyond
//! computing its value: [`Analysis`] gives each operator, expression and bound environment the
//! [`Uses`] of the runtime operators it reaches, from each one's catalog effect
//! ([`Uses`]), and [`ExecutionPlan`] groups them by the phase of the check that
//! evaluates them, once startup has resolved the PROPERTIES
//!
//! The analysis follows calls, operators passed as arguments, LET definitions, LAMBDAs and,
//! in an environment, unevaluated arguments and operator closures. A captured value that still
//! holds a lazy set or function, whose expression the environment no longer names, counts as
//! reaching everything

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

pub(crate) use warpspec_sema::builtin::Uses;
use warpspec_sema::builtin::{GetKey, Replay};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, Literal, Names, OpDef, OpId};
use warpspec_sema::plan::CfgOp;

use crate::eval::{Binding, Closure, Env, Frame, Machine, NAMED_PREFIX};
use crate::load::Program;
use crate::startup::ResolvedChecks;

/// How the evaluations of a phase reach TLC's registers
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Registers {
    /// Each numbered register reached: those reached only as a counter,
    /// `TLCSet(k, TLCGet(k) + n)` for a literal `k` and a literal natural `n`, and those reached
    /// any other way
    Known {
        counted: BTreeSet<i64>,
        other: BTreeSet<i64>,
    },
    /// A register the analysis cannot name: a computed key, a named register, every register at
    /// once, or a Java override that reaches the registers
    Any,
}

impl Default for Registers {
    fn default() -> Self {
        Self::Known {
            counted: BTreeSet::new(),
            other: BTreeSet::new(),
        }
    }
}

impl Registers {
    fn counted(k: i64) -> Self {
        Self::Known {
            counted: BTreeSet::from([k]),
            other: BTreeSet::new(),
        }
    }

    fn other(k: i64) -> Self {
        Self::Known {
            counted: BTreeSet::new(),
            other: BTreeSet::from([k]),
        }
    }

    /// The registers counted and never reached another way: whatever order evaluations bump
    /// them in, each ends with the same value, and no evaluation sees one in between
    pub(crate) fn counters(&self) -> Vec<i64> {
        match self {
            Self::Known { counted, other } => counted.difference(other).copied().collect(),
            Self::Any => Vec::new(),
        }
    }

    /// The registers `e` reaches itself, apart from its children and the operators it calls
    fn own(e: &Expr, names: &Names) -> Self {
        match &e.kind {
            ExprKind::Builtin(b, args)
                if matches!(
                    b.facts().replay(),
                    Replay::ReadRegister | Replay::WriteRegister
                ) =>
            {
                match args.first().map(|a| &a.kind) {
                    Some(ExprKind::Lit(Literal::Int(k))) => Self::other(*k),
                    // TLC's search counters and settings and `"exit"`, which name no register
                    Some(ExprKind::Lit(Literal::Str(s)))
                        if !names.text(*s).starts_with(NAMED_PREFIX)
                            && !names.text(*s).starts_with("all") =>
                    {
                        Self::default()
                    }
                    _ => Self::Any,
                }
            }
            ExprKind::Builtin(b, _)
                if b.facts()
                    .uses()
                    .any_of(Uses::READS_REGISTERS.with(Uses::WRITES_REGISTERS)) =>
            {
                Self::Any
            }
            _ => Self::default(),
        }
    }
}

/// The register `e` bumps where it is `TLCSet(k, TLCGet(k) + n)` or `TLCSet(k, n + TLCGet(k))`
/// for a literal `k` and a literal natural `n`: its read only feeds its own write, and bumps
/// of naturals give one total in every order
fn increment(e: &Expr) -> Option<i64> {
    let ExprKind::Builtin(BuiltinId::TlcSet, args) = &e.kind else {
        return None;
    };
    let [key, value] = args.as_slice() else {
        return None;
    };
    let ExprKind::Lit(Literal::Int(k)) = key.kind else {
        return None;
    };
    let ExprKind::Builtin(BuiltinId::Plus, sum) = &value.kind else {
        return None;
    };
    let [a, b] = sum.as_slice() else {
        return None;
    };
    let read = |x: &Expr| match &x.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, get) => {
            matches!(get.as_slice(), [j] if matches!(j.kind, ExprKind::Lit(Literal::Int(j)) if j == k))
        }
        _ => false,
    };
    let natural = |x: &Expr| matches!(x.kind, ExprKind::Lit(Literal::Int(n)) if n >= 0);
    ((read(a) && natural(b)) || (natural(a) && read(b))).then_some(k)
}

/// A summary the analysis joins over everything an evaluation reaches
trait Summary: Clone + Default + PartialEq {
    /// What the analysis cannot see into reaches
    const TOP: Self;

    fn join(self, other: Self) -> Self;
}

impl Summary for Uses {
    const TOP: Self = Self::ALL;

    fn join(self, other: Self) -> Self {
        self.with(other)
    }
}

impl Summary for Registers {
    const TOP: Self = Self::Any;

    fn join(self, other: Self) -> Self {
        match (self, other) {
            (
                Self::Known { counted, other },
                Self::Known {
                    counted: c,
                    other: o,
                },
            ) => Self::Known {
                counted: counted.union(&c).copied().collect(),
                other: other.union(&o).copied().collect(),
            },
            _ => Self::Any,
        }
    }
}

/// Each operator's [`Uses`] and [`Registers`], through every operator it calls or passes on
pub(crate) struct Analysis {
    ops: Vec<Uses>,
    regs: Vec<Registers>,
    names: Names,
}

impl Analysis {
    /// The analysis of the operators `ops`, whose string literals `names` holds
    pub(crate) fn new(ops: &[OpDef], names: &Names) -> Self {
        Self::beyond(ops, names, |_| false)
    }

    /// The analysis of `prog`'s operators once startup computed its definitions: a use of one
    /// whose value TLC keeps reads that value and does nothing its body does
    pub(crate) fn after_startup(prog: &Program) -> Self {
        Self::beyond(prog.hir.ops.as_slice(), &prog.uses.names, |id| {
            prog.cache(id).holds_value()
        })
    }

    /// The analysis of `ops`, where those `held` do nothing
    fn beyond(ops: &[OpDef], names: &Names, held: impl Fn(OpId) -> bool) -> Self {
        let held: Vec<bool> = (0..ops.len()).map(|i| held(OpId::from_index(i))).collect();
        let mut analysis = Self {
            ops: vec![Uses::NONE; ops.len()],
            regs: vec![Registers::default(); ops.len()],
            names: names.clone(),
        };
        // the summaries only grow, so the walk ends once a pass changes none
        loop {
            let mut changed = false;
            for (i, op) in ops.iter().enumerate().filter(|(i, _)| !held[*i]) {
                let uses = analysis.ops[i].with(analysis.expr(&op.body));
                let regs = analysis.regs[i].clone().join(analysis.registers(&op.body));
                if uses != analysis.ops[i] || regs != analysis.regs[i] {
                    analysis.ops[i] = uses;
                    analysis.regs[i] = regs;
                    changed = true;
                }
            }
            if !changed {
                return analysis;
            }
        }
    }

    /// What calling operator `id` may do
    pub(crate) fn op(&self, id: OpId) -> Uses {
        self.ops[id.index()]
    }

    /// What evaluating `e` may do
    pub(crate) fn expr(&self, e: &Expr) -> Uses {
        self.in_scope(e, &None)
    }

    fn in_scope(&self, e: &Expr, env: &Env<'_>) -> Uses {
        let numbered = |key: &Expr| match key.kind {
            ExprKind::Lit(Literal::Int(_)) => true,
            // startup has already bound quantified property parameters to concrete values
            ExprKind::Local(slot) if env.is_some() => matches!(
                crate::eval::lookup(env, slot).0,
                Binding::Val(crate::value::Value::Int(_))
            ),
            _ => false,
        };
        let own = match &e.kind {
            ExprKind::Builtin(b, args) if b.facts().replay() == Replay::ReadRegister => {
                match args.as_slice() {
                    [key] if numbered(key) => GetKey::Numbered.reads(),
                    [
                        Expr {
                            kind: ExprKind::Lit(Literal::Str(s)),
                            ..
                        },
                    ] => GetKey::literal(self.names.text(*s))
                        .unwrap_or(GetKey::Other)
                        .reads(),
                    _ => b.facts().uses(),
                }
            }
            ExprKind::Builtin(bi, _) => bi.facts().uses(),
            ExprKind::Call(id, _) | ExprKind::OpRef(id) => self.ops[id.index()],
            _ => Uses::NONE,
        };
        let mut uses = own;
        // a nested binder changes the local slots, so its keys remain computed
        let child_env = match e.kind {
            ExprKind::Lambda(_)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Except(..) => &None,
            _ => env,
        };
        e.each_child(&mut |c| uses = uses.with(self.in_scope(c, child_env)));
        uses
    }

    /// The registers evaluating `e` may reach
    pub(crate) fn registers(&self, e: &Expr) -> Registers {
        // a counter's children are literals and its own read, which reach nothing more
        if let Some(k) = increment(e) {
            return Registers::counted(k);
        }
        let own = Registers::own(e, &self.names);
        let mut regs = match &e.kind {
            ExprKind::Call(id, _) | ExprKind::OpRef(id) => own.join(self.regs[id.index()].clone()),
            _ => own,
        };
        e.each_child(&mut |c| regs = std::mem::take(&mut regs).join(self.registers(c)));
        regs
    }

    /// What evaluating `e` in the environment `env` may do: `e` and whatever the environment
    /// still holds unevaluated
    pub(crate) fn scoped(&self, e: &Expr, env: &Env<'_>) -> Uses {
        self.in_scope(e, env).with(self.env(env))
    }

    /// The registers evaluating `e` in the environment `env` may reach
    pub(crate) fn scoped_registers(&self, e: &Expr, env: &Env<'_>) -> Registers {
        let mut seen = HashSet::new();
        let walk = Walk {
            expr: &|e| self.registers(e),
            op: &|id| self.regs[id.index()].clone(),
        };
        self.registers(e).join(walk.frames(env, &mut seen))
    }

    /// What the unevaluated arguments, operator closures and captured values of `env` may do
    pub(crate) fn env(&self, env: &Env<'_>) -> Uses {
        let mut seen = HashSet::new();
        let walk = Walk {
            expr: &|e| self.expr(e),
            op: &|id| self.op(id),
        };
        walk.frames(env, &mut seen)
    }
}

/// A walk of an environment's frames for one summary of what an expression or operator reaches
struct Walk<'a, T> {
    expr: &'a dyn Fn(&Expr) -> T,
    op: &'a dyn Fn(OpId) -> T,
}

impl<T: Summary> Walk<'_, T> {
    fn frames(&self, env: &Env<'_>, seen: &mut HashSet<*const Frame<'static>>) -> T {
        let mut summary = T::default();
        let mut at = env.clone();
        while let Some(frame) = at {
            if !seen.insert(Rc::as_ptr(&frame).cast()) {
                break;
            }
            for slot in &frame.slots {
                summary = summary.join(self.binding(slot, seen));
            }
            at = frame.next.clone();
        }
        summary
    }

    fn binding(&self, b: &Binding<'_>, seen: &mut HashSet<*const Frame<'static>>) -> T {
        match b {
            Binding::Val(v) if warpspec_tlc_value::order::stamp(v).holds_lazy() => T::TOP,
            Binding::Val(_) => T::default(),
            Binding::Thunk(e, env) | Binding::Arg(e, env, _) => {
                (self.expr)(e).join(self.frames(env, seen))
            }
            Binding::Op(Closure::Global(id)) => (self.op)(*id),
            Binding::Op(Closure::Undefined) => T::default(),
            Binding::Op(Closure::Lambda(l, env)) => {
                (self.expr)(&l.body).join(self.frames(env, seen))
            }
            Binding::Op(Closure::Let(d, frame)) => {
                (self.expr)(&d.body).join(self.frames(&Some(frame.clone()), seen))
            }
            Binding::Let(d, _, _) => (self.expr)(&d.body),
        }
    }
}

/// What each phase of a check from the search on may do, from the expressions startup
/// resolved it to evaluate. The ASSUMEs are not among them: they run once before the search,
/// so nothing they do makes a later evaluation see another value than the search's saw
#[derive(Clone, Debug, Default)]
pub(crate) struct ExecutionPlan {
    /// Initial predicates, which a diagnostic expansion of Next does not repeat
    initial: Uses,
    /// Next, the constraints, fingerprints, invariants and action properties
    pub successors: Uses,
    /// What `successors` evaluates of the spec's own: a `_POSSIBLE` predicate without the
    /// operator that counts it
    own: Uses,
    /// What counting the `_POSSIBLE` predicates does, which reads one register nothing else of
    /// the check writes
    counting: Uses,
    /// What the liveness graph evaluates: the temporal PROPERTIES and the fairness
    pub temporal: Uses,
    /// What trace recovery evaluates again: Init and Next, the constraints that keep their
    /// states, and the VIEW and SYMMETRY their fingerprints come from
    pub recovery: Uses,
    /// What runs once the search ends: the ALIAS, the POSTCONDITIONs and the `_POSSIBLE` checks
    pub finalizers: Uses,
    /// Numbered registers used only as counters in unordered rows ([`Registers::counters`])
    pub counters: Vec<i64>,
}

/// How the search answers an evaluation TLC's liveness step repeats
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Repeats {
    /// Again, with its effects and under the run's state by then
    Evaluated,
    /// With the value it gave the first time on the same states, as Next, the successor checks
    /// and the temporal predicates compute nothing but a value from the states they read
    Recorded,
}

/// Why the interpreter cannot run a phase as TLC does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlanRefusal {
    /// TLC expands the state a liveness error was raised on again, only to rebuild a call
    /// stack, and that expansion may fail where the search's did not
    DiagnosticExpansion,
    /// TLC evaluates the temporal PROPERTIES again on a safety-temporal trace to name the
    /// violated one, and that evaluation may print, write or see other values
    PropertyNaming,
    /// TLC runs Init, Next and the tableau again to recover a trace the check does not walk
    /// live, and that walk may print, write or see other values
    Recovery,
    /// After a stop, TLC reports a finite counterexample its liveness step meets as a second
    /// error, whose trace, ALIAS and POSTCONDITIONs the check does not evaluate
    SecondReport,
}

impl std::fmt::Display for PlanRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::DiagnosticExpansion => {
                "TLC's second expansion of the state a liveness error was raised on, where Next \
                 or a successor check reads what can change after the search and may fail where \
                 the search did not"
            }
            Self::PropertyNaming => {
                "a safety-temporal violation of a property whose evaluation TLC repeats to name \
                 the violated property, where that evaluation prints, writes or can see other \
                 values"
            }
            Self::Recovery => {
                "trace recovery the check does not walk live, where TLC's walk of Init, Next and \
                 the tableau prints, writes or can see other values"
            }
            Self::SecondReport => {
                "a safety-temporal violation the liveness step met after the search stopped, \
                 which TLC reports as a second error, where recovering its trace or evaluating \
                 the temporal PROPERTIES, the ALIAS or a POSTCONDITION on it prints or writes"
            }
        })
    }
}

impl ExecutionPlan {
    /// The plan of the check on `m` once startup decided its constraints and resolved its
    /// PROPERTIES to `props`
    pub(crate) fn new(m: &Machine<'_>, props: &ResolvedChecks<'_>) -> Self {
        let prog = m.prog;
        let a = &prog.uses;
        let plan = &prog.plan;
        let successor_checks = || props.invariants.iter().chain(&props.action_props);
        let all =
            |es: &mut dyn Iterator<Item = &Expr>| es.fold(Uses::NONE, |u, e| u.with(a.expr(e)));
        // the search evaluates everything trace recovery does: Init, Next, both kinds of
        // constraint, and the VIEW and SYMMETRY its fingerprints come from
        let initial = all(&mut plan.init.iter()).with(
            props
                .init_props
                .iter()
                .fold(Uses::NONE, |u, p| u.with(a.scoped(p.expr, &p.env))),
        );
        let checks = successor_checks().fold(Uses::NONE, |u, p| u.with(a.scoped(p.expr, &p.env)));
        let successors = all(&mut m.successor_reads()).with(checks);
        let predicates = m.tracked_predicates().map(|(_, predicate)| predicate);
        let own = all(&mut m.deciding_reads().chain(predicates)).with(checks);
        let counting = m
            .tracked_predicates()
            .fold(Uses::NONE, |u, (track, _)| u.with(a.op(track)));
        let temporal = props
            .temporal
            .iter()
            .fold(all(&mut plan.fairness.iter()), |u, t| {
                u.with(a.scoped(t.expr, &t.env))
            });
        let recovery = all(&mut m.recovery_reads());
        // Init can seed a counter but never runs inside a successor or revisit row
        let unscoped = m
            .successor_reads()
            .chain(&plan.fairness)
            .fold(Registers::default(), |r, e| r.join(a.registers(e)));
        // what the ALIAS that labels a graph's nodes does with a register is seen row by row
        let unscoped = match prog.node_alias().and_then(CfgOp::op) {
            Some(alias) => unscoped.join(a.regs[alias.index()].clone()),
            None => unscoped,
        };
        let registers = successor_checks()
            .map(|p| (p.expr, &p.env))
            .chain(props.temporal.iter().map(|t| (t.expr, &t.env)))
            .fold(unscoped, |r, (e, env)| r.join(a.scoped_registers(e, env)));
        // a finalizer name that defines nothing is seen into no further
        let finalizers = crate::finalize::Finalizers::resolved_roots(prog)
            .map_or(Uses::ALL, |roots| all(&mut roots.into_iter()));
        Self {
            initial,
            successors,
            own,
            counting,
            temporal,
            recovery,
            finalizers,
            counters: registers.counters(),
        }
    }

    /// Whether the startup register image suffices for the entire witness
    pub(crate) fn verification(&self) -> crate::eval::Deferral {
        use crate::eval::Deferral;
        if self
            .initial
            .with(self.successors)
            .with(self.temporal)
            .any_of(Uses::WRITES_REGISTERS)
        {
            Deferral::Verification
        } else {
            Deferral::FixedRegisters
        }
    }

    /// How the liveness step may answer what it repeats
    pub(crate) fn repeats(&self) -> Repeats {
        match self.successors.with(self.temporal).is_pure() {
            true => Repeats::Recorded,
            false => Repeats::Evaluated,
        }
    }

    /// What every phase may do
    fn all_phases(&self) -> Uses {
        self.initial
            .with(self.successors)
            .with(self.own)
            .with(self.temporal)
            .with(self.recovery)
            .with(self.finalizers)
    }

    /// Whether `uses`, evaluated again after the search, can see values other than the
    /// search's evaluation saw: it draws or reads the host or context, or reads registers that
    /// `writes` can change
    fn may_differ(&self, uses: Uses, writes: Uses) -> bool {
        uses.varies()
            || (uses.any_of(Uses::READS_REGISTERS) && writes.any_of(Uses::WRITES_REGISTERS))
    }

    /// TLC expands the state a liveness error was raised on again after it printed the trace
    /// and ran the finalizers, only to rebuild a call stack. What that expansion prints is not
    /// part of the answer, but it can fail where the search's did not, and change TLC's exit,
    /// where Next or a successor check reads what an evaluation since can change. Counting a
    /// `_POSSIBLE` predicate again adds to the count it kept, which no evaluation fails on
    /// unless the spec writes registers itself
    pub(crate) fn diagnostic_expansion(&self) -> Result<(), PlanRefusal> {
        // the diagnostic retry expands the same state at the same level, unlike
        // counterexample recovery. Other reads can change after expansion, trace
        // recovery, the tableau and the finalizers
        let own = self.own.without(Uses::LEVEL);
        let spec = (self.initial)
            .with(self.own)
            .with(self.temporal)
            .with(self.finalizers);
        match self.may_differ(own, self.all_phases()) || self.may_differ(self.counting, spec) {
            true => Err(PlanRefusal::DiagnosticExpansion),
            false => Ok(()),
        }
    }

    /// TLC evaluates the temporal PROPERTIES again on a safety-temporal trace to name the
    /// violated ones, which the check repeats with no effect
    pub(crate) fn property_naming(&self) -> Result<(), PlanRefusal> {
        match self.temporal.observable() || self.may_differ(self.temporal, self.all_phases()) {
            true => Err(PlanRefusal::PropertyNaming),
            false => Ok(()),
        }
    }

    /// TLC's report of a finite counterexample after a stop recovers its trace, names the
    /// property and evaluates the ALIAS and the POSTCONDITIONs on it. The first error keeps the
    /// exit, and an error of the report is dropped, so only its effects can change the answer
    pub(crate) fn second_report(&self) -> Result<(), PlanRefusal> {
        self.property_naming()?;
        match self.recovery.with(self.finalizers).observable() {
            true => Err(PlanRefusal::SecondReport),
            false => Ok(()),
        }
    }

    /// TLC recovers a counterexample by running Init, Next and the tableau again; where the
    /// check does not walk that recovery live, it can only stand for TLC's when the walk does
    /// nothing observable and sees the values the search saw
    pub(crate) fn unwalked_recovery(&self) -> Result<(), PlanRefusal> {
        let walk = self.recovery.with(self.temporal);
        match walk.observable() || self.may_differ(walk, self.all_phases()) {
            true => Err(PlanRefusal::Recovery),
            false => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_retry_of_the_same_expansion_preserves_the_level() {
        let plan = ExecutionPlan {
            own: Uses::LEVEL,
            recovery: Uses::LEVEL,
            ..ExecutionPlan::default()
        };
        assert_eq!(plan.diagnostic_expansion(), Ok(()));
        assert_eq!(plan.unwalked_recovery(), Err(PlanRefusal::Recovery));
        let mixed = ExecutionPlan {
            own: Uses::LEVEL.with(Uses::CONTEXT),
            ..plan
        };
        assert_eq!(
            mixed.diagnostic_expansion(),
            Err(PlanRefusal::DiagnosticExpansion)
        );
    }

    #[test]
    fn only_pure_successors_and_predicates_repeat_their_values() {
        assert_eq!(ExecutionPlan::default().repeats(), Repeats::Recorded);
        for uses in [
            Uses::PRINTS,
            Uses::READS_REGISTERS,
            Uses::WRITES_REGISTERS,
            Uses::DRAWS,
            Uses::READS_HOST,
            Uses::NAMES,
            Uses::CONTEXT,
            Uses::TRACE,
            Uses::LEVEL,
            Uses::ACTION,
            Uses::COUNTERS,
        ] {
            let successors = ExecutionPlan {
                successors: uses,
                ..ExecutionPlan::default()
            };
            let temporal = ExecutionPlan {
                temporal: uses,
                ..ExecutionPlan::default()
            };
            assert_eq!(successors.repeats(), Repeats::Evaluated, "{uses:?}");
            assert_eq!(temporal.repeats(), Repeats::Evaluated, "{uses:?}");
        }
    }

    #[test]
    fn a_register_read_differs_only_where_some_phase_writes_one() {
        let reads = ExecutionPlan {
            own: Uses::READS_REGISTERS,
            ..ExecutionPlan::default()
        };
        assert_eq!(reads.diagnostic_expansion(), Ok(()));
        let aliased = ExecutionPlan {
            finalizers: Uses::WRITES_REGISTERS,
            ..reads
        };
        assert_eq!(
            aliased.diagnostic_expansion(),
            Err(PlanRefusal::DiagnosticExpansion)
        );
        // a successor that writes the register it reads sees its own write on the second
        // expansion
        let both = Uses::READS_REGISTERS.with(Uses::WRITES_REGISTERS);
        let searched = ExecutionPlan {
            own: both,
            ..ExecutionPlan::default()
        };
        assert_eq!(
            searched.diagnostic_expansion(),
            Err(PlanRefusal::DiagnosticExpansion)
        );
        // counting a `_POSSIBLE` predicate reads only what counting wrote
        let counted = ExecutionPlan {
            counting: both,
            successors: both,
            recovery: both,
            ..ExecutionPlan::default()
        };
        assert_eq!(counted.diagnostic_expansion(), Ok(()));
        let shared = ExecutionPlan {
            own: Uses::WRITES_REGISTERS,
            ..counted
        };
        assert_eq!(
            shared.diagnostic_expansion(),
            Err(PlanRefusal::DiagnosticExpansion)
        );
        let naming = ExecutionPlan {
            temporal: Uses::READS_REGISTERS,
            ..ExecutionPlan::default()
        };
        assert_eq!(naming.property_naming(), Ok(()));
        let written = ExecutionPlan {
            successors: Uses::WRITES_REGISTERS,
            ..naming
        };
        assert_eq!(written.property_naming(), Err(PlanRefusal::PropertyNaming));
        let printing = ExecutionPlan {
            recovery: Uses::PRINTS,
            ..ExecutionPlan::default()
        };
        assert_eq!(printing.unwalked_recovery(), Err(PlanRefusal::Recovery));
        assert_eq!(ExecutionPlan::default().unwalked_recovery(), Ok(()));
    }
}
