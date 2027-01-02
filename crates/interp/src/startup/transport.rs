//! The plan a search hands its workers, so none of them resolves the cfg again
//!
//! [`WorkerPlan::freeze`] refuses, before any worker starts, a plan another machine cannot hold
//! exactly as the coordinator does, and the search then runs on one thread. Each worker takes
//! the plan over ([`WorkerPlan::install`]) and projects what it then holds, which must be the
//! [`PlanProjection`] the coordinator took of its own checks

use std::collections::HashMap;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::ops::Range;
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::hir::{Expr, ExprId, ExprKind, Lambda, LetDef};
use warpspec_sema::startup::TemporalTest;
use warpspec_tableau::frontend::AtomKind;

use super::checks::{ActiveList, ResolvedChecks, ScopedProp, ScopedTemporal};
use super::frozen::{
    Encoded, Encoding, Freezer, FrozenArgs, FrozenAtom, FrozenAtoms, FrozenBinding, FrozenCheck,
    FrozenOperator, FrozenRun, FrozenScope, visit_program,
};
use crate::action::{LabelArgs, split::Planned};
use crate::check::Permutations;
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Env, Frame, Machine, Memo};
use crate::live::Atom;
use crate::load::FrozenProgram;
use crate::par::decode_value;
use crate::snapshot::FrozenPermutation;
use crate::value::{self, Value};

/// Why the checks startup resolved stay on the machine that resolved them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TransportRefusal {
    /// The strings' order is not known, so they have no rank
    InternOrder,
    /// A captured value holds a closure by its place in this machine's arena
    ClosureHandle,
    /// A scope is inside an entry of a recursive function being built
    FunctionEntry,
    /// A captured value holds a string without a rank
    UnrankedString,
    /// A captured value is a union a constant definition shares, whose sharing a copy loses
    SharedUnion,
    /// Startup left no split of Next
    ActionSplit,
    /// A member of the SYMMETRY group moves a string without a rank
    Permutation,
}

/// The strings startup ranked, as a count and a digest
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ranks {
    count: usize,
    digest: u64,
}

impl Ranks {
    fn of<S: AsRef<str>>(names: &[S]) -> Self {
        let names: Vec<&str> = names.iter().map(S::as_ref).collect();
        Self {
            count: names.len(),
            digest: BuildHasherDefault::<DefaultHasher>::default().hash_one(names),
        }
    }
}

/// What the checks, atoms and actions on one machine are, apart from the values they captured:
/// the order and ids of the checks, each action's slot, the atoms the schedule numbers with
/// their guards, the group's moves by rank and the strings the ranks name
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PlanProjection {
    run: FrozenRun<()>,
    reads: Option<FrozenAtoms>,
    permutations: Vec<FrozenPermutation>,
    ranks: Ranks,
}

/// The temporal atoms a worker may read ahead, in the order their schedule numbers them
#[derive(Clone, Copy)]
pub(crate) struct ReadAtoms<'a, 'p> {
    pub(crate) state: &'a [Atom<'p>],
    pub(crate) step: &'a [Atom<'p>],
}

/// The resolved checks as every worker of a pool takes them over
pub(crate) struct WorkerPlan {
    buf: Vec<u8>,
    run: FrozenRun<Encoded>,
    reads: Option<FrozenAtoms>,
    permutations: Vec<FrozenPermutation>,
    /// What each worker must hold once it took the plan over
    expected: PlanProjection,
}

/// What a machine checks, once a [`WorkerPlan`] is installed on it
pub(crate) struct Installed<'p> {
    pub(crate) checks: ResolvedChecks<'p>,
    pub(crate) perms: Permutations,
    /// The state and step atoms to read ahead
    pub(crate) reads: Option<(Vec<Atom<'p>>, Vec<Atom<'p>>)>,
}

impl WorkerPlan {
    /// Freezes what `m` checks, or says why only `m` can check it
    pub(crate) fn freeze(
        m: &Machine<'_>,
        checks: &ResolvedChecks<'_>,
        perms: &Permutations,
        reads: Option<ReadAtoms<'_, '_>>,
    ) -> Result<Self, TransportRefusal> {
        let interner = &m.prog.interner;
        if !interner.can_snapshot_order() {
            return Err(TransportRefusal::InternOrder);
        }
        let names = interner.names();
        let mut f = Freezer::new(m, names.len());
        let reads = reads.map(|r| f.atoms(r.state, r.step));
        let (run, Encoding { buf, local }) =
            f.finish(checks).ok_or(TransportRefusal::ActionSplit)?;
        if let Some(why) = local {
            return Err(why);
        }
        let permutations = perms
            .moves()
            .map(|p| FrozenPermutation::freeze(&p, &names))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| TransportRefusal::Permutation)?;
        let expected = PlanProjection {
            run: run.shape(),
            reads: reads.clone(),
            permutations: permutations.clone(),
            ranks: Ranks::of(&names),
        };
        Ok(Self {
            buf,
            run,
            reads,
            permutations,
            expected,
        })
    }

    /// Gives `m`, a machine over the same program that thawed the coordinator's store, the
    /// constraints and actions of the plan, and returns the rest. An error where `m` then holds
    /// another plan than the coordinator froze
    pub(crate) fn install<'p>(&self, m: &Machine<'p>) -> R<Installed<'p>> {
        let names = m.prog.interner.names();
        let atoms: Vec<_> = names.iter().map(|n| m.prog.interner.atom(n)).collect();
        let nodes = Nodes::of(m.prog.frozen(), &self.run, self.reads.as_ref());
        let value = |range: &Encoded| -> R<Value> {
            let bytes = range
                .as_ref()
                .and_then(|r: &Range<usize>| self.buf.get(r.clone()));
            let bytes = bytes.ok_or_else(|| mismatch("a captured value"))?;
            let v = decode_value(bytes, &atoms, &m.prog.interner, m.budget())?;
            value::clear_inline_sources(&v);
            Ok(v)
        };
        let mut scopes: Vec<Rc<Frame<'p>>> = Vec::with_capacity(self.run.frames.len());
        for frame in &self.run.frames {
            let thaw = Thaw {
                nodes: &nodes,
                frames: &scopes,
            };
            let slots = frame.slots.iter().map(|b| thaw.binding(b, &value));
            let slots = slots.collect::<R<Vec<_>>>()?;
            let next = thaw.scope(frame.next)?;
            scopes.push(Rc::new(Frame::new(slots, next)));
        }
        let thaw = Thaw {
            nodes: &nodes,
            frames: &scopes,
        };
        let mut checks = ResolvedChecks::default();
        thaw.checks(&self.run.invariants, &mut checks.invariants)?;
        thaw.checks(&self.run.init, &mut checks.init_props)?;
        thaw.checks(&self.run.action, &mut checks.action_props)?;
        for t in &self.run.temporal {
            checks.temporal.push(ScopedTemporal {
                property: t.source.property.clone(),
                expr: nodes.expr(t.expr)?,
                env: thaw.scope(t.scope)?,
            });
        }
        checks.schedule.clone_from(&self.run.schedule);
        m.activate_constraints(Arc::clone(&self.run.constraints));
        let actions = self.run.actions.iter().map(|a| {
            let args = match &a.args {
                FrozenArgs::None => None,
                FrozenArgs::Values(xs) => {
                    let xs = xs.iter().map(value).collect::<R<Vec<_>>>()?;
                    Some(LabelArgs::Values(xs.into()))
                }
                FrozenArgs::Operator(s) => Some(LabelArgs::WithOperator(Rc::from(s.as_str()))),
            };
            let (pred, env) = (nodes.expr(a.expr)?, thaw.scope(a.scope)?);
            Ok(Planned::thawed(
                pred,
                env,
                (&a.name, a.naming),
                args,
                a.split,
            ))
        });
        m.install_actions(actions.collect::<R<_>>()?)?;
        let thaw_atoms = |atoms: &[FrozenAtom]| -> R<Vec<Atom<'p>>> {
            atoms.iter().map(|a| thaw.atom(a)).collect()
        };
        let reads = self
            .reads
            .as_ref()
            .map(|r| -> R<_> { Ok((thaw_atoms(&r.state)?, thaw_atoms(&r.step)?)) });
        let moves = self.permutations.iter().map(|p| p.thaw(&atoms));
        let moves = moves
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| mismatch("the SYMMETRY group"))?;
        let installed = Installed {
            checks,
            perms: Permutations::thawed(moves.into_iter()),
            reads: reads.transpose()?,
        };
        self.verify(m, &names, &installed)?;
        Ok(installed)
    }

    fn verify(&self, m: &Machine<'_>, names: &[String], installed: &Installed<'_>) -> R<()> {
        let ranked = names.get(..self.expected.ranks.count);
        let ranked = ranked.ok_or_else(|| mismatch("the ranked strings"))?;
        let reads = (installed.reads.as_ref()).map(|(state, step)| ReadAtoms { state, step });
        let held = Self::freeze(m, &installed.checks, &installed.perms, reads)
            .map_err(|_| mismatch("the captured values"))?;
        let held = PlanProjection {
            ranks: Ranks::of(ranked),
            ..held.expected
        };
        if held != self.expected {
            return Err(mismatch("the checks"));
        }
        Ok(())
    }
}

/// A worker that holds another plan than the coordinator froze starts no search
fn mismatch(what: &str) -> Fault {
    Fault::Internal(format!(
        "a search worker thawed another plan than startup resolved: {what}"
    ))
}

/// The nodes of a program a frozen plan names, by id
struct Nodes<'p> {
    exprs: HashMap<ExprId, &'p Expr>,
    defs: HashMap<ExprId, &'p LetDef>,
    lambdas: HashMap<ExprId, &'p Lambda>,
}

impl<'p> Nodes<'p> {
    fn of(
        program: &'p FrozenProgram,
        run: &FrozenRun<Encoded>,
        reads: Option<&FrozenAtoms>,
    ) -> Self {
        let mut wanted = Wanted::default();
        wanted.run(run);
        if let Some(reads) = reads {
            wanted.atoms(&reads.state);
            wanted.atoms(&reads.step);
        }
        let mut nodes = Self {
            exprs: HashMap::new(),
            defs: HashMap::new(),
            lambdas: HashMap::new(),
        };
        if wanted.0.is_empty() {
            return nodes;
        }
        visit_program(program, &mut |e| {
            if wanted.0.contains(&e.id()) {
                nodes.exprs.insert(e.id(), e);
            }
            match &e.kind {
                ExprKind::Let(group, _) => {
                    for d in &group.defs {
                        if wanted.0.contains(&d.body.id()) {
                            nodes.defs.insert(d.body.id(), d);
                        }
                    }
                }
                ExprKind::Lambda(l) if wanted.0.contains(&l.body.id()) => {
                    nodes.lambdas.insert(l.body.id(), l);
                }
                _ => {}
            }
        });
        nodes
    }

    fn expr(&self, id: ExprId) -> R<&'p Expr> {
        let found = self.exprs.get(&id).copied();
        found.ok_or_else(|| mismatch("an expression"))
    }

    fn def(&self, id: ExprId) -> R<&'p LetDef> {
        let found = self.defs.get(&id).copied();
        found.ok_or_else(|| mismatch("a LET definition"))
    }

    fn lambda(&self, id: ExprId) -> R<&'p Lambda> {
        let found = self.lambdas.get(&id).copied();
        found.ok_or_else(|| mismatch("a LAMBDA"))
    }
}

/// The ids a plan names
#[derive(Default)]
struct Wanted(std::collections::HashSet<ExprId>);

impl Wanted {
    fn run(&mut self, run: &FrozenRun<Encoded>) {
        let checks = [&run.invariants, &run.init, &run.action, &run.temporal];
        self.0.extend(checks.into_iter().flatten().map(|c| c.expr));
        self.0.extend(run.actions.iter().map(|a| a.expr));
        for slot in run.frames.iter().flat_map(|f| &f.slots) {
            match slot {
                FrozenBinding::Thunk(e, _)
                | FrozenBinding::Argument(e, _)
                | FrozenBinding::Definition(e, _)
                | FrozenBinding::Operator(
                    FrozenOperator::Lambda(e, _) | FrozenOperator::Let(e, _),
                ) => {
                    self.0.insert(*e);
                }
                FrozenBinding::Value(_)
                | FrozenBinding::Operator(FrozenOperator::Global(_) | FrozenOperator::Undefined) => {
                }
            }
        }
    }

    fn atoms(&mut self, atoms: &[FrozenAtom]) {
        for a in atoms {
            match a.test {
                TemporalTest::Pred(e) | TemporalTest::Bare(e) => {
                    self.0.insert(e);
                }
                TemporalTest::Enabled { act, sub }
                | TemporalTest::Angle { act, sub, .. }
                | TemporalTest::Square { act, sub }
                | TemporalTest::Implied { act, sub } => self.0.extend([act, sub]),
            }
        }
    }
}

/// Rebuilds scopes over the frames thawed so far
struct Thaw<'a, 'p> {
    nodes: &'a Nodes<'p>,
    frames: &'a [Rc<Frame<'p>>],
}

impl<'p> Thaw<'_, 'p> {
    fn scope(&self, scope: FrozenScope) -> R<Env<'p>> {
        let frame = |id: super::frozen::FrameId| self.frames.get(id.0).cloned();
        scope
            .map(|id| frame(id).ok_or_else(|| mismatch("a captured scope")))
            .transpose()
    }

    fn binding(
        &self,
        b: &FrozenBinding<Encoded>,
        value: &impl Fn(&Encoded) -> R<Value>,
    ) -> R<Binding<'p>> {
        let nodes = self.nodes;
        Ok(match b {
            FrozenBinding::Value(v) => Binding::value(value(v)?),
            FrozenBinding::Thunk(e, env) => Binding::Thunk(nodes.expr(*e)?, self.scope(*env)?),
            FrozenBinding::Argument(e, env) => {
                Binding::Arg(nodes.expr(*e)?, self.scope(*env)?, Memo::default())
            }
            FrozenBinding::Operator(c) => Binding::Op(match c {
                FrozenOperator::Global(id) => Closure::Global(*id),
                FrozenOperator::Lambda(l, env) => {
                    Closure::Lambda(nodes.lambda(*l)?, self.scope(*env)?)
                }
                FrozenOperator::Let(d, frame) => {
                    let frame = self.scope(Some(*frame))?;
                    let frame = frame.ok_or_else(|| mismatch("a captured scope"))?;
                    Closure::Let(nodes.def(*d)?, frame)
                }
                FrozenOperator::Undefined => Closure::Undefined,
            }),
            FrozenBinding::Definition(d, from) => {
                let d = nodes.def(*d)?;
                Binding::Let(d, *from, Memo::definition(*from, d))
            }
        })
    }

    fn checks<K>(&self, frozen: &[FrozenCheck], into: &mut ActiveList<'p, K>) -> R<()> {
        for c in frozen {
            into.push(ScopedProp {
                name: c.source.name.clone(),
                property: c.source.property.clone(),
                expr: self.nodes.expr(c.expr)?,
                env: self.scope(c.scope)?,
            });
        }
        Ok(())
    }

    fn atom(&self, a: &FrozenAtom) -> R<Atom<'p>> {
        let expr = |id| self.nodes.expr(id);
        let kind = match a.test {
            TemporalTest::Pred(e) => AtomKind::Pred(expr(e)?),
            TemporalTest::Enabled { act, sub } => AtomKind::Enabled {
                act: expr(act)?,
                sub: expr(sub)?,
            },
            TemporalTest::Angle { act, sub, enabled } => AtomKind::Angle {
                act: expr(act)?,
                sub: expr(sub)?,
                enabled,
            },
            TemporalTest::Square { act, sub } => AtomKind::Square {
                act: expr(act)?,
                sub: expr(sub)?,
            },
            TemporalTest::Bare(act) => AtomKind::Bare(expr(act)?),
            TemporalTest::Implied { act, sub } => AtomKind::Implied {
                act: expr(act)?,
                sub: expr(sub)?,
            },
        };
        Ok(Atom {
            kind,
            env: self.scope(a.scope)?,
            label: a.label.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, Program, load};
    use crate::snapshot::Holding;
    use crate::startup::checks::{ActiveId, Decision};
    use crate::startup::{Begun, FrozenChecks, Started, StartupMode, program_nodes, run_startup};
    use warpspec_value::canon::{AdmissionError, Decline};

    /// A cfg with a folded and a deferred check, two active ones of each kind, a split of two
    /// actions, a CONSTRAINT, a SYMMETRY and a fairness condition whose step atom names its
    /// `ENABLED`
    const SPEC: &str = r"---- MODULE Plan ----
EXTENDS Integers, TLC
CONSTANT P
VARIABLES x, p
vars == <<x, p>>
Sym == Permutations(P)
Init == x = 0 /\ p \in P
Up(n) == x < 3 /\ x' = x + n /\ p' = p
Back == x > 0 /\ x' = 0 /\ p' = p
Next == Up(1) \/ Back
Spec == Init /\ [][Next]_vars /\ WF_vars(Up(1))
Ordered == 1 < 2
Small == x < 5
Member == p \in P
Fits == x < 9
Starts == x = 0
Grows == \A n \in {1, 2} : [][x' <= x + n]_vars
Reaches == \A n \in {2} : <>(x = n)
====
";
    const CFG: &str = "CONSTANT P = {a, b}\nSPECIFICATION Spec\nINVARIANTS Ordered Small Member\n\
                       CONSTRAINT Fits\nSYMMETRY Sym\nPROPERTIES Starts Grows Reaches\n\
                       CHECK_DEADLOCK FALSE\n";

    fn program(spec: &str, cfg: &str, mode: LoadMode) -> Program {
        let dir = tempfile::tempdir().expect("a spec directory");
        let (tla, config) = (dir.path().join("Plan.tla"), dir.path().join("Plan.cfg"));
        std::fs::write(&tla, spec).expect("write the spec");
        std::fs::write(&config, cfg).expect("write the cfg");
        let options = Options {
            workers: 2,
            ..Options::default()
        };
        load(&tla, &config, &options, mode).expect("load the spec")
    }

    fn machine(prog: &Program) -> Machine<'_> {
        Machine::with_limits(
            prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        )
    }

    fn started<'p>(m: &Machine<'p>, mode: StartupMode) -> Box<Started<'p>> {
        match run_startup(m, mode, &mut Vec::new()) {
            Ok(Begun::Searching(started)) => started,
            Ok(Begun::Settled { verdict, .. }) => panic!("startup settled the check: {verdict:?}"),
            Err(stopped) => panic!("startup stopped: {stopped:?}"),
        }
    }

    fn frozen(m: &Machine<'_>, started: &Started<'_>) -> Result<WorkerPlan, TransportRefusal> {
        let plan = started.plan.as_ref();
        let reads = plan.map(|plan| ReadAtoms {
            state: &plan.state,
            step: &plan.step,
        });
        WorkerPlan::freeze(m, &started.props, &started.perms, reads)
    }

    /// Installs `plan` on a worker's machine over the coordinator's program, and projects what
    /// the worker then holds
    fn installed(m: &Machine<'_>, plan: &WorkerPlan) -> R<PlanProjection> {
        let store = crate::snapshot::FrozenSemanticStore::freeze(m, Holding::All)
            .expect("the store crosses threads");
        let prog = Program::instance(Arc::clone(m.prog.frozen()), &store)?;
        let worker = machine(&prog);
        store.thaw(&worker)?;
        let held = plan.install(&worker)?;
        let reads = (held.reads.as_ref()).map(|(state, step)| ReadAtoms { state, step });
        let again = WorkerPlan::freeze(&worker, &held.checks, &held.perms, reads);
        Ok(again.expect("a worker's plan freezes again").expected)
    }

    #[test]
    fn every_reader_of_a_run_holds_the_plan_startup_resolved() {
        let prog = program(SPEC, CFG, LoadMode::Bfs);
        let m = machine(&prog);
        let search = started(&m, StartupMode::Search);
        let plan = frozen(&m, &search).expect("the plan crosses threads");
        let run = &plan.expected.run;

        let decided: Vec<(&str, Decision)> = (run.schedule.iter())
            .map(|e| (e.name.as_str(), e.decision))
            .collect();
        let at = |list: &[&str], name| list.iter().position(|&n| n == name);
        let names: Vec<&str> = decided.iter().map(|(name, _)| *name).collect();
        assert!(at(&names, "Ordered") < at(&names, "Small"));
        assert!(decided.contains(&("Ordered", Decision::Constant)));
        let active = |wanted: &str| {
            let found = decided.iter().filter(|(name, _)| *name == wanted);
            found
                .filter_map(|(_, d)| match d {
                    Decision::Active(ActiveId::Invariant(k)) => Some(("invariant", k.number())),
                    Decision::Active(ActiveId::Initial(k)) => Some(("initial", k.number())),
                    Decision::Active(ActiveId::Action(k)) => Some(("action", k.number())),
                    Decision::Active(ActiveId::Temporal(k)) => Some(("temporal", *k)),
                    Decision::Active(ActiveId::Constraint(k)) => Some(("constraint", *k)),
                    Decision::Active(ActiveId::ActionConstraint(_))
                    | Decision::Deferred(_)
                    | Decision::Constant
                    | Decision::Disabled => None,
                })
                .collect::<Vec<_>>()
        };
        // a check TLC folded takes a place in the cfg and none among the active ones
        assert_eq!(active("Small"), [("invariant", 0)]);
        assert_eq!(active("Member"), [("invariant", 1)]);
        assert_eq!(active("Starts"), [("initial", 0)]);
        // one check for each value a quantifier binds, each named by its place in the spec
        let steps = decided.iter().filter_map(|(_, decision)| match decision {
            Decision::Active(ActiveId::Action(k)) => Some(k.number()),
            _ => None,
        });
        assert_eq!(steps.collect::<Vec<_>>(), [0, 1]);
        let temporal = decided.iter().filter_map(|(_, decision)| match decision {
            Decision::Active(ActiveId::Temporal(k)) => Some(*k),
            _ => None,
        });
        assert_eq!(temporal.collect::<Vec<_>>(), [0]);
        assert_eq!(active("Fits"), [("constraint", 0)]);
        let actions: Vec<(u64, &str)> = (run.actions.iter())
            .map(|a| (a.split, a.name.as_str()))
            .collect();
        assert_eq!(actions, [(0, "Up"), (1, "Back")]);
        assert_eq!(plan.permutations.len(), 1);
        let reads = plan.reads.as_ref().expect("a temporal schedule");
        let guarded = (reads.step.iter()).find_map(|a| match a.test {
            TemporalTest::Angle { enabled, .. } => Some(enabled),
            TemporalTest::Pred(_)
            | TemporalTest::Enabled { .. }
            | TemporalTest::Square { .. }
            | TemporalTest::Bare(_)
            | TemporalTest::Implied { .. } => None,
        });
        let guard = guarded.flatten().expect("the fair step names its ENABLED");
        assert!(matches!(
            reads.state[guard].test,
            TemporalTest::Enabled { .. }
        ));

        // a search on one thread reads what startup left, and a worker what it installed
        assert_eq!(
            installed(&m, &plan).expect("a worker takes the plan over"),
            plan.expected
        );

        // a random walk over the same program starts from the same plan
        let walker = machine(&prog);
        let walk = started(&walker, StartupMode::RandomWalk);
        let walk = frozen(&walker, &walk).expect("the plan crosses threads");
        assert_eq!(walk.expected.run.schedule, run.schedule);
        assert_eq!(walk.expected.run.invariants, run.invariants);
        assert_eq!(walk.expected.run.init, run.init);
        assert_eq!(walk.expected.run.action, run.action);
        assert_eq!(walk.expected.run.temporal, run.temporal);
        assert_eq!(walk.expected.run.constraints, run.constraints);
        assert_eq!(walk.expected.run.actions, run.actions);
        assert_eq!(walk.expected.reads, plan.expected.reads);
        assert_eq!(walk.expected.permutations, plan.expected.permutations);

        // and a compiler projects it
        let base_ranked = prog.interner.names().len();
        let checks = FrozenChecks::freeze(&m, &search, base_ranked).expect("the checks freeze");
        let (exprs, _) = program_nodes(prog.frozen());
        let unread = |_: &[u8]| Err(AdmissionError::Decline(Decline::Identity(String::new())));
        let (compiled, split, temporal) = checks
            .project(prog.frozen(), &exprs, &unread)
            .expect("the checks project");
        let ids = |cs: &[FrozenCheck]| -> Vec<(String, ExprId)> {
            cs.iter().map(|c| (c.source.name.clone(), c.expr)).collect()
        };
        for (projected, held) in [
            (&compiled.invariants, &run.invariants),
            (&compiled.init, &run.init),
            (&compiled.action, &run.action),
            (&compiled.temporal, &run.temporal),
        ] {
            let projected: Vec<_> = (projected.iter())
                .map(|c| (c.source.name.clone(), c.expr.id()))
                .collect();
            assert_eq!(projected, ids(held));
        }
        assert_eq!(compiled.constraints.len(), 1);
        let split: Vec<_> = (split.iter())
            .map(|a| (a.split, a.name.as_str(), a.expr.id()))
            .collect();
        let held: Vec<_> = (run.actions.iter())
            .map(|a| (a.split, a.name.as_str(), a.expr))
            .collect();
        assert_eq!(split, held);
        assert!(temporal.is_some());
    }

    #[test]
    fn a_worker_refuses_a_plan_changed_in_one_place() {
        let prog = program(SPEC, CFG, LoadMode::Bfs);
        let m = machine(&prog);
        let search = started(&m, StartupMode::Search);
        type Change = fn(&mut WorkerPlan);
        let changes: [(&str, Change); 9] = [
            ("an invariant's expression", |p| {
                p.run.invariants[0].expr = p.run.invariants[1].expr;
            }),
            ("the invariants' order", |p| p.run.invariants.swap(0, 1)),
            ("the schedule's order", |p| p.run.schedule.swap(0, 1)),
            ("a check's scope", |p| {
                p.run.action[0].scope = p.run.action[1].scope;
            }),
            ("an action's slot", |p| p.run.actions.swap(0, 1)),
            ("the SYMMETRY group", |p| p.permutations.clear()),
            ("a rank", |p| p.expected.ranks.digest ^= 1),
            ("how many strings are ranked", |p| {
                p.expected.ranks.count = usize::MAX;
            }),
            ("a fairness guard", |p| {
                let reads = p.reads.as_mut().expect("a temporal schedule");
                for atom in &mut reads.step {
                    if let TemporalTest::Angle { enabled, .. } = &mut atom.test {
                        *enabled = None;
                    }
                }
            }),
        ];
        let whole = frozen(&m, &search).expect("the plan crosses threads");
        assert!(installed(&m, &whole).is_ok());
        for (what, change) in changes {
            let mut plan = frozen(&m, &search).expect("the plan crosses threads");
            change(&mut plan);
            let refused = installed(&m, &plan).err();
            assert!(matches!(refused, Some(Fault::Internal(_))), "{what}");
        }
    }

    #[test]
    fn a_plan_only_its_own_machine_can_hold_names_why() {
        let spec = |property: &str| {
            format!(
                "---- MODULE Plan ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
                 Next == x < 3 /\\ x' = x + 1\nProp == {property}\n====\n"
            )
        };
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        for (property, refusal) in [
            (r"\A f \in {[i \in Nat |-> i + 1]} : [](f[x] > x)", true),
            (r"\A s \in {{i \in Nat : i > 9}} : [][10 \in s]_x", true),
            (r"\A n \in {1} : [](x + n > x)", false),
        ] {
            let prog = program(&spec(property), cfg, LoadMode::Bfs);
            let m = machine(&prog);
            let search = started(&m, StartupMode::Search);
            let why = frozen(&m, &search).err();
            let expected = refusal.then_some(TransportRefusal::ClosureHandle);
            assert_eq!(why, expected, "{property}");
        }
    }
}
