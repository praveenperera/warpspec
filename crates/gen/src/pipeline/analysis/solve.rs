//! The states the search reaches, as the analysis follows them, and every proof the rules
//! made on the way
//!
//! The solve walks the state graph state by state while every state it meets is canonical
//! and there are at most [`STATE_LIMIT`] of them, met in [`EXACT_STEPS`]: each state's successors, constraints,
//! invariants and VIEW are evaluated exactly once, as TLC evaluates them. Past any limit
//! it keeps one [`Cover`] per variable instead, enumerates the pre-states the covers allow
//! (generalizing the widest exact cover while there are too many), and repeats until the
//! kept covers settle, widening each abstract bound that keeps growing after
//! [`WIDEN_AFTER`] rounds.
//!
//! Every state a successor walk generates is in the generated covers a layout sizes, whether
//! or not a constraint keeps it. Each generated state's [`Fate`] decides what else is
//! evaluated on it, as TLC decides: a state the constraints keep is explored and has its
//! invariants and VIEW evaluated the first time the search meets it, and a state a
//! constraint or action constraint discards still has its invariants evaluated, though it is
//! never explored and no VIEW keys it. The constraints run in TLC's order, the action
//! constraints only where the state constraints keep the state, each stopping where one is
//! sure to fail
//!
//! An initial-state PROPERTY is evaluated on every initial state and a `[][A]_v` PROPERTY on
//! every step Next generates, seen before or discarded alike, after the state's invariants. The
//! liveness atoms are evaluated on every kept state, on its stuttering step and on each step
//! that leads to a kept state, whose guard may hold
//!
//! The constraints, the VIEW and the invariants of a discarded state read each value as the
//! step assigned it. TLC fingerprints a state once its constraints keep it, and the object
//! it then explores may have been normalized in place, or built by another path that reached
//! the state first: so the invariants of a new state and every step from it read each value
//! through what every assignment to its variable gave, joined, keeping only facts that hold
//! whatever TLC did to the value since ([`StateFacts`]). With a VIEW TLC fingerprints the
//! view's value instead, so a state is read as assigned throughout. Each state the walk
//! meets one by one carries how its step assigned it; one the covers allow is read as every
//! assignment to its variables held them, joined. A walk that widens those facts after it
//! read a state through narrower ones walks again from scratch, and past [`SORT_ROUNDS`] walks
//! a sort of hidden members that still grows proves nothing
//!
//! Under a SYMMETRY TLC explores each state it meets first as it was generated, so the walk
//! follows the states themselves, a superset of the ones TLC keeps. It normalizes a state's
//! values before it evaluates a VIEW, so a state under both is read as one without a VIEW is,
//! and it evaluates the VIEW on the state's least image: on that image itself while the walk is
//! exact, and past that on every state the kept covers allow, which are closed over the
//! group's images. The generated covers a layout sizes are closed too, as the search stores
//! images of the states in the same layout

use std::collections::{HashMap, HashSet, VecDeque};

use warpspec_sema::hir::{Expr, ExprId, ExprKind, VarId};
use warpspec_sema::startup::{ActiveCheck, ActiveConstraint, CompilerInput, TemporalTest};
use warpspec_value::canon::{CanonValue, Node, Sorts, Store};

use super::domain::{Cover, Limits, Lost, Val};
use super::facts::{Fingerprinted, SetFacts, StateFacts};
use super::rules::Rules;
use super::transfer::{Binding, Cx, Env, Flow, Halt, R, Summary, Uses, gap};
use super::{Applications, Capture, Scoped, SearchPlan, tested};
use crate::pipeline::symmetry::Group;

/// States the walk visits one by one before it keeps covers instead
const STATE_LIMIT: usize = 20_000;

/// Expressions the walk evaluates state by state before it goes over covers, a small part of
/// all it may evaluate so that what is left settles them
const EXACT_STEPS: u64 = 3_000_000;

/// Expressions one round over covers may evaluate before it generalizes the widest covers
const ROUND_STEPS: u64 = 500_000;

/// Pre-states a round enumerates before it reads functions key by key rather than one by one
const FUNCTION_LIMIT: usize = 32;

/// Rounds over covers before a growing bound is widened
const WIDEN_AFTER: u32 = 3;

/// Rounds over covers before a bound still growing is opened rather than taken to the next
/// limit some comparison sets
const LIMIT_AFTER: u32 = 16;

/// Rounds over covers before values still held one by one, and still growing in number, are
/// held by their shape, which leaves the rounds after it to settle them
const OPEN_AFTER: u32 = 56;

/// Rounds over covers before the solve gives up
const MAX_ROUNDS: u32 = 64;

/// Walks of the state graph before the facts the variables are held as must have settled
const FACT_ROUNDS: u32 = 16;

/// Walks before the sort of a variable's hidden members that is still growing is given up on
const SORT_ROUNDS: u32 = 4;

/// What the solve proved
pub(crate) struct Reach<'p> {
    /// Every value each variable takes in a generated state or one of its images under the
    /// SYMMETRY, none where no state is generated
    pub generated: Vec<Option<Cover>>,
    /// Every value the VIEW takes in a kept state, where the check has one
    pub view: Option<Cover>,
    /// What each evaluated expression was proven to do
    pub proofs: HashMap<ExprId, Summary>,
    pub applications: Applications<'p>,
}

/// A state a step generated, with how the step's assignments hold each value
#[derive(Clone)]
struct Made {
    values: Vec<Val>,
    facts: Vec<SetFacts>,
}

fn lost(at: &Expr, l: Lost) -> Halt {
    Halt::Gap {
        expr: at.id(),
        why: l.0,
    }
}

fn join_into(at: &Expr, covers: &mut [Option<Cover>], st: &[Val]) -> R<()> {
    for (slot, v) in covers.iter_mut().zip(st) {
        let one = Cover::of_val(v).map_err(|l| lost(at, l))?;
        let next = match slot.take() {
            Some(c) => c.join(&one).map_err(|l| lost(at, l))?,
            None => one,
        };
        *slot = Some(next);
    }
    Ok(())
}

fn exact(st: &[Val]) -> Option<Vec<CanonValue>> {
    st.iter()
        .map(|v| match v {
            Val::Canon(c) => Some(c.clone()),
            Val::Int(_)
            | Val::Seq { .. }
            | Val::Set { .. }
            | Val::Keyed(_)
            | Val::Atoms(_)
            | Val::Lazy(_) => None,
        })
        .collect()
}

struct Solver<'s, 'p> {
    rules: Rules<'p>,
    input: &'p CompilerInput<'p>,
    search: &'s SearchPlan<'p>,
    symmetry: Option<&'s Group>,
    nvars: usize,
    generated: Vec<Option<Cover>>,
    view: Option<Cover>,
    kept_sets: HashMap<VarId, u32>,
    /// How every assignment met so far, and every one the walks before this one met, held
    /// each variable's values, joined
    held: Vec<Option<SetFacts>>,
    /// What every such assignment says of each variable's values once a state is explored,
    /// joined
    explored: Vec<Option<StateFacts>>,
    /// Whether a state was read as the search explores it, through `explored`
    read_explored: bool,
    /// Whether a state the covers allow was read as assigned, through `held` itself
    read_joined: bool,
    /// Whether `held` widened after a read through it, so a proof may rest on facts
    /// narrower than the variables'
    widened: bool,
    /// Whether the walks before this one left a hidden sort growing long enough to give up on
    settling: bool,
    /// How many states were expanded
    expanded: u64,
}

/// The reachable states of `input`'s check and the proofs made evaluating them
pub(super) fn solve<'p>(
    input: &'p CompilerInput<'p>,
    search: &SearchPlan<'p>,
    symmetry: Option<&Group>,
) -> R<Reach<'p>> {
    let nvars = input.program.vars.len();
    let mut held = vec![None; nvars];
    let mut explored = vec![None; nvars];
    let mut shared = HashSet::new();
    for round in 0..FACT_ROUNDS {
        let mut s = Solver {
            rules: Rules::new(input).sharing(shared.clone()),
            input,
            search,
            symmetry,
            nvars,
            generated: vec![None; nvars],
            view: None,
            kept_sets: HashMap::new(),
            held,
            explored,
            read_explored: false,
            read_joined: false,
            widened: false,
            settling: round >= SORT_ROUNDS,
            expanded: 0,
        };
        let first = s.initial()?;
        s.walk(first)?;
        let newly_shared = s.rules.newly_shared();
        if s.widened || newly_shared.is_some() {
            shared = newly_shared.unwrap_or(shared);
            held = s.held;
            explored = s.explored;
            continue;
        }
        let generated = close(symmetry, &s.generated, input)?;
        let (proofs, mut applications) = s.rules.into_proofs();
        applications.kept_sets = s.kept_sets;
        return Ok(Reach {
            generated,
            view: s.view,
            proofs,
            applications,
        });
    }
    gap(
        search.next,
        format!("how the state's values are held does not settle within {FACT_ROUNDS} walks"),
    )
}

/// `covers` with every image of each value they hold under the SYMMETRY's `group`
fn close(
    group: Option<&Group>,
    covers: &[Option<Cover>],
    input: &CompilerInput<'_>,
) -> R<Vec<Option<Cover>>> {
    let Some(group) = group else {
        return Ok(covers.to_vec());
    };
    covers
        .iter()
        .map(|c| {
            c.as_ref()
                .map(|c| c.closed(group, &input.startup.tree))
                .transpose()
                .map_err(Halt::Symmetry)
        })
        .collect()
}

/// A fresh frame for each evaluation keeps LET memos local to that state
fn environment<'p>(sorts: &Sorts, frames: &[Capture<'p>]) -> Env<'p> {
    frames.iter().fold(Env::default(), |env, frame| {
        env.push(match frame {
            // startup refuses a captured value it did not find normalized, as it does a
            // definition's value, so each is held as an admitted one is
            Capture::Values(values) => values
                .iter()
                .map(|&v| Binding::Val(Val::Canon(v.clone()), SetFacts::admitted(sorts, v)))
                .collect(),
            // TLC reads an action or a property through its LETs and keeps none of their values
            Capture::Definitions(group) => (0..group.defs.len())
                .map(|idx| Binding::Def {
                    group,
                    idx,
                    uses: Uses::Own,
                    settled: false,
                })
                .collect(),
        })
    })
}

impl<'p> Solver<'_, 'p> {
    /// Joins how a step's assignments held each value `values` into each variable's facts
    fn assigned(&mut self, values: &[Val], facts: &[SetFacts]) {
        let sorts = self.input.startup.tree.sorts();
        let settling = self.settling;
        for (slot, f) in self.held.iter_mut().zip(facts) {
            let next = slot.map_or(*f, |s| match settling {
                true => s.widen(f, sorts),
                false => s.join(f, sorts),
            });
            if *slot != Some(next) {
                self.widened |= self.read_joined;
                *slot = Some(next);
            }
        }
        for ((slot, f), v) in self.explored.iter_mut().zip(facts).zip(values) {
            let one = StateFacts::assigned(&f.settle(v));
            let next = slot.map_or(one, |s| match settling {
                true => s.widen(one, sorts),
                false => s.join(one, sorts),
            });
            if *slot != Some(next) {
                self.widened |= self.read_explored;
                *slot = Some(next);
            }
        }
    }

    /// Whether TLC explores a state as its step assigned it: where it fingerprints the VIEW
    /// alone. Under a SYMMETRY it normalizes the state's values first
    fn keeps_assigned(&self) -> bool {
        self.input.plan.view.is_some() && self.symmetry.is_none()
    }

    /// The state `m` as the search reads it once it explores it: each value as every
    /// assignment to its variable says it reads whatever TLC did to it since, or as assigned
    /// where a VIEW is fingerprinted instead
    fn explored(&mut self, m: &Made) -> Vec<(Val, SetFacts)> {
        if self.keeps_assigned() {
            return self.as_assigned(m);
        }
        self.normalized(m.values.clone())
    }

    /// The values a state TLC has fingerprinted holds, each as every assignment to its
    /// variable says it reads whatever TLC did to it since
    fn normalized(&mut self, values: Vec<Val>) -> Vec<(Val, SetFacts)> {
        self.read_explored = true;
        let of = match self.input.plan.view {
            Some(_) => Fingerprinted::View,
            None => Fingerprinted::State,
        };
        values
            .into_iter()
            .zip(&self.explored)
            .map(|(v, explored)| {
                let facts = explored.map_or(SetFacts::UNKNOWN, |e| e.explored(&v, of));
                (v, facts)
            })
            .collect()
    }

    /// The state `m` as its step assigned it, before TLC fingerprints it
    fn as_assigned(&self, m: &Made) -> Vec<(Val, SetFacts)> {
        m.values
            .iter()
            .zip(&m.facts)
            .map(|(v, f)| (v.clone(), f.settle(v)))
            .collect()
    }

    /// A state the covers allow, held as every assignment to its variables held them
    fn joined(&mut self, values: Vec<Val>) -> Made {
        self.read_joined = true;
        let facts = self
            .held
            .iter()
            .map(|h| h.unwrap_or(SetFacts::UNKNOWN))
            .collect();
        Made { values, facts }
    }

    /// The states the paths of a complete action assign, each with how it holds its values
    fn made(&mut self, at: &Expr, f: Flow<'p, Vec<Val>>) -> R<Vec<Made>> {
        let mut states = Vec::new();
        for (values, cx) in f.returns() {
            join_into(at, &mut self.generated, &values)?;
            let Some(facts) = cx.assigned_facts() else {
                return gap(at, "a complete state with a variable left unassigned");
            };
            self.assigned(&values, &facts);
            states.push(Made { values, facts });
        }
        Ok(states)
    }

    /// The states `Init` assigns in full
    fn initial(&mut self) -> R<Vec<Made>> {
        let init = self.search.init;
        let f = self
            .rules
            .root()
            .act(init, Cx::init(self.nvars))?
            .complete(init);
        self.rules.prove(init, f.summary());
        self.made(init, f)
    }

    /// The states `Next` assigns in full from the kept state `pre`
    fn successors(&mut self, pre: &Made) -> R<Vec<Made>> {
        self.expanded += 1;
        let mut states = Vec::new();
        let mut summary = Summary::default();
        let held = self.explored(pre);
        for action in &self.search.actions {
            let expr = action.root.expr;
            let mut cx = Cx::next(held.clone());
            cx.env = environment(self.input.startup.tree.sorts(), &action.frames);
            let f = self.rules.root().successor(expr, cx)?.complete(expr);
            let proof = f.summary();
            self.rules.prove(expr, proof);
            summary = summary.join(proof);
            states.extend(self.made(expr, f)?);
        }
        // attribute the joined proof to the relation without evaluating its startup calls
        let next = self.search.next;
        self.rules.prove(next, summary);
        if let ExprKind::Call(id, _) = &next.kind {
            self.rules.prove(&self.input.program.ops[*id].body, summary);
        }
        Ok(states)
    }

    /// Whether every predicate of `preds`, in order, may hold, each evaluated only where the
    /// ones before it may
    fn all_may_hold(
        &mut self,
        preds: &'p [ActiveConstraint<'p>],
        cx: impl Fn() -> Cx<'p>,
    ) -> R<bool> {
        for p in preds {
            let f = self.rules.root().constraint(p.expr, cx())?;
            if !holds_somewhere(f) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the state constraints may keep `st`, which TLC has not fingerprinted yet
    fn constrained(&mut self, st: &Made) -> R<bool> {
        let checks = &self.input.checks;
        let held = self.as_assigned(st);
        self.all_may_hold(&checks.constraints, || Cx::state(held.clone()))
    }

    /// The state `st` with each value within what the state constraints that keep it prove of
    /// the integers they compare, none where they discard it
    fn constrained_within(&mut self, st: &Made) -> R<Option<Made>> {
        let checks = &self.input.checks;
        let mut st = st.clone();
        for p in &checks.constraints {
            let held = self.as_assigned(&st);
            let f = self.rules.root().constraint(p.expr, Cx::state(held))?;
            let mut within: Vec<Option<Cover>> = vec![None; self.nvars];
            let mut keeps = false;
            for (_, cx) in f.returns().filter(|(b, _)| b.holds()) {
                keeps = true;
                let values = self.rules.narrowed(&cx);
                let values = values.into_iter().collect::<Option<Vec<Val>>>();
                let Some(values) = values else {
                    return gap(
                        p.expr,
                        "a constraint on a state with an unassigned variable",
                    );
                };
                join_into(p.expr, &mut within, &values)?;
            }
            if !keeps {
                return Ok(None);
            }
            for (value, cover) in st.values.iter_mut().zip(within) {
                // several paths may leave no one value that covers them all
                if let Some([one]) = cover.as_ref().map(Cover::choices).as_deref() {
                    *value = one.clone();
                }
            }
        }
        Ok(Some(st))
    }

    /// Whether the action constraints may keep the step from the kept state `pre` to
    /// `post`, which TLC has not fingerprinted yet
    fn action_constrained(&mut self, pre: &Made, post: &Made) -> R<bool> {
        let checks = &self.input.checks;
        let (pre, post) = (self.explored(pre), self.as_assigned(post));
        self.all_may_hold(&checks.action_constraints, || {
            Cx::step(pre.clone(), post.clone())
        })
    }

    /// The invariants of a state TLC checks them on, held as `held` says, in order. Each is
    /// evaluated even past one that certainly fails, as a run that continues past a violation
    /// does, so the proofs cover that run too
    fn invariants(&mut self, held: Vec<(Val, SetFacts)>) -> R<()> {
        for check in &self.search.invariants {
            let mut cx = Cx::state(held.clone());
            cx.env = environment(self.input.startup.tree.sorts(), &check.frames);
            let _ = self.rules.root().invariant(check.root.expr, cx)?;
        }
        Ok(())
    }

    /// The PROPERTY conjuncts `checks` on one initial state or step, in order, each where those
    /// before it may hold
    fn properties(
        &mut self,
        checks: &[Scoped<'p, ActiveCheck<'p>>],
        cx: impl Fn() -> Cx<'p>,
    ) -> R<()> {
        for check in checks {
            let mut cx = cx();
            cx.env = environment(self.input.startup.tree.sorts(), &check.frames);
            let e = check.root.expr;
            let f = self.rules.root().predicate(e, cx)?;
            unobserved(e, f.summary())?;
            if !holds_somewhere(f) {
                break;
            }
        }
        Ok(())
    }

    /// The initial-state PROPERTIES on the initial state `st`
    fn init_properties(&mut self, st: &Made, fate: Fate) -> R<()> {
        let checks = &self.search.init_properties;
        if checks.is_empty() {
            return Ok(());
        }
        let held = self.checked(st, fate);
        self.properties(checks, || Cx::state(held.clone()))
    }

    /// The `[][A]_v` PROPERTIES on the step from the kept state `pre` to `post`, which TLC
    /// checks on every step it generates (`Worker.doNextCheckImplied`)
    fn action_properties(&mut self, pre: &Made, post: &Made, fate: Fate) -> R<()> {
        let checks = &self.search.action_properties;
        if checks.is_empty() {
            return Ok(());
        }
        let (pre, post) = (self.explored(pre), self.checked(post, fate));
        self.properties(checks, || Cx::step(pre.clone(), post.clone()))
    }

    /// What the liveness pass reads of the kept state `pre`: its state atoms, and its step
    /// atoms on the stuttering step and on those to the kept states `posts`, each where its
    /// guard may hold
    fn liveness(&mut self, pre: &Made, posts: &[Made]) -> R<()> {
        let search = self.search;
        if search.atoms().next().is_none() {
            return Ok(());
        }
        let held = self.explored(pre);
        let mut holds = Vec::with_capacity(search.state_atoms.len());
        for atom in &search.state_atoms {
            let mut cx = Cx::state(held.clone());
            cx.env = environment(self.input.startup.tree.sorts(), &atom.frames);
            holds.push(self.atom(atom.root.test, cx)?);
        }
        for post in std::iter::once(pre).chain(posts) {
            let next = self.explored(post);
            for atom in &search.step_atoms {
                let test = atom.root.test;
                if let TemporalTest::Angle {
                    enabled: Some(k), ..
                } = test
                    && !holds[k]
                {
                    continue;
                }
                let mut cx = Cx::step(held.clone(), next.clone());
                cx.env = environment(self.input.startup.tree.sorts(), &atom.frames);
                self.atom(test, cx)?;
            }
        }
        Ok(())
    }

    /// Whether the liveness atom `test` may hold on the path `cx`
    fn atom(&mut self, test: TemporalTest<&'p Expr>, cx: Cx<'p>) -> R<bool> {
        let f = self.rules.root().atom(test, cx)?;
        if let Some(e) = tested(&test).first() {
            unobserved(e, f.summary())?;
        }
        Ok(holds_somewhere(f))
    }

    /// Only kept states consume the requested set capacity and contribute to the VIEW,
    /// which TLC evaluates on the state as assigned to fingerprint it
    fn kept(&mut self, st: &Made) -> R<()> {
        for (i, value) in st.values.iter().enumerate() {
            let count = match value {
                Val::Canon(c) => match c.node() {
                    Node::Set(xs) => u32::try_from(xs.len()).unwrap_or(u32::MAX),
                    _ => continue,
                },
                // an empty bound is no members, not a cap past every set
                Val::Set { card, .. } if !card.open_hi => {
                    u32::try_from(card.hi.max(0)).unwrap_or(u32::MAX)
                }
                Val::Set { .. } => continue,
                Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) | Val::Lazy(_) => {
                    continue;
                }
            };
            let n = self.kept_sets.entry(VarId::from_index(i)).or_default();
            *n = (*n).max(count);
        }
        let Some(view) = &self.input.plan.view else {
            return Ok(());
        };
        let held = self.viewed(st)?;
        let f = self.rules.root().eval(view, Cx::state(held))?;
        // the table can recompute either fingerprint, including during growth and recovery
        if f.summary().effects.any() {
            return Err(Halt::Effect {
                expr: view.id(),
                why: "a VIEW key must be independent of the run's effects".into(),
            });
        }
        for (v, _) in f.returns() {
            let one = Cover::of_val(&v).map_err(|l| lost(view, l))?;
            self.view = Some(match self.view.take() {
                Some(c) => c.join(&one).map_err(|l| lost(view, l))?,
                None => one,
            });
        }
        Ok(())
    }

    /// The state TLC evaluates the VIEW on to fingerprint `st`: `st` as assigned, or under a
    /// SYMMETRY its least image. TLC normalizes that image first, and a set it permuted is an
    /// enumeration of the images of its members, so what holds of a normalized state's values
    /// holds of the image's
    fn viewed(&mut self, st: &Made) -> R<Vec<(Val, SetFacts)>> {
        let Some(group) = self.symmetry else {
            return Ok(self.as_assigned(st));
        };
        // an abstract state is one of the closed covers, so its images are others of them
        let values = match exact(&st.values) {
            Some(values) => group
                .least(&values, &self.input.startup.tree)
                .map_err(Halt::Symmetry)?
                .into_iter()
                .map(Val::Canon)
                .collect(),
            None => st.values.clone(),
        };
        Ok(self.normalized(values))
    }

    /// How TLC holds a generated state where it checks its invariants: as the search explores
    /// it once the constraints keep it, as assigned where they discard it
    fn checked(&mut self, st: &Made, fate: Fate) -> Vec<(Val, SetFacts)> {
        match fate {
            Fate::New | Fate::Seen => self.explored(st),
            Fate::Discarded => self.as_assigned(st),
        }
    }

    /// What TLC evaluates on a generated state, by its [`Fate`]
    fn settle(&mut self, st: &Made, fate: Fate) -> R<()> {
        if fate.explored() {
            self.kept(st)?;
        }
        if fate.checks_invariants() {
            let held = self.checked(st, fate);
            self.invariants(held)?;
        }
        Ok(())
    }

    /// [`Self::settle`] on an exact state, evaluating its invariants once however often the
    /// search generates it held the same way, since their proof is the same each time
    fn settle_exact(
        &mut self,
        checked: &mut HashSet<Checked>,
        key: &[CanonValue],
        st: &Made,
        fate: Fate,
    ) -> R<()> {
        if fate.explored() {
            self.kept(st)?;
        }
        if fate.checks_invariants() {
            let held = self.checked(st, fate);
            let facts = held.iter().map(|(_, f)| *f).collect();
            if checked.insert((key.to_vec(), facts)) {
                self.invariants(held)?;
            }
        }
        Ok(())
    }

    /// Whether the state constraints may keep the exact state `st`, answered once for each
    /// way the search holds it
    fn constrained_exact(
        &mut self,
        holds: &mut HashMap<Checked, bool>,
        key: &[CanonValue],
        st: &Made,
    ) -> R<bool> {
        let id = (key.to_vec(), st.facts.clone());
        if let Some(k) = holds.get(&id) {
            return Ok(*k);
        }
        let k = self.constrained(st)?;
        holds.insert(id, k);
        Ok(k)
    }

    /// The state graph from `first`, state by state while it stays small and exact, by
    /// covers past that
    fn walk(&mut self, first: Vec<Made>) -> R<()> {
        let mut kept_set: HashSet<Checked> = HashSet::new();
        let mut checked: HashSet<Checked> = HashSet::new();
        let mut constraint_holds: HashMap<Checked, bool> = HashMap::new();
        let mut frontier: VecDeque<Made> = VecDeque::new();
        let mut kept: Vec<Option<Cover>> = vec![None; self.nvars];
        let mut exact_mode = true;

        // Init's states meet only the state constraints (`DoInitFunctor.addElement`)
        for st in first {
            match exact(&st.values) {
                Some(key) if exact_mode => {
                    let keep = self.constrained_exact(&mut constraint_holds, &key, &st)?;
                    let fate = Fate::of(keep, || kept_set.insert(self.kept_key(&key, &st)));
                    self.settle_exact(&mut checked, &key, &st, fate)?;
                    self.init_properties(&st, fate)?;
                    if fate.explored() {
                        join_into(self.search.init, &mut kept, &st.values)?;
                        frontier.push_back(st);
                    }
                }
                Some(_) | None => {
                    exact_mode = false;
                    let fate = if self.constrained(&st)? {
                        // the rounds over covers check the kept states
                        join_into(self.search.init, &mut kept, &st.values)?;
                        Fate::New
                    } else {
                        self.settle(&st, Fate::Discarded)?;
                        Fate::Discarded
                    };
                    self.init_properties(&st, fate)?;
                }
            }
        }
        exact_mode &= self.all_exact();

        let next = self.search.next;
        while exact_mode && let Some(pre) = frontier.pop_front() {
            let mut steps: Vec<Made> = Vec::new();
            let mut stepped: HashSet<Checked> = HashSet::new();
            for post in self.successors(&pre)? {
                let Some(key) = exact(&post.values) else {
                    exact_mode = false;
                    if self.constrained(&post)? && self.action_constrained(&pre, &post)? {
                        join_into(next, &mut kept, &post.values)?;
                    } else {
                        self.settle(&post, Fate::Discarded)?;
                    }
                    continue;
                };
                let keep_state = self.constrained_exact(&mut constraint_holds, &key, &post)?;
                // TLC evaluates the action constraints only where the state constraints keep
                // the state (`ModelChecker.doNext`)
                let keep = keep_state && self.action_constrained(&pre, &post)?;
                let fate = Fate::of(keep, || kept_set.insert(self.kept_key(&key, &post)));
                self.settle_exact(&mut checked, &key, &post, fate)?;
                self.action_properties(&pre, &post, fate)?;
                if keep && stepped.insert(self.kept_key(&key, &post)) {
                    steps.push(post.clone());
                }
                if fate.explored() {
                    join_into(next, &mut kept, &post.values)?;
                    frontier.push_back(post);
                }
            }
            self.liveness(&pre, &steps)?;
            // every state met so far has its constraint answer recorded once
            if constraint_holds.len() > STATE_LIMIT
                || self.rules.steps() > EXACT_STEPS
                || !self.all_exact()
            {
                exact_mode = false;
            }
        }
        if exact_mode {
            return Ok(());
        }
        // the frontier's states are kept but not yet explored; the rounds over covers
        // explore every state the kept covers allow, these included
        self.rounds(kept)
    }

    /// What tells two kept exact states apart. An explored state is read through the facts
    /// joined over every assignment, so equal values are one state; under a VIEW
    /// TLC keeps each state as its step assigned it, and the first way the search meets a
    /// state is not proven to be TLC's, so each way it holds equal values is explored
    fn kept_key(&self, key: &[CanonValue], st: &Made) -> Checked {
        let facts = match self.keeps_assigned() {
            true => st.facts.clone(),
            false => Vec::new(),
        };
        (key.to_vec(), facts)
    }

    /// Whether every generated cover still holds its values one by one
    fn all_exact(&self) -> bool {
        self.generated.iter().flatten().all(Cover::is_exact)
    }

    /// `kept` with the images of its values wherever TLC evaluates a VIEW on those
    fn viewable(&self, kept: Vec<Option<Cover>>) -> R<Vec<Option<Cover>>> {
        match self.input.plan.view {
            Some(_) => close(self.symmetry, &kept, self.input),
            None => Ok(kept),
        }
    }

    /// How many pre-states one round may expand, fewer the more each has cost so far
    fn round_states(&self) -> usize {
        let each = self.rules.steps() / self.expanded.max(1);
        let states = usize::try_from(ROUND_STEPS / each.max(1)).unwrap_or(STATE_LIMIT);
        states.clamp(1, STATE_LIMIT)
    }

    /// Rounds over the kept covers until they settle, then what TLC evaluates on the states
    /// they allow and on every successor of those the constraints discard
    fn rounds(&mut self, kept: Vec<Option<Cover>>) -> R<()> {
        let next = self.search.next;
        // no kept state: the search explores nothing
        let kept = self.viewable(kept)?;
        let Some(mut kept) = kept.into_iter().collect::<Option<Vec<Cover>>>() else {
            return Ok(());
        };
        let mut round = 0;
        let mut limit;
        loop {
            round += 1;
            limit = self.round_states();
            if round > MAX_ROUNDS {
                return gap(
                    next,
                    format!("the reachable states do not settle within {MAX_ROUNDS} rounds"),
                );
            }
            let mut grown: Vec<Option<Cover>> = kept.iter().cloned().map(Some).collect();
            for pre in pre_states(next, &kept, limit)? {
                let pre = self.joined(pre);
                for post in self.successors(&pre)? {
                    let Some(kept) = self.constrained_within(&post)? else {
                        continue;
                    };
                    if self.action_constrained(&pre, &post)? {
                        join_into(next, &mut grown, &kept.values)?;
                    }
                }
            }
            let grown = self.viewable(grown)?;
            let none = Limits::default();
            let limits = match round > LIMIT_AFTER {
                true => &none,
                false => &self.rules.limits,
            };
            let mut changed = false;
            for (old, new) in kept.iter_mut().zip(grown) {
                let Some(new) = new else { continue };
                if *old == new {
                    continue;
                }
                let settled = if round > OPEN_AFTER {
                    old.bounds()
                        .widen(&new.bounds(), limits)
                        .map_err(|l| lost(next, l))?
                } else if round > WIDEN_AFTER {
                    old.widen(&new, limits).map_err(|l| lost(next, l))?
                } else {
                    new
                };
                changed |= *old != settled;
                *old = settled;
            }
            if !changed {
                break;
            }
        }
        // the settled covers over-approximate the kept states, each of which TLC meets new
        // once, and their successors a constraint discards
        for pre in pre_states(next, &kept, limit)? {
            let pre = self.joined(pre);
            self.settle(&pre, Fate::New)?;
            let mut steps = Vec::new();
            for post in self.successors(&pre)? {
                if self.constrained(&post)? && self.action_constrained(&pre, &post)? {
                    self.action_properties(&pre, &post, Fate::Seen)?;
                    steps.push(post);
                } else {
                    self.settle(&post, Fate::Discarded)?;
                    self.action_properties(&pre, &post, Fate::Discarded)?;
                }
            }
            self.liveness(&pre, &steps)?;
        }
        Ok(())
    }
}

/// An exact state and how it is held where something is evaluated on it, which together
/// decide the proof
type Checked = (Vec<CanonValue>, Vec<SetFacts>);

/// What TLC does with a state a step generates, which alone decides what the analysis
/// evaluates on it (`ModelChecker.doNext` and `ModelChecker$DoInitFunctor.addElement`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fate {
    /// The constraints keep it and the search meets it first: TLC checks its invariants,
    /// fingerprints it (by VIEW) and explores it
    New,
    /// The constraints keep it and the search met it before: TLC checks nothing more on it
    Seen,
    /// A state or action constraint discards it: TLC still checks its invariants, each time
    /// it generates it, but never fingerprints or explores it
    Discarded,
}

impl Fate {
    /// The fate of a state the constraints `keep` or not, `first` telling whether a kept
    /// state is met for the first time
    fn of(keep: bool, first: impl FnOnce() -> bool) -> Fate {
        if !keep {
            Fate::Discarded
        } else if first() {
            Fate::New
        } else {
            Fate::Seen
        }
    }

    /// Whether TLC checks the invariants on the state
    fn checks_invariants(self) -> bool {
        match self {
            Fate::New | Fate::Discarded => true,
            Fate::Seen => false,
        }
    }

    /// Whether TLC fingerprints and explores the state
    fn explored(self) -> bool {
        match self {
            Fate::New => true,
            Fate::Seen | Fate::Discarded => false,
        }
    }
}

/// A PROPERTY's evaluation must leave no trace: TLC evaluates one in an order, and as often,
/// as its liveness pass and its workers happen to
fn unobserved(at: &Expr, s: Summary) -> R<()> {
    match s.effects.any() {
        true => Err(Halt::Effect {
            expr: at.id(),
            why: "a PROPERTY or fairness condition that performs an effect".into(),
        }),
        false => Ok(()),
    }
}

/// Whether some path of a predicate's flow is `TRUE`
fn holds_somewhere(f: Flow<'_, super::transfer::BooleanResult>) -> bool {
    f.returns().any(|(b, _)| b.holds())
}

/// The states the covers allow, as a product of each variable's choices: the widest exact
/// cover of functions is generalized while there are more than [`FUNCTION_LIMIT`], since each
/// key keeps its own values, and the widest of any kind while there are more than `limit`
fn pre_states(at: &Expr, covers: &[Cover], limit: usize) -> R<Vec<Vec<Val>>> {
    let mut covers = covers.to_vec();
    loop {
        let size = covers
            .iter()
            .try_fold(1usize, |n, c| n.checked_mul(c.width()));
        if size.is_some_and(|n| n <= FUNCTION_LIMIT.min(limit)) {
            break;
        }
        let few = size.is_some_and(|n| n <= limit);
        let mut order: Vec<usize> = (0..covers.len())
            .filter(|&i| covers[i].width() > 1)
            .collect();
        order.sort_by_key(|&i| std::cmp::Reverse(covers[i].width()));
        let mut coarsened = false;
        for i in order {
            if let Ok(c) = covers[i].coarsen()
                && c.width() < covers[i].width()
                && (!few || matches!(c, Cover::Keyed(_)))
            {
                covers[i] = c;
                coarsened = true;
                break;
            }
        }
        if !coarsened && size.is_some_and(|n| n <= STATE_LIMIT) {
            break;
        }
        if !coarsened {
            return gap(
                at,
                format!("more than {STATE_LIMIT} pre-states no cover can generalize"),
            );
        }
    }
    let mut out: Vec<Vec<Val>> = vec![Vec::new()];
    for c in &covers {
        let choices = c.choices();
        out = out
            .into_iter()
            .flat_map(|prefix| {
                choices.iter().map(move |v| {
                    let mut p = prefix.clone();
                    p.push(v.clone());
                    p
                })
            })
            .collect();
    }
    Ok(out)
}
