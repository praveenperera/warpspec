//! The states the search reaches, as the analysis follows them, and every proof the rules
//! made on the way
//!
//! The solve walks the state graph state by state while every state it meets is canonical
//! and there are at most [`STATE_LIMIT`] of them: each state's successors, constraints,
//! invariants and VIEW are evaluated exactly once, as TLC evaluates them. Past either limit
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

use std::collections::{HashMap, HashSet, VecDeque};

use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::CanonValue;

use super::domain::{Cover, Lost, Val};
use super::rules::Rules;
use super::transfer::{Binding, Cx, Env, Flow, Halt, R, Summary, gap};
use super::{Applications, Capture, SearchPlan};

/// States the walk visits one by one before it keeps covers instead
const STATE_LIMIT: usize = 20_000;

/// Rounds over covers before a growing bound is widened
const WIDEN_AFTER: u32 = 3;

/// Rounds over covers before the solve gives up
const MAX_ROUNDS: u32 = 64;

/// What the solve proved
pub(crate) struct Reach<'p> {
    /// Every value each variable takes in a generated state, none where no state is
    /// generated
    pub generated: Vec<Option<Cover>>,
    /// Every value the VIEW takes in a kept state, where the check has one
    pub view: Option<Cover>,
    /// What each evaluated expression was proven to do
    pub proofs: HashMap<ExprId, Summary>,
    pub applications: Applications<'p>,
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
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Lazy(_) => None,
        })
        .collect()
}

struct Solver<'s, 'p> {
    rules: Rules<'p>,
    input: &'p CompilerInput<'p>,
    search: &'s SearchPlan<'p>,
    nvars: usize,
    generated: Vec<Option<Cover>>,
    view: Option<Cover>,
}

/// The reachable states of `input`'s check and the proofs made evaluating them
pub(super) fn solve<'p>(input: &'p CompilerInput<'p>, search: &SearchPlan<'p>) -> R<Reach<'p>> {
    let nvars = input.program.vars.len();
    let mut s = Solver {
        rules: Rules::new(input),
        input,
        search,
        nvars,
        generated: vec![None; nvars],
        view: None,
    };
    let first = s.initial()?;
    s.walk(first)?;
    let (proofs, applications) = s.rules.into_proofs();
    Ok(Reach {
        generated: s.generated,
        view: s.view,
        proofs,
        applications,
    })
}

/// A fresh frame for each evaluation keeps LET memos local to that state
fn environment<'p>(frames: &[Capture<'p>]) -> Env<'p> {
    frames.iter().fold(Env::default(), |env, frame| {
        env.push(match frame {
            Capture::Values(values) => values
                .iter()
                .map(|&v| Binding::Val(Val::Canon(v.clone())))
                .collect(),
            Capture::Definitions(group) => (0..group.defs.len())
                .map(|idx| Binding::Def { group, idx })
                .collect(),
        })
    })
}

impl<'p> Solver<'_, 'p> {
    /// The states `Init` assigns in full
    fn initial(&mut self) -> R<Vec<Vec<Val>>> {
        let init = self.search.init;
        let f = self
            .rules
            .root()
            .act(init, Cx::init(self.nvars))?
            .complete(init);
        self.rules.prove(init, f.summary());
        let states: Vec<Vec<Val>> = f.returns().map(|(st, _)| st).collect();
        for st in &states {
            join_into(init, &mut self.generated, st)?;
        }
        Ok(states)
    }

    /// The states `Next` assigns in full from `pre`
    fn successors(&mut self, pre: &[Val]) -> R<Vec<Vec<Val>>> {
        let mut states = Vec::new();
        let mut summary = Summary::default();
        for action in &self.search.actions {
            let expr = action.root.expr;
            let mut cx = Cx::next(pre.to_vec());
            cx.env = environment(&action.frames);
            let f = self.rules.root().successor(expr, cx)?.complete(expr);
            let proof = f.summary();
            self.rules.prove(expr, proof);
            summary = summary.join(proof);
            for (st, _) in f.returns() {
                join_into(expr, &mut self.generated, &st)?;
                states.push(st);
            }
        }
        // attribute the joined proof to the relation without evaluating its startup calls
        let next = &self.input.plan.next;
        self.rules.prove(next, summary);
        if let ExprKind::Call(id, _) = &next.kind {
            self.rules.prove(&self.input.program.ops[*id].body, summary);
        }
        Ok(states)
    }

    /// Whether every predicate of `preds`, in order, may hold, each evaluated only where the
    /// ones before it may
    fn all_may_hold(&mut self, preds: &'p [Expr], cx: impl Fn() -> Cx<'p>) -> R<bool> {
        for p in preds {
            let f = self.rules.root().constraint(p, cx())?;
            if !holds_somewhere(f) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the state constraints may keep `st`
    fn constrained(&mut self, st: &[Val]) -> R<bool> {
        let plan = self.input.plan;
        self.all_may_hold(&plan.constraints, || Cx::state(st.to_vec()))
    }

    /// Whether the action constraints may keep the step from `pre` to `post`
    fn action_constrained(&mut self, pre: &[Val], post: &[Val]) -> R<bool> {
        let plan = self.input.plan;
        self.all_may_hold(&plan.action_constraints, || {
            Cx::step(pre.to_vec(), post.to_vec())
        })
    }

    /// The invariants of a state TLC checks them on, in order, each where those before it
    /// may hold
    fn invariants(&mut self, st: &[Val]) -> R<()> {
        for check in &self.search.invariants {
            let mut cx = Cx::state(st.to_vec());
            cx.env = environment(&check.frames);
            let f = self.rules.root().predicate(check.root.expr, cx)?;
            if !holds_somewhere(f) {
                break;
            }
        }
        Ok(())
    }

    /// The VIEW of a state the search keeps, which only a kept state's fingerprint reads
    fn view(&mut self, st: &[Val]) -> R<()> {
        let Some(view) = &self.input.plan.view else {
            return Ok(());
        };
        let f = self.rules.root().eval(view, Cx::state(st.to_vec()))?;
        for (v, _) in f.returns() {
            let one = Cover::of_val(&v).map_err(|l| lost(view, l))?;
            self.view = Some(match self.view.take() {
                Some(c) => c.join(&one).map_err(|l| lost(view, l))?,
                None => one,
            });
        }
        Ok(())
    }

    /// What TLC evaluates on a generated state, by its [`Fate`]
    fn settle(&mut self, st: &[Val], fate: Fate) -> R<()> {
        if fate.checks_invariants() {
            self.invariants(st)?;
        }
        if fate.explored() {
            self.view(st)?;
        }
        Ok(())
    }

    /// [`Self::settle`] on an exact state, evaluating its invariants once however often the
    /// search generates it, since their proof is the same each time
    fn settle_exact(
        &mut self,
        checked: &mut HashSet<Vec<CanonValue>>,
        key: &[CanonValue],
        st: &[Val],
        fate: Fate,
    ) -> R<()> {
        if fate.checks_invariants() && checked.insert(key.to_vec()) {
            self.invariants(st)?;
        }
        if fate.explored() {
            self.view(st)?;
        }
        Ok(())
    }

    /// The state graph from `first`, state by state while it stays small and exact, by
    /// covers past that
    fn walk(&mut self, first: Vec<Vec<Val>>) -> R<()> {
        let mut kept_set: HashSet<Vec<CanonValue>> = HashSet::new();
        let mut checked: HashSet<Vec<CanonValue>> = HashSet::new();
        let mut constraint_holds: HashMap<Vec<CanonValue>, bool> = HashMap::new();
        let mut frontier: VecDeque<Vec<Val>> = VecDeque::new();
        let mut kept: Vec<Option<Cover>> = vec![None; self.nvars];
        let mut exact_mode = true;

        // Init's states meet only the state constraints (`DoInitFunctor.addElement`)
        for st in first {
            match exact(&st) {
                Some(key) if exact_mode => {
                    let keep = match constraint_holds.get(&key) {
                        Some(k) => *k,
                        None => {
                            let k = self.constrained(&st)?;
                            constraint_holds.insert(key.clone(), k);
                            k
                        }
                    };
                    let fate = Fate::of(keep, || kept_set.insert(key.clone()));
                    self.settle_exact(&mut checked, &key, &st, fate)?;
                    if fate.explored() {
                        join_into(self.search.init, &mut kept, &st)?;
                        frontier.push_back(st);
                    }
                }
                Some(_) | None => {
                    exact_mode = false;
                    if self.constrained(&st)? {
                        // the rounds over covers check the kept states
                        join_into(self.search.init, &mut kept, &st)?;
                    } else {
                        self.settle(&st, Fate::Discarded)?;
                    }
                }
            }
        }
        exact_mode &= self.all_exact();

        let next = &self.input.plan.next;
        while exact_mode && let Some(pre) = frontier.pop_front() {
            for post in self.successors(&pre)? {
                let Some(key) = exact(&post) else {
                    exact_mode = false;
                    if self.constrained(&post)? && self.action_constrained(&pre, &post)? {
                        join_into(next, &mut kept, &post)?;
                    } else {
                        self.settle(&post, Fate::Discarded)?;
                    }
                    continue;
                };
                let keep_state = match constraint_holds.get(&key) {
                    Some(k) => *k,
                    None => {
                        let k = self.constrained(&post)?;
                        constraint_holds.insert(key.clone(), k);
                        k
                    }
                };
                // TLC evaluates the action constraints only where the state constraints keep
                // the state (`ModelChecker.doNext`)
                let keep = keep_state && self.action_constrained(&pre, &post)?;
                let fate = Fate::of(keep, || kept_set.insert(key.clone()));
                self.settle_exact(&mut checked, &key, &post, fate)?;
                if fate.explored() {
                    join_into(next, &mut kept, &post)?;
                    frontier.push_back(post);
                }
            }
            // every state met so far has its constraint answer recorded once
            if constraint_holds.len() > STATE_LIMIT || !self.all_exact() {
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

    /// Whether every generated cover still holds its values one by one
    fn all_exact(&self) -> bool {
        self.generated.iter().flatten().all(Cover::is_exact)
    }

    /// Rounds over the kept covers until they settle, then what TLC evaluates on the states
    /// they allow and on every successor of those the constraints discard
    fn rounds(&mut self, kept: Vec<Option<Cover>>) -> R<()> {
        let next = &self.input.plan.next;
        // no kept state: the search explores nothing
        let Some(mut kept) = kept.into_iter().collect::<Option<Vec<Cover>>>() else {
            return Ok(());
        };
        let mut round = 0;
        loop {
            round += 1;
            if round > MAX_ROUNDS {
                return gap(
                    next,
                    format!("the reachable states do not settle within {MAX_ROUNDS} rounds"),
                );
            }
            let mut grown: Vec<Option<Cover>> = kept.iter().cloned().map(Some).collect();
            for pre in pre_states(next, &kept)? {
                for post in self.successors(&pre)? {
                    if self.constrained(&post)? && self.action_constrained(&pre, &post)? {
                        join_into(next, &mut grown, &post)?;
                    }
                }
            }
            let mut changed = false;
            for (old, new) in kept.iter_mut().zip(grown) {
                let Some(new) = new else { continue };
                if *old == new {
                    continue;
                }
                let settled = match round > WIDEN_AFTER {
                    true => old.widen(&new).map_err(|l| lost(next, l))?,
                    false => new,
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
        for pre in pre_states(next, &kept)? {
            self.settle(&pre, Fate::New)?;
            for post in self.successors(&pre)? {
                if !(self.constrained(&post)? && self.action_constrained(&pre, &post)?) {
                    self.settle(&post, Fate::Discarded)?;
                }
            }
        }
        Ok(())
    }
}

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

/// Whether some path of a predicate's flow is `TRUE`
fn holds_somewhere(f: Flow<'_, super::transfer::BooleanResult>) -> bool {
    f.returns().any(|(b, _)| b.holds())
}

/// The states the covers allow, as a product of each variable's choices, the widest exact
/// cover generalized while there are more than [`STATE_LIMIT`]
fn pre_states(at: &Expr, covers: &[Cover]) -> R<Vec<Vec<Val>>> {
    let mut covers = covers.to_vec();
    loop {
        let size = covers
            .iter()
            .try_fold(1usize, |n, c| n.checked_mul(c.width()));
        if size.is_some_and(|n| n <= STATE_LIMIT) {
            break;
        }
        let mut order: Vec<usize> = (0..covers.len())
            .filter(|&i| covers[i].width() > 1)
            .collect();
        order.sort_by_key(|&i| std::cmp::Reverse(covers[i].width()));
        let mut coarsened = false;
        for i in order {
            if let Ok(c) = covers[i].coarsen()
                && c.width() < covers[i].width()
            {
                covers[i] = c;
                coarsened = true;
                break;
            }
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
