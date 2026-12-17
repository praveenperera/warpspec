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
//! or not a constraint keeps it; only the states the constraints and action constraints may
//! keep are explored and have their invariants and VIEW evaluated, in TLC's order: the
//! constraints, then the action constraints, each stopping where one is sure to fail

use std::collections::{HashMap, HashSet, VecDeque};

use warpspec_sema::hir::{Expr, ExprId};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::CanonValue;

use super::domain::{Cover, Lost, Val};
use super::rules::Rules;
use super::transfer::{Cx, Flow, Halt, R, Summary, gap};

/// States the walk visits one by one before it keeps covers instead
const STATE_LIMIT: usize = 20_000;

/// Rounds over covers before a growing bound is widened
const WIDEN_AFTER: u32 = 3;

/// Rounds over covers before the solve gives up
const MAX_ROUNDS: u32 = 64;

/// What the solve proved
pub(crate) struct Reach {
    /// Every value each variable takes in a generated state, none where no state is
    /// generated
    pub generated: Vec<Option<Cover>>,
    /// Every value the VIEW takes in a kept state, where the check has one
    pub view: Option<Cover>,
    /// What each evaluated expression was proven to do
    pub proofs: HashMap<ExprId, Summary>,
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

struct Solver<'p> {
    rules: Rules<'p>,
    input: &'p CompilerInput<'p>,
    init: &'p Expr,
    nvars: usize,
    generated: Vec<Option<Cover>>,
    view: Option<Cover>,
}

/// The reachable states of `input`'s check and the proofs made evaluating them
pub(crate) fn solve<'p>(input: &'p CompilerInput<'p>, init: &'p Expr) -> R<Reach> {
    let nvars = input.program.vars.len();
    let mut s = Solver {
        rules: Rules::new(input),
        input,
        init,
        nvars,
        generated: vec![None; nvars],
        view: None,
    };
    let first = s.initial()?;
    s.walk(first)?;
    Ok(Reach {
        generated: s.generated,
        view: s.view,
        proofs: s.rules.into_proofs(),
    })
}

impl<'p> Solver<'p> {
    /// The states `Init` assigns in full
    fn initial(&mut self) -> R<Vec<Vec<Val>>> {
        let init = self.init;
        let f = self.rules.act(init, Cx::init(self.nvars))?.complete(init);
        self.rules.prove(init, f.summary());
        let states: Vec<Vec<Val>> = f.returns().map(|(st, _)| st).collect();
        for st in &states {
            join_into(init, &mut self.generated, st)?;
        }
        Ok(states)
    }

    /// The states `Next` assigns in full from `pre`
    fn successors(&mut self, pre: &[Val]) -> R<Vec<Vec<Val>>> {
        let next = &self.input.plan.next;
        let f = self.rules.act(next, Cx::next(pre.to_vec()))?.complete(next);
        self.rules.prove(next, f.summary());
        let states: Vec<Vec<Val>> = f.returns().map(|(st, _)| st).collect();
        for st in &states {
            join_into(next, &mut self.generated, st)?;
        }
        Ok(states)
    }

    /// Whether every predicate of `preds`, in order, may hold, each evaluated only where the
    /// ones before it may
    fn all_may_hold(&mut self, preds: &'p [Expr], cx: impl Fn() -> Cx<'p>) -> R<bool> {
        for p in preds {
            let f = self.rules.predicate(p, cx())?;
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

    /// The invariants (in order, each where those before it may hold) and the VIEW of a kept
    /// state
    fn check(&mut self, st: &[Val]) -> R<()> {
        let plan = self.input.plan;
        for (_, inv) in &plan.invariants {
            let f = self.rules.predicate(inv, Cx::state(st.to_vec()))?;
            if !holds_somewhere(f) {
                break;
            }
        }
        if let Some(view) = &plan.view {
            let f = self.rules.eval(view, Cx::state(st.to_vec()))?;
            for (v, _) in f.returns() {
                let one = Cover::of_val(&v).map_err(|l| lost(view, l))?;
                self.view = Some(match self.view.take() {
                    Some(c) => c.join(&one).map_err(|l| lost(view, l))?,
                    None => one,
                });
            }
        }
        Ok(())
    }

    /// The state graph from `first`, state by state while it stays small and exact, by
    /// covers past that
    fn walk(&mut self, first: Vec<Vec<Val>>) -> R<()> {
        let mut seen: HashSet<Vec<CanonValue>> = HashSet::new();
        let mut kept_set: HashSet<Vec<CanonValue>> = HashSet::new();
        let mut constraint_holds: HashMap<Vec<CanonValue>, bool> = HashMap::new();
        let mut frontier: VecDeque<Vec<Val>> = VecDeque::new();
        let mut kept: Vec<Option<Cover>> = vec![None; self.nvars];
        let mut exact_mode = true;

        for st in first {
            match exact(&st) {
                Some(key) if exact_mode => {
                    if !seen.insert(key.clone()) {
                        continue;
                    }
                    let keep = self.constrained(&st)?;
                    constraint_holds.insert(key.clone(), keep);
                    if keep {
                        kept_set.insert(key);
                        join_into(self.init, &mut kept, &st)?;
                        self.check(&st)?;
                        frontier.push_back(st);
                    }
                }
                Some(_) | None => {
                    exact_mode = false;
                    if self.constrained(&st)? {
                        join_into(self.init, &mut kept, &st)?;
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
                    }
                    continue;
                };
                seen.insert(key.clone());
                let keep_state = match constraint_holds.get(&key) {
                    Some(k) => *k,
                    None => {
                        let k = self.constrained(&post)?;
                        constraint_holds.insert(key.clone(), k);
                        k
                    }
                };
                if !keep_state || !self.action_constrained(&pre, &post)? {
                    continue;
                }
                if kept_set.insert(key) {
                    join_into(next, &mut kept, &post)?;
                    self.check(&post)?;
                    frontier.push_back(post);
                }
            }
            if seen.len() > STATE_LIMIT || !self.all_exact() {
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

    /// Rounds over the kept covers until they settle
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
        for st in pre_states(next, &kept)? {
            self.check(&st)?;
        }
        Ok(())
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
