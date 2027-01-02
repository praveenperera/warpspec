//! Recovery of a liveness counterexample's states under a VIEW

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named};
use crate::early::Known;
use crate::error::{Fault, R, RecoveryGap};
use crate::eval::Deferral;
use crate::list::List;
use crate::live;
use crate::memory::{BudgetedTable, BudgetedVec};
use crate::regenerated::Rebuilt;
use crate::value::{Items, Value};

use crate::check::failure::{recovery, recovery_gap};
use crate::check::recovery::Step;
use crate::check::recovery::recovered_fault;
use crate::check::search::Search;
use crate::check::store::node_id;
use crate::check::witness::Evidence;

/// Who walks Init or Next again
#[derive(Clone, Copy, PartialEq, Eq)]
enum WalkOf {
    /// TLC too, whose coverage counts it
    Tlc,
    /// This checker alone, looking for what TLC's own walk will meet
    Checker,
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// The first successor of `from` Next generates in kept node `to`'s view under the VIEW,
    /// with its action, as TLC recovers a liveness counterexample's next state from its
    /// fingerprint: action by action with no CONSTRAINT, each action's successors in full, the
    /// first that fingerprints alike. What TLC's recovery fails on, an action generating more
    /// than `-maxSetSize` or an error, is refused. The VIEW calls no runtime operator, and
    /// any effect Next would run is refused rather than run again. `from` is at TLC level
    /// `level`, its depth in the trace
    fn first_of_view(
        &self,
        from: &List<Value>,
        to: u32,
        level: u64,
    ) -> R<Option<(Label, List<Value>)>> {
        let m = self.m;
        let (prints, regs) = (m.output.prints.len(), m.registers.values.borrow().clone());
        let r = {
            let _deferred = m.defer_as(Deferral::Liveness);
            m.with_levels(level, None, || {
                self.first_of_view_in(from, &self.replay_key(to), level, WalkOf::Checker)
            })
        };
        m.output.prints.truncate(prints);
        *m.registers.values.borrow_mut() = regs;
        r
    }

    /// The first state Init generates in kept initial node `to`'s view under the VIEW, as TLC
    /// recovers a liveness counterexample's first state from its fingerprint: with no
    /// CONSTRAINT, so it may be one the CONSTRAINT prunes, ahead of the state `to` stands
    /// for. An error fingerprinting a state before the match, which TLC's recovery raises
    /// too, is refused, as is any effect Init would run again
    fn first_initial_of_view(&self, to: u32) -> R<List<Value>> {
        let m = self.m;
        let (prints, regs) = (m.output.prints.len(), m.registers.values.borrow().clone());
        let r = {
            let _deferred = m.defer_as(Deferral::Liveness);
            self.first_initial_of_view_in(&self.replay_key(to), WalkOf::Checker)
        };
        m.output.prints.truncate(prints);
        *m.registers.values.borrow_mut() = regs;
        r
    }

    /// [`Self::first_initial_of_view`]'s walk over Init's states, to the first of key `want`,
    /// counted as `by` says
    fn first_initial_of_view_in(&self, want: &Value, by: WalkOf) -> R<List<Value>> {
        let (m, prog) = (self.m, self.prog);
        let mut buf = vec![None; prog.hir.vars.len()];
        let mut found: Option<List<Value>> = None;
        let res = {
            let found = &mut found;
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                if by == WalkOf::Tlc {
                    m.output.regenerated.initial();
                }
                // Tool.getState enumerates all of Init even after it finds the fingerprint
                if found.is_some() {
                    return Ok(true);
                }
                let t = t.to_list();
                let (key, norm_t) = self.key_and_state(&t, 1)?;
                let t = norm_t.unwrap_or(t);
                if key == *want {
                    *found = Some(t);
                }
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            m.output.regenerated.of_init(by == WalkOf::Tlc, || {
                enumerate_init(m, self.init, &mut buf, &mut sink, None)
            })
        };
        if let Err(f) = res {
            return Err(recovered_fault(f.fault));
        }
        found.ok_or_else(|| recovery("an initial state Init does not give again"))
    }

    /// How many actions TLC splits Next into, which its recovery and its liveness revisit
    /// generate one at a time
    pub(in crate::check) fn recovery_actions(&self) -> R<usize> {
        self.m.next_actions().map(<[_]>::len).map_err(|e| match e {
            crate::action::split::SplitFailure::Refused(f) => f,
            crate::action::split::SplitFailure::Startup(m) => Fault::unsupported(m),
        })
    }

    /// [`Self::first_of_view`]'s walk over the successors of `from` at TLC level `level`, to the
    /// first of key `want`, which leaves the machine's level there for the caller to restore,
    /// and counts what it gives as `by` says
    fn first_of_view_in(
        &self,
        from: &List<Value>,
        want: &Value,
        level: u64,
        by: WalkOf,
    ) -> R<Option<(Label, List<Value>)>> {
        let (m, prog) = (self.m, self.prog);
        let cap = prog.max_set_size;
        let mut buf = vec![None; prog.hir.vars.len()];
        // the match and the action it is in, once found
        let mut matched: Option<(u64, Label, List<Value>)> = None;
        let mut rebuilt = Rebuilt::new(m, by == WalkOf::Tlc);
        let mut problem: Option<Fault> = None;
        let _level = m.at_level(level);
        // set once an action matched or passed the cap: TLC finishes that action and enters
        // no other
        let done = std::cell::Cell::new(false);
        let actions = self.recovery_actions()?;
        let res = {
            let (matched, problem) = (&mut matched, &mut problem);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
                let split = act.split();
                if matched.as_ref().is_some_and(|(s, ..)| *s != split) {
                    return Ok(false);
                }
                if rebuilt.next(act) > cap {
                    *problem = Some(recovery_gap(
                        RecoveryGap::MaxSetSize,
                        "an action generating more than -maxSetSize successors",
                    ));
                    done.set(true);
                    return Ok(false);
                }
                if matched.is_some() {
                    return Ok(true);
                }
                let t = t.to_list();
                let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                let key_res = self.key_and_state(&t, level + 1);
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                let (key, norm_t) = key_res?;
                let t = norm_t.unwrap_or(t);
                if key == *want {
                    *matched = Some((split, act.label(), t));
                    done.set(true);
                }
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            if prog.uses_random_search {
                m.seed_state_rng(from);
            }
            let mut res = Ok(0);
            for index in 0..actions {
                res = crate::action::action_states(m, from, &mut buf, index, &mut sink);
                buf.iter_mut().for_each(|x| *x = None);
                if res.is_err() || done.get() {
                    break;
                }
            }
            res
        };
        match &res {
            Ok(_) => rebuilt.ended(),
            Err(f) => rebuilt.raised(f.split),
        }
        let split = matched.as_ref().map(|(s, ..)| *s);
        match res {
            Ok(_) => {}
            // TLC never generates an action after the match's
            Err(f) if split.is_some() && f.split.is_some() && f.split != split => {
                if f.fault.is_refusal() {
                    return Err(f.fault);
                }
            }
            Err(f) => return Err(recovered_fault(f.fault)),
        }
        if let Some(p) = problem {
            return Err(p);
        }
        Ok(matched.map(|(_, l, t)| (l, t)))
    }

    /// The state of key `want` as TLC recovers it, with the effects of doing so: by Init where
    /// `from` is None, else by Next from state `from` at depth `level`
    fn recover_to(&self, from: Option<&List<Value>>, want: &Value, level: u64) -> R<List<Value>> {
        self.m.with_levels(0, None, || match from {
            None => self.first_initial_of_view_in(want, WalkOf::Tlc),
            Some(from) => self
                .first_of_view_in(from, want, level, WalkOf::Tlc)?
                .map(|(_, state)| state)
                .ok_or_else(|| recovery("a lasso step Next does not give again")),
        })
    }

    /// The step back from a lasso's last state `from`, at depth `level`, to the one of key
    /// `want`, as TLC recovers it
    fn close_at(&self, from: &List<Value>, want: &Value, level: u64) -> R<()> {
        self.m
            .with_levels(level, None, || {
                self.first_of_view_in(from, want, level, WalkOf::Tlc)
            })?
            .ok_or_else(|| recovery("a missing lasso closing action"))?;
        Ok(())
    }

    /// Every successor of `from`, in the order Next generates them, with its action's split,
    /// its action and the kept node of its view, if any, generated as
    /// [`Self::first_of_view`] generates them; None where generating them fails, an action
    /// generates more than `-maxSetSize`, or a VIEW raises an error, none of which TLC's
    /// recovery of one step need meet
    fn successors_by_view(&self, from: &List<Value>) -> Option<ViewSuccs> {
        let m = self.m;
        let (prints, regs, rng) = (
            m.output.prints.len(),
            m.registers.values.borrow().clone(),
            m.rng_state(),
        );
        let r = {
            let _deferred = m.defer_as(Deferral::Liveness);
            self.successors_by_view_in(from)
        };
        m.set_rng_state(rng);
        m.output.prints.truncate(prints);
        *m.registers.values.borrow_mut() = regs;
        r
    }

    /// [`Self::successors_by_view`]'s walk over the successors
    fn successors_by_view_in(&self, from: &List<Value>) -> Option<ViewSuccs> {
        let (m, prog) = (self.m, self.prog);
        let cap = prog.max_set_size;
        let mut buf = vec![None; prog.hir.vars.len()];
        let mut out: ViewSuccs = Vec::new();
        let mut run: Option<(u64, u64)> = None;
        let mut over = false;
        let _level = m.at_level(1);
        let res = {
            let (out, run, over) = (&mut out, &mut run, &mut over);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
                let split = act.split();
                let count = match run {
                    Some((s, n)) if *s == split => {
                        *n += 1;
                        *n
                    }
                    _ => {
                        *run = Some((split, 1));
                        1
                    }
                };
                if count > cap {
                    *over = true;
                    return Ok(false);
                }
                let t = t.to_list();
                let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                let key_res = self.key_and_state(&t, 2);
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                let (key, norm_t) = key_res?;
                let t = norm_t.unwrap_or(t);
                out.push((split, act.label(), t, self.node_of(&key)));
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            if prog.uses_random_search {
                m.seed_state_rng(from);
            }

            enumerate_named(m, from, &mut buf, &mut sink)
        };
        (res.is_ok() && !over).then_some(out)
    }

    /// The same key as key_and_state, including when the state itself is the key
    fn replay_key(&self, to: u32) -> Value {
        self.seen.keys.get(to as usize).cloned().unwrap_or_else(|| {
            Value::tuple(Items::small_shared(self.nodes[to as usize].state.clone()))
        })
    }

    /// The kept node whose key is `key`
    fn node_of(&self, key: &Value) -> Option<u32> {
        let seen = &self.seen;
        seen.table
            .find(key.hash64(), |&j| seen.keys[j as usize] == *key)
            .copied()
    }
}

/// Each successor of a state with its action's split, its action and the node of its view
type ViewSuccs = Vec<(u64, Label, List<Value>, Option<u32>)>;

/// TLC's recovery of a liveness counterexample's states under a VIEW (`live::Replay`): the
/// states it meets, numbered, and what it found from each, as the checks of the replay ask
/// for the same step many times
pub(in crate::check) struct ViewReplay<'s, 'm, 'p, E> {
    search: &'s Search<'m, 'p, E>,
    pub(in crate::check) states: RefCell<BudgetedVec<List<Value>>>,
    /// The states' numbers, keyed by state hash
    numbers: RefCell<BudgetedTable<u32>>,
    /// Each state's successors in the order Next generates them, or none where generating
    /// them all fails or one fingerprints with an error, which TLC's recovery may never
    /// reach, so each step from it is recovered alone
    succs: RefCell<HashMap<u32, Option<Rc<[ViewSucc]>>>>,
    /// The steps recovered alone, by state and node
    alone: RefCell<HashMap<(u32, u32), Option<Recovered>>>,
    /// The number of the first state Init generates in each initial node's view, by node
    pub(in crate::check) initial: RefCell<HashMap<u32, u32>>,
}

/// A step recovered: its action and the number of the state it reached
type Recovered = (Label, u32);

/// A successor Next generated: its action's split, the action, its number and the node of
/// its view, if one was kept
struct ViewSucc {
    split: u64,
    label: Label,
    number: u32,
    node: Option<u32>,
}

impl<'s, 'm, 'p, E: Evidence> ViewReplay<'s, 'm, 'p, E> {
    pub(in crate::check) fn new(search: &'s Search<'m, 'p, E>) -> Self {
        ViewReplay {
            search,
            states: RefCell::default(),
            numbers: RefCell::default(),
            succs: RefCell::default(),
            alone: RefCell::default(),
            initial: RefCell::default(),
        }
    }

    /// Recover the concrete states TLC prints for a finite safety counterexample
    pub(in crate::check) fn safety_path(&self, path: &[u32]) -> R<Vec<Step>> {
        use live::Replay;
        let mut current = self.initial(path[0])?;
        let mut steps = vec![(self.state(current), None, false, None)];
        for &to in &path[1..] {
            let (label, target) = self
                .first_of_view(current, to)?
                .ok_or_else(|| recovery("a missing safety step"))?;
            steps.push((self.state(target), Some(label), false, None));
            current = target;
        }
        Ok(steps)
    }

    /// Whether no other state is merged into the ones `path` keeps: `steps` recovered each
    /// node's own, and so is every successor of one that stays on the path. The tableau then
    /// followed this very behavior, in whatever form each step built its values
    pub(in crate::check) fn merges_nothing(&self, path: &[u32], steps: &[Step]) -> R<bool> {
        let kept = |node: u32| &self.search.nodes[node as usize].state;
        for (&node, step) in path.iter().zip(steps) {
            if !self.search.same_state(&step.0, kept(node))? {
                return Ok(false);
            }
            let from = live::Replay::number(self, &step.0)?;
            let Some(all) = self.successors(from)? else {
                return Ok(false);
            };
            for x in all.iter() {
                let Some(to) = x.node.filter(|n| path.contains(n)) else {
                    continue;
                };
                let t = live::Replay::state(self, x.number);
                if !self.search.same_state(&t, kept(to))? {
                    return Ok(false);
                }
            }
        }
        Ok(path.len() == steps.len())
    }

    /// The successors of the state numbered `from`, all of them, as [`ViewReplay::succs`]
    /// keeps them
    fn successors(&self, from: u32) -> R<Option<Rc<[ViewSucc]>>> {
        if let Some(hit) = self.succs.borrow().get(&from) {
            return Ok(hit.clone());
        }
        let s = live::Replay::state(self, from);
        let found = match self.search.successors_by_view(&s) {
            Some(all) => {
                let mut v = Vec::with_capacity(all.len());
                for (split, label, t, node) in all {
                    v.push(ViewSucc {
                        split,
                        label,
                        number: live::Replay::number(self, &t)?,
                        node,
                    });
                }
                Some(Rc::from(v))
            }
            None => None,
        };
        self.succs.borrow_mut().insert(from, found.clone());
        Ok(found)
    }
}

impl<E: Evidence> live::RecoverSteps for ViewReplay<'_, '_, '_, E> {
    fn recover_step(&self, from: Option<&List<Value>>, to: u32, level: u64) -> R<List<Value>> {
        self.search
            .recover_to(from, &self.search.replay_key(to), level)
    }

    fn close_cycle(&self, from: &List<Value>, to: u32, level: u64) -> R<()> {
        self.search
            .close_at(from, &self.search.replay_key(to), level)
    }
}

/// TLC's recovery of a counterexample over states a search need not have kept, with no VIEW
/// and no SYMMETRY, so a state is its own key
pub(in crate::check) struct StateReplay<'s, 'm, 'p, E> {
    pub(in crate::check) search: &'s Search<'m, 'p, E>,
    pub(in crate::check) states: &'s [List<Value>],
}

impl<E: Evidence> StateReplay<'_, '_, '_, E> {
    fn key(&self, to: u32) -> R<Value> {
        let state = self
            .states
            .get(to as usize)
            .ok_or_else(|| recovery("a state outside the counterexample"))?;
        Ok(Value::tuple(Items::small_shared(state.clone())))
    }
}

impl<E: Evidence> live::RecoverSteps for StateReplay<'_, '_, '_, E> {
    fn recover_step(&self, from: Option<&List<Value>>, to: u32, level: u64) -> R<List<Value>> {
        self.search.recover_to(from, &self.key(to)?, level)
    }

    fn close_cycle(&self, from: &List<Value>, to: u32, level: u64) -> R<()> {
        self.search.close_at(from, &self.key(to)?, level)
    }
}

impl<E: Evidence> live::Replay for ViewReplay<'_, '_, '_, E> {
    fn number(&self, s: &List<Value>) -> R<u32> {
        let h = Value::seq_hash(s.iter());
        let gate = &self.search.m.limits.memory;
        let states = &mut *self.states.borrow_mut();
        let mut numbers = self.numbers.borrow_mut();
        if let Some(&n) = numbers.find(h, |&n| states[n as usize] == *s) {
            return Ok(n);
        }
        let n = node_id(states.len())?;
        let kept = states.len();
        states.push(s.clone(), Some(gate), || {
            format!("VIEW replay states ({kept} numbered)")
        })?;
        numbers.reserve(
            1,
            |&j| Value::seq_hash(states[j as usize].iter()),
            Some(gate),
            || format!("VIEW replay states ({kept} numbered)"),
        )?;
        numbers.insert_unique(h, n, |&j| Value::seq_hash(states[j as usize].iter()));
        Ok(n)
    }

    fn state(&self, n: u32) -> List<Value> {
        self.states.borrow()[n as usize].clone()
    }

    fn initial(&self, node: u32) -> R<u32> {
        let search = self.search;
        let kept = &search.nodes[node as usize].state;
        // with no active CONSTRAINT Init's first state in a view is the one the search kept for it
        if !search.m.constraints().prunes_states() {
            return self.number(kept);
        }
        if let Some(&hit) = self.initial.borrow().get(&node) {
            return Ok(hit);
        }
        let t = search.first_initial_of_view(node)?;
        let n = self.number(&t)?;
        self.initial.borrow_mut().insert(node, n);
        Ok(n)
    }

    fn first_of_view(&self, from: u32, to: u32) -> R<Option<(Label, u32)>> {
        if let Some(all) = self.successors(from)? {
            // TLC generates the actions one after another, each in full, up to the one the
            // match is in, and fails where one of those generates more than -maxSetSize
            let cap = self.search.prog.max_set_size;
            let mut run: Option<(u64, u64)> = None;
            let mut matched: Option<&ViewSucc> = None;
            for x in all.iter() {
                if matched.is_some_and(|m| m.split != x.split) {
                    break;
                }
                let count = match &mut run {
                    Some((split, n)) if *split == x.split => {
                        *n += 1;
                        *n
                    }
                    _ => {
                        run = Some((x.split, 1));
                        1
                    }
                };
                if count > cap {
                    return Err(recovery_gap(
                        RecoveryGap::MaxSetSize,
                        "an action generating more than -maxSetSize successors",
                    ));
                }
                if matched.is_none() && x.node == Some(to) {
                    matched = Some(x);
                }
            }
            return Ok(matched.map(|x| (x.label.clone(), x.number)));
        }
        if let Some(hit) = self.alone.borrow().get(&(from, to)) {
            return Ok(hit.clone());
        }
        let s = self.state(from);
        // the replay's successors are numbered by state alone, as [`Self::successors`] keeps
        // them, so it steps from each at the level of an initial state's successors
        let r = match self.search.first_of_view(&s, to, 1)? {
            Some((l, t)) => Some((l, self.number(&t)?)),
            None => None,
        };
        self.alone.borrow_mut().insert((from, to), r.clone());
        Ok(r)
    }
}
