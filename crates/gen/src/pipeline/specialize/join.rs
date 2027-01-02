//! The branches of a conditional action joined where the rest of the path goes on alike
//!
//! TLC walks the one branch its condition picks and then the conjuncts after the conditional.
//! Written once after every branch, the conjuncts after `n` conditionals in a row are written
//! `2^n` times. Where each branch has at most one path and the paths assign the same variables,
//! the conditional is instead a value: what the branch taken assigned, and whether a guard in it
//! held. The rest of the path follows it once. The branch taken still evaluates what TLC
//! evaluates, in its order and before the rest, and still gives no more than one successor
//!
//! A joined variable no longer has the value the path statically gave it, so a later conjunct
//! may be declined that is not declined in a copy. Only a program whose copies outgrow the
//! compiler is written this way ([`Written`])

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use warpspec_sema::hir::{ExprId, VarId};

use super::action::{Cont, one_path};
use super::expansion::Written;
use super::outcome::{Fails, Halt};
use super::{Assignment, Before, Binding, Mode, R, SlotValue, Spec, St, sorts, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::core_ir::{Action, CoreExpr, CoreVal, Def, Sort, Stmt, TempId};

/// Where the paths of a branch that is being joined end
pub(super) struct Arrivals<'a> {
    /// What each path assigned, in the order of their ends in the region
    paths: RefCell<Vec<St<'a>>>,
    /// Whether a part of the branch needs the rest of the path itself
    apart: Cell<bool>,
    /// What follows the conditional
    pub(super) rest: Rc<Cont<'a>>,
}

impl<'a> Arrivals<'a> {
    pub(super) fn arrive(&self, st: St<'a>) -> Action {
        self.paths.borrow_mut().push(st);
        Action::Found
    }

    pub(super) fn needs_rest(&self) {
        self.apart.set(true);
    }
}

/// What a joined conditional leaves with: the variables its branches assigned
struct Row<'a> {
    /// Whether a path may end at a guard that does not hold
    guarded: bool,
    /// The variables whose value the branch taken decides
    slots: Vec<(usize, Binding<'a>)>,
    /// The variables every path gives one value, which no branch has to yield
    settled: Vec<(usize, Settled<'a>)>,
}

impl Row<'_> {
    /// How many values the conditional leaves with
    fn width(&self) -> usize {
        self.slots.len() + usize::from(self.guarded)
    }
}

/// A value every path of a conditional gives a variable
enum Settled<'a> {
    Assigned(Assignment<'a>),
    /// The value the variable has now, read again after the branches
    Current(Binding<'a>),
}

/// How many paths of `a` go on, and whether any stops at a guard: none for a region that is no
/// tree of conditions
fn paths(a: &Action) -> Option<(usize, bool)> {
    match a {
        Action::Found => Some((1, false)),
        Action::Disabled => Some((0, true)),
        Action::Raise(_) => Some((0, false)),
        Action::Do(_, rest) => paths(rest),
        Action::If { then, els, .. } => {
            let ((a, x), (b, y)) = (paths(then)?, paths(els)?);
            Some((a + b, x || y))
        }
        Action::Choose(_) | Action::ForEach { .. } | Action::Generate(_) => None,
    }
}

/// The temporaries of `a` that hold the current value of a variable
fn current(a: &Action, reads: &mut HashMap<TempId, VarId>) {
    match a {
        Action::Do(stmts, rest) => {
            for s in stmts {
                if let Stmt::Let {
                    dst,
                    def: Def::Expr(CoreExpr::ReadVar(v)),
                    ..
                } = s
                {
                    reads.insert(*dst, *v);
                }
            }
            current(rest, reads);
        }
        Action::If { then, els, .. } => {
            current(then, reads);
            current(els, reads);
        }
        Action::Found
        | Action::Disabled
        | Action::Raise(_)
        | Action::Choose(_)
        | Action::ForEach { .. }
        | Action::Generate(_) => {}
    }
}

/// Walks one branch of a conditional up to the continuation it is given
type Arm<'f, 'a> = dyn Fn(&mut Spec<'a>, Rc<Cont<'a>>, St<'a>) -> R<Action> + 'f;

impl<'a> Spec<'a> {
    /// Walks `then` where `c`, known only at run time, holds and `els` elsewhere, each going on
    /// with `k`. `site` names the conditional
    pub(super) fn branches(
        &mut self,
        c: CoreVal,
        site: ExprId,
        k: &Rc<Cont<'a>>,
        st: &St<'a>,
        then: impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> R<Action>,
        els: impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> R<Action>,
    ) -> R<Action> {
        match self.written {
            Written::Copied | Written::Apart => self.copies |= !k.short(),
            Written::Once | Written::Shallow => {
                if let Some((joined, row)) = self.join_branches(&c, site, k, st, &then, &els)? {
                    return self.leave_joined(joined, row, k, st.clone());
                }
            }
        }
        let then = self.branch(|s| then(s, k.clone(), st.clone()))?;
        let els = self.branch(|s| els(s, k.clone(), st.clone()))?;
        Ok(Action::If {
            cond: c,
            then: Box::new(then),
            els: Box::new(els),
        })
    }

    /// The value of the conditional and what it holds, or none where its branches do not join
    fn join_branches(
        &mut self,
        c: &CoreVal,
        site: ExprId,
        k: &Rc<Cont<'a>>,
        st: &St<'a>,
        then: &impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> R<Action>,
        els: &impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> R<Action>,
    ) -> R<Option<(CoreVal, Row<'a>)>> {
        if !matches!(st.mode, Mode::Next | Mode::Witness)
            || matches!(st.before, Before::Walked { .. })
            || k.short()
            || self.unjoined.contains(&site)
        {
            return Ok(None);
        }
        let mark = self.mark();
        match self.try_join(c, k, st, then, els) {
            Ok(Some(joined)) => {
                self.keep(mark);
                return Ok(Some(joined));
            }
            Err(h @ Halt::Halted(_)) => {
                self.forget(mark);
                return Err(h);
            }
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
        }
        self.forget(mark);
        if self.unjoined.insert(site)
            && let Some(log) = &mut self.changes
        {
            log.unjoined.push(site);
        }
        Ok(None)
    }

    fn try_join(
        &mut self,
        c: &CoreVal,
        k: &Rc<Cont<'a>>,
        st: &St<'a>,
        then: &Arm<'_, 'a>,
        els: &Arm<'_, 'a>,
    ) -> R<Option<(CoreVal, Row<'a>)>> {
        let arm = |s: &mut Self, f: &Arm<'_, 'a>| {
            let ends = Rc::new(Arrivals {
                paths: RefCell::default(),
                apart: Cell::new(false),
                rest: k.clone(),
            });
            let region = s.branch(|s| f(s, Rc::new(Cont::Arrive(ends.clone())), st.clone()))?;
            let arrived = ends.paths.take();
            // a trial inside the branch also arrives, and its path is no end of the region
            let whole = !ends.apart.get()
                && one_path(&region)
                && paths(&region).is_some_and(|(n, _)| n == arrived.len());
            Ok::<_, Halt>(whole.then_some((region, arrived)))
        };
        let Some((then, x)) = arm(self, then)? else {
            return Ok(None);
        };
        let Some((els, y)) = arm(self, els)? else {
            return Ok(None);
        };
        // a branch that never goes on copies nothing
        if x.is_empty() || y.is_empty() {
            return Ok(None);
        }
        let Some(row) = self.joined_row([&then, &els], &x, &y, st) else {
            return Ok(None);
        };
        let joined = self.cond(
            c.clone(),
            |s| s.arrived(then, &x, &row),
            |s| s.arrived(els, &y, &row),
        )?;
        Ok(Some((joined, row)))
    }

    /// What the paths that arrived leave with, none where they assigned different variables or
    /// no register holds both of their values
    fn joined_row(
        &self,
        regions: [&Action; 2],
        x: &[St<'a>],
        y: &[St<'a>],
        st: &St<'a>,
    ) -> Option<Row<'a>> {
        let mut reads = HashMap::new();
        let mut guarded = false;
        for region in regions {
            current(region, &mut reads);
            guarded |= paths(region)?.1;
        }
        let mut row = Row {
            guarded,
            slots: Vec::new(),
            settled: Vec::new(),
        };
        for (i, before) in st.primed.iter().enumerate() {
            let given: Vec<_> = x.iter().chain(y).map(|st| &st.primed[i]).collect();
            if before.is_some() || given.iter().all(|a| a.is_none()) {
                continue;
            }
            let given: Vec<&Assignment> = given.into_iter().flatten().collect();
            if given.len() != x.len() + y.len() {
                return None;
            }
            let first = given[0];
            if !given.iter().all(|a| a.facts.same(&first.facts)) {
                return None;
            }
            // one temporary both branches name was bound before them
            if given.iter().all(|a| a.held == first.held) {
                row.settled.push((i, Settled::Assigned(first.clone())));
                continue;
            }
            let values: Vec<&CoreVal> = given.iter().filter_map(|a| a.held.built()).collect();
            if values.len() != given.len() {
                return None;
            }
            let v = VarId::from_index(i);
            let now = |x: &&CoreVal| match x {
                CoreVal::Dynamic(t, _) => reads.get(t) == Some(&v),
                CoreVal::Static(_) => false,
            };
            if values.iter().all(now) {
                row.settled.push((i, Settled::Current(first.facts.clone())));
                continue;
            }
            let mut sorts: Vec<Sort> = values.into_iter().map(sorts::of).collect();
            if guarded {
                // a path that stops at a guard yields what the variable holds now
                if i >= self.vars() {
                    return None;
                }
                sorts.push(self.var_sort(v));
            }
            let whole = sorts.iter().any(sorts::has_dynamic);
            if !whole && sorts::has_dynamic(&sorts::join_all(sorts.into_iter())) {
                return None;
            }
            row.slots.push((i, first.facts.clone()));
        }
        Some(row)
    }

    /// The region `a` of a branch as a value, whose paths arrived with `at`
    fn arrived(&mut self, a: Action, at: &[St<'a>], row: &Row<'a>) -> R<CoreVal> {
        match a {
            Action::Found => {
                let [st] = at else {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a joined path that ends twice",
                    );
                };
                self.yielded(Some(st), row)
            }
            Action::Disabled => self.yielded(None, row),
            Action::Raise(site) => Err(Halt::Fails(Fails::Raise(site))),
            Action::Do(stmts, rest) => {
                stmts.into_iter().for_each(|s| self.b.push(s));
                self.arrived(*rest, at, row)
            }
            Action::If { cond, then, els } => {
                let n = paths(&then).map_or(0, |(n, _)| n);
                let (x, y) = at.split_at(n);
                self.cond(
                    cond,
                    |s| s.arrived(*then, x, row),
                    |s| s.arrived(*els, y, row),
                )
            }
            Action::Choose(_) | Action::ForEach { .. } | Action::Generate(_) => unsupported(
                DeclineRule::UnprovenOperation,
                "a joined path with several ends",
            ),
        }
    }

    /// What a path leaves the conditional with: whether it goes on, where a guard decides that,
    /// and then the value of each variable of `row`
    fn yielded(&mut self, st: Option<&St<'a>>, row: &Row<'a>) -> R<CoreVal> {
        let mut parts = Vec::with_capacity(row.width());
        if row.guarded {
            parts.push(self.bool(st.is_some()));
        }
        for (i, _) in &row.slots {
            let assigned = st.and_then(|st| st.primed[*i].as_ref());
            parts.push(match assigned.map(|a| &a.held) {
                Some(SlotValue::Built(x)) => x.clone(),
                Some(SlotValue::Unbuilt(_)) => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a joined path that left a set unbuilt",
                    );
                }
                None => self.now(VarId::from_index(*i)),
            });
        }
        if row.width() < 2 {
            return Ok(parts.pop().unwrap_or_else(|| self.bool(true)));
        }
        // a tuple whatever the sorts of its parts, which no later read counts
        let sorts = parts.iter().map(sorts::of).collect();
        Ok(self.bind(CoreExpr::MakeSeq(parts), Sort::Tuple(sorts)))
    }

    /// The value `v` has in the state the action starts from
    fn now(&mut self, v: VarId) -> CoreVal {
        match self.fixed(v) {
            Some(x) => x,
            None => {
                let sort = self.var_sort(v);
                self.bind(CoreExpr::ReadVar(v), sort)
            }
        }
    }

    /// The rest of the path after the branches, where the one taken goes on
    fn leave_joined(
        &mut self,
        joined: CoreVal,
        row: Row<'a>,
        k: &Rc<Cont<'a>>,
        mut st: St<'a>,
    ) -> R<Action> {
        let width = row.width();
        let part = |s: &mut Self, i: usize| match width {
            1 => Ok(joined.clone()),
            _ => s.apply(joined.clone(), s.int(i + 1)?, None),
        };
        let holds = match row.guarded {
            true => part(self, 0)?,
            false => self.bool(true),
        };
        let first = usize::from(row.guarded);
        self.guarded_by(holds, |s| {
            for (i, settled) in row.settled {
                st.primed[i] = Some(match settled {
                    Settled::Assigned(a) => a,
                    Settled::Current(facts) => facts.bind(s.now(VarId::from_index(i))),
                });
            }
            for (at, (i, facts)) in row.slots.into_iter().enumerate() {
                st.primed[i] = Some(facts.bind(part(s, first + at)?));
            }
            s.next_conj(k.clone(), st)
        })
    }
}
