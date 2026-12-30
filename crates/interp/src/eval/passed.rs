//! The states a costly invariant is known to hold in, by the values of the variables it reads

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};

use warpspec_sema::hir::{Expr, ExprKind, VarId};

use crate::error::R;
use crate::eval::Machine;
use crate::eval::context::Ctx;
use crate::eval::env::Env;
use crate::eval::state_memo::MemoKey;
use crate::reach::Reached;
use crate::value::Value;

/// The evaluation steps past which reading a key costs far less than evaluating again
const COSTLY_STEPS: u32 = 256;

/// How many costly evaluations may find a constant still unsettled before the memo gives up
const SETTLING_RUNS: u32 = 64;

/// How many values the keys of one memo may hold in all, some 10 MiB
const KEPT_PARTS: usize = 1 << 18;

/// How many states are asked before the memo is judged by how many it answered
const TRIAL: u32 = 4096;

/// A memo that answers fewer than one state in this many costs more than it saves
const WORTHWHILE: u32 = 8;

/// The states a pure state-level definition reading a proper subset of the variables was TRUE
/// in. Only passing states are kept, so a failure is always evaluated where it is reported
pub(crate) struct PassedStates {
    vars: Vec<VarId>,
    stage: RefCell<Stage>,
}

enum Stage {
    /// No evaluation was costly enough with every constant settled
    Watching {
        unsettled: u32,
    },
    Keeping(Kept),
    /// The memo cannot help this definition
    Off,
}

#[derive(Default)]
struct Kept {
    states: HashMap<u64, MemoKey, BuildHasherDefault<DefaultHasher>>,
    parts: usize,
    asked: Cell<u32>,
    answered: Cell<u32>,
}

impl Kept {
    fn hash(&self, key: &MemoKey) -> u64 {
        self.states.hasher().hash_one(&key.vars)
    }

    fn holds(&self, key: &MemoKey) -> bool {
        self.asked.set(self.asked.get().saturating_add(1));
        let held = (self.states.get(&self.hash(key))).is_some_and(|kept| key.serves(kept));
        if held {
            self.answered.set(self.answered.get().saturating_add(1));
        }
        held
    }

    fn insert(&mut self, key: MemoKey) {
        let size = key.vars.iter().map(parts).sum::<usize>();
        if size > KEPT_PARTS {
            return;
        }
        if self.parts + size > KEPT_PARTS {
            self.states.clear();
            self.parts = 0;
        }
        let hash = self.hash(&key);
        if let Some(replaced) = self.states.insert(hash, key) {
            self.parts -= replaced.vars.iter().map(parts).sum::<usize>();
        }
        self.parts += size;
    }

    fn worthwhile(&self) -> bool {
        self.asked.get() < TRIAL || self.answered.get() >= self.asked.get() / WORTHWHILE
    }
}

/// How many values `v` is made of
fn parts(v: &Value) -> usize {
    1 + match v {
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().map(parts).sum(),
        Value::Rec(fs, _) => fs.iter().map(|(_, x)| parts(x)).sum(),
        Value::Fun(kv, _) => kv.iter().map(|(k, x)| parts(k) + parts(x)).sum(),
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::Lazy(_)
        | Value::LazyFun(_) => 0,
    }
}

impl std::fmt::Debug for PassedStates {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("PassedStates")
    }
}

impl PassedStates {
    pub(super) fn new(vars: Vec<VarId>) -> Self {
        Self {
            vars,
            stage: RefCell::new(Stage::Watching { unsettled: 0 }),
        }
    }

    /// Forgets every state, as a rehearsal's values may hold atoms it allocated
    pub(super) fn forget(&self) {
        let mut stage = self.stage.borrow_mut();
        if let Stage::Keeping(_) = *stage {
            *stage = Stage::Keeping(Kept::default());
        }
    }

    fn judge<'p>(&self, m: &Machine<'p>, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let key = match &*self.stage.borrow() {
            Stage::Keeping(kept) => {
                // an evaluation in a state with a list still to normalize can change the state
                let key = MemoKey::capture(&self.vars, cx).filter(MemoKey::is_settled);
                if key.as_ref().is_some_and(|key| kept.holds(key)) {
                    return Ok(Value::TRUE);
                }
                key
            }
            Stage::Watching { .. } => None,
            Stage::Off => return m.eval(e, env, cx),
        };
        let before = m.limits.ticks.get();
        let value = m.eval(e, env, cx)?;
        let costly = m.limits.ticks.get().wrapping_sub(before) >= COSTLY_STEPS;
        if costly && matches!(value, Value::Bool(true)) {
            self.passed(m, e, key);
        }
        Ok(value)
    }

    /// Records that a costly evaluation was TRUE in the state of `key`
    fn passed(&self, m: &Machine<'_>, e: &Expr, key: Option<MemoKey>) {
        let mut stage = self.stage.borrow_mut();
        match &mut *stage {
            Stage::Watching { unsettled } => {
                if Reached::from(m.prog, [e]).fixed(m.prog) {
                    *stage = Stage::Keeping(Kept::default());
                } else if *unsettled == SETTLING_RUNS {
                    *stage = Stage::Off;
                } else {
                    *unsettled += 1;
                }
            }
            Stage::Keeping(kept) if !kept.worthwhile() => *stage = Stage::Off,
            Stage::Keeping(kept) => {
                if let Some(key) = key {
                    kept.insert(key);
                }
            }
            Stage::Off => {}
        }
    }
}

impl<'p> Machine<'p> {
    /// The value of the invariant `e` in the state of `cx`, read from the states it is known to
    /// hold in where it has one. A diagnostic pass evaluates it again, as TLC's call stack shows
    /// every expression it enters
    pub(crate) fn invariant(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if let ExprKind::Call(id, args) = &e.kind
            && args.is_empty()
            && env.is_none()
            && !self.in_diagnostic()
            && let Some(passed) = &self.prog.cache(*id).passed
        {
            return passed.judge(self, e, env, cx);
        }
        self.eval(e, env, cx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::context::St;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, Program, load};
    use crate::startup::run_startup;
    use crate::value::Cutoff;
    use crate::{Recorded, capability};

    /// What the first invariant is in the state `x`, `y`, and the steps finding it took
    fn judged(m: &Machine<'_>, x: i64, y: i64) -> (R<Value>, u32) {
        let state = [Value::Int(x), Value::Int(y)];
        let (_, e) = m.prog.plan.invariants.first().expect("an invariant");
        let before = m.limits.ticks.get();
        let value = m.invariant(e, &None, &Ctx::succ(None, St::Full(&state)));
        (value, m.limits.ticks.get() - before)
    }

    fn program(invariant: &str) -> Program {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-passed-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        let text = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == UNCHANGED <<x, y>>\nInv == {invariant}\n====\n"
        );
        std::fs::write(&spec, text).expect("a spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("a cfg");
        let prog = load(&spec, &cfg, &Options::default(), LoadMode::Finalized).expect("loads");
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
        prog
    }

    fn started(prog: &Program) -> Machine<'_> {
        let m = Machine::with_limits(
            prog,
            capability::grant(Recorded::default()),
            Cutoff::default(),
            Default::default(),
            stack_for(None),
        );
        run_startup(&m, &mut Vec::new()).expect("startup");
        m
    }

    #[test]
    fn only_a_state_the_invariant_held_in_answers_for_another() {
        let prog = program(r"\A S \in SUBSET (0..7) : 7 \in S => 10 \div (5 - x) < 10");
        let m = started(&prog);
        // the definition's own memo keeps the last value of `x`, so the states alternate
        for (x, y) in [(0, 0), (1, 0), (0, 1)] {
            assert!(matches!(judged(&m, x, y), (Ok(Value::Bool(true)), s) if s >= COSTLY_STEPS));
        }
        for (x, y) in [(1, 1), (0, 2), (1, 2)] {
            assert!(matches!(judged(&m, x, y), (Ok(Value::Bool(true)), 0)));
        }
        for y in 0..2 {
            assert!(matches!(judged(&m, 4, y), (Ok(Value::Bool(false)), s) if s > 0));
            assert!(matches!(judged(&m, 5, y), (Err(_), s) if s > 0));
        }
        assert!(matches!(judged(&m, 1, 3), (Ok(Value::Bool(true)), 0)));
    }

    #[test]
    fn an_invariant_of_every_variable_is_evaluated_in_each_state() {
        let prog = program(r"\A S \in SUBSET (0..7) : 7 \in S => x < 5 /\ y < 5");
        let m = started(&prog);
        for x in [0, 1, 0, 1] {
            assert!(matches!(judged(&m, x, 0), (Ok(Value::Bool(true)), s) if s >= COSTLY_STEPS));
        }
    }
}
