//! What a machine keeps of one global operator between evaluations

use std::cell::{Cell, RefCell};

use warpspec_sema::hir::{ExprId, VarId};

use crate::error::{Fault, R};
use crate::eval::context::Ctx;
use crate::eval::memo::Kept;
use crate::eval::passed::PassedStates;
use crate::eval::state_memo::{MemoShape, StateMemo};
use crate::reach::Reader;
use crate::tlc_eval::ContextUse;
use crate::value::{self, Value};

/// Which values a machine keeps of one global operator between evaluations, as the load
/// decided once for every machine of the run; each machine's [`OpCache`] holds the values
#[derive(Clone, Debug, Default)]
pub(crate) struct CachePlan {
    /// Whether it is an INSTANCE substitution's definition that keeps its value ([`SubstMemo`])
    pub(crate) subst: bool,
    /// Whether it is an INSTANCE substitution's definition ([`Machine::keeps_written`])
    ///
    /// [`Machine::keeps_written`]: crate::eval::Machine
    pub(crate) substitution: bool,
    /// The state variables a state-level definition's kept value is keyed by ([`StateMemo`])
    pub(crate) state_memo: Option<(Vec<VarId>, MemoShape)>,
    pub(crate) predicate: PredicatePlan,
    /// What the definition's body needs to know of TLC's `Context` where it is used
    pub(crate) context: ContextUse,
    /// The first code that reads its value whole, which a decline to copy a function it holds
    /// names
    pub(crate) whole_reader: Option<Reader>,
}

#[derive(Clone, Debug, Default)]
pub(crate) enum PredicatePlan {
    #[default]
    Every,
    /// The cfg can name a definition more than once, each with its own written body.
    Once(Vec<ExprId>),
    PassedStates(Vec<VarId>),
}

/// What TLC's `SpecProcessor` holds of a definition it computes at startup. TLC computes each
/// in its place and drops the error of one that fails. Here only a definition whose startup
/// shows (`StartupOrder::eager`) is computed there, and any other at its first use, so a
/// missing value alone would not tell one still to compute from one TLC failed to compute
#[derive(Clone, Debug, Default)]
pub(crate) enum Fold<T> {
    /// Not computed yet
    #[default]
    Pending,
    /// Every use reads this value
    Folded(T),
    /// Computing it failed, so every use evaluates the definition in its own state
    Unfolded,
    /// Startup kept a value that holds a closure of the machine it ran on, which this one was
    /// not given as the search cannot use it. A use is refused ([`Fold::held`])
    Withheld,
}

impl<T> Fold<T> {
    pub(crate) fn value(&self) -> Option<&T> {
        match self {
            Self::Folded(v) => Some(v),
            Self::Pending | Self::Unfolded | Self::Withheld => None,
        }
    }

    /// Refuses a use of what startup kept where this machine was not given it
    pub(super) fn held(&self) -> R<&Self> {
        match self {
            Self::Withheld => Err(Fault::Internal(
                "a search worker used the value of a definition the search does not reach".into(),
            )),
            Self::Pending | Self::Folded(_) | Self::Unfolded => Ok(self),
        }
    }

    /// Records that TLC failed to compute the definition, which leaves a value an earlier step
    /// kept in place
    pub(super) fn drop_error(&mut self) {
        if let Self::Pending = self {
            *self = Self::Unfolded;
        }
    }

    /// The same state holding what `f` makes of the value
    pub(crate) fn try_map<U, E>(&self, f: impl FnOnce(&T) -> Result<U, E>) -> Result<Fold<U>, E> {
        Ok(match self {
            Self::Pending => Fold::Pending,
            Self::Folded(v) => Fold::Folded(f(v)?),
            Self::Unfolded => Fold::Unfolded,
            Self::Withheld => Fold::Withheld,
        })
    }
}

/// What the machine keeps of one global operator between evaluations, beside its resolved
/// definition, which holds none of it
#[derive(Debug, Default)]
pub(crate) struct OpCache {
    /// The value of a definition TLC computes at startup
    pub(crate) memo: RefCell<Fold<Value>>,
    /// Whether SpecProcessor stored a value on the declaration, which a use folding the
    /// definition into `memo` on its own does not
    pub(crate) declared: Cell<bool>,
    /// What TLC's root table holds of the definition, which a later value of the declaration
    /// leaves in place
    pub(crate) root: RefCell<RootEntry>,
    /// What an INSTANCE substitution's pure, state-level definition keeps between uses
    pub(crate) subst: Option<SubstMemo>,
    /// Whether an INSTANCE's `WITH` passes this definition's value
    pub(crate) substitution: bool,
    /// What a pure state-level 0-arg definition reading a subset of state variables keeps
    /// between calls with identical values of those variables
    pub(crate) state_memo: Option<StateMemo>,
    /// The states an invariant that reads a subset of the variables is known to hold in
    pub(crate) passed: Option<PassedStates>,
    /// The domain sets of a recursive function definition TLC computes at startup
    pub(crate) rec_dom: RefCell<Fold<Vec<Value>>>,
}

impl OpCache {
    /// Whether every use reads a value startup computed whole, so none evaluates any part of
    /// the definition again
    pub(crate) fn holds_value(&self) -> bool {
        (self.memo.borrow().value())
            .is_some_and(|v| !warpspec_tlc_value::order::stamp(v).holds_lazy())
    }
}

/// A definition's entry in TLC's root table (`defns`), which the cfg's fields read by name. The
/// spec's own uses read the declaration instead, so the two hold different values where a
/// definition that draws is computed again for a constant the cfg replaces by it
#[derive(Clone, Debug, Default)]
pub(crate) enum RootEntry {
    /// The definition itself, as SANY left it
    #[default]
    Definition,
    /// The value startup first computed in its place
    Value(Value),
    /// The recursive function startup computed in its place, of which it kept the domain alone
    Function,
    /// The value startup computed in its place, which this machine was not given
    /// ([`Fold::Withheld`])
    Withheld,
}

impl RootEntry {
    /// Puts what startup computed in the definition's place. SpecProcessor replaces only an
    /// entry that still holds the definition, so the first value stays
    pub(super) fn install(&mut self, computed: Self) {
        if let Self::Definition = self {
            *self = computed;
        }
    }
}

impl OpCache {
    /// An empty cache of the shape `plan` gives
    pub(crate) fn of(plan: &CachePlan) -> Self {
        OpCache {
            memo: RefCell::default(),
            declared: Cell::default(),
            root: RefCell::default(),
            subst: plan.subst.then(SubstMemo::default),
            substitution: plan.substitution,
            state_memo: plan
                .state_memo
                .clone()
                .map(|(vars, shape)| StateMemo::new(vars, shape)),
            passed: match &plan.predicate {
                PredicatePlan::PassedStates(vars) => Some(PassedStates::new(vars.clone())),
                PredicatePlan::Once(_) | PredicatePlan::Every => None,
            },
            rec_dom: RefCell::default(),
        }
    }
}

/// The values an INSTANCE substitution's definition keeps, one computed unprimed and one
/// primed, as TLC passes a substitution to the instantiated module's operators as a
/// `LazyValue` that keeps its value. Only a definition that reaches no effect and no ENABLED
/// keeps one ([`crate::load`]). Each call gets a fresh `LazyValue` in TLC, so a result
/// can outlive the call only if later comparisons cannot change it
#[derive(Default)]
pub(crate) struct SubstMemo(pub(super) [RefCell<Option<Kept<Value>>>; 2]);

impl std::fmt::Debug for SubstMemo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SubstMemo")
    }
}

impl SubstMemo {
    pub(super) fn get(&self, cx: &Ctx) -> Option<Value> {
        // a cache lookup between distinct calls must not normalize the new state
        self.0[usize::from(cx.primed)]
            .borrow()
            .as_ref()?
            .reuse(cx, Value::identical)
    }

    pub(super) fn put(&self, cx: &Ctx, v: &Value) {
        *self.0[usize::from(cx.primed)].borrow_mut() = value::can_reuse(v)
            .then(|| Kept::of(cx, v))
            .filter(|kept| kept.seen.iter().flatten().all(value::can_reuse));
    }
}

#[cfg(test)]
mod tests {
    use crate::capability::{Recorded, grant};
    use crate::error::R;
    use crate::eval::context::{Ctx, St};
    use crate::eval::{Machine, stack_for};
    use crate::load::{LoadMode, Options, Program, load};
    use crate::value::Value;

    /// A program whose invariant reads the definition `D`, whose body is `body`. `D` reads one
    /// of two variables, as the load plans no memo for a definition that reads every one
    fn program(name: &str, body: &str) -> Program {
        let dir =
            std::env::temp_dir().join(format!("warpspec-op-cache-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        let text = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nD == {body}\nInv == Cardinality(D) = 2\n====\n"
        );
        std::fs::write(&spec, text).expect("a spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("a cfg");
        let prog = load(&spec, &cfg, &Options::default(), LoadMode::Finalized).expect("loads");
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
        prog
    }

    fn machine(prog: &Program) -> Machine<'_> {
        Machine::with_limits(
            prog,
            grant(Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        )
    }

    /// What the invariant is where `x` is this, and the steps finding it took
    fn evaluated(m: &Machine<'_>, x: i64) -> (R<Value>, u32) {
        let state = [Value::Int(x), Value::Int(0)];
        let before = m.limits.ticks.get();
        let cx = Ctx::succ(None, St::Full(&state));
        let value = m.eval(&m.prog.plan.invariants[0].1, &None, &cx);
        (value, m.limits.ticks.get() - before)
    }

    #[test]
    fn a_definition_that_failed_is_evaluated_again() {
        let prog = program("failed", r"{k \in 1..40 : k \div x > 19}");
        assert!(prog.caches.iter().any(|cache| cache.state_memo.is_some()));
        let m = machine(&prog);
        let (first, steps) = evaluated(&m, 0);
        let (again, repeated) = evaluated(&m, 0);
        assert!(first.is_err() && again.is_err());
        assert!(steps > 0 && repeated >= steps, "{steps} then {repeated}");

        let (held, steps) = evaluated(&m, 2);
        let (kept, repeated) = evaluated(&m, 2);
        assert_eq!((held.unwrap(), kept.unwrap()), (Value::FALSE, Value::FALSE));
        assert!(repeated < steps, "{steps} then {repeated}");
    }

    #[test]
    fn a_definition_that_prints_prints_at_each_use() {
        let prog = program("prints", r"{k \in 1..2 : PrintT(k) /\ x = x}");
        let m = machine(&prog);
        for uses in 1..=3 {
            assert_eq!(evaluated(&m, 0).0.unwrap(), Value::TRUE);
            assert_eq!(m.output.prints.len(), 2 * uses);
        }
    }
}
