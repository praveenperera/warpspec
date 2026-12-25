//! What a machine keeps of one global operator between evaluations

use std::cell::{Cell, RefCell};

use warpspec_sema::hir::VarId;

use crate::eval::context::Ctx;
use crate::eval::memo::Kept;
use crate::eval::state_memo::{MemoShape, StateMemo};
use crate::value::{self, Value};

/// Which values a machine keeps of one global operator between evaluations, as the load
/// decided once for every machine of the run; each machine's [`OpCache`] holds the values
#[derive(Clone, Debug, Default)]
pub(crate) struct CachePlan {
    /// Whether it is an INSTANCE substitution's definition that keeps its value ([`SubstMemo`])
    pub(crate) subst: bool,
    /// The state variables a state-level definition's kept value is keyed by ([`StateMemo`])
    pub(crate) state_memo: Option<(Vec<VarId>, MemoShape)>,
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
}

impl<T> Fold<T> {
    pub(crate) fn value(&self) -> Option<&T> {
        match self {
            Self::Folded(v) => Some(v),
            Self::Pending | Self::Unfolded => None,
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
    /// What a pure state-level 0-arg definition reading a subset of state variables keeps
    /// between calls with identical values of those variables
    pub(crate) state_memo: Option<StateMemo>,
    /// The domain sets of a recursive function definition TLC computes at startup
    pub(crate) rec_dom: RefCell<Fold<Vec<Value>>>,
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
            state_memo: plan
                .state_memo
                .clone()
                .map(|(vars, shape)| StateMemo::new(vars, shape)),
            rec_dom: RefCell::default(),
        }
    }

    /// Clears only the pure per-evaluation caches (`subst` and `state_memo`), leaving startup
    /// caches (`memo`, `declared`, `root`, `rec_dom`) untouched
    pub(crate) fn clear_eval_caches(&self) {
        if let Some(subst) = &self.subst {
            subst.clear();
        }
        if let Some(state_memo) = &self.state_memo {
            state_memo.clear();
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

    pub(super) fn clear(&self) {
        self.0[0].borrow_mut().take();
        self.0[1].borrow_mut().take();
    }
}
