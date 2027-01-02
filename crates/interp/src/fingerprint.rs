//! The key the seen set tells a state apart by, and the state TLC keeps, as
//! `TLCStateMut.fingerPrint()` makes them. The sequential search and every parallel worker
//! read both here, and nothing else evaluates the VIEW for a key
//!
//! Without a VIEW, TLC fingerprints each variable, which normalizes it in place and lists
//! the lazy sets it holds; under SYMMETRY it fingerprints the least permutation. With a
//! VIEW it first runs `deepNormalize()` on every variable, then fingerprints the VIEW's
//! value. Either way the state it keeps holds every record and function normalized for good
//! ([`order::Settled`])

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_sema::hir::Expr;
use warpspec_tlc_value::order::{self, Settled};

use crate::action::Succ;
use crate::check::{Permutations, check_view_symmetry_order, min_orbit, permuted_variables};
use crate::diagnostic::{HeldFailure, permuted_sources};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, Settling, St};
use crate::list::List;
use crate::load::Program;
use crate::uses::{Analysis, Uses};
use crate::value::{self, Budget, Items, Value};

/// A state the search checks: one it built, or a successor where the enumeration holds it,
/// which it builds only to keep it or show it in a trace
#[derive(Clone, Copy)]
pub(crate) enum State<'a> {
    Built(&'a List<Value>),
    Held(Succ<'a>),
}

impl<'a> State<'a> {
    pub(crate) fn st(self) -> St<'a> {
        match self {
            State::Built(t) => St::Full(t),
            State::Held(t) => t.st(),
        }
    }

    /// What variable `i` holds
    fn value(self, i: usize) -> &'a Value {
        match self {
            State::Built(t) => &t[i],
            State::Held(t) => t.get(i),
        }
    }

    /// The values, in variable order
    pub(crate) fn values(self) -> impl Iterator<Item = &'a Value> {
        let (built, held) = match self {
            State::Built(t) => (Some(t.iter()), None),
            State::Held(t) => (None, Some(t.iter())),
        };
        built
            .into_iter()
            .flatten()
            .chain(held.into_iter().flatten())
    }

    /// The hash of the state as a sequence, which keys it without a VIEW or SYMMETRY
    pub(crate) fn hash64(self) -> u64 {
        match self {
            State::Built(t) => Value::seq_hash(t.iter()),
            State::Held(t) => t.hash64(),
        }
    }

    pub(crate) fn same_as(self, u: &[Value]) -> bool {
        match self {
            State::Built(t) => t[..] == *u,
            State::Held(t) => t.same_as(u),
        }
    }

    pub(crate) fn to_list(self) -> List<Value> {
        match self {
            State::Built(t) => t.clone(),
            State::Held(t) => t.to_list(),
        }
    }
}

/// What fingerprinting a state gave: the key it is told apart by where that is not the state
/// itself (its VIEW, or under SYMMETRY the least of its permutations, one entry a variable),
/// and the state TLC keeps where fingerprinting rebuilt it by listing lazy values. A state
/// not rebuilt was settled in place
pub(crate) struct StateKey {
    pub(crate) key: Option<Settled>,
    pub(crate) state: Option<List<Value>>,
}

impl StateKey {
    /// The hash the seen set files state `t` under
    pub(crate) fn hash(&self, t: State<'_>) -> u64 {
        match (&self.key, &self.state) {
            (Some(key), _) => key.hash64(),
            (None, Some(state)) => Value::seq_hash(state.iter()),
            (None, None) => t.hash64(),
        }
    }

    /// State `t` as the search keeps it, its lazy values listed. This is the state every
    /// comparison without a key reads, since `t` itself can still hold its sets in the order
    /// its step built them
    pub(crate) fn effective<'a>(&'a self, t: State<'a>) -> State<'a> {
        match &self.state {
            Some(built) => State::Built(built),
            None => t,
        }
    }

    /// Whether the search takes `t`, keyed by `self`, for the state `prior`, keyed by
    /// `prior_key`
    pub(crate) fn same_state(
        &self,
        t: State<'_>,
        prior_key: &StateKey,
        prior: &List<Value>,
    ) -> bool {
        match (&self.key, &prior_key.key) {
            (Some(a), Some(b)) => **a == **b,
            (None, None) => {
                let prior = prior_key.state.as_ref().unwrap_or(prior);
                self.effective(t).same_as(prior)
            }
            _ => false,
        }
    }
}

/// `TLCState.deepNormalize()`: sorts what every value of a state holds, in place
pub(crate) fn normalize<'v>(
    mut values: impl Iterator<Item = &'v Value>,
    budget: Budget<'_>,
) -> R<()> {
    values.try_for_each(|v| order::settle(v.clone(), budget).map(drop))
}

/// Fingerprints state `t`, at TLC level `level`, as TLC does to a state it reaches: the key
/// it is told apart by and the state TLC keeps, raising TLC's error where fingerprinting
/// fails. `perms` are the SYMMETRY's permutations
pub(crate) fn state_key<'p>(
    m: &Machine<'p>,
    prog: &'p Program,
    perms: &Permutations,
    t: State<'_>,
    level: u64,
) -> R<StateKey> {
    let budget = m.budget();
    // what `TLCStateMut.fingerPrint` does first to each variable, in the order it holds them
    let by = match (&prog.plan.view, perms.is_empty()) {
        (_, false) => Settling::Permuted,
        (Some(_), true) => Settling::Sorted,
        (None, true) => Settling::Fingerprinted,
    };
    if let Some(view) = &prog.plan.view {
        // `deepNormalize()` sorts a variable the VIEW omits too
        for &i in &prog.state_order {
            let v = t.value(i);
            unsorted(v, budget)
                .and_then(|()| order::settle(v.clone(), budget).map(drop))
                .map_err(|f| m.variable_refused(i, v, by, f))?;
        }
        if perms.is_empty() {
            let _level = m.at_level(level);
            return Ok(StateKey {
                key: Some(view_key(m, view, t.st())?),
                state: None,
            });
        }
    }
    let unbuilt = match prog.plan.view {
        Some(_) => m.unbuilt_functions(t),
        None => Vec::new(),
    };
    // without a VIEW, TLC fingerprints every variable it permutes
    let fingerprinted = |i| prog.plan.view.is_none() || prog.view_projection.keeps(i);
    // a failure TLC raises only where it reaches the variable
    let deferred = |i, f: &Fault| f.is_tlc_error() && !fingerprinted(i);
    let mut raised: Vec<(usize, Fault, HeldFailure)> = Vec::new();
    let rebuilt = if t.values().any(Value::needs_fingerprint_norm) {
        let mut norm: Vec<Value> = t.values().cloned().collect();
        for &i in &prog.state_order {
            let v = t.value(i);
            let listed = unfingerprintable(v, budget)
                .and_then(|()| listed(v, budget))
                .map_err(|f| m.variable_refused(i, v, by, f));
            norm[i] = match listed {
                Err(f) if deferred(i, &f) => {
                    raised.push((i, f, m.set_aside()));
                    Value::FALSE
                }
                listed => listed?,
            };
        }
        Some(List::from(norm))
    } else {
        None
    };
    if perms.is_empty() {
        // TLC fingerprints the state, which lists the filters and unions it holds
        match &rebuilt {
            Some(state) => state.iter().try_for_each(value::fingerprinted)?,
            None => t.values().try_for_each(value::fingerprinted)?,
        }
        return Ok(StateKey {
            key: None,
            state: rebuilt,
        });
    }
    let built = rebuilt.unwrap_or_else(|| t.to_list());
    let orbit = min_orbit(&built, perms, budget).map_err(|f| m.orbit_fault(f, &built, perms))?;
    let permuted = match raised.is_empty() && unbuilt.is_empty() {
        true => &prog.state_order[..],
        false => permuted_variables(&built, perms, &prog.state_order, budget)?,
    };
    for i in permuted {
        if let Some(at) = raised.iter().position(|(j, ..)| i == j) {
            let (_, fault, failure) = raised.swap_remove(at);
            m.hold_again(failure);
            return Err(fault);
        }
    }
    if let Some(view) = &prog.plan.view {
        check_view_symmetry_order(prog, &built, &orbit)?;
        for (i, id) in unbuilt {
            if !permuted.contains(&i) {
                m.leave_unconverted(id)?;
            }
        }
        // an image less than the state has every variable permuted, so where TLC came to only
        // some of them the least is the state itself, which holds the others as they were
        let partly = (permuted.len() < built.len()).then(|| {
            let values = orbit.state.iter().zip(t.values()).enumerate();
            let read = |(i, (kept, own)): (usize, (&Value, &Value))| match permuted.contains(&i) {
                true => kept.clone(),
                false => own.clone(),
            };
            List::from(values.map(read).collect::<Vec<_>>())
        });
        let least = partly.as_ref().unwrap_or(&orbit.state);
        // TLC evaluates `viewMap` on `this` when `minvals == this.values` (keeping `level`
        // and `Trace`) and on `new TLCStateMut(minvals)` otherwise, whose `TLCState.level`
        // is 1 and whose `TLCExt!Trace` is a singleton of `minvals`
        let _level = m.at_level(if orbit.changed { 1 } else { level });
        let saved_trace = if orbit.changed && prog.uses_trace {
            let rec = m.state_record(least)?;
            Some(m.search.trace_prefix.replace(Some(vec![rec])))
        } else {
            None
        };
        let evaluate = || view_key(m, view, St::Full(least));
        let key = match orbit.changed && m.in_diagnostic() {
            true => m.checking_built(permuted_sources(&built, least), evaluate),
            false => evaluate(),
        };
        if let Some(prev) = saved_trace {
            *m.search.trace_prefix.borrow_mut() = prev;
        }
        // The orbit needs concrete graphs, but only the VIEW is fingerprinted.
        // Replacing the stored state would turn a hidden action into a value.
        return Ok(StateKey {
            key: Some(key?),
            state: None,
        });
    }
    // without a VIEW, TLC fingerprints every variable of `minvals`, listing the filters it holds
    built.iter().try_for_each(value::fingerprinted)?;
    let best = Value::tuple(Items::small_shared(orbit.state));
    Ok(StateKey {
        key: Some(order::settle_listed(best, budget)?),
        state: Some(built),
    })
}

/// The error TLC raises fingerprinting state `t`, at TLC level `level`, which the search did not
/// keep, or None where TLC can fingerprint it. TLC fingerprints each state of a trace before it
/// prints its row
pub(crate) fn state_error<'p>(
    m: &Machine<'p>,
    prog: &'p Program,
    perms: &Permutations,
    t: &List<Value>,
    level: u64,
) -> R<Option<Fault>> {
    let refused = match state_key(m, prog, perms, State::Built(t), level) {
        Ok(_) => return Ok(None),
        Err(f) if f.is_tlc_error() => return Ok(Some(f)),
        Err(f) => f,
    };
    // a set the interpreter does not list can still be one TLC lists, which each variable
    // decides alone where nothing else reads it
    if !matches!(refused, Fault::Unsupported(_)) || prog.plan.view.is_some() || !perms.is_empty() {
        return Err(refused);
    }
    for v in t.iter() {
        if let Some(f) = order::fingerprint_error(v, m.budget())? {
            return Ok(Some(f));
        }
    }
    Ok(None)
}

/// The error TLC raises writing the values of a state's row, in order, or None where it writes
/// them all. It sorts each set as it writes it, so a state no fingerprint sorted can fail here
pub(crate) fn text_error<'v>(
    m: &Machine<'_>,
    values: impl IntoIterator<Item = &'v Value>,
) -> R<Option<Fault>> {
    for v in values {
        match v.with_print_copy(m.budget(), |v, b| v.argument_text(b)) {
            Ok(_) => {}
            Err(f) if f.is_tlc_error() => return Ok(Some(f)),
            // a value with no text of TLC's here is written as the row always was
            Err(Fault::Unsupported(_)) if !m.expired() && m.limits.memory.stopped().is_none() => {}
            Err(f) => return Err(f),
        }
    }
    Ok(None)
}

/// The members of lazy set `v` as TLC lists them when it fingerprints a state holding it,
/// which is the enumeration SYMMETRY permutes
pub(crate) fn listed_members(v: &Value, budget: Budget<'_>) -> R<Items<Value>> {
    let listed = order::settle_listed(v.clone(), budget)?;
    Ok(listed
        .listed()
        .expect("a set kept in a state is listed")
        .clone())
}

/// The error TLC raises fingerprinting `v`, none where it fingerprints it
pub(crate) fn settling_fault(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    order::settle_listed(v.clone(), budget).err()
}

/// State `state` as one tuple, as TLC holds it once it fingerprinted it, so trace recovery
/// compares a recovered successor by the equality `Tool.getState` uses
pub(crate) fn kept_tuple(state: &List<Value>, budget: Budget<'_>) -> R<Value> {
    order::settle_listed(Value::tuple(Items::small_shared(state.clone())), budget)
        .map(Settled::into_value)
}

/// Deep-normalizes a reported non-empty `CounterExample` record as TLC's SpecTE does before
/// POSTCONDITION runs, sorting its top-level fields by intern order and normalizing inner
/// aliased records
pub(crate) fn settle_counterexample(rec: Value, budget: Budget<'_>) -> R<Value> {
    order::settle(rec, budget).map(Settled::into_value)
}

/// What evaluating the cfg's VIEW may read or do once startup has run, or `None` without one
pub(crate) fn view_uses(prog: &Program) -> Option<Uses> {
    let view = prog.plan.view.as_ref();
    view.map(|e| Analysis::after_startup(prog).expr(e))
}

/// The cfg's VIEW of a whole state, as `-view` prints it, or `None` without one
pub(crate) fn view_value(m: &Machine<'_>, state: &List<Value>) -> R<Option<Value>> {
    let view = m.prog.plan.view.as_ref();
    view.map(|e| m.eval(e, &None, &Ctx::succ(None, St::Full(state))))
        .transpose()
}

/// State `t`'s VIEW as TLC fingerprints it. `TLCStateMut.fingerPrint` always evaluates it
/// with the plain tool, in a diagnostic pass too, so nothing the VIEW builds has a source, while
/// a value the pass built and the VIEW reads keeps its own
fn view_key<'p>(m: &Machine<'p>, view: &'p Expr, t: St<'_>) -> R<Settled> {
    m.fingerprinting(view, t, || {
        let cx = Ctx::succ(None, t);
        let v = m.eval(view, &None, &cx)?;
        let held = m.in_diagnostic().then(|| v.clone());
        fingerprint(v, m.budget()).map_err(|fault| match held {
            Some(v) => {
                let from = m.provenance(view, &None, &cx);
                m.unfingerprinted(&v, &from, Settling::Fingerprinted, fault)
            }
            None => fault,
        })
    })
}

/// The VIEW's value as TLC fingerprints it
fn fingerprint(v: Value, budget: Budget<'_>) -> R<Settled> {
    let key = order::settle_listed(v, budget)?;
    unfingerprintable(&key, budget)?;
    value::fingerprinted(&key)?;
    Ok(key)
}

fn unsorted(v: &Value, budget: Budget<'_>) -> R<()> {
    value::unsorted_error(v, budget).map_or(Ok(()), Err)
}

/// Value `v` as TLC permutes and fingerprints it, its functions built and its sets listed
fn listed(v: &Value, budget: Budget<'_>) -> R<Value> {
    let listed = order::settle_listed(v.clone(), budget)?;
    unfingerprintable(&listed, budget)?;
    Ok(listed.into_value())
}

// a held filter whose predicate failed raises once TLC fingerprints it
fn unfingerprintable(v: &Value, budget: Budget<'_>) -> R<()> {
    unsorted(v, budget)?;
    value::failed_filter_error(v, budget).map_or(Ok(()), Err)
}
