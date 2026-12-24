//! Recursive functions and their domains, and how deep evaluation may recurse

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use warpspec_sema::hir::{Bind, Expr, ExprKind, LocalSlot, OpDef, OpId};

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::Ctx;
use crate::eval::env::{Binding, Env, Frame, lookup};
use crate::eval::function::apply;
use crate::eval::op_cache::Fold;
use crate::value::{self, Value};

/// The state a function's entries read. TLC's `FcnLambdaValue` keeps the states it was built
/// on, so where it was built, and not where it is applied, settles what its body reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryState {
    /// The state of the use, which evaluates the constructor anew
    Use,
    /// No state: TLC keeps the function from startup, unbuilt on its empty state
    Startup,
}

impl EntryState {
    /// The context an entry is evaluated in where the function is used in `cx`
    pub(super) fn context<'a>(self, cx: &'a Ctx<'a>) -> &'a Ctx<'a> {
        match self {
            Self::Use => cx,
            Self::Startup => &Ctx::CONSTANT,
        }
    }
}

/// A recursive function definition as a use of it finds it
pub(super) struct RecursiveFunction {
    /// The domain of each bound
    pub(super) sets: Vec<Value>,
    pub(super) state: EntryState,
}

/// One entry of a recursive function, its argument checked and bound
pub(crate) struct RecursiveEntry<'p> {
    pub(crate) body: &'p Expr,
    pub(crate) env: Env<'p>,
    /// What the entry reads as a value. TLC walks an entry applied as an action on the step
    /// being built instead, whatever the function was built on
    pub(super) state: EntryState,
}

/// An early application shares its domain only with its own recursive calls
pub(super) struct EarlyDomain<'a>(&'a RefCell<Vec<(OpId, Vec<Value>)>>);

impl Drop for EarlyDomain<'_> {
    fn drop(&mut self) {
        self.0.borrow_mut().pop();
    }
}

pub(super) struct Activation<'p> {
    pub(super) helper: &'p Expr,
    pub(super) sets: Vec<Value>,
}

fn function_entry<'p>(
    helper: &'p Expr,
    scope: Env<'p>,
    key: Value,
    activation: Option<Rc<Activation<'p>>>,
) -> R<(&'p Expr, Env<'p>)> {
    let result = helper
        .function_result()
        .ok_or_else(|| Fault::unsupported("unexpected function guard"))?;
    let mut frame = Frame::new(vec![Binding::Val(key)], scope);
    frame.activation = activation;
    Ok((result, Some(Rc::new(frame))))
}

/// How deep evaluation may recurse before the interpreter gives up
pub(super) const MAX_DEPTH: u32 = 20_000;

/// The stack the interpreter's thread runs on: evaluation recurses with the spec's own
/// recursion, as TLC's does
pub(crate) const STACK: usize = 256 << 20;

/// The least stack the interpreter's thread runs on under an address-space limit
const MIN_STACK: usize = 16 << 20;

/// The stack the interpreter's thread runs on under an address-space limit of
/// `address_space` (`RLIMIT_AS`), which holds a thread's whole stack from the start: an
/// eighth of the limit, between [`MIN_STACK`] and [`STACK`], so a tight limit leaves room for
/// the values a search builds; evaluation that recurses past it gives up as unsupported
pub(crate) fn stack_for(address_space: Option<u64>) -> usize {
    match address_space {
        Some(max) => usize::try_from(max / 8).map_or(STACK, |s| s.clamp(MIN_STACK, STACK)),
        None => STACK,
    }
}

/// The stack evaluation may use of a thread's `stack` before the interpreter gives up rather
/// than overflow: a frame count alone cannot bound it, as an unoptimized build's frames are
/// many times larger
pub(super) fn stack_budget(stack: usize) -> usize {
    stack / 4 * 3
}

/// Where the stack is now, as an address
pub(super) fn stack_here() -> usize {
    let probe = 0u8;
    std::ptr::addr_of!(probe) as usize
}

/// Resets the evaluation depth when an evaluation returns
pub(crate) struct DepthGuard<'a>(pub(super) &'a Cell<u32>);

impl Drop for DepthGuard<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

impl<'p> Machine<'p> {
    pub(super) fn early_domain(&self, body: &Expr, sets: &[Value]) -> Option<EarlyDomain<'_>> {
        self.startup.at.get()?;
        let ExprKind::Call(id, _) = &body.kind else {
            return None;
        };
        let owner = self.prog.hir.ops.saved_domain_owner(*id)?;
        let cache = self.prog.cache(owner);
        if cache.rec_dom.borrow().value().is_some() {
            return None;
        }
        self.startup
            .early_domains
            .borrow_mut()
            .push((owner, sets.to_vec()));
        Some(EarlyDomain(&self.startup.early_domains))
    }

    /// The recursive function `id` as a use of it in `cx` finds it. TLC computes the domain
    /// alone at startup, and where that succeeds it keeps the function, unbuilt on startup's
    /// empty state, so every use shares the domain and an entry that reads the state fails.
    /// Where it fails TLC keeps nothing, and each use evaluates `binds` and the entries itself.
    /// It holds no `RefCell` borrow across an evaluation
    pub(super) fn recursive_function(
        &self,
        id: OpId,
        binds: &'p [Bind],
        cx: &Ctx,
    ) -> R<RecursiveFunction> {
        let (mut kept, pending) = match &*self.prog.cache(id).rec_dom.borrow() {
            Fold::Folded(sets) => (Some(sets.clone()), false),
            Fold::Unfolded => (None, false),
            Fold::Pending => (None, true),
        };
        if pending && self.prog.hir.ops[id].startup.keeps_domain() && self.fold_due(id) {
            kept = match self.fold_domain(id, binds) {
                Ok(sets) => Some(sets),
                Err(f) if f.is_refusal() => return Err(f),
                Err(_) => None,
            };
        }
        let sets = match kept {
            Some(sets) => sets,
            None => self.bind_sets(binds, &None, cx)?,
        };
        Ok(RecursiveFunction {
            sets,
            state: self.entry_state(id),
        })
    }

    /// The state the entries of the recursive function `id` read, by whether startup kept its
    /// domain
    fn entry_state(&self, id: OpId) -> EntryState {
        match &*self.prog.cache(id).rec_dom.borrow() {
            Fold::Folded(_) => EntryState::Startup,
            Fold::Pending | Fold::Unfolded => EntryState::Use,
        }
    }

    /// Evaluates a constant recursive function's `f!app($arg)` helper by checking membership
    /// against `owner`'s cached domain (`owner.rec_dom`) rather than re-evaluating the domain
    /// expressions on every recursive step
    pub(crate) fn saved_entry(
        &self,
        op: &'p OpDef,
        owner_id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<RecursiveEntry<'p>> {
        let owner = &self.prog.hir.ops[owner_id];
        let (ExprKind::FuncCons(binds, _), [arg]) = (&owner.body.kind, args) else {
            return Err(Fault::unsupported("unexpected saved function application"));
        };
        // only the lowered recursive call uses this activation's domain. A cfg
        // substitution that reads the function again constructs a fresh lambda
        let active = self
            .startup
            .early_domains
            .borrow()
            .iter()
            .rev()
            .find(|(id, _)| *id == owner_id)
            .map(|(_, sets)| sets.clone());
        let RecursiveFunction { sets, state } = match active {
            Some(sets) => RecursiveFunction {
                sets,
                state: self.entry_state(owner_id),
            },
            None => self.recursive_function(owner_id, binds, cx)?,
        };
        let key = self.eval(arg, env, cx)?;
        self.check_function_key(&key, &sets)?;
        let (body, env) = function_entry(&op.body, None, key, None)?;
        Ok(RecursiveEntry { body, env, state })
    }

    fn check_function_key(&self, arg: &Value, sets: &[Value]) -> R<()> {
        let budget = self.budget();
        let in_dom = if sets.len() == 1 {
            value::member(arg, &sets[0], budget)?
        } else {
            let mut ok = true;
            for (j, s) in sets.iter().enumerate() {
                let part = apply(arg, &Value::Int(j as i64 + 1), budget)?;
                if !value::member(&part, s, budget)? {
                    ok = false;
                    break;
                }
            }
            ok
        };
        if !in_dom {
            return Err(Fault::eval(format!(
                "In applying a function, the argument {arg} is not in its domain"
            )));
        }
        Ok(())
    }

    pub(super) fn function_helper(
        &self,
        body: &'p Expr,
        env: &Env<'p>,
        unbound: usize,
    ) -> Option<(&'p Expr, Env<'p>, bool)> {
        let suffix = warpspec_syntax::lower::FUNCTION_APP;
        match &body.kind {
            ExprKind::CallLocal(slot, _) => {
                let (Binding::Let(def, ..), frame) = lookup(
                    env,
                    LocalSlot {
                        depth: slot.depth.checked_sub(u32::try_from(unbound).ok()?)?,
                        ..*slot
                    },
                ) else {
                    return None;
                };
                def.name
                    .ends_with(suffix)
                    .then(|| (&def.body, Some(frame.clone()), def.recursive))
            }
            ExprKind::Call(id, _) => {
                let def = &self.prog.hir.ops[*id];
                def.name
                    .ends_with(suffix)
                    .then_some((&def.body, None, def.rec_dom_owner.is_some()))
            }
            _ => None,
        }
    }

    // only the constructor's own call has already checked its key. A nested
    // constructor may call the same private operator at a different key
    pub(super) fn bound_entry(
        &self,
        body: &'p Expr,
        inner: &Env<'p>,
        key: &Value,
        sets: &[Value],
    ) -> R<(&'p Expr, Env<'p>)> {
        if let Some((helper, scope, recursive)) = self.function_helper(body, inner, 0) {
            let owns = |expr: &Expr| matches!(&expr.kind, ExprKind::FuncCons(_, entry) if std::ptr::eq(entry.as_ref(), body));
            let own = match &scope {
                Some(frame) => frame
                    .slots
                    .iter()
                    .any(|binding| matches!(binding, Binding::Let(owner, ..) if owns(&owner.body))),
                None => self.prog.hir.ops.iter().any(|(_, owner)| owns(&owner.body)),
            };
            if own {
                let domain = recursive.then(|| {
                    Rc::new(Activation {
                        helper,
                        sets: sets.to_vec(),
                    })
                });
                return function_entry(helper, scope, key.clone(), domain);
            }
        }
        Ok((body, inner.clone()))
    }

    /// Reuses the domain of the active recursive function, including its effects
    pub(crate) fn recursive_entry(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Option<RecursiveEntry<'p>>> {
        let args = match &e.kind {
            ExprKind::CallLocal(_, args) | ExprKind::Call(_, args) => args,
            _ => return Ok(None),
        };
        let Some((helper, scope, true)) = self.function_helper(e, env, 0) else {
            return Ok(None);
        };
        let mut at = env;
        while let Some(frame) = at {
            if let Some(domain) = &frame.activation
                && std::ptr::eq(domain.helper, helper)
                && match (&frame.next, &scope) {
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
            {
                let [arg] = args.as_slice() else {
                    return Err(Fault::unsupported("unexpected recursive function arity"));
                };
                let key = self.eval(arg, env, cx)?;
                self.check_function_key(&key, &domain.sets)?;
                let state = match &e.kind {
                    ExprKind::Call(id, _) => self
                        .prog
                        .hir
                        .ops
                        .saved_domain_owner(*id)
                        .map_or(EntryState::Use, |owner| self.entry_state(owner)),
                    _ => EntryState::Use,
                };
                let (body, env) = function_entry(helper, scope, key, Some(domain.clone()))?;
                return Ok(Some(RecursiveEntry { body, env, state }));
            }
            at = &frame.next;
        }
        Ok(None)
    }
}
