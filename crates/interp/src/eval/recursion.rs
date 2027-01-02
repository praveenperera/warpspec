//! Recursive functions and their domains, and how deep evaluation may recurse

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use warpspec_sema::hir::{Bind, Expr, ExprKind, LocalSlot, OpDef, OpId};

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx};
use crate::eval::env::{Binding, Env, Frame, lookup};
use crate::eval::function::{long_key_refusal, tuple_width};
use crate::eval::memo::Memo;
use crate::eval::op_cache::Fold;
use crate::eval::provenance::Key;
use crate::value::{self, Value};

/// The state a function's entries read. TLC's `FcnLambdaValue` keeps the states it was built
/// on, so where it was built, and not where it is applied, settles what its body reads
#[derive(Clone)]
pub(crate) enum EntryState {
    /// The state of the use, which evaluates the constructor anew
    Use,
    /// No state: TLC keeps the function from startup, unbuilt on its empty state
    Startup,
    /// The states of the evaluation that built it, which a later use may have assigned more of
    Captured(Rc<SnapCtx>),
}

impl EntryState {
    /// The context an entry is evaluated in where the function is used in `cx`
    pub(super) fn context<'a>(&'a self, cx: &Ctx<'a>) -> Ctx<'a> {
        match self {
            Self::Use => *cx,
            Self::Startup => Ctx::CONSTANT,
            Self::Captured(built) => built.as_ctx(),
        }
    }

    /// The state of a function evaluated in `cx` whose maker keeps it for later uses
    pub(super) fn kept_from(&self, cx: &Ctx) -> Self {
        match self {
            Self::Use if cx.may_be_assigned_more() => {
                Self::Captured(Rc::new(SnapCtx::from_ctx(cx)))
            }
            state => state.clone(),
        }
    }

    /// The state of a function an entry of this one gave, whose own `state` is that entry's
    pub(super) fn of_result(&self, state: Self) -> Self {
        match state {
            Self::Use => self.clone(),
            own => own,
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

/// The private operator holding one entry of a function definition (`f!app`)
pub(super) struct EntryHelper<'p> {
    pub(super) body: &'p Expr,
    /// The arity of each parameter: those of the INSTANCE the function belongs to, then the key
    pub(super) params: &'p [u32],
    /// The frame of the LET that defines it, or none for a definition of a module
    pub(super) scope: Env<'p>,
    pub(super) recursive: bool,
}

pub(super) struct Activation<'p> {
    pub(super) helper: &'p Expr,
    pub(super) binds: &'p [Bind],
    pub(super) sets: Vec<Value>,
}

fn function_entry<'p>(
    helper: &'p Expr,
    scope: Env<'p>,
    leading: Vec<Binding<'p>>,
    key: Key,
    activation: Option<Rc<Activation<'p>>>,
) -> R<(&'p Expr, Env<'p>)> {
    let result = helper
        .function_result()
        .ok_or_else(|| Fault::unsupported("unexpected function guard"))?;
    let mut slots = leading;
    slots.push(key.binding());
    let mut frame = Frame::new(slots, scope);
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
        let (mut kept, pending) = match self.prog.cache(id).rec_dom.borrow().held()? {
            Fold::Folded(sets) => (Some(sets.clone()), false),
            Fold::Unfolded | Fold::Withheld => (None, false),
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
            None => self.function_domains(binds, &None, cx)?,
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
            Fold::Pending | Fold::Unfolded | Fold::Withheld => EntryState::Use,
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
        if matches!(state, EntryState::Startup) {
            self.tests_kept_width(owner_id, binds, &key)?;
        }
        let key = self.recursive_key(key, arg, env, cx, (binds, &sets))?;
        let (body, env) = function_entry(&op.body, None, Vec::new(), key, None)?;
        Ok(RecursiveEntry { body, env, state })
    }

    /// Refuses a key longer than the `binds` of the recursive function `id` startup kept, where
    /// some expression may read it whole. Every use shares that function, and a use TLC evaluated
    /// on another state or worker may have built it. Unbuilt it binds the first parts of the key
    pub(super) fn tests_kept_width(&self, id: OpId, binds: &[Bind], key: &Value) -> R<()> {
        let Some(width) = tuple_width(key).filter(|width| *width > binds.len()) else {
            return Ok(());
        };
        if binds.len() > 1 && self.prog.may_read_whole(id) {
            return Err(long_key_refusal(binds.len(), width));
        }
        Ok(())
    }

    /// The `key` the expression `arg` gives a recursive function bound by `binds` over `sets`
    fn recursive_key(
        &self,
        key: Value,
        arg: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        (binds, sets): (&[Bind], &[Value]),
    ) -> R<Key> {
        Ok(Key {
            value: self.check_function_key(key, binds, sets)?,
            built: self.key_provenance(std::slice::from_ref(arg), env, cx),
        })
    }

    fn check_function_key(&self, arg: Value, binds: &[Bind], sets: &[Value]) -> R<Value> {
        let outside = || {
            self.evaluator_fault(format!(
                "In applying a function, the argument {arg} is not in its domain"
            ))
        };
        let pattern = || {
            self.evaluator_fault(format!(
                "In applying a function, the argument {arg} does not match its formal parameter"
            ))
        };
        let check = |part: &Value, bind: &Bind, set: &Value| -> R<()> {
            if !value::member(part, set, self.budget())? {
                return Err(outside());
            }
            if bind.tuple {
                match self.to_tuple(part)? {
                    Some(items) if items.len() == bind.n as usize => {}
                    Some(_) if binds.len() == 1 => {
                        return Err(Fault::unsupported(
                            "a tuple member of the wrong width makes a lazy function return Java null",
                        ));
                    }
                    _ => return Err(pattern()),
                }
            }
            Ok(())
        };
        if let ([bind], [set]) = (binds, sets) {
            check(&arg, bind, set)?;
            return Ok(arg);
        }
        let parts = self.to_tuple(&arg)?.ok_or_else(pattern)?;
        for (index, (bind, set)) in binds.iter().zip(sets).enumerate() {
            let Some(part) = parts.get(index) else {
                return Err(self.evaluator_fault(format!(
                    "Index {index} out of bounds for length {}",
                    parts.len()
                )));
            };
            check(part, bind, set)?;
        }
        Ok(Value::tuple(parts))
    }

    pub(super) fn function_helper(
        &self,
        body: &'p Expr,
        env: &Env<'p>,
        unbound: usize,
    ) -> Option<EntryHelper<'p>> {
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
                def.name.ends_with(suffix).then(|| EntryHelper {
                    body: &def.body,
                    params: &def.params,
                    scope: Some(frame.clone()),
                    recursive: def.recursive,
                })
            }
            ExprKind::Call(id, _) => {
                let def = &self.prog.hir.ops[*id];
                def.name.ends_with(suffix).then(|| EntryHelper {
                    body: &def.body,
                    params: &def.params,
                    scope: None,
                    recursive: def.rec_dom_owner.is_some(),
                })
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
        key: &Key,
        sets: &[Value],
    ) -> R<(&'p Expr, Env<'p>)> {
        if let Some(helper) = self.function_helper(body, inner, 0) {
            let binds_of = |expr: &'p Expr| match &expr.kind {
                ExprKind::FuncCons(binds, entry) if std::ptr::eq(entry.as_ref(), body) => {
                    Some(binds.as_slice())
                }
                _ => None,
            };
            let binds = match &helper.scope {
                Some(frame) => frame.slots.iter().find_map(|binding| match binding {
                    Binding::Let(owner, ..) => binds_of(&owner.body),
                    _ => None,
                }),
                None => self
                    .prog
                    .hir
                    .ops
                    .iter()
                    .find_map(|(_, owner)| binds_of(&owner.body)),
            };
            if let Some(binds) = binds {
                let (leading, _) = self.instance_args(&helper, body, inner)?;
                let domain = helper.recursive.then(|| {
                    Rc::new(Activation {
                        helper: helper.body,
                        binds,
                        sets: sets.to_vec(),
                    })
                });
                return function_entry(helper.body, helper.scope, leading, key.clone(), domain);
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
        let Some(helper) = self
            .function_helper(e, env, 0)
            .filter(|helper| helper.recursive)
        else {
            return Ok(None);
        };
        let mut at = env;
        while let Some(frame) = at {
            if let Some(domain) = &frame.activation
                && std::ptr::eq(domain.helper, helper.body)
                && match (&frame.next, &helper.scope) {
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
            {
                let (leading, arg) = self.instance_args(&helper, e, env)?;
                let key = self.eval(arg, env, cx)?;
                let key = self.recursive_key(key, arg, env, cx, (domain.binds, &domain.sets))?;
                let state = match &e.kind {
                    ExprKind::Call(id, _) => self
                        .prog
                        .hir
                        .ops
                        .saved_domain_owner(*id)
                        .map_or(EntryState::Use, |owner| self.entry_state(owner)),
                    _ => EntryState::Use,
                };
                let (body, env) = function_entry(
                    helper.body,
                    helper.scope,
                    leading,
                    key,
                    Some(domain.clone()),
                )?;
                return Ok(Some(RecursiveEntry { body, env, state }));
            }
            at = &frame.next;
        }
        Ok(None)
    }

    /// The parameters of the INSTANCE a function belongs to, which its helper takes before the
    /// key, as the entry in `env` holds them, with the key's own expression
    fn instance_args(
        &self,
        helper: &EntryHelper<'p>,
        call: &'p Expr,
        env: &Env<'p>,
    ) -> R<(Vec<Binding<'p>>, &'p Expr)> {
        let (ExprKind::CallLocal(_, args) | ExprKind::Call(_, args)) = &call.kind else {
            return Err(Fault::unsupported("unexpected function entry"));
        };
        let Some((key, leading)) = args
            .split_last()
            .filter(|_| args.len() == helper.params.len())
        else {
            return Err(Fault::unsupported("unexpected recursive function arity"));
        };
        let leading = leading
            .iter()
            .zip(helper.params)
            .map(|(a, &arity)| {
                if arity > 0 {
                    return self.operator_argument(a, env).map(Binding::Op);
                }
                let ExprKind::Local(slot) = a.kind else {
                    return Ok(Binding::Arg(a, env.clone(), Memo::default()));
                };
                Ok(match &lookup(env, slot).0 {
                    Binding::Val(v, built) => Binding::Val(v.clone(), built.clone()),
                    Binding::Thunk(x, at) => Binding::Thunk(x, at.clone()),
                    // each entry passes the parameter on to the next, so naming the one it was
                    // passed keeps a deep recursion from reading it through every entry
                    Binding::Arg(x, at, _) if matches!(x.kind, ExprKind::Local(_)) => {
                        Binding::Arg(x, at.clone(), Memo::default())
                    }
                    _ => Binding::Arg(a, env.clone(), Memo::default()),
                })
            })
            .collect::<R<_>>()?;
        Ok((leading, key))
    }
}
