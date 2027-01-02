//! What TLC's SpecProcessor computes once at startup, and the unions it shares

use std::cell::Cell;

use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, JavaNative, OpId};
use warpspec_sema::plan::Destination;

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::call::check_arity;
use crate::eval::context::Ctx;
use crate::eval::members::Members;
use crate::eval::op_cache::{Fold, RootEntry};
use crate::value::{self, Lazy, LazySet, Value};

/// What the definition a fold computes reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Folding {
    /// No state, so an error in it is the same at every use
    Constant,
    /// The state, of which startup has none, so each use may do what the fold cannot
    ReadsState,
}

impl<'p> Machine<'p> {
    /// Stores evaluated domain sets in `cache.rec_dom` and registers any shared repeated unbuilt
    /// unions in `self.shared_cups` (matching `cache.memo`) so walking the domain refuses rather
    /// than yielding duplicate members after an in-place build such as `Cardinality`
    fn store_rec_dom(&self, id: OpId, sets: Vec<Value>) -> R<()> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        for v in &sets {
            self.clear_sources(v)?;
            if let Value::Lazy(l) = v
                && self.shared_cup_direct(l).is_none()
                && self.shared_repeat(v)?
            {
                self.startup
                    .shared_cups
                    .borrow_mut()
                    .push((l.clone(), op.name.clone()));
            }
        }
        // the saved domain also owns the lambda. A bare copy of the bounds would
        // forget a conversion between a comparison and a later DOMAIN or EXCEPT
        if !sets.iter().all(value::is_reducible)
            && let ExprKind::FuncCons(binds, body) = &op.body.kind
        {
            let function = self.build_func_cons(binds, &sets, body, &None, &Ctx::CONSTANT)?;
            *cache.memo.borrow_mut() = Fold::Folded(function);
        }
        *cache.rec_dom.borrow_mut() = Fold::Folded(sets);
        Ok(())
    }

    /// Whether TLC has come to the step of startup that computes `id`. One a cfg substitution
    /// reads before its step is evaluated there as written
    pub(super) fn fold_due(&self, id: OpId) -> bool {
        self.startup
            .at
            .get()
            .is_none_or(|site| self.prog.plan.startup.storage.keeps(id, site.position()))
    }

    /// Whether a use of `id` may read a value TLC computed at startup rather than the body.
    /// It settles a definition that reads the state ([`Self::settle`]) first, as its body
    /// means something else at each use
    pub(crate) fn kept(&self, id: OpId) -> R<bool> {
        self.settle(id)?;
        Ok(self.may_keep(id))
    }

    /// [`Self::kept`] by what is known so far, which holds once the use has been evaluated
    pub(super) fn may_keep(&self, id: OpId) -> bool {
        self.prog.hir.ops[id].startup.keeps_value()
            && self.fold_due(id)
            && !matches!(*self.prog.cache(id).memo.borrow(), Fold::Unfolded)
    }

    /// Computes `id` if it reads the state and TLC has already tried to compute it
    pub(super) fn settle(&self, id: OpId) -> R<()> {
        if self.prog.reads_state(id) {
            self.folded(id)?;
        }
        Ok(())
    }

    /// The value TLC holds in place of the definition `id`, computed now if startup left it for
    /// its first use, or `None` where TLC evaluates the body at each use
    pub(crate) fn folded(&self, id: OpId) -> R<Option<Value>> {
        if self.prog.hir.ops[id].startup.keeps_domain() {
            return Ok(self.prog.cache(id).memo.borrow().held()?.value().cloned());
        }
        if !self.prog.hir.ops[id].startup.keeps_value() {
            return Ok(None);
        }
        match self.prog.cache(id).memo.borrow().held()? {
            Fold::Folded(v) => return Ok(Some(v.clone())),
            Fold::Unfolded | Fold::Withheld => return Ok(None),
            Fold::Pending => {}
        }
        if !self.fold_due(id) {
            return Ok(None);
        }
        match self.fold_global(id) {
            Ok(v) => Ok(Some(v)),
            Err(f) if f.is_refusal() => Err(f),
            Err(_) => Ok(None),
        }
    }

    /// Whether IOUtils has read its environment in this machine
    pub(crate) fn io_utils_initialized(&self) -> bool {
        self.startup.environment_loaded.get()
    }

    /// Whether startup printed, queued or made a world write, touched a TLC register,
    /// initialized IOUtils' environment, or consumed a clock or random draw
    pub(crate) fn startup_had_effects(&self) -> bool {
        self.output.prints.len() != 0
            || !self.output.pending_writes.borrow().is_empty()
            || !self.registers.values.borrow().is_empty()
            || self.registers.writes.get() != 0
            || self.output.changed_world.get()
            || self.io_utils_initialized()
            || !self.draw_position().is_zero()
            || !matches!(self.random.draws.get(), crate::eval::Draws::None)
    }

    /// Starts this machine where another of the same run left IOUtils: initialized there, its
    /// environment's names are already among those this machine's interner was seeded with
    pub(crate) fn thaw_io_utils(&self, initialized: bool) {
        self.startup.environment_loaded.set(initialized);
    }

    /// IOUtils constructs ENV in its static initializer on the first method call, interning
    /// every variable's name and value. The environment comes from the run's host where the
    /// machine is live, from the inputs a recorded run was given, and nowhere else: a machine
    /// that may not read the host refuses rather than initialize IOUtils without it
    pub(crate) fn initialize_io_utils(&self) -> R<()> {
        if self.startup.environment_loaded.get() {
            return Ok(());
        }
        let Some(env) = self.authority.environment() else {
            return Err(Fault::unsupported(
                "IOUtils reading the environment as it initializes, in an evaluation that \
                 may not read the host",
            ));
        };
        let vars = env.all();
        self.startup.environment_loaded.set(true);
        let interner = &self.prog.interner;
        match vars.and_then(|vars| warpspec_sema::order::io_environment_of(vars, &[])) {
            Ok(entries) => {
                for (key, value) in entries {
                    interner.atom(&key);
                    interner.atom(&value);
                }
            }
            Err(reason) => interner.unknown_order(reason),
        }
        Ok(())
    }

    /// Evaluate a startup instruction. Only a successful normalization commits its destinations
    pub(crate) fn compute_startup(
        &self,
        id: OpId,
        slot: DefinitionSlot,
        destination: Destination,
    ) -> R<()> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        if slot == DefinitionSlot::Own && cache.declared.get() {
            return Ok(());
        }
        if matches!(
            op.body.kind,
            ExprKind::Builtin(BuiltinId::Java(JavaNative::IoEnv), _)
        ) {
            self.initialize_io_utils()?;
            // each use reads the environment IOUtils now holds
            *cache.memo.borrow_mut() = Fold::Unfolded;
            return Ok(());
        }
        let computed = if op.rec_fn {
            let ExprKind::FuncCons(binds, _) = &op.body.kind else {
                return Err(Fault::unsupported("recursive definition without a domain"));
            };
            self.fold_domain(id, binds)?;
            RootEntry::Function
        } else {
            let value = self.fold_global(id)?;
            if matches!(*cache.memo.borrow(), Fold::Unfolded) {
                return Ok(());
            }
            RootEntry::Value(value)
        };
        cache.declared.set(true);
        match destination {
            Destination::Declaration => {}
            Destination::DeclarationAndRoot => cache.root.borrow_mut().install(computed),
        }
        Ok(())
    }

    /// What TLC's root table holds of the definition, never the declaration's own value
    pub(crate) fn root_entry(&self, id: OpId) -> RootEntry {
        self.prog.cache(id).root.borrow().clone()
    }

    /// Whether startup replaced the definition in TLC's root table
    pub(crate) fn root_written(&self, id: OpId) -> bool {
        !matches!(*self.prog.cache(id).root.borrow(), RootEntry::Definition)
    }

    /// Whether a definition is being computed as TLC computes it at startup
    pub(crate) fn in_fold(&self) -> bool {
        self.startup.folding.get().is_some()
    }

    /// Runs `compute` as `SpecProcessor.evalConstantDefn` runs at startup, wherever the run is now.
    /// The control and the diagnostic stack of a use are not startup's, and an error TLC drops
    /// there must leave no trace at the use
    pub(super) fn fold<T>(&self, id: OpId, compute: impl FnOnce() -> R<T>) -> R<T> {
        let folding = self
            .startup
            .folding
            .replace(Some(if self.prog.reads_state(id) {
                Folding::ReadsState
            } else {
                Folding::Constant
            }));
        let keep_lazy = self.lazy.keep.replace(false);
        let read_stateless = self.search.read_stateless.get();
        let result = self.off_stack(compute);
        self.search.read_stateless.set(read_stateless);
        self.lazy.keep.set(keep_lazy);
        self.startup.folding.set(folding);
        result
    }

    /// Computes `id` as startup does and records how that ended: TLC keeps the value once it has
    /// normalized it, and keeps none on an error. A refusal decides neither
    fn fold_global(&self, id: OpId) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        let cache = self.prog.cache(id);
        let ranked = self.prog.interner.ranked();
        let written = Cell::new(false);
        let result = self.fold(id, || {
            let v = self.eval(&op.body, &None, &Ctx::CONSTANT)?;
            if cache.substitution && self.keeps_written(&v)? {
                written.set(true);
                return Ok(v);
            }
            v.normalize_constant(self.budget())?;
            Ok(v)
        });
        // TLC computes every such definition at startup, in their order, and interns a
        // string one makes then; the startup pass computes each that may make one, so
        // a new string here is one that pass missed, whose rank may not be TLC's
        if self.startup.at.get().is_none() && self.prog.interner.ranked() != ranked {
            return Err(Fault::unsupported(format!(
                "the constant definition {}, which makes a string TLC interns as it computes the definitions at startup",
                op.name
            )));
        }
        let v = match result {
            Ok(v) => v,
            Err(f) => {
                if !f.is_refusal() {
                    cache.memo.borrow_mut().drop_error();
                }
                return Err(f);
            }
        };
        if written.get() {
            if self.reads_again(id) {
                self.startup.rereads_written.set(true);
            }
            cache.memo.borrow_mut().drop_error();
            return Ok(v);
        }
        self.clear_sources(&v)?;
        if let Value::Lazy(l) = &v
            && self.shared_repeat(&v)?
        {
            self.startup
                .shared_cups
                .borrow_mut()
                .push((l.clone(), op.name.clone()));
        }
        *cache.memo.borrow_mut() = Fold::Folded(v.clone());
        Ok(v)
    }

    /// Whether `v`, the value of an INSTANCE substitution, holds a set whose written repeats
    /// count against `-maxSetSize` until something sorts it. SpecProcessor computes and sorts
    /// no substitution, as `SubstInNode` passes each use of an instantiated definition a
    /// `LazyValue` of its own
    fn keeps_written(&self, v: &Value) -> R<bool> {
        Ok(value::holds_unsorted(v) || self.shared_repeat(v)?)
    }

    /// Whether one use of a definition instantiated with the substitution `id` can read it
    /// more than once
    fn reads_again(&self, id: OpId) -> bool {
        let ops = &self.prog.hir.ops;
        let instance = ops[id]
            .name
            .rsplit_once("__sub_")
            .map_or("", |(instance, _)| instance);
        ops.iter().any(|(user, op)| {
            user != id
                && op.name.starts_with(instance)
                && self.substitution_reads(&op.body, id, instance, &mut vec![user]) > 1
        })
    }

    /// How often `e` reads the substitution `id` of `instance`, counting two for any read
    /// that a bound variable or a recursive call can repeat
    fn substitution_reads(&self, e: &Expr, id: OpId, instance: &str, calls: &mut Vec<OpId>) -> u32 {
        let mut reads = 0u32;
        let once: &[Bind] = match &e.kind {
            ExprKind::Quant(_, binds, _)
            | ExprKind::SetMap(_, binds)
            | ExprKind::FuncCons(binds, _) => binds,
            ExprKind::Choose(bind, _) | ExprKind::SetFilter(bind, _) => {
                std::slice::from_ref(&**bind)
            }
            _ => &[],
        };
        let repeats = !once.is_empty() || matches!(e.kind, ExprKind::Lambda(..));
        e.each_child(&mut |c| {
            let n = self.substitution_reads(c, id, instance, calls);
            let bound = once.iter().any(|b| std::ptr::eq(&b.set, c));
            reads = reads.saturating_add(if repeats && !bound {
                n.saturating_mul(2)
            } else {
                n
            });
        });
        let (ExprKind::Call(callee, _) | ExprKind::OpRef(callee)) = &e.kind else {
            return reads;
        };
        if *callee == id {
            return reads.saturating_add(1);
        }
        let op = &self.prog.hir.ops[*callee];
        if !op.name.starts_with(instance) {
            return reads;
        }
        if calls.contains(callee) {
            return reads.saturating_add(2);
        }
        calls.push(*callee);
        reads = reads.saturating_add(self.substitution_reads(&op.body, id, instance, calls));
        calls.pop();
        reads
    }

    /// [`Self::fold_global`] for a recursive function, of which TLC computes the domain alone
    pub(super) fn fold_domain(&self, id: OpId, binds: &'p [Bind]) -> R<Vec<Value>> {
        let sets = match self.fold(id, || self.function_domains(binds, &None, &Ctx::CONSTANT)) {
            Ok(sets) => sets,
            Err(f) => {
                if !f.is_refusal() {
                    self.prog.cache(id).rec_dom.borrow_mut().drop_error();
                }
                return Err(f);
            }
        };
        self.store_rec_dom(id, sets.clone())?;
        Ok(sets)
    }

    /// Evaluate a cfg finalizer without reading its own startup value
    pub(crate) fn call_written_global(&self, id: OpId, args: &'p [Expr], cx: &Ctx) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        if op.startup.keeps_value() {
            check_arity(op, args)?;
            self.eval(&op.body, &None, cx)
        } else {
            self.call_global(id, args, &None, cx)
        }
    }

    /// Whether both sides of the unbuilt union `v` hold a member, which TLC's `SetCupValue`
    /// walks twice until it builds the union in place; not where `v` is no unbuilt union or a
    /// side cannot be walked, which fails where TLC walks it too
    fn shared_repeat(&self, v: &Value) -> R<bool> {
        let Value::Lazy(l) = v else {
            return Ok(false);
        };
        let Lazy::Cup(a, b, _) = &**l else {
            return Ok(false);
        };
        if value::is_unlisted(l) {
            return Ok(false);
        }
        let budget = self.budget();
        let Ok(mb) = Members::of(b, budget) else {
            return Ok(false);
        };
        for i in 0..mb.len() {
            budget.tick()?;
            // checking for repeats must not force a deferred predicate fault
            let x = match mb.get(i, budget) {
                Ok(x) => x,
                Err(f) if f.is_tlc_error() => return Ok(false),
                Err(f) => return Err(f),
            };
            if value::member(&x, a, budget).unwrap_or(false) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether any constant definition with a repeated unbuilt union is registered.
    pub(crate) fn has_shared_cups(&self) -> bool {
        !self.startup.shared_cups.borrow().is_empty()
    }

    /// If `lazy` itself is registered in [`StartupState::shared_cups`], returns the first matching
    /// constant definition name.
    pub(crate) fn shared_cup_direct(&self, lazy: &LazySet) -> Option<String> {
        self.startup
            .shared_cups
            .borrow()
            .iter()
            .find(|(c, _)| c.shares_listing(lazy))
            .map(|(_, name)| name.clone())
    }

    /// If walking `set` reaches an entry in [`StartupState::shared_cups`], returns the first
    /// matching constant definition name in [`Machine::walk_shared`] traversal order.
    fn shared_cup_name(&self, set: &Value) -> Option<String> {
        let shared = self.startup.shared_cups.borrow();
        if shared.is_empty() {
            return None;
        }
        fn find<'a>(set: &Value, shared: &'a [(LazySet, String)]) -> Option<&'a str> {
            let Value::Lazy(l) = set else {
                return None;
            };
            if let Some((_, name)) = shared.iter().find(|(c, _)| c.shares_listing(l)) {
                return Some(name.as_str());
            }
            match &**l {
                Lazy::Cup(a, b, _) => find(a, shared).or_else(|| find(b, shared)),
                Lazy::Product(ss) => ss.iter().find_map(|s| find(s, shared)),
                Lazy::Union(s) => find(s, shared),
                _ => None,
            }
        }
        find(set, &shared).map(str::to_owned)
    }

    /// Registers a decoded startup memo value in [`StartupState::shared_cups`] on a worker machine.
    pub(crate) fn push_shared_cup(&self, lazy: LazySet, name: String) {
        self.startup.shared_cups.borrow_mut().push((lazy, name));
    }

    /// Refuses walking `set` in TLC's `elements()` order where the walk reaches a union a
    /// constant definition shares with a repeat ([`StartupState::shared_cups`]): TLC meets the
    /// repeat only until some operation built the shared value in place, which the
    /// interpreter does not track
    pub(crate) fn walk_shared(&self, set: &Value) -> R<()> {
        if let Some(name) = self.shared_cup_name(set) {
            return Err(Fault::unsupported(format!(
                "walking the constant definition {name}, an unbuilt union with a member on both \
                 sides, which TLC walks with the repeat only until an operation such as \
                 Cardinality builds it in place"
            )));
        }
        Ok(())
    }
}
