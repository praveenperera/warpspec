use std::cell::{Cell, RefCell};

use warpspec_tlc_value::order::SharedNames;

use super::{Fold, Machine, OpCache, Stage};
use crate::execution::Context;

struct Restore<F: FnMut()>(F);

impl<F: FnMut()> Drop for Restore<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

fn save<T: Clone>(slot: &RefCell<T>) -> impl Drop {
    let before = slot.clone();
    Restore(move || slot.swap(&before))
}

fn save_copy<T: Copy>(slot: &Cell<T>) -> impl Drop {
    let before = slot.get();
    Restore(move || slot.set(before))
}

fn save_sorted(names: &SharedNames) -> impl Drop {
    let before = names.sorted();
    Restore(move || names.set_sorted(before))
}

impl OpCache {
    fn rehearse(&self) -> impl Drop {
        let pending = matches!(*self.memo.borrow(), Fold::Pending);
        let domain_pending = matches!(*self.rec_dom.borrow(), Fold::Pending);
        Restore(move || {
            if pending {
                self.memo.replace(Fold::Pending);
            }
            if domain_pending {
                self.rec_dom.replace(Fold::Pending);
            }
            if let Some(memo) = &self.state_memo {
                memo.last.take();
                memo.walk.take();
            }
            if let Some(passed) = &self.passed {
                passed.forget();
            }
            if let Some(memo) = &self.subst {
                for slot in &memo.0 {
                    slot.take();
                }
            }
        })
    }
}

impl Machine<'_> {
    /// Only the result of an extra Init check may reach the walk. No value that
    /// holds an atom or a closure allocated by the check may leave this scope.
    pub(crate) fn rehearse_init<T>(&self, check: impl FnOnce() -> T) -> T {
        assert_eq!(self.stage.get(), Stage::Search);
        assert!(matches!(*self.context(), Context::Running));
        self.prog.interner.rehearse(|| {
            let _ops: Vec<_> = self.prog.caches.iter().map(OpCache::rehearse).collect();
            let prints = self.output.prints.len();
            let writes = self.output.pending_writes.borrow().len();
            let models = self.startup.made_models_order.borrow().len();
            let cups = self.startup.shared_cups.borrow().len();
            let _appended = Restore(|| {
                self.output.prints.truncate(prints);
                let mut pending = self.output.pending_writes.borrow_mut();
                while pending.len() > writes {
                    pending.pop();
                }
                self.startup.shared_cups.borrow_mut().truncate(cups);
                let mut made = self.startup.made_models.borrow_mut();
                for name in self.startup.made_models_order.borrow_mut().drain(models..) {
                    made.remove(&name);
                }
            });
            let _state = (
                save(&self.output.messages),
                save(&self.output.init_diagnostic),
                save_copy(&self.output.changed_world),
                save(&self.registers.values),
                save_copy(&self.registers.writes),
                save_copy(&self.registers.named_after_init),
                save(&self.tlc_cache.values),
                save(&self.tlc_cache.levels),
                save(&self.tlc_cache.placements),
                save_copy(&self.random.rng),
                save_copy(&self.random.draws),
                save_copy(&self.random.enumerable),
                save_copy(&self.startup.environment_loaded),
                save_sorted(&self.startup.exec_names),
                save_copy(&self.startup.observed_run_config),
                save_copy(&self.startup.folding),
                save_copy(&self.search.read_stateless),
                save_copy(&self.search.queue),
                save_copy(&self.lazy.built_early),
                save_copy(&self.lazy.keep),
                save(&self.lazy.funs),
                save(&self.lazy.filters),
            );
            check()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{CachePlan, Ctx, MemoShape, St};
    use crate::value::{Interner, Value};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use warpspec_sema::hir::VarId;

    #[test]
    fn unwinding_drops_operator_values_before_reusing_atom_ranks() {
        let names = Interner::default();
        let state = OpCache::of(&CachePlan {
            state_memo: Some((vec![VarId::from_index(0)], MemoShape::Map)),
            ..Default::default()
        });
        let instance = OpCache::of(&CachePlan {
            subst: true,
            ..Default::default()
        });
        let memo = state.state_memo.as_ref().unwrap();
        let subst = instance.subst.as_ref().unwrap();
        let vars = [Value::Int(0)];
        let cx = Ctx::succ(None, St::Full(&vars));
        let result = catch_unwind(AssertUnwindSafe(|| {
            names.rehearse(|| {
                let _state = state.rehearse();
                let _instance = instance.rehearse();
                let z = Value::Str(names.atom("z"));
                memo.keep(&cx, || Ok(z.clone())).unwrap();
                subst.put(&cx, &z);
                assert!(memo.last.borrow().is_some());
                assert_eq!(subst.get(&cx), Some(z));
                panic!("abort evaluation");
            });
        }));
        assert_eq!(
            result.unwrap_err().downcast_ref::<&str>(),
            Some(&"abort evaluation")
        );
        assert_eq!(names.atom("a").rank(), 0);
        assert!(subst.get(&cx).is_none());
        assert_eq!(memo.keep(&cx, || Ok(Value::Int(1))).unwrap(), Value::Int(1));
    }
}
