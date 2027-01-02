//! Checked accounting for the work that builds one compiled model

use std::num::NonZeroU64;

/// Maximum expansion work before a model must use another engine
pub const NODE_LIMIT: NonZeroU64 = NonZeroU64::new(250_000).unwrap();

/// A snapshot of the work already done, including discarded intermediate code
#[derive(Clone, Copy, Debug, Default)]
pub struct NodeBudget {
    used: u64,
}

/// An operation that would exceed the node limit, with its saturating size
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BudgetExceeded {
    /// Total work attempted
    pub size: u64,
}

impl NodeBudget {
    /// Reserve work before attaching a subtree or expanding a continuation
    pub fn charge(&mut self, cost: u64) -> Result<(), BudgetExceeded> {
        if cost > NODE_LIMIT.get() - self.used {
            return Err(BudgetExceeded {
                size: self.used.saturating_add(cost),
            });
        }
        self.used += cost;
        Ok(())
    }

    /// The work done since `earlier`, a snapshot of the same budget
    pub fn since(&self, earlier: Self) -> u64 {
        self.used.saturating_sub(earlier.used)
    }
}

#[cfg(kani)]
mod proofs {
    use super::{NODE_LIMIT, NodeBudget};

    #[kani::proof]
    #[kani::unwind(7)]
    fn bounded_charges() {
        let mut budget = NodeBudget::default();
        for i in 0..6 {
            let cost: u64 = kani::any();
            let before = budget.used;
            let result = budget.charge(cost);
            let fits = cost <= NODE_LIMIT.get() - before;
            assert_eq!(result.is_ok(), fits);
            if let Err(err) = result {
                assert_eq!(budget.used, before);
                assert_eq!(err.size, before.saturating_add(cost));
                kani::cover!(i == 5 && before == NODE_LIMIT.get() && cost == u64::MAX);
                return;
            }
            assert_eq!(budget.used, before + cost);
            assert!(budget.used <= NODE_LIMIT.get());
        }
        kani::cover!(budget.used == NODE_LIMIT.get());
    }
}

#[cfg(test)]
mod tests {
    use super::{BudgetExceeded, NODE_LIMIT, NodeBudget};
    use crate::build::{BuildError, ModuleBuilder, StagedVal};
    use crate::interp::Interp;
    use crate::ir::{Int, Ty};
    use crate::opt::{node_counts, optimize};

    #[test]
    fn shared_selects_keep_local_reads() {
        for n in [2, 4, 6, 8, 10, 12, 16, 20] {
            let mut m = ModuleBuilder::new(crate::CheckCoverage::UNPRUNED);
            m.func("chain", Ty::Int(Int::U64), false, |f| {
                let mut b = f.body();
                let mut x = StagedVal::u64(7);
                for _ in 0..n {
                    let prior = b.share("prior", x)?;
                    x = StagedVal::select(StagedVal::bool(true), prior.clone(), prior)?;
                }
                b.ret(x)
            })
            .unwrap();
            let m = m.finish().unwrap();
            assert_eq!(node_counts(&m), (4 * n, n));
            let optimized = optimize(&m);
            for module in [&m, &optimized] {
                assert!(node_counts(module).0 <= 4 * n);
                assert_eq!(
                    Interp::new(module)
                        .unwrap()
                        .call("chain", &mut [], None)
                        .unwrap()
                        .bits(),
                    Some(7)
                );
            }
        }
    }

    #[test]
    fn branches_and_functions_cannot_reset_the_budget() {
        let mut budget = NodeBudget::default();
        budget.charge(NODE_LIMIT.get() - 6).unwrap();
        let mut m = ModuleBuilder::with_budget(budget, crate::CheckCoverage::UNPRUNED);
        m.func("one", Ty::Unit, false, |f| {
            let mut b = f.body();
            b.if_then(StagedVal::bool(true), |b| {
                b.expr_stmt(StagedVal::bool(false))
            })?;
            b.ret_unit()
        })
        .unwrap();
        assert_eq!(m.budget().used, NODE_LIMIT.get() - 1);
        let err = m
            .func("two", Ty::Bool, false, |f| {
                f.body().ret(StagedVal::bool(true))
            })
            .unwrap_err();
        assert_eq!(
            err,
            BuildError::Budget(BudgetExceeded {
                size: NODE_LIMIT.get() + 1
            })
        );
        assert_eq!(m.budget().used, NODE_LIMIT.get() - 1);
    }
}
