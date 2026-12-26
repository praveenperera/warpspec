//! TLC's Java bag queries inspect the function graph independently of the definition of Nat

use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_value::canon::Fcn;

use super::{CoreVal, Env, Halt, R, Sort, Spec, St, sorts};
use crate::pipeline::analysis::{BagCall, BagQuery, BagScan};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, Domain, FoldSource, IterPlan};

impl<'a> Spec<'a> {
    pub(super) fn bag_query(
        &mut self,
        call: BagCall<'a>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let operand = |s: &mut Self, e| {
            s.ordered_operand(|s| s.value(e, env, st))
                .map_err(|mut halt| {
                    if let Halt::Decline(doubt) = &mut halt {
                        call.operand_declined(&mut doubt.reason);
                    }
                    halt
                })
        };
        let query = match call.query {
            BagQuery::Scan(scan) => BagQuery::Scan(scan),
            BagQuery::CopiesIn(k) => BagQuery::CopiesIn((k, operand(self, k)?)),
            BagQuery::BagIn(k) => BagQuery::BagIn((k, operand(self, k)?)),
        };
        let read = |s: &mut Self, e| {
            let v = operand(s, e)?;
            s.read_bag(&query, e, v, env, id)
        };
        // where handles are unavailable, join the scalar answers of unlike arms
        if !self.has_arena()
            && let ExprKind::If(c, yes, no) = &call.receiver.kind
        {
            let c = self.truth(c, env, st, "an IF condition")?;
            return self.cond(c, |s| read(s, yes), |s| read(s, no));
        }
        read(self, call.receiver)
    }

    fn read_bag(
        &mut self,
        query: &BagQuery<(&'a Expr, CoreVal)>,
        receiver: &'a Expr,
        bag: CoreVal,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let validate = matches!(query, BagQuery::Scan(BagScan::Valid));
        let domain = match &bag {
            CoreVal::Static(v) if let Some(graph) = Fcn::of(v.node()) => {
                if let BagQuery::Scan(scan) = query {
                    self.charge(graph.len())?;
                    let seed = self.bag_seed(*scan)?;
                    return (0..graph.len()).try_fold(seed, |acc, i| {
                        self.bag_step(*scan, acc, CoreVal::Static(graph.val_child(i).clone()), id)
                    });
                }
                self.domain(bag.clone(), id)?
            }
            CoreVal::Dynamic(_, sort)
                if validate && (sorts::has_dynamic(sort) || matches!(sort, Sort::Variants(_))) =>
            {
                return self.on_arena(ArenaOp::IsABag, [bag], id);
            }
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                self.on_arena(ArenaOp::ModuleDomain, [bag.clone()], id)?
            }
            CoreVal::Dynamic(_, sort) if sort.is_function() => self.domain(bag.clone(), id)?,
            _ if validate => return Ok(self.bool(false)),
            _ => {
                return self.fail(
                    ArenaOp::ModuleDomain.fault_cause(),
                    "Expected a function with a finite domain".into(),
                    id,
                );
            }
        };
        match query {
            BagQuery::CopiesIn((k, key)) | BagQuery::BagIn((k, key)) => {
                self.compared(
                    &sorts::of(key),
                    &sorts::elem(&sorts::of(&domain)),
                    id,
                    |s| s.may_be_unlisted(k, env, key) || s.may_be_unlisted(receiver, env, &bag),
                )?;
                // membership proves the key compares with every domain member, raises
                // an unconditional kind clash, or declines. Only a hit reads a count
                let found = self.contains(key.clone(), domain, id)?;
                let count = self.cond(found, |s| s.bag_count(&bag, key, id), |s| s.int(0))?;
                if matches!(query, BagQuery::BagIn(_)) {
                    self.compare(CoreBinOp::Gt, count, self.int(0)?, id)
                } else {
                    Ok(count)
                }
            }
            BagQuery::Scan(scan) => {
                let seed = self.bag_seed(*scan)?;
                let step = |s: &mut Self, acc, key| {
                    let v = s.apply(bag.clone(), key, id)?;
                    s.bag_step(*scan, acc, v, id)
                };
                // fixed keys keep heterogeneous fields separate
                if let CoreVal::Static(keys) = &domain {
                    let keys = self.set_members(keys, id)?;
                    self.charge(keys.len())?;
                    return keys.iter().try_fold(seed, |acc, key| {
                        step(self, acc, CoreVal::Static(key.clone()))
                    });
                }
                let (bound, key) = self.bound(Domain::Set(domain));
                let source = FoldSource::Members(IterPlan {
                    bounds: vec![bound],
                });
                self.fold_loop(seed, source, id, |s, acc| step(s, acc, key.clone()))
            }
        }
    }

    fn bag_seed(&self, scan: BagScan) -> R<CoreVal> {
        match scan {
            BagScan::Valid => Ok(self.bool(true)),
            BagScan::Cardinality => self.int(0),
        }
    }

    fn bag_step(
        &mut self,
        scan: BagScan,
        acc: CoreVal,
        count: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let cause = ArenaOp::ModuleDomain.fault_cause();
        match scan {
            BagScan::Valid => {
                if sorts::of(&count) != Sort::Int {
                    return Ok(self.bool(false));
                }
                let positive = self.compare(CoreBinOp::Gt, count, self.int(0)?, id)?;
                Ok(self.connect(true, acc, positive))
            }
            BagScan::Cardinality => {
                let count = self.integer(count, cause, id)?;
                let positive = self.compare(CoreBinOp::Gt, count.clone(), self.int(0)?, id)?;
                self.check(positive, cause, "Expected a positive bag count".into(), id)?;
                self.arith(CoreBinOp::Add, acc, count, id)
            }
        }
    }
}
