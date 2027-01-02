//! TLC's Java bag queries inspect the function graph independently of the definition of Nat

use crate::pipeline::DeclineRule;
use warpspec_abi::{FaultCause, TrapReason};
use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::Fcn;

use super::value::comparable;
use super::{CoreVal, Env, Halt, R, Sort, Spec, St, sorts, unsupported};
use crate::pipeline::analysis::{Application, BagCall, BagQuery, BagScan, application};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, Domain, FoldSource, IterPlan, SetOp};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Combine {
    Sum,
    Difference,
    /// Whether `Difference` leaves no key
    Subset,
}

impl<'a> Spec<'a> {
    /// Java converts both operands before checking counts. Difference and subset cast only
    /// matching right counts, so an invalid bag cannot use the sum's diagnostic. TLC stops at
    /// the first key of a subset with too many copies, and no later key of a valid bag can fail
    pub(super) fn combine_bags(
        &mut self,
        op: Combine,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let left = self.ordered_operand(|s| s.value(a, env, st))?;
        let right = self.ordered_operand(|s| s.value(b, env, st))?;
        for (source, bag) in [(a, &left), (b, &right)] {
            let valid = self.read_bag(
                &BagQuery::Scan(BagScan::Valid),
                source,
                bag.clone(),
                env,
                st,
                id,
            )?;
            if op == Combine::Sum {
                self.check_bag(valid, bag, id)?;
            } else {
                self.trap_unless(
                    valid,
                    TrapReason::Unsupported,
                    "a bag with uncertain count casts",
                    id,
                )?;
            }
        }
        let l = self.domain(left.clone(), id)?;
        let r = self.domain(right.clone(), id)?;
        let (ls, rs) = (sorts::elem(&sorts::of(&l)), sorts::elem(&sorts::of(&r)));
        if !comparable(&ls, &rs, self.types) {
            let Some(models) = self.models.clone().filter(|_| !self.types.clash()) else {
                return unsupported(
                    DeclineRule::IncomparableOperands,
                    "bag arithmetic with incomparable keys",
                );
            };
            let models = self.op(self.tree.set(models.to_vec()), id)?;
            for domain in [&l, &r] {
                let safe = self.on_arena_or_trap(
                    ArenaOp::SubsetEq,
                    [domain.clone(), CoreVal::Static(models.clone())],
                    id,
                )?;
                self.trap_unless(
                    safe,
                    TrapReason::Unsupported,
                    "bag keys outside the model values",
                    id,
                )?;
            }
        }
        let keys = match op {
            Combine::Sum => self.set_op(SetOp::Union, l.clone(), r.clone(), [true, true], id)?,
            Combine::Difference | Combine::Subset => l.clone(),
        };
        let count = |s: &mut Self, k: CoreVal| {
            let copies = |s: &mut Self, bag, domain| {
                let has = s.contains(k.clone(), domain, id)?;
                s.cond(has, |s| s.bag_count(bag, &k, id), |s| s.int(0))
            };
            let x = copies(s, &left, l.clone())?;
            let y = copies(s, &right, r.clone())?;
            match op {
                Combine::Sum => {
                    // an entry past the compiled integer width cannot be stored
                    let room = s.arith(CoreBinOp::Sub, s.int(i32::MAX as usize)?, y.clone(), id)?;
                    let fits = s.compare(CoreBinOp::Le, x.clone(), room, id)?;
                    s.trap_unless(
                        fits,
                        TrapReason::Unsupported,
                        "bag count outside the compiled range",
                        id,
                    )?;
                    s.arith(CoreBinOp::Add, x, y, id)
                }
                Combine::Difference | Combine::Subset => s.arith(CoreBinOp::Sub, x, y, id),
            }
        };
        if let CoreVal::Static(keys) = &keys
            && op == Combine::Sum
        {
            let keys = self.set_members(keys, id)?;
            self.charge(keys.len())?;
            let mut pairs = Vec::with_capacity(keys.len());
            for k in keys {
                pairs.push((k.clone(), count(self, CoreVal::Static(k.clone()))?));
            }
            return self.make_function(pairs, id);
        }
        let (bound, key) = self.bound(Domain::Set(keys));
        let source = FoldSource::Members(IterPlan {
            bounds: vec![bound],
        });
        if op == Combine::Subset {
            let seed = self.bool(true);
            return self.fold_loop(seed, source, id, |s, acc| {
                let n = count(s, key.clone())?;
                let covered = s.compare(CoreBinOp::Le, n, s.int(0)?, id)?;
                s.cond(acc, |_| Ok(covered), |s| Ok(s.bool(false)))
            });
        }
        let seed = self.make_seq(Vec::new(), id)?;
        self.fold_loop(seed, source, id, |s, acc| {
            let n = count(s, key.clone())?;
            let keep = s.compare(CoreBinOp::Gt, n.clone(), s.int(0)?, id)?;
            s.cond(
                keep,
                |s| s.merged(acc.clone(), key.clone(), n, id),
                |_| Ok(acc.clone()),
            )
        })
    }

    /// Keep the left-biased insertion order of a chain of singleton functions.
    /// Evaluating the whole graph first would sort it and lose the first failure
    fn bag_entries(&self, e: &'a Expr, entries: &mut Vec<(&'a Expr, &'a Expr)>) -> bool {
        match application(self.input, e, Entry::Value) {
            Ok(Application::Builtin(BuiltinId::AtAt, [l, r])) => {
                self.bag_entries(l, entries) && self.bag_entries(r, entries)
            }
            Ok(Application::Builtin(BuiltinId::ColonGt, [k, v])) => {
                entries.push((k, v));
                true
            }
            _ => false,
        }
    }

    pub(super) fn bag_query(
        &mut self,
        call: BagCall<'a>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let operand = |s: &mut Self, e| {
            s.ordered_operand(|s| s.value(e, env, st))
                .map_err(|halt| match halt {
                    Halt::Decline(decline) => {
                        Halt::Decline(decline.explained(|reason| call.operand_declined(reason)))
                    }
                    halt @ (Halt::Fails(_) | Halt::Halted(_)) => halt,
                })
        };
        let query = match call.query {
            BagQuery::Scan(scan) => BagQuery::Scan(scan),
            BagQuery::CopiesIn(k) => BagQuery::CopiesIn((k, operand(self, k)?)),
            BagQuery::BagIn(k) => BagQuery::BagIn((k, operand(self, k)?)),
        };
        let read = |s: &mut Self, e| {
            let mut entries = Vec::new();
            if matches!(query, BagQuery::Scan(BagScan::Cardinality))
                && s.bag_entries(e, &mut entries)
                && entries.len() > 2
            {
                let mut counts = Vec::new();
                let mut keys = std::collections::HashSet::new();
                let mut sort = Sort::Bottom;
                for (k, v) in entries {
                    let CoreVal::Static(k) = operand(s, k)? else {
                        return unsupported(
                            DeclineRule::IncomparableOperands,
                            "BagCardinality with varying merge keys",
                        );
                    };
                    sort = sorts::join(&sort, &sorts::of_value(&k));
                    if !comparable(&sort, &sort, s.types) || sort.is_function() {
                        return unsupported(
                            DeclineRule::IncomparableOperands,
                            "BagCardinality with ambiguous merge keys",
                        );
                    }
                    let count = operand(s, v)?;
                    if keys.insert(k) {
                        counts.push(count);
                    }
                }
                // the keys all compare, so TLC prints the bag where it prints its counts
                let printed = s.make_seq(counts.clone(), id)?;
                return counts.into_iter().try_fold(s.int(0)?, |acc, count| {
                    s.bag_step(BagScan::Cardinality, &printed, acc, count, id)
                });
            }
            let v = operand(s, e)?;
            s.read_bag(&query, e, v, env, st, id)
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
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let validate = matches!(query, BagQuery::Scan(BagScan::Valid));
        let domain = match &bag {
            CoreVal::Static(v) if let Some(graph) = Fcn::of(v.node()) => {
                if let BagQuery::Scan(scan) = query {
                    self.charge(graph.len())?;
                    let seed = self.bag_seed(*scan)?;
                    return (0..graph.len()).try_fold(seed, |acc, i| {
                        self.bag_step(
                            *scan,
                            &bag,
                            acc,
                            CoreVal::Static(graph.val_child(i).clone()),
                            id,
                        )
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
            // `CopiesIn` and `BagIn` fail before they print the bag
            _ => {
                let label = "Expected a function with a finite domain".into();
                return match query {
                    BagQuery::Scan(_) => self.fail_printed(&bag, label, id),
                    BagQuery::CopiesIn(_) | BagQuery::BagIn(_) => {
                        self.fail(ArenaOp::ModuleDomain.fault_cause(), label, id)
                    }
                };
            }
        };
        match query {
            BagQuery::CopiesIn((k, key)) | BagQuery::BagIn((k, key)) => {
                self.compared(
                    &sorts::of(key),
                    &sorts::elem(&sorts::of(&domain)),
                    id,
                    |s| {
                        s.may_be_unlisted(st, k, env, key)
                            || s.may_be_unlisted(st, receiver, env, &bag)
                    },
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
                    s.bag_step(*scan, &bag, acc, v, id)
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

    /// The check `(+)` makes of an operand: one that is no function fails before TLC prints it,
    /// and a function with a count that is no positive integer after
    fn check_bag(&mut self, valid: CoreVal, bag: &CoreVal, id: Option<ExprId>) -> R<()> {
        let label = "Expected a bag";
        if self.always_sorted(bag) {
            return self.check(valid, FaultCause::ModuleError, label.into(), id);
        }
        let kept = self.cond(
            valid,
            |s| Ok(s.bool(true)),
            |s| {
                let is_set = s.is_set(bag, id)?;
                s.cond(
                    is_set,
                    |s| s.fail(FaultCause::ModuleError, label.into(), id),
                    |s| s.fail_printed(bag, label.into(), id),
                )
            },
        );
        kept.map(drop)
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
        bag: &CoreVal,
        acc: CoreVal,
        count: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match scan {
            BagScan::Valid => {
                if sorts::of(&count) != Sort::Int {
                    return Ok(self.bool(false));
                }
                let positive = self.compare(CoreBinOp::Gt, count, self.int(0)?, id)?;
                Ok(self.connect(true, acc, positive))
            }
            BagScan::Cardinality => {
                let count = self.integer_printed(count, bag, id)?;
                let positive = self.compare(CoreBinOp::Gt, count.clone(), self.int(0)?, id)?;
                self.check_printed(positive, bag, "Expected a positive bag count".into(), id)?;
                self.arith(CoreBinOp::Add, acc, count, id)
            }
        }
    }
}
