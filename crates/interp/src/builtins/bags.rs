//! `Bags`, whose Java checks its arguments before it evaluates the TLA+ body, and the
//! `BagsExt!FoldBag` walks whose order cannot matter

use warpspec_sema::IntegerPolicy;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LocalSlot, OpDef};
use warpspec_sema::overrides::BagCheck;
use warpspec_tlc_value::bags;

use crate::error::{Fault, R};
use crate::eval::{Closure, Ctx, Env, Machine};
use crate::value::{self, Value};

impl<'p> Machine<'p> {
    /// The value of the `Bags` method `check` names, whose arguments precede the TLA+ body
    pub(super) fn bag_method(
        &self,
        check: BagCheck,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let (_, params) = args.split_last().expect("Bags source body");
        let budget = self.budget();
        if check == BagCheck::Image {
            let call = (check.method().call()).expect("a method the table states");
            let operands = self.java_operands(call, params, env, cx)?;
            let (op, bag) = (operands[0].operator(), operands[1].value());
            return bags::bag_of_all(bag, budget, |k| self.apply_closure(op, vec![k.clone()], cx));
        }
        let values = check
            .values(params)
            .iter()
            .map(|a| self.eval(a, env, cx))
            .collect::<R<Vec<_>>>()?;
        match check {
            BagCheck::Image => unreachable!("the method with an operator ran above"),
            BagCheck::Difference => bags::bag_diff(&values[0], &values[1], budget),
            BagCheck::Subset => bags::sq_subseteq(&values[0], &values[1], budget).map(Value::Bool),
            // BagToSet reads the converted graph's domain, even for a lazy function
            BagCheck::Function => bags::bag_to_set(&values[0], budget),
            BagCheck::Union => bags::bag_union(&values[0], budget),
            BagCheck::Set => bags::set_to_bag(&values[0], budget),
        }
    }

    /// `FoldBag(op, base, bag)`
    pub(super) fn fold_bag(
        &self,
        op: &Closure<'p>,
        base: &Value,
        bag: &Value,
        cx: &Ctx,
    ) -> R<Value> {
        let budget = self.budget();
        let name = "FoldBag";
        let Some(entries) = bag.graph(budget)? else {
            unreachable!("a checked function")
        };
        // TLC's FoldBag walks the bag's domain in construction order (e.g. `(2 :> 1) @@ (1 :> 1)`
        // visits 2 before 1). A multi-key bag whose order is uncertain is therefore only
        // folded when all counts are valid positive integers and `op` is provably
        // order-independent on these exact values (including verifying no permutation
        // can hit an intermediate overflow).
        let ordered = entries.len() <= 1 || bags::ordered_domain(bag);
        if !ordered
            && (!entries
                .iter()
                .all(|(_, mult)| matches!(mult, Value::Int(n) if *n > 0))
                || !is_order_independent_fold(
                    self.prog.integers,
                    op,
                    base,
                    &entries,
                    self.prog.hir.ops.defs(),
                ))
        {
            return Err(Fault::unsupported(
                "BagsExt!FoldBag with an order-sensitive, invalid, or overflow-prone multi-key bag, whose TLC domain construction order is not tracked",
            ));
        }
        // Validate each key's multiplicity lazily as TLC visits it so assertions or
        // effects on earlier keys run before a later invalid multiplicity is rejected.
        let mut acc = base.clone();
        for (k, mult) in entries {
            let Value::Int(count @ 1..) = mult else {
                // FoldBag prints the count, then the key and count together
                value::check_diagnostic(&mult)?;
                return Err(Value::module_fault(
                    &k,
                    format!(
                        "Applying {name} to the following value,\nwhich is not an element of Nat:\n{mult} (in: {k}:>{mult})"
                    ),
                ));
            };
            for _ in 0..count {
                budget.tick()?;
                acc = self.apply_closure(op, vec![acc, k.clone()], cx)?;
            }
        }
        Ok(acc)
    }
}

/// `entries` starting from `base` (including checking that no permutation of `+` or `*` can
/// trigger an intermediate integer overflow that another permutation avoids).
fn is_order_independent_fold(
    integers: IntegerPolicy,
    op: &Closure<'_>,
    base: &Value,
    entries: &[(Value, Value)],
    ops: &[OpDef],
) -> bool {
    let body = match op {
        Closure::Lambda(l, _) if l.params == 2 => &l.body,
        Closure::Global(id) if ops[id.index()].params == [0, 0] => &ops[id.index()].body,
        Closure::Let(d, _) if d.params == [0, 0] => &d.body,
        _ => return false,
    };
    let is_param_pair = |a: &Expr, b: &Expr| {
        matches!(
            (&a.kind, &b.kind),
            (
                ExprKind::Local(LocalSlot { depth: 0, idx: 0 }),
                ExprKind::Local(LocalSlot { depth: 0, idx: 1 }),
            ) | (
                ExprKind::Local(LocalSlot { depth: 0, idx: 1 }),
                ExprKind::Local(LocalSlot { depth: 0, idx: 0 }),
            )
        )
    };
    match &body.kind {
        ExprKind::Builtin(BuiltinId::Plus, args)
            if args.len() == 2 && is_param_pair(&args[0], &args[1]) =>
        {
            let Value::Int(b) = *base else { return false };
            let mut pos: i128 = 0;
            let mut neg: i128 = 0;
            for (k, mult) in entries {
                let (Value::Int(kv), Value::Int(c)) = (k, mult) else {
                    return false;
                };
                let term = i128::from(*kv).saturating_mul(i128::from(*c));
                if term >= 0 {
                    pos = pos.saturating_add(term);
                } else {
                    neg = neg.saturating_add(term);
                }
            }
            let hi = i128::from(b).saturating_add(pos);
            let lo = i128::from(b).saturating_add(neg);
            lo >= i128::from(*integers.range().start()) && hi <= i128::from(*integers.range().end())
        }
        ExprKind::Builtin(BuiltinId::Times, args)
            if args.len() == 2 && is_param_pair(&args[0], &args[1]) =>
        {
            let Value::Int(b) = *base else { return false };
            if b == 0 {
                return entries.iter().all(|(k, _)| matches!(k, Value::Int(_)));
            }
            // Worst-case intermediate magnitude ignores any 0 elements (a permutation might
            // multiply all non-zero elements before reaching 0).
            let mut mag: i128 = i128::from(b).abs();
            for (k, mult) in entries {
                let (Value::Int(kv), Value::Int(c)) = (k, mult) else {
                    return false;
                };
                if *kv == 0 {
                    continue;
                }
                let ak = i128::from(*kv).abs();
                if ak > 1 {
                    for _ in 0..*c {
                        mag = mag.saturating_mul(ak);
                        if mag > i128::from(*integers.range().end()) {
                            return false;
                        }
                    }
                }
            }
            // either sign must fit after a permutation
            mag <= i128::from(*integers.range().end())
        }
        ExprKind::And(xs) | ExprKind::Or(xs) if xs.len() == 2 && is_param_pair(&xs[0], &xs[1]) => {
            matches!(base, Value::Bool(_))
                && entries.iter().all(|(k, _)| matches!(k, Value::Bool(_)))
        }
        _ => false,
    }
}
