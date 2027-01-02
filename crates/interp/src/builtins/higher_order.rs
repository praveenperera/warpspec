//! The CommunityModules operators that apply an operator argument to each element: TLC
//! evaluates their arguments, then runs a Java method that walks the elements in its own order

use warpspec_sema::hir::{BuiltinId, Expr};
use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::overrides::call::JavaCall;

use super::operators::Operand;
use crate::error::{Fault, R};
use crate::eval::{Closure, Ctx, Env, Machine, Members, apply};
use crate::value::{self, Lazy, Value};

impl<'p> Machine<'p> {
    /// A CommunityModules operator TLC overrides with a Java method taking an operator: TLC
    /// evaluates each argument, left to right, then runs the method, which calls the operator
    /// on each element in its own order and stops where it stops. `MethodValue` passes an
    /// `EvalException` the method raises through, and wraps any other error, an operator's
    /// too, in its own message naming the method
    pub(super) fn java_method(
        &self,
        bi: BuiltinId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let call = (bi.java_method().and_then(JavaOverride::call))
            .expect("a higher-order Java method the table states");
        let operands = self.java_operands(call, args, env, cx)?;
        let (ops, vals): (Vec<_>, Vec<_>) =
            (operands.iter()).partition(|operand| matches!(operand, Operand::Operator(_)));
        let [op] = ops.as_slice() else {
            unreachable!("each method run here takes one operator")
        };
        let vals: Vec<&Value> = vals.into_iter().map(Operand::value).collect();
        self.java_run((bi, call), op.operator(), &vals, cx)
            .map_err(|f| match f {
                Fault::Eval(m) | Fault::Method(m) | Fault::Sourced(m) | Fault::Undefined(m) => {
                    Fault::eval(call.exception(&m))
                }
                other => other,
            })
    }

    /// What the Java method `call` of `bi` computes with its operator and its other arguments,
    /// which passed its checks
    fn java_run(
        &self,
        (bi, call): (BuiltinId, &JavaCall),
        op: &Closure<'p>,
        vals: &[&Value],
        cx: &Ctx,
    ) -> R<Value> {
        let budget = self.budget();
        let name = call.operator();
        let sequence = |v: &Value| -> R<_> { Ok(self.to_tuple(v)?.expect("a checked sequence")) };
        match (bi, vals) {
            (BuiltinId::FoldSet, [base, set]) => {
                let xs = Members::of(set, budget)?;
                let mut acc = (*base).clone();
                for i in 0..xs.len() {
                    budget.tick()?;
                    let x = xs.get(i, budget)?;
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::FoldFunction | BuiltinId::FoldSeq, [base, fun]) => {
                // TLC folds over the domain `getDomain` gives, normalized for a function it
                // built and the set as written for one it holds unbuilt, which the interpreter
                // does not keep
                if fun.unbuilt() {
                    return Err(Fault::unsupported(format!(
                        "{name} of a function TLC holds unbuilt, which it folds in the order of the set it was built on"
                    )));
                }
                let dom = Members::of(&fun.domain(budget)?, budget)?;
                self.fold_function(op, (*base).clone(), fun, &dom, cx)
            }
            (BuiltinId::FoldFunctionOnSet, [base, fun, set]) => {
                let xs = Members::of(set, budget)?;
                self.fold_function(op, (*base).clone(), fun, &xs, cx)
            }
            (BuiltinId::FoldLeft | BuiltinId::FoldLeftDomain, [base, seq]) => {
                let xs = sequence(seq)?;
                let mut acc = (*base).clone();
                for (i, x) in xs.iter().enumerate() {
                    budget.tick()?;
                    let x = if bi == BuiltinId::FoldLeft {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![acc, x], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::FoldRight | BuiltinId::FoldRightDomain, [seq, base]) => {
                let xs = sequence(seq)?;
                let mut acc = (*base).clone();
                for (i, x) in xs.iter().enumerate().rev() {
                    budget.tick()?;
                    let x = if bi == BuiltinId::FoldRight {
                        x.clone()
                    } else {
                        index(i)?
                    };
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::Quantify, [set]) => {
                // Only intervals can skip toSetEnum's ordering and size checks.
                let xs = if matches!(set, Value::Lazy(l) if matches!(**l, Lazy::Interval(..))) {
                    let interval = Members::of(set, budget)?;
                    let len = interval.len().min(u128::from(u64::MAX)) as u64;
                    if len > value::LIST_LIMIT {
                        return Err(Fault::unsupported(format!(
                            "listing a set of {len} members, more than the interpreter lists"
                        )));
                    }
                    interval
                } else {
                    Members::Listed(set.members(budget)?)
                };
                let mut n: u64 = 0;
                for i in 0..xs.len() {
                    budget.tick()?;
                    if self.java_test(call, op, vec![xs.get(i, budget)?], cx)? {
                        n += 1;
                    }
                }
                self.prog
                    .integers
                    .checked(i64::try_from(n).ok(), || "Quantify".into())
                    .map(Value::Int)
            }
            (BuiltinId::SelectInSeq | BuiltinId::SelectLastInSeq, [seq]) => {
                let xs = sequence(seq)?;
                let mut at = budget.collect(0..xs.len())?;
                if bi == BuiltinId::SelectLastInSeq {
                    at.reverse();
                }
                self.select_first(call, op, &xs, at, cx)
            }
            (BuiltinId::SelectInSubSeq | BuiltinId::SelectLastInSubSeq, [seq, from, to]) => {
                let xs = sequence(seq)?;
                let (&Value::Int(f), &Value::Int(t)) = (*from, *to) else {
                    unreachable!("checked integers")
                };
                if f > t {
                    return Ok(Value::Int(0));
                }
                let len = xs.len() as i64;
                for (which, k) in [("second", f), ("third", t)] {
                    if k < 1 || k > len {
                        return Err(Value::module_fault(
                            seq,
                            format!(
                                "The {which} argument of {name} must be in the domain of its first argument:\n{seq}\n, but instead it is\n{k}"
                            ),
                        ));
                    }
                }
                let mut at = budget.collect(f as usize - 1..t as usize)?;
                if bi == BuiltinId::SelectLastInSubSeq {
                    at.reverse();
                }
                self.select_first(call, op, &xs, at, cx)
            }
            (BuiltinId::FoldBag, [base, bag]) => self.fold_bag(op, base, bag, cx),
            (BuiltinId::RemoveFirstMatch, [seq]) => {
                let xs = sequence(seq)?;
                let mut out = budget.vec(xs.len())?;
                let mut found = false;
                for x in xs.iter() {
                    budget.tick()?;
                    if !found && self.java_test(call, op, vec![x.clone()], cx)? {
                        found = true;
                        continue;
                    }
                    out.push(x.clone());
                }
                Ok(Value::tuple(budget.items(out)?))
            }
            _ => Err(Fault::unsupported(format!(
                "{name} applied to {} values",
                vals.len()
            ))),
        }
    }

    /// TLC's `foldFunctionOnSet`: `op(fun[k], acc)` for each key `k` of `keys` in turn, each
    /// applied as `f[k]` is, out of the domain TLC's error
    fn fold_function(
        &self,
        op: &Closure<'p>,
        base: Value,
        fun: &Value,
        keys: &Members,
        cx: &Ctx,
    ) -> R<Value> {
        let budget = self.budget();
        let mut acc = base;
        for i in 0..keys.len() {
            budget.tick()?;
            let key = keys.get(i, budget)?;
            let item = apply(fun, &key, budget)?;
            acc = self.apply_closure(op, vec![item, acc], cx)?;
        }
        Ok(acc)
    }

    /// The 1-based index of the first element of `xs`, walked at `at` in turn, that `test`
    /// holds of, or 0, as TLC's `SelectInSeq` and its kin stop at the first
    fn select_first(
        &self,
        call: &JavaCall,
        test: &Closure<'p>,
        xs: &[Value],
        at: Vec<usize>,
        cx: &Ctx,
    ) -> R<Value> {
        for i in at {
            self.budget().tick()?;
            if self.java_test(call, test, vec![xs[i].clone()], cx)? {
                return index(i);
            }
        }
        Ok(Value::Int(0))
    }
}

/// The 1-based index of slot `i`
fn index(i: usize) -> R<Value> {
    i64::try_from(i + 1)
        .map(Value::Int)
        .map_err(|_| Fault::unsupported("a sequence longer than TLC's integers"))
}
