//! The CommunityModules operators that apply an operator argument to each element: TLC
//! evaluates their arguments, then runs a Java method that walks the elements in its own order

use warpspec_sema::hir::{BuiltinId, Expr};
use warpspec_tlc_value::tlc_enumerable;

use super::arg_error;
use super::operators::JavaSignature;
use crate::error::{Fault, R, WalkFault};
use crate::eval::{Closure, Ctx, Env, Machine, Members, Unions, apply};
use crate::value::{self, Budget, Lazy, Value};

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
        let signature = JavaSignature::of(bi);
        assert_eq!(args.len(), signature.arity());
        let mut vals = Vec::with_capacity(args.len());
        let mut op = None;
        for (i, a) in args.iter().enumerate() {
            if signature.takes_operator(i) {
                op = Some(self.closure_of(a, env)?);
            } else {
                vals.push(self.eval(a, env, cx)?);
            }
        }
        let op = op.expect("every Java override with an operator takes one");
        self.check_java_operators(bi, [&op], None)?;
        self.java_run(bi, signature.operator, &op, &vals, cx)
            .map_err(|f| match f {
                Fault::Eval(m) | Fault::Method(m) | Fault::Sourced(m) | Fault::Undefined(m) => {
                    let wrapped = signature.exception(&m);
                    self.raised_here(&wrapped);
                    wrapped
                }
                other => other,
            })
    }

    /// The body of the Java method `bi`, which its errors call `name`, on its operator and its
    /// other arguments' values
    fn java_run(
        &self,
        bi: BuiltinId,
        name: &str,
        op: &Closure<'p>,
        vals: &[Value],
        cx: &Ctx,
    ) -> R<Value> {
        let budget = self.budget();
        let java_tuple = |v: &Value, which: &str| {
            self.sequence_argument(v, name, || arg_error(which, name, "sequence", v))
        };
        match (bi, vals) {
            (BuiltinId::FoldSet, [base, set]) => {
                let xs = self.java_enumerable(set, name, budget)?;
                let mut acc = base.clone();
                for i in 0..xs.len() {
                    budget.tick()?;
                    let x = xs.get(i, budget)?;
                    acc = self.apply_closure(op, vec![x, acc], cx)?;
                }
                Ok(acc)
            }
            (BuiltinId::FoldFunction | BuiltinId::FoldSeq, [base, fun]) => {
                // FoldSeq's method is FoldFunction's, whose message it raises
                java_function(fun, "third", "FoldFunction")?;
                // TLC folds over the domain `getDomain` gives, normalized for a function it
                // built and the set as written for one it holds unbuilt, which the interpreter
                // does not keep
                if fun.unbuilt() {
                    return Err(Fault::unsupported(format!(
                        "{name} of a function TLC holds unbuilt, which it folds in the order of the set it was built on"
                    )));
                }
                let dom = Members::of(&fun.domain(budget)?, budget)?;
                self.fold_function(op, base.clone(), fun, &dom, cx)
            }
            (BuiltinId::FoldFunctionOnSet, [base, fun, set]) => {
                java_function(fun, "third", name)?;
                if !set.is_set() {
                    return Err(arg_error("fourth", name, "set", set));
                }
                let xs = self.java_enumerable(set, name, budget)?;
                self.fold_function(op, base.clone(), fun, &xs, cx)
            }
            (BuiltinId::FoldLeft | BuiltinId::FoldLeftDomain, [base, seq]) => {
                let xs = java_tuple(seq, "third")?;
                let mut acc = base.clone();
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
                let xs = java_tuple(seq, "second")?;
                let mut acc = base.clone();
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
                if !set.is_set() {
                    return Err(arg_error("first", name, "set", set));
                }
                refuse_unlisted(set, name)?;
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
                    if self.java_test(op, xs.get(i, budget)?, name, cx)? {
                        n += 1;
                    }
                }
                self.prog
                    .integers
                    .checked(i64::try_from(n).ok(), || "Quantify".into())
                    .map(Value::Int)
            }
            (BuiltinId::SelectInSeq | BuiltinId::SelectLastInSeq, [seq]) => {
                let xs = java_tuple(seq, "first")?;
                let mut at = budget.collect(0..xs.len())?;
                if bi == BuiltinId::SelectLastInSeq {
                    at.reverse();
                }
                self.select_first(op, &xs, at, name, cx)
            }
            (BuiltinId::SelectInSubSeq | BuiltinId::SelectLastInSubSeq, [seq, from, to]) => {
                let xs = java_tuple(seq, "first")?;
                let Value::Int(f) = *from else {
                    return Err(arg_error("second", name, "natural", from));
                };
                let Value::Int(t) = *to else {
                    return Err(arg_error("third", name, "natural", to));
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
                self.select_first(op, &xs, at, name, cx)
            }
            (BuiltinId::FoldBag, [base, bag]) => self.fold_bag(op, base, bag, cx),
            (BuiltinId::RemoveFirstMatch, [seq]) => {
                let xs = java_tuple(seq, "first")?;
                let mut out = budget.vec(xs.len())?;
                let mut found = false;
                for x in xs.iter() {
                    budget.tick()?;
                    if !found && self.java_test(op, x.clone(), name, cx)? {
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

    /// `test(x)` as a Java override asks it, which must be a Boolean: TLC's error for another
    /// value prints the operator, which the interpreter does not reproduce
    fn java_test(&self, test: &Closure<'p>, x: Value, name: &str, cx: &Ctx) -> R<bool> {
        match self.apply_closure(test, vec![x], cx)? {
            Value::Bool(b) => Ok(b),
            v => Err(Fault::unsupported(format!(
                "{name}'s test giving the non-Boolean {v}, whose error TLC prints with the operator"
            ))),
        }
    }

    /// The 1-based index of the first element of `xs`, walked at `at` in turn, that `test`
    /// holds of, or 0, as TLC's `SelectInSeq` and its kin stop at the first
    fn select_first(
        &self,
        test: &Closure<'p>,
        xs: &[Value],
        at: Vec<usize>,
        name: &str,
        cx: &Ctx,
    ) -> R<Value> {
        for i in at {
            self.budget().tick()?;
            if self.java_test(test, xs[i].clone(), name, cx)? {
                return index(i);
            }
        }
        Ok(Value::Int(0))
    }
    /// The members of `set`, an argument a Java override takes as an `Enumerable`, in the order
    /// its `elements()` walks them. TLC fails the call on a value that is no `Enumerable`, with a
    /// message from Java's reflection, which the interpreter does not reproduce
    fn java_enumerable(&self, set: &Value, name: &str, budget: Budget<'_>) -> R<Members> {
        if !set.is_set() {
            return Err(Fault::unsupported(format!(
                "{name} of {} {set}, which is no set",
                set.describe()
            )));
        }
        refuse_unlisted(set, name)?;
        Members::walk_in(set, budget, Unions::Kept, Some(self)).map_err(WalkFault::into_fault)
    }
}

/// The 1-based index of slot `i`
fn index(i: usize) -> R<Value> {
    i64::try_from(i + 1)
        .map(Value::Int)
        .map_err(|_| Fault::unsupported("a sequence longer than TLC's integers"))
}

/// Checks `v`, an argument a Java override takes as a function (`FunctionValue`)
fn java_function(v: &Value, which: &str, name: &str) -> R<()> {
    if v.is_fcn() {
        Ok(())
    } else {
        Err(arg_error(which, name, "function", v))
    }
}

/// Refuses a set whose TLC class does not implement `Enumerable` (`UserValue`s such as `Nat`,
/// `Int`, `STRING`, `Seq(S)`), which Java reflection rejects before the method runs
fn refuse_unlisted(set: &Value, name: &str) -> R<()> {
    if !tlc_enumerable(set) {
        return Err(Fault::unsupported(format!(
            "{name} of the non-enumerable set {set}"
        )));
    }
    Ok(())
}
