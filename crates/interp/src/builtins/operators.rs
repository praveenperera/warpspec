//! The arguments of the operators TLC computes in Java, operators among them, evaluated and
//! checked as the table of Java calls states ([`JavaCall`])

use warpspec_sema::evaluation::{JavaOperator, OperatorSource, undefined_operator};
use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::overrides::call::{JavaCall, Wants};
use warpspec_tlc_value::java_call;

use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Env, Machine, lookup, undefined_java_operand};
use crate::value::Value;

/// One argument of a Java method as TLC passes it
pub(crate) enum Operand<'p> {
    Value(Value),
    Operator(Closure<'p>),
}

impl<'p> Operand<'p> {
    /// The value of a parameter that takes no operator
    pub(crate) fn value(&self) -> &Value {
        match self {
            Self::Value(v) => v,
            Self::Operator(_) => unreachable!("the table states a value here"),
        }
    }

    /// The operator of a parameter that takes one
    pub(crate) fn operator(&self) -> &Closure<'p> {
        match self {
            Self::Operator(op) => op,
            Self::Value(_) => unreachable!("the table states an operator here"),
        }
    }
}

impl<'p> Machine<'p> {
    /// The operator an argument expression passes to an operator TLC computes in Java
    pub(crate) fn closure_of(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match self.operator_argument(a, env)? {
            Closure::Undefined => Err(undefined_java_operand()),
            c @ (Closure::Global(_) | Closure::Lambda(..) | Closure::Let(..)) => Ok(c),
        }
    }

    /// The operator an argument expression passes, which may be one nothing defines
    pub(crate) fn operator_argument(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match OperatorSource::of(a) {
            Some(OperatorSource::Lambda(l)) => Ok(Closure::Lambda(l, env.clone())),
            Some(OperatorSource::Global(id)) => Ok(Closure::Global(id)),
            Some(OperatorSource::Local(s)) => {
                let (b, frame) = lookup(env, s);
                match b {
                    Binding::Op(c) => Ok(c.clone()),
                    Binding::Let(d, ..) => Ok(Closure::Let(d, frame.clone())),
                    _ => Err(Fault::unsupported("a value passed for an operator")),
                }
            }
            None if undefined_operator(a) => Ok(Closure::Undefined),
            None => match &a.kind {
                ExprKind::Unsupported(why) => Err(Fault::unsupported(why.to_string())),
                _ => Err(Fault::unsupported("an expression passed for an operator")),
            },
        }
    }

    /// Literal that Tool.lookup supplies in place of an operator
    fn operator_literal(&self, op: &Closure<'p>) -> Option<Value> {
        let (literal, body) = match op {
            Closure::Global(id) => {
                let d = &self.prog.hir.ops[*id];
                (d.literal_body, &d.body)
            }
            Closure::Let(d, _) => (d.literal_body, &d.body),
            Closure::Lambda(l, _) => (l.literal_body, &l.body),
            Closure::Undefined => return None,
        };
        match JavaOperator::of(literal) {
            JavaOperator::Callable => None,
            JavaOperator::Literal => Some(self.prog.literal_value(body).expect("startup literal")),
        }
    }

    /// The operands of the Java method `call`, evaluated in order and then checked as it does
    pub(crate) fn java_operands(
        &self,
        call: &JavaCall,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Operand<'p>>> {
        let operands = self.java_arguments(call, args, env, cx)?;
        self.check_operands(call, &operands)?;
        Ok(operands)
    }

    /// The arguments of `call` in the order TLC evaluates them, not checked yet
    pub(crate) fn java_arguments(
        &self,
        call: &JavaCall,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Operand<'p>>> {
        assert_eq!(args.len(), call.params.len());
        (args.iter().zip(call.params))
            .map(|(a, param)| {
                if param.takes_operator() {
                    self.closure_of(a, env).map(Operand::Operator)
                } else {
                    self.eval(a, env, cx).map(Operand::Value)
                }
            })
            .collect()
    }

    /// Makes the checks of `call`, before it computes anything of `operands`
    pub(crate) fn check_operands(&self, call: &JavaCall, operands: &[Operand<'p>]) -> R<()> {
        let budget = self.budget();
        for check in call.checks() {
            match &operands[check.operand] {
                Operand::Value(v) if check.wants == Wants::Sequence => {
                    self.sequence_argument(v, call.operator(), || {
                        java_call::rejected(call, check.fails, v, budget)
                    })?;
                }
                Operand::Value(v) => java_call::checked(call, check, v, budget)?,
                Operand::Operator(op) => {
                    let skipped = check.wants == Wants::OperatorUnlessEmpty
                        && self
                            .to_tuple(operands[0].value())?
                            .is_some_and(|xs| xs.is_empty());
                    if !skipped && let Some(literal) = self.operator_literal(op) {
                        return Err(java_call::rejected(call, check.fails, &literal, budget));
                    }
                }
            }
        }
        Ok(())
    }

    /// `test(x)` as the Java method `call` asks it, whose error for a value that is no
    /// Boolean prints the operator
    pub(crate) fn java_test(
        &self,
        call: &JavaCall,
        test: &Closure<'p>,
        vals: Vec<Value>,
        cx: &Ctx,
    ) -> R<bool> {
        match self.apply_closure(test, vals, cx)? {
            Value::Bool(holds) => Ok(holds),
            _ => {
                let name = match test {
                    Closure::Global(id) => &self.prog.hir.ops[*id].name,
                    Closure::Let(d, _) => &d.name,
                    Closure::Lambda(..) | Closure::Undefined => "LAMBDA",
                };
                let printed = format!("<Operator {name}>");
                Err(java_call::failed(
                    call,
                    call.no_boolean(),
                    "OpLambdaValue",
                    &printed,
                ))
            }
        }
    }
}
