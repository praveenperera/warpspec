//! Operators passed as arguments to the operators TLC computes in Java, and the Java
//! signatures that say where and how each is checked

use warpspec_sema::evaluation::{JavaOperator, OperatorSource, undefined_operator};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative};
use warpspec_sema::overrides::BagCheck;

use super::arg_error;
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Env, Machine, lookup, undefined_java_operand};
use crate::value::Value;

/// How a Java method takes an operator. CommunityModules casts `OpValue` parameters before
/// entering Java. The standard modules take `Value` and check it themselves, after the empty
/// return in SelectSeq
enum Entry {
    Cast,
    Bag,
    Sequence,
    Nonempty,
}

enum JavaParam {
    Value,
    Enumerable,
    Tuple,
    Operator(Entry),
}

impl JavaParam {
    /// The Java type of the parameter
    fn class(&self) -> &'static str {
        match self {
            JavaParam::Value
            | JavaParam::Operator(Entry::Bag | Entry::Sequence | Entry::Nonempty) => {
                "tlc2.value.impl.Value"
            }
            JavaParam::Operator(Entry::Cast) => "tlc2.value.impl.OpValue",
            JavaParam::Enumerable => "tlc2.value.impl.Enumerable",
            JavaParam::Tuple => "tlc2.value.impl.TupleValue",
        }
    }
}

/// A Java method that takes an operator, as its module of overrides declares it
pub(super) struct JavaSignature {
    class: &'static str,
    method: &'static str,
    /// The TLA+ operator it computes, which its own errors name
    pub(super) operator: &'static str,
    params: &'static [JavaParam],
}

impl JavaSignature {
    /// The signature of the method TLC binds to `bi`, one of the operators this module lists
    pub(super) fn of(bi: BuiltinId) -> Self {
        use JavaParam::{Enumerable, Operator, Tuple, Value as V};
        const OP: JavaParam = Operator(Entry::Cast);
        type Row = (
            &'static str,
            &'static str,
            &'static str,
            &'static [JavaParam],
        );
        let (class, method, operator, params): Row = match bi {
            BuiltinId::SelectSeq => (
                "Sequences",
                "SelectSeq",
                "SelectSeq",
                &[V, Operator(Entry::Nonempty)],
            ),
            BuiltinId::SortSeq => ("TLC", "SortSeq", "SortSeq", &[V, Operator(Entry::Sequence)]),
            BuiltinId::BagMethod(BagCheck::Image) => {
                ("Bags", "BagOfAll", "BagOfAll", &[Operator(Entry::Bag), V])
            }
            BuiltinId::FoldSet => ("FiniteSetsExt", "foldSet", "FoldSet", &[OP, V, Enumerable]),
            BuiltinId::Quantify => ("FiniteSetsExt", "quantify", "Quantify", &[V, OP]),
            BuiltinId::FoldFunction => ("Functions", "foldFunction", "FoldFunction", &[OP, V, V]),
            BuiltinId::FoldFunctionOnSet => (
                "Functions",
                "foldFunctionOnSet",
                "FoldFunctionOnSet",
                &[OP, V, V, V],
            ),
            BuiltinId::FoldSeq => ("SequencesExt", "foldSeq", "FoldSeq", &[OP, V, V]),
            BuiltinId::FoldLeft => ("SequencesExt", "foldLeft", "FoldLeft", &[OP, V, V]),
            BuiltinId::FoldRight => ("SequencesExt", "foldRight", "FoldRight", &[OP, V, V]),
            BuiltinId::FoldLeftDomain => (
                "SequencesExt",
                "foldLeftDomain",
                "FoldLeftDomain",
                &[OP, V, V],
            ),
            BuiltinId::FoldRightDomain => (
                "SequencesExt",
                "foldRightDomain",
                "FoldRightDomain",
                &[OP, V, V],
            ),
            BuiltinId::SelectInSeq => ("SequencesExt", "selectInSeq", "SelectInSeq", &[V, OP]),
            BuiltinId::SelectInSubSeq => (
                "SequencesExt",
                "SelectInSubSeq",
                "SelectInSubSeq",
                &[V, V, V, OP],
            ),
            BuiltinId::SelectLastInSeq => (
                "SequencesExt",
                "selectLastInSeq",
                "SelectLastInSeq",
                &[V, OP],
            ),
            BuiltinId::SelectLastInSubSeq => (
                "SequencesExt",
                "SelectLastInSubSeq",
                "SelectLastInSubSeq",
                &[V, V, V, OP],
            ),
            BuiltinId::RemoveFirstMatch => (
                "SequencesExt",
                "removeFirstMatch",
                "RemoveFirstMatch",
                &[V, OP],
            ),
            BuiltinId::FoldBag => ("BagsExt", "foldBag", "FoldBag", &[OP, V, V]),
            BuiltinId::DotDiGraph => ("GraphViz", "dotDiGraph", "DotDiGraph", &[V, OP, OP]),
            BuiltinId::Java(JavaNative::CausalOrder) => (
                "VectorClocks",
                "causalOrder",
                "CausalOrder",
                &[Tuple, OP, OP, OP],
            ),
            _ => unreachable!("not a higher-order Java method: {bi:?}"),
        };
        JavaSignature {
            class,
            method,
            operator,
            params,
        }
    }

    /// Whether parameter `i` takes an operator
    pub(super) fn takes_operator(&self, i: usize) -> bool {
        matches!(self.params[i], JavaParam::Operator(_))
    }

    pub(super) fn arity(&self) -> usize {
        self.params.len()
    }

    /// The error of a method that threw `message`, naming the method as TLC prints it
    pub(super) fn exception(&self, message: &str) -> Fault {
        let params: Vec<_> = self.params.iter().map(JavaParam::class).collect();
        // only DotDiGraph's method declares what it throws
        let throws = if self.class == "GraphViz" {
            " throws java.lang.Exception"
        } else {
            ""
        };
        Fault::eval(format!(
            "Attempted to apply the operator overridden by the Java method\n\
             public static {} tlc2.overrides.{}.{}({}){throws},\n\
             but it produced the following error:\n{message}",
            JavaParam::Value.class(),
            self.class,
            self.method,
            params.join(",")
        ))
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

    /// Check operator arguments after argument evaluation and before iteration
    pub(crate) fn check_java_operators<const N: usize>(
        &self,
        bi: BuiltinId,
        ops: [&Closure<'p>; N],
        sequence_len: Option<usize>,
    ) -> R<()> {
        let mut ops = ops.into_iter();
        let signature = JavaSignature::of(bi);
        for param in signature.params {
            let JavaParam::Operator(check) = param else {
                continue;
            };
            let op = ops.next().expect("operator argument for Java parameter");
            if matches!(check, Entry::Nonempty) && sequence_len.expect("sequence argument") == 0 {
                continue;
            }
            let Some(value) = self.operator_literal(op) else {
                continue;
            };
            return Err(match check {
                Entry::Cast => {
                    let class = match value {
                        Value::Int(_) => "IntValue",
                        Value::Str(_) => "StringValue",
                        _ => unreachable!("startup literals are numerals or strings"),
                    };
                    signature.exception(&format!(
                        "Cannot cast tlc2.value.impl.{class} to tlc2.value.impl.OpValue"
                    ))
                }
                Entry::Sequence | Entry::Nonempty => {
                    arg_error(
                        "second",
                        signature.operator,
                        "operator",
                        &value,
                        self.budget(),
                    )
                }
                Entry::Bag => value.module_fault(self.budget(), |value| {
                    format!(
                        "The first argument of {} should be an operator, but instead it is:\n{value}",
                        signature.operator
                    )
                }),
            });
        }
        assert!(ops.next().is_none());
        Ok(())
    }
}
