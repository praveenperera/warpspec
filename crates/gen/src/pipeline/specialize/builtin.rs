//! The built-in operators of the standard modules: computed by `warpspec_value::canon::ops`
//! where every operand is known, otherwise written as ANF nodes behind the explicit checks TLC
//! makes (a zero divisor, an overflow past 32 bits, `Head` of `<<>>`), and the TLC module's
//! effects as ordered [`CoreEffect`]s
//!
//! Integer division, remainder and exponentiation have no operator in `canon::ops`, which
//! builds values: on known operands `warpspec_value::integer` computes them, so the value and
//! TLC's error text (with its operands) come from the one owner the interpreter also uses. On
//! operands known only at run time the check's label names the error for diagnostics

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId};
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{CanonValue, Node, OpError, Read, Reader, ops, to_tlc_string};
use warpspec_value::integer::{self, Division};
use warpspec_value::{Fault, FaultClass};

use super::env::Env;
use super::value::{members, static_int};
use super::{Halt, Mode, R, Spec, St, sorts, unsupported};
use crate::pipeline::types::{
    CoreBinOp, CoreEffect, CoreExpr, CoreUnOp, CoreVal, DeclineReason, Sort,
};

impl<'a> Spec<'a> {
    pub(super) fn builtin(
        &mut self,
        b: BuiltinId,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        use BuiltinId as B;
        // Boolean-valued effects first: their arguments are evaluated in order too
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.value(a, env, st)?);
        }
        let arg = |i: usize| vals[i].clone();
        match b {
            B::Plus | B::Minus | B::Times => self.arith(b, arg(0), arg(1), id),
            B::Div | B::Mod => self.divide(b, arg(0), arg(1), id),
            B::Pow => self.power(arg(0), arg(1), id),
            B::Neg => {
                let x = self.integer(arg(0), id)?;
                let zero = CoreVal::Static(self.tree.int(0));
                self.arith(B::Minus, zero, x, id)
            }
            B::Lt => self.compare(CoreBinOp::Lt, arg(0), arg(1), id),
            B::Gt => self.compare(CoreBinOp::Gt, arg(0), arg(1), id),
            B::Le => self.compare(CoreBinOp::Le, arg(0), arg(1), id),
            B::Ge => self.compare(CoreBinOp::Ge, arg(0), arg(1), id),
            B::Range => {
                let (Some(lo), Some(hi)) = (static_int(&arg(0)), static_int(&arg(1))) else {
                    return unsupported("an interval with bounds known only at run time");
                };
                let n = i64::from(hi) - i64::from(lo) + 1;
                if n > super::MAX_UNROLL as i64 {
                    return unsupported("an interval too large to list");
                }
                let xs = (lo..=hi).map(|i| self.tree.int(i)).collect();
                self.op(self.tree.set(xs), FaultCause::EvalError, id)
                    .map(CoreVal::Static)
            }
            B::Boolean => {
                let xs = vec![self.tree.bool(false), self.tree.bool(true)];
                self.op(self.tree.set(xs), FaultCause::EvalError, id)
                    .map(CoreVal::Static)
            }
            B::Union | B::Intersect | B::SetMinus => {
                let op = match b {
                    B::Union => CoreBinOp::SetUnion,
                    B::Intersect => CoreBinOp::SetIntersect,
                    _ => CoreBinOp::SetDiff,
                };
                self.set_op(op, arg(0), arg(1), id)
            }
            B::Subseteq => self.subseteq(arg(0), arg(1), id),
            B::Subset | B::BigUnion => match arg(0) {
                CoreVal::Static(s) => {
                    let r = if b == B::Subset {
                        ops::subset::<_, OpError>(self.tree, &s)
                    } else {
                        ops::big_union::<_, OpError>(self.tree, &s)
                    };
                    self.op(r, FaultCause::EvalError, id).map(CoreVal::Static)
                }
                v @ CoreVal::Dynamic(..) => {
                    let s = sorts::of(&v);
                    let (op, sort) = if b == B::Subset {
                        (CoreUnOp::Subset, Sort::Set(Box::new(s)))
                    } else {
                        (CoreUnOp::Union, sorts::elem(&s))
                    };
                    Ok(self.b.bind(CoreExpr::Unary(op, v), sort))
                }
            },
            B::Domain => self.domain(arg(0), id),
            B::Cardinality => match arg(0) {
                CoreVal::Static(s) => {
                    let n = ops::cardinality(self.tree, &s);
                    let n = self.op(n.map_err(OpError::Tlc), FaultCause::ModuleError, id)?;
                    let n = i32::try_from(n).map_err(|_| {
                        Halt::Decline(DeclineReason::LayoutLimit {
                            var: None,
                            why: "a cardinality past 32 bits".into(),
                        })
                    })?;
                    Ok(CoreVal::Static(self.tree.int(n)))
                }
                v => {
                    if !matches!(sorts::of(&v), Sort::Set(_)) {
                        return unsupported("Cardinality of a value whose sort is no set");
                    }
                    Ok(self.b.bind(CoreExpr::Unary(CoreUnOp::Card, v), Sort::Int))
                }
            },
            B::IsFiniteSet => match arg(0) {
                CoreVal::Static(s) if members(&s).is_some() => Ok(self.bool(true)),
                CoreVal::Dynamic(_, Sort::Set(_)) => Ok(self.bool(true)),
                _ => unsupported("IsFiniteSet of a value that is no listed set"),
            },
            B::Len => match arg(0) {
                CoreVal::Static(s) => {
                    let n = self.op(
                        ops::len(self.tree, &s).map_err(OpError::Tlc),
                        FaultCause::ModuleError,
                        id,
                    )?;
                    Ok(CoreVal::Static(self.tree.int(n as i32)))
                }
                v => Ok(self.b.bind(CoreExpr::Unary(CoreUnOp::Len, v), Sort::Int)),
            },
            B::Head | B::Tail => match arg(0) {
                CoreVal::Static(s) => {
                    let r = if b == B::Head {
                        ops::head::<_, OpError>(self.tree, &s)
                    } else {
                        ops::tail::<_, OpError>(self.tree, &s)
                    };
                    self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static)
                }
                v => {
                    let len = self
                        .b
                        .bind(CoreExpr::Unary(CoreUnOp::Len, v.clone()), Sort::Int);
                    let zero = CoreVal::Static(self.tree.int(0));
                    let ok = self
                        .b
                        .bind(CoreExpr::Binary(CoreBinOp::Gt, len, zero), Sort::Bool);
                    let what = if b == B::Head { "Head" } else { "Tail" };
                    self.check(
                        ok,
                        FaultCause::ModuleError,
                        format!("Attempted to apply {what} to the empty sequence"),
                        id,
                    )?;
                    let s = sorts::of(&v);
                    // a tuple's tail is shorter than it, so it is a sequence of its parts
                    let (op, sort) = if b == B::Head {
                        (CoreUnOp::Head, sorts::apply(&s))
                    } else {
                        (CoreUnOp::Tail, Sort::Seq(Box::new(sorts::apply(&s))))
                    };
                    Ok(self.b.bind(CoreExpr::Unary(op, v), sort))
                }
            },
            B::Append | B::Concat => match (arg(0), arg(1)) {
                (CoreVal::Static(x), CoreVal::Static(y)) => {
                    let r = if b == B::Append {
                        ops::append::<_, OpError>(self.tree, &x, &y)
                    } else {
                        ops::concat::<_, OpError>(self.tree, &x, &y)
                    };
                    self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static)
                }
                (x, y) => {
                    // the result's length is the operands' together, so it is a sequence of
                    // the elements of both
                    let sort = match b {
                        B::Append => Sort::Seq(Box::new(sorts::join(
                            &sorts::apply(&sorts::of(&x)),
                            &sorts::of(&y),
                        ))),
                        _ => Sort::Seq(Box::new(sorts::join(
                            &sorts::apply(&sorts::of(&x)),
                            &sorts::apply(&sorts::of(&y)),
                        ))),
                    };
                    let op = if b == B::Append {
                        CoreBinOp::Append
                    } else {
                        CoreBinOp::Concat
                    };
                    Ok(self.b.bind(CoreExpr::Binary(op, x, y), sort))
                }
            },
            B::ColonGt => self.all_static(
                &vals,
                "a function of one key",
                |s, v| ops::single::<_, OpError>(s.tree, &v[0], &v[1]),
                id,
            ),
            B::AtAt => self.all_static(
                &vals,
                "a merge of functions",
                |s, v| ops::merge_fcn::<_, OpError>(s.tree, &v[0], &v[1]),
                id,
            ),
            B::SubSeq => self.all_static(
                &vals,
                "SubSeq",
                |s, v| {
                    let m = ops::as_int(s.tree, &v[1]).map_err(OpError::Tlc)?;
                    let n = ops::as_int(s.tree, &v[2]).map_err(OpError::Tlc)?;
                    ops::subseq::<_, OpError>(s.tree, &v[0], i64::from(m), i64::from(n))
                },
                id,
            ),
            B::TlcEval => Ok(arg(0)),
            B::Print => {
                self.effect(
                    CoreEffect::Print {
                        value: arg(1),
                        label: arg(0),
                    },
                    id,
                )?;
                Ok(arg(1))
            }
            B::PrintT => {
                self.effect(CoreEffect::PrintT { value: arg(0) }, id)?;
                Ok(self.bool(true))
            }
            B::Assert => {
                let ok = self.boolean(arg(0), "the condition of Assert", id)?;
                let msg = match &vals[1] {
                    CoreVal::Static(c) => match c.node() {
                        Node::Str(s) => Reader.str_text(s).to_owned(),
                        _ => to_tlc_string(&Reader, c),
                    },
                    // the message TLC prints is the value, which no check label can hold
                    CoreVal::Dynamic(..) if self.static_bool(&ok) != Some(true) => {
                        return unsupported("an Assert whose message is known only at run time");
                    }
                    CoreVal::Dynamic(..) => return Ok(self.bool(true)),
                };
                self.check(ok, FaultCause::AssertFalse, msg, id)?;
                Ok(self.bool(true))
            }
            B::TlcGet => self.tlc_get(arg(0), id),
            B::TlcSet => {
                let key = self.register(&vals[0], id)?;
                if let Some(regs) = &mut self.regs
                    && let CoreVal::Static(v) = &vals[1]
                {
                    regs.insert(key.clone(), Ok(v.clone()));
                } else if self.regs.is_some() {
                    return unsupported("TLCSet in Init of a value known only at run time");
                } else if sorts::of(&vals[1]) != Sort::Int {
                    // a register read as the search runs is read as an integer, which only
                    // holds while every write the search makes is one
                    return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "TLCSet in Next of a value that is no integer".into(),
                    }));
                }
                self.effect(CoreEffect::WriteRegister { key, value: arg(1) }, id)?;
                Ok(self.bool(true))
            }
            B::RandomElement => {
                if st.mode == Mode::Init {
                    return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "RandomElement in Init draws from the run's random stream".into(),
                    }));
                }
                let dst = self.b.fresh_temp();
                let set = arg(0);
                let sort = sorts::elem(&sorts::of(&set));
                self.effect(CoreEffect::RandomElement { dst, set }, id)?;
                Ok(CoreVal::Dynamic(dst, sort))
            }
            B::Nat | B::IntSet | B::Real | B::Strings | B::Seq => {
                unsupported("an infinite set as a value")
            }
            B::JavaTime | B::Any | B::ToString | B::Permutations | B::SortSeq | B::SelectSeq => {
                unsupported(format!("the TLC operator {b:?}"))
            }
            B::FoldSet
            | B::FoldFunction
            | B::FoldSeq
            | B::FoldFunctionOnSet
            | B::FoldLeft
            | B::FoldRight
            | B::FoldLeftDomain
            | B::FoldRightDomain
            | B::Quantify
            | B::SelectInSeq
            | B::SelectInSubSeq
            | B::SelectLastInSeq
            | B::SelectLastInSubSeq
            | B::RemoveFirstMatch
            | B::FoldBag
            | B::DotDiGraph
            | B::BagMethod(_)
            | B::Java(_) => unsupported(format!("the module operator {b:?}")),
        }
    }

    /// Writes an ordered effect where the walk stands, which runs exactly where TLC evaluates
    /// it: conditional arms are statements, never speculative
    fn effect(&mut self, effect: CoreEffect, id: Option<ExprId>) -> R<()> {
        // Init's registers are followed at compile time, which an arm taken only at run time
        // would leave unknown
        if self.arms > 0
            && self.regs.is_some()
            && matches!(effect, CoreEffect::WriteRegister { .. })
        {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!(
                    "TLCSet inside a conditional value of Init (expression {:?})",
                    id.map(ExprId::get)
                ),
            }));
        }
        if !self.opts.allow_effects || self.opts.gpu_target {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: "an effect on a target that allows none".into(),
            }));
        }
        self.b.effect(effect);
        Ok(())
    }

    /// The register a TLCGet or TLCSet key names
    fn register(&mut self, key: &CoreVal, id: Option<ExprId>) -> R<StartupRegister> {
        let CoreVal::Static(k) = key else {
            return unsupported("a register key known only at run time");
        };
        match k.node() {
            // TLC raises on a negative register, which no statement here models
            Node::Int(i) if i < 0 => unsupported("a negative TLC register"),
            Node::Int(i) => Ok(StartupRegister::Index(i64::from(i))),
            Node::Str(_) => Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!(
                    "the named TLC register {k} (expression {:?})",
                    id.map(ExprId::get)
                ),
            })),
            _ => unsupported("a register key that is neither an integer nor a string"),
        }
    }

    fn tlc_get(&mut self, key: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let reg = self.register(&key, id)?;
        if let Some(regs) = &self.regs {
            self.init_reads = true;
            // Init runs in TLC's order, so the registers it reads are those startup and the
            // Init walk so far left
            return match regs.get(&reg) {
                Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
                Some(Err(err)) => Err(super::admission(format!("register {reg:?}"), err)),
                None => self.fail(
                    FaultCause::EvalError,
                    format!(
                        "TLCGet({}) is not set",
                        to_tlc_string(
                            &Reader,
                            match &key {
                                CoreVal::Static(c) => c,
                                CoreVal::Dynamic(..) => unreachable!("a static key"),
                            }
                        )
                    ),
                    id,
                ),
            };
        }
        // a register Init leaves unset or holding no integer is declined rather than read: TLC
        // would raise on the first or give a value whose sort the walk cannot know
        if !self.int_registers.contains(&reg) {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!(
                    "TLCGet in Next of register {reg:?}, which Init leaves without an integer"
                ),
            }));
        }
        let dst = self.b.fresh_temp();
        self.effect(
            CoreEffect::ReadRegister {
                dst,
                key: reg,
                default: None,
            },
            id,
        )?;
        Ok(CoreVal::Dynamic(dst, Sort::Int))
    }

    /// An operator computed only on values known at compile time
    fn all_static(
        &mut self,
        vals: &[CoreVal],
        what: &str,
        f: impl FnOnce(&Self, &[CanonValue]) -> Result<CanonValue, OpError>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(cs) = super::value::all_static(vals) else {
            return unsupported(format!("{what} of values known only at run time"));
        };
        let r = f(self, &cs);
        self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static)
    }

    fn set_op(&mut self, op: CoreBinOp, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let r = match op {
                CoreBinOp::SetUnion => ops::union::<_, OpError>(self.tree, x, y),
                CoreBinOp::SetIntersect => ops::intersect::<_, OpError>(self.tree, x, y),
                _ => ops::diff::<_, OpError>(self.tree, x, y),
            };
            return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        let sort = sorts::join(&sa, &sb);
        if !matches!(sort, Sort::Set(_))
            || !super::value::comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.typed_models)
        {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a set operation on sets of members of different sorts".into(),
            }));
        }
        Ok(self.b.bind(CoreExpr::Binary(op, a, b), sort))
    }

    /// `+`, `-` or `*` on TLC's 32-bit integers, its overflow TLC's error
    fn arith(&mut self, b: BuiltinId, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, id)?;
        let y = self.integer(y, id)?;
        if let (CoreVal::Static(p), CoreVal::Static(q)) = (&x, &y) {
            let r = match b {
                BuiltinId::Plus => ops::add::<_, OpError>(self.tree, p, q),
                BuiltinId::Minus => ops::sub::<_, OpError>(self.tree, p, q),
                _ => ops::mul::<_, OpError>(self.tree, p, q),
            };
            return self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static);
        }
        let op = match b {
            BuiltinId::Plus => CoreBinOp::Add,
            BuiltinId::Minus => CoreBinOp::Sub,
            _ => CoreBinOp::Mul,
        };
        let r = self.b.bind(CoreExpr::Binary(op, x, y), Sort::Int);
        self.in_range(r, id)
    }

    /// Checks that an integer computed in a wider type is one of TLC's 32-bit integers
    fn in_range(&mut self, r: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let lo = CoreVal::Static(self.tree.int(i32::MIN));
        let hi = CoreVal::Static(self.tree.int(i32::MAX));
        let ge = self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Ge, r.clone(), lo), Sort::Bool);
        let le = self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Le, r.clone(), hi), Sort::Bool);
        let ok = self.connect(true, ge, le);
        self.check(
            ok,
            FaultCause::ModuleError,
            "Overflow: TLC's integers are 32-bit".into(),
            id,
        )?;
        Ok(r)
    }

    /// `\div` (floor division, an error on 0) or `%` (the floor remainder, an error unless the
    /// divisor is positive)
    fn divide(&mut self, b: BuiltinId, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, id)?;
        let y = self.integer(y, id)?;
        let div = if b == BuiltinId::Div {
            Division::Quotient
        } else {
            Division::Modulo
        };
        if let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) {
            return self.integer_result(div.eval(i64::from(p), i64::from(q)), id);
        }
        let (cmp, label) = match div {
            Division::Quotient => (CoreBinOp::Ne, "the second argument of \\div is 0"),
            Division::Modulo => (CoreBinOp::Gt, "the second argument of % is not positive"),
        };
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self
            .b
            .bind(CoreExpr::Binary(cmp, y.clone(), zero), Sort::Bool);
        self.check(ok, FaultCause::ModuleError, label.into(), id)?;
        match div {
            Division::Quotient => {
                let r = self
                    .b
                    .bind(CoreExpr::Binary(CoreBinOp::Div, x, y), Sort::Int);
                self.in_range(r, id)
            }
            Division::Modulo => Ok(self
                .b
                .bind(CoreExpr::Binary(CoreBinOp::Mod, x, y), Sort::Int)),
        }
    }

    /// `x ^ y` on values known at compile time
    fn power(&mut self, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, id)?;
        let y = self.integer(y, id)?;
        let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) else {
            return unsupported("an exponent of values known only at run time");
        };
        self.integer_result(integer::power(i64::from(p), i64::from(q)), id)
    }

    /// The value of an integer operation on known operands, or TLC's error it raises here
    fn integer_result(&mut self, r: Result<i64, Fault>, id: Option<ExprId>) -> R<CoreVal> {
        match r {
            Ok(v) => match i32::try_from(v) {
                Ok(v) => Ok(CoreVal::Static(self.tree.int(v))),
                Err(_) => unsupported("an integer result past TLC's 32 bits"),
            },
            Err(f) => match f.class() {
                FaultClass::Module | FaultClass::Overflow => {
                    let label = f.message().to_owned();
                    self.fail(FaultCause::ModuleError, label, id)
                }
                FaultClass::Core
                | FaultClass::Sourced
                | FaultClass::Undefined
                | FaultClass::Assert
                | FaultClass::MaybeEval
                | FaultClass::Unsupported => {
                    unsupported(format!("an integer operation raising {:?}", f.class()))
                }
            },
        }
    }
}
