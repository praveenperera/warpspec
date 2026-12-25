//! The built-in operators of the standard modules: computed by `warpspec_value::canon::ops`
//! where every operand is known, otherwise written as ANF nodes behind the explicit checks TLC
//! makes (a zero divisor, an overflow past 32 bits, `Head` of `<<>>`), and the TLC module's
//! effects as ordered [`Effect`]s
//!
//! Every argument is evaluated first, in order, as TLC evaluates the arguments of an operator
//! its Java code implements. Integer division, remainder and exponentiation on known operands
//! come from `warpspec_value::integer`, the one owner the interpreter also uses

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, JavaNative, LocalSlot};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::Reader;
use warpspec_value::canon::{CanonValue, Node, OpError, ops, to_tlc_string};
use warpspec_value::integer::Division;
use warpspec_value::{Fault, FaultClass};

use super::env::{Bound, Env, push};
use super::value::{SEQ_ROOM, all_static};
use crate::pipeline::analysis::{
    FoldMethod, MAX_SET_BITS, ShapeId, Shapes, Span, member_shape, over_interval,
};

use super::{
    Halt, Mode, R, Raising, Spec, St, members, sorts, static_bool, static_int, static_str,
    unsupported,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, Domain, End, FoldPlan, FoldSource, IterPlan, SetOp, SetSource, Stmt,
};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Effect, EffectPhase, Sort};
use crate::pipeline::types::{DeclineReason, EffectGrant, TrapReason};

/// Most integers an interval whose bounds are known only at run time is listed over
const INTERVAL_ROOM: i64 = 256;

/// Most times the body of a fold is specialized to settle what its accumulator holds
const FOLD_ROUNDS: usize = 8;

/// A resolved binary operator with its lexical frame, not the caller's
struct FoldBody<'a> {
    method: FoldMethod,
    body: &'a Expr,
    outer: Env<'a>,
    id: ExprId,
}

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
        // the infinite sets are values no walk lists; membership tests them apart
        if let B::Nat | B::IntSet | B::Real | B::Strings | B::Seq = b {
            return unsupported("an infinite set as a value");
        }
        if let Some(method) = FoldMethod::of(b) {
            return self.fold(method, args, env, st, e.id());
        }
        if let (B::SelectSeq, [seq, test]) = (b, args) {
            return self.select_sequence(seq, test, env, st, id);
        }
        if let (B::BagMethod(check), [operand, body]) = (b, args) {
            return self.bag_method(check, operand, body, env, st, id);
        }
        if let (B::BagMethod(BagCheck::Subset), [left, right, _body]) = (b, args) {
            return self.bag_subset(left, right, env, st, id);
        }
        if let (B::Java(JavaNative::BagCardinality), [bag]) = (b, args) {
            return self.bag_cardinality(bag, env, st, id);
        }
        if let (B::Java(JavaNative::CopiesIn), [key, bag]) = (b, args) {
            return self.copies_in(key, bag, env, st, id);
        }
        // handle infinite-set and lazy-set fault contracts before eager argument evaluation
        if let (B::Cardinality, [arg0]) = (b, args) {
            return self.eval_cardinality(arg0, env, st, id);
        }
        if let (B::Permutations, [arg0]) = (b, args)
            && !self.facts.effects.at(arg0.id()).any()
        {
            let inner = if let ExprKind::Builtin(B::Subset, sargs) = &arg0.kind
                && sargs.len() == 1
            {
                &sargs[0]
            } else {
                arg0
            };
            if let ExprKind::SetEnum(xs) = &inner.kind {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.value(x, env, st)?);
                }
                if self.set_elements_always_clash(xs, &vs) {
                    return self.fail(
                        FaultCause::EvalError,
                        "Attempted to normalize a set with incomparable elements".into(),
                        id,
                    );
                }
            }
        }
        if let (B::BigUnion, [arg0]) = (b, args)
            && let Some(res) = self.try_big_union_filtered_union(arg0, env, st, id)?
        {
            return Ok(res);
        }
        if let (B::SubSeq, [seq_arg, lo_arg, hi_arg]) = (b, args)
            && !self.facts.effects.at(seq_arg.id()).any()
            && !self.facts.effects.at(lo_arg.id()).any()
            && !self.facts.effects.at(hi_arg.id()).any()
        {
            let (seq_expr, seq_env) = unwrap_lazy(seq_arg, env);
            if let ExprKind::Tuple(elems) = &seq_expr.kind
                && elems
                    .iter()
                    .any(|x| self.is_compound_infinite_set(x, &seq_env, 0))
            {
                for elem in elems {
                    if !self.is_compound_infinite_set(elem, &seq_env, 0) {
                        self.value(elem, &seq_env, st)?;
                    }
                }
                let lo = self.value(lo_arg, env, st)?;
                let hi = self.value(hi_arg, env, st)?;
                if let (Some(m), Some(n)) = (static_int(&lo), static_int(&hi))
                    && m <= n
                    && (m < 1 || usize::try_from(n).is_ok_and(|hi_u| hi_u > elems.len()))
                {
                    return self.fail(
                        FaultCause::EvalError,
                        "Attempted to enumerate an infinite set in SubSeq".into(),
                        id,
                    );
                }
            }
        }
        if let (B::Len, [arg0]) = (b, args)
            && !self.facts.effects.at(arg0.id()).any()
        {
            if let ExprKind::SetEnum(xs) = &arg0.kind {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.value(x, env, st)?);
                }
                if self.set_elements_always_clash(xs, &vs) {
                    return self.fail(
                        FaultCause::EvalError,
                        "Attempted to normalize a set with incomparable elements".into(),
                        id,
                    );
                }
            }
            if let ExprKind::Builtin(B::Union, uargs) = &arg0.kind
                && let [a, b_arg] = uargs.as_slice()
            {
                let va = self.value(a, env, st)?;
                let vb = self.value(b_arg, env, st)?;
                let is_set = |v: &CoreVal| match v {
                    CoreVal::Static(c) => members(c).is_some(),
                    CoreVal::Dynamic(_, Sort::Set(_)) => true,
                    CoreVal::Dynamic(..) => false,
                };
                if is_set(&va) && is_set(&vb) {
                    return self.fail(
                        FaultCause::ModuleError,
                        "The argument of Len must be a sequence".into(),
                        id,
                    );
                }
            }
        }
        let Some(arity) = arity(b) else {
            return unsupported(format!("the operator {b:?}"));
        };
        if args.len() != arity {
            return unsupported(format!("{b:?} applied to {} arguments", args.len()));
        }
        // a subset test against a set membership tests by its definition, or of a set TLC
        // lists in an order of its own, walks the left set's members one at a time in TLC's
        // order. An interval and a product stay unlisted: TLC tests each member by its bounds
        // and by its components
        if let (B::Subseteq, [left, right]) = (b, args) {
            if !matches!(
                right.kind,
                ExprKind::Builtin(B::Range, _) | ExprKind::Product(_)
            ) && let ExprKind::SetEnum(xs) = &left.kind
                && (1..=3).contains(&xs.len())
                && let Some(res) = self.try_listed_tuple_subset(xs, right, env, st, id)?
            {
                return Ok(res);
            }
            let shape = member_shape(self.input, right, env.clone());
            if matches!(
                right.kind,
                ExprKind::Builtin(B::Range, _) | ExprKind::Product(_)
            ) || shape.walks_fields()
                || self.tests_subsets(&shape)
                || !self.form(left, env).lists_canonically()
            {
                return self.subset_of(left, right, env, st, id);
            }
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.value(a, env, st)?);
        }
        let arg = |i: usize| vals[i].clone();
        match b {
            B::Plus => self.arith(CoreBinOp::Add, arg(0), arg(1), id),
            B::Minus => self.arith(CoreBinOp::Sub, arg(0), arg(1), id),
            B::Times => self.arith(CoreBinOp::Mul, arg(0), arg(1), id),
            B::Div => self.divide(Division::Quotient, arg(0), arg(1), id),
            B::Mod => self.divide(Division::Modulo, arg(0), arg(1), id),
            B::Pow => self.power(arg(0), arg(1), id),
            B::Neg => {
                if let Some(n) = static_int(&arg(0)) {
                    return self
                        .integer_result(self.input.config.integers.negate(i64::from(n)), id);
                }
                let zero = CoreVal::Static(self.tree.int(0));
                self.arith(CoreBinOp::Sub, zero, arg(0), id)
            }
            B::Lt => self.compare(CoreBinOp::Lt, arg(0), arg(1), id),
            B::Gt => self.compare(CoreBinOp::Gt, arg(0), arg(1), id),
            B::Le => self.compare(CoreBinOp::Le, arg(0), arg(1), id),
            B::Ge => self.compare(CoreBinOp::Ge, arg(0), arg(1), id),
            B::Range => self.interval(&arg(0), &arg(1), id),
            B::Boolean => {
                let xs = vec![self.tree.bool(false), self.tree.bool(true)];
                self.op(self.tree.set(xs), FaultCause::EvalError, id)
                    .map(CoreVal::Static)
            }
            B::Union | B::Intersect | B::SetMinus => {
                let op = if b == B::Union {
                    SetOp::Union
                } else if b == B::Intersect {
                    SetOp::Intersect
                } else {
                    SetOp::Difference
                };
                let computed = args.iter().all(|a| self.computed(a, env));
                let sorts = [arg(0), arg(1)].map(|v| sorts::of(&v));
                self.compared(&sorts[0], &sorts[1], id, |_| !computed)?;
                self.order_free(computed, id, |s| s.set_op(op, arg(0), arg(1), id))
            }
            B::Subseteq => {
                let sorts = [arg(0), arg(1)].map(|v| sorts::of(&v));
                self.compared(&sorts[0], &sorts[1], id, |s| {
                    !args.iter().all(|a| s.computed(a, env))
                })?;
                self.subseteq(arg(0), arg(1), id)
            }
            B::Subset => match arg(0) {
                CoreVal::Static(s) => {
                    // the compiled path lists fewer subsets than the store would build
                    if let Some(n) = members(&s).map(|m| m.len()).filter(|&n| n > 16) {
                        return super::too_large("SUBSET of a set", Some(n), id);
                    }
                    let most = members(&s).map(|m| 1u64 << m.len());
                    self.lists(most, id)?;
                    let r = ops::subset::<_, OpError>(self.tree, &s);
                    self.op(r, FaultCause::EvalError, id).map(CoreVal::Static)
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                    let most = self.most(&v).and_then(|n| 1u64.checked_shl(n));
                    self.lists(most, id)?;
                    let sort = Sort::Set(Box::new(sorts::of(&v)));
                    self.produce(SetSource::Power(v), sort, id)
                }
                v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_power(v, id),
                CoreVal::Dynamic(..) => unsupported("SUBSET of a non-set"),
            },
            B::BigUnion => match arg(0) {
                CoreVal::Static(s) => {
                    let listed = members(&s).and_then(|sets| {
                        sets.iter()
                            .try_fold(0u64, |n, x| Some(n + members(x)?.len() as u64))
                    });
                    self.lists(listed.map(|n| n.max(self.entries)), id)?;
                    let r = ops::big_union::<_, OpError>(self.tree, &s);
                    self.op(r, FaultCause::EvalError, id).map(CoreVal::Static)
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_))
                    if matches!(sorts::elem(&sorts::of(&v)), Sort::Set(_)) =>
                {
                    let shape = self.shape(&v);
                    let member = self.shapes.elem(shape);
                    let listed = (self.capacity(shape))
                        .zip(self.capacity(member))
                        .and_then(|(n, m)| u64::from(n).checked_mul(u64::from(m)));
                    self.lists(listed.map(|n| n.max(self.entries)), id)?;
                    let sort = sorts::elem(&sorts::of(&v));
                    self.produce(SetSource::Flatten(v), sort, id)
                }
                v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_union(v, id),
                CoreVal::Dynamic(..) => unsupported("UNION of a value other than a set of sets"),
            },
            B::Domain => self.domain(arg(0), id),
            B::Cardinality => match arg(0) {
                CoreVal::Static(s) => {
                    let n = ops::cardinality(self.tree, &s);
                    let n = self.op(n, FaultCause::ModuleError, id)?;
                    let Ok(n) = i32::try_from(n) else {
                        return unsupported("a cardinality past 32 bits");
                    };
                    Ok(CoreVal::Static(self.tree.int(n)))
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_) | Sort::Dynamic) => self.cardinality(v, id),
                CoreVal::Dynamic(..) => unsupported("Cardinality of a value whose sort is no set"),
            },
            B::IsFiniteSet => match arg(0) {
                CoreVal::Static(s) if members(&s).is_some() => Ok(self.bool(true)),
                CoreVal::Dynamic(_, Sort::Set(_)) => Ok(self.bool(true)),
                CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                    unsupported("IsFiniteSet of a value that is no listed set")
                }
            },
            B::Len => {
                let v = arg(0);
                match &v {
                    CoreVal::Static(_)
                    | CoreVal::Dynamic(
                        _,
                        Sort::Seq(_) | Sort::Tuple(_) | Sort::Dynamic | Sort::Bottom,
                    ) => self.length(&v, id),
                    CoreVal::Dynamic(_, Sort::Bool | Sort::Int | Sort::Model | Sort::Set(_)) => {
                        self.fail(
                            FaultCause::ModuleError,
                            "The argument of Len must be a sequence".into(),
                            id,
                        )
                    }
                    CoreVal::Dynamic(_, Sort::Record(fs)) => {
                        if fs.is_empty() {
                            Ok(CoreVal::Static(self.tree.int(0)))
                        } else {
                            self.fail(
                                FaultCause::ModuleError,
                                "The argument of Len must be a sequence".into(),
                                id,
                            )
                        }
                    }
                    CoreVal::Dynamic(_, Sort::Function { .. }) => {
                        let shape_id = self.shape(&v);
                        if let crate::pipeline::analysis::Shape::Fun { keys, .. } =
                            self.shapes.get(shape_id)
                        {
                            let is_seq_domain = keys.iter().enumerate().all(|(i, k)| {
                                matches!(
                                    k.node(),
                                    Node::Int(n) if i32::try_from(i + 1).is_ok_and(|want| n == want)
                                )
                            });
                            if is_seq_domain {
                                return match i32::try_from(keys.len()) {
                                    Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
                                    Err(_) => unsupported("a length past 32 bits"),
                                };
                            }
                            return self.fail(
                                FaultCause::ModuleError,
                                "The argument of Len must be a sequence".into(),
                                id,
                            );
                        }
                        if self.has_arena() {
                            self.on_arena(ArenaOp::Len, [v], FaultCause::ModuleError, id)
                        } else {
                            unsupported("Len of a function whose domain is unknown at compile time")
                        }
                    }
                    CoreVal::Dynamic(_, Sort::Str | Sort::Variants(_)) => {
                        if self.has_arena() {
                            self.on_arena(ArenaOp::Len, [v], FaultCause::ModuleError, id)
                        } else {
                            unsupported("Len of a string or variant value without an arena")
                        }
                    }
                }
            }
            B::Head | B::Tail => self.head_tail(b == B::Head, arg(0), id),
            B::Append | B::Concat => self.extend(b == B::Append, arg(0), arg(1), id),
            B::ColonGt if all_static(&vals).is_none() => self.single_fun(arg(0), arg(1), id),
            B::AtAt if all_static(&vals).is_none() => self.merge_fun(arg(0), arg(1), id),
            B::ColonGt => self.folded(&vals, "a function of one key", id, |s, v| {
                ops::single::<_, OpError>(s.tree, &v[0], &v[1])
            }),
            B::AtAt => self.folded(&vals, "a merge of functions", id, |s, v| {
                ops::merge_fcn::<_, OpError>(s.tree, &v[0], &v[1])
            }),
            B::SubSeq => self.sub_seq(arg(0), arg(1), arg(2), id),
            B::TlcEval => Ok(arg(0)),
            B::Print => {
                // TLC prints both arguments and returns the second
                self.printable(&vals[0])?;
                self.printable(&vals[1])?;
                self.effect(Effect::Print {
                    label: arg(0),
                    value: arg(1),
                })?;
                Ok(arg(1))
            }
            B::PrintT => {
                self.printable(&vals[0])?;
                self.effect(Effect::PrintT { value: arg(0) })?;
                Ok(self.bool(true))
            }
            B::Assert => self.assert(arg(0), &vals[1], id),
            B::TlcGet => self.tlc_get(arg(0), id),
            B::TlcSet => self.tlc_set(arg(0), arg(1), st, id),
            B::RandomElement => Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: "RandomElement draws from the run's random stream".into(),
            })),
            B::Nat | B::IntSet | B::Real | B::Strings | B::Seq => {
                unsupported("an infinite set as a value")
            }
            B::JavaTime
            | B::Any
            | B::ToString
            | B::Permutations
            | B::SortSeq
            | B::SelectSeq
            | B::FoldSet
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

    /// `SetToBag(S)` and `BagToSet(B)`: TLC converts the operand in Java, failing on a value
    /// of another kind, and the source body gives the result
    fn bag_method(
        &mut self,
        check: BagCheck,
        operand: &'a Expr,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let given = self.value(operand, env, st)?;
        if check == BagCheck::Union {
            return self.bag_union(given, id);
        }
        let sort = sorts::of(&given);
        let (converts, what) = match check {
            BagCheck::Set => (matches!(sort, Sort::Set(_)), "a finite set"),
            BagCheck::Function => (sort.is_function(), "a function with a finite domain"),
            BagCheck::Image | BagCheck::Difference | BagCheck::Subset | BagCheck::Union => {
                return unsupported("a Bags operator without a proven operand plan");
            }
        };
        if sort == Sort::Dynamic && matches!(given, CoreVal::Dynamic(..)) {
            // counting the set or listing the keys fails on just the values TLC does not convert
            let op = match check == BagCheck::Set {
                true => ArenaOp::Card,
                false => ArenaOp::Domain,
            };
            self.on_arena(op, [given], FaultCause::ModuleError, id)?;
            return self.value(body, env, st);
        }
        if converts {
            return self.value(body, env, st);
        }
        if matches!(sort, Sort::Bottom | Sort::Dynamic) {
            return unsupported("a Bags operator on a value whose shape varies across states");
        }
        self.fail(
            FaultCause::ModuleError,
            format!("A Bags operator was applied to a value that is not {what}"),
            id,
        )
    }

    /// Whether `e` names an infinite built-in set (`Nat`, `Int`, `Real`, `STRING`, `Seq(S)`)
    fn is_infinite_set(&self, e: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        if depth > 16 {
            return false;
        }
        if let ExprKind::Label(x) = &e.kind {
            return self.is_infinite_set(x, env, depth + 1);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let env = super::env::let_frame(g, env);
            return self.is_infinite_set(body, &env, depth + 1);
        }
        if matches!(
            &e.kind,
            ExprKind::Builtin(
                BuiltinId::Nat
                    | BuiltinId::IntSet
                    | BuiltinId::Real
                    | BuiltinId::Strings
                    | BuiltinId::Seq,
                _,
            )
        ) {
            return true;
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
            && !self.input.program.ops[*op].rec_fn
        {
            return self.is_infinite_set(&self.input.program.ops[*op].body, &None, depth + 1);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match super::env::lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.is_infinite_set(&def.body, &at, depth + 1)
                }
                Some((Bound::Lazy(x, xenv), _)) => self.is_infinite_set(x, &xenv, depth + 1),
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => false,
            };
        }
        false
    }

    /// Whether `e` builds a lazy compound infinite set (`SUBSET Nat`, `UNION {Nat}`,
    /// `Nat \cup Nat`) whose construction succeeds in TLC but whose forced enumeration raises
    /// `EvalError`
    fn is_compound_infinite_set(&self, e: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        if depth > 16 {
            return false;
        }
        if let ExprKind::Label(x) = &e.kind {
            return self.is_compound_infinite_set(x, env, depth + 1);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let env = super::env::let_frame(g, env);
            return self.is_compound_infinite_set(body, &env, depth + 1);
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
            && !self.input.program.ops[*op].rec_fn
        {
            return self.is_compound_infinite_set(
                &self.input.program.ops[*op].body,
                &None,
                depth + 1,
            );
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match super::env::lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.is_compound_infinite_set(&def.body, &at, depth + 1)
                }
                Some((Bound::Lazy(x, xenv), _)) => {
                    self.is_compound_infinite_set(x, &xenv, depth + 1)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => false,
            };
        }
        let is_inf = |x: &'a Expr, e_env: &Env<'a>| {
            self.is_infinite_set(x, e_env, depth + 1)
                || self.is_compound_infinite_set(x, e_env, depth + 1)
        };
        let is_pure_empty_set =
            |x: &'a Expr| matches!(&x.kind, ExprKind::SetEnum(ys) if ys.is_empty());
        if let ExprKind::Builtin(b, args) = &e.kind {
            use BuiltinId as B;
            if let (B::Subset, [a]) = (b, args.as_slice()) {
                return is_inf(a, env);
            }
            if let (B::BigUnion, [arg0]) = (b, args.as_slice())
                && let ExprKind::SetEnum(xs) = &arg0.kind
            {
                return xs.iter().any(|x| is_inf(x, env))
                    && xs.iter().all(|x| {
                        !self.facts.effects.at(x.id()).any()
                            && (is_inf(x, env) || is_pure_empty_set(x))
                    });
            }
            if let (B::Union, [a, b_arg]) = (b, args.as_slice()) {
                return (is_inf(a, env) || is_inf(b_arg, env))
                    && (is_inf(a, env) || is_pure_empty_set(a))
                    && (is_inf(b_arg, env) || is_pure_empty_set(b_arg));
            }
        }
        false
    }

    /// Evaluates `UNION {y \in A \cup B : P(y)}` when `A` and `B` are static sets of sets,
    /// walking `A` then `B` lazily and merging only the kept sets
    fn try_big_union_filtered_union(
        &mut self,
        arg0: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let ExprKind::SetFilter(b, p) = &arg0.kind else {
            return Ok(None);
        };
        if self.facts.effects.at(arg0.id()).any() {
            return Ok(None);
        }
        let ExprKind::Builtin(BuiltinId::Union, uargs) = &b.set.kind else {
            return Ok(None);
        };
        let [left, right] = uargs.as_slice() else {
            return Ok(None);
        };
        // TLC only keeps `A \cup B` lazy when at least one side is non-reducible; two
        // reducible sets merge eagerly before the filter predicate runs
        if self.form(left, env).reduces() != Some(false)
            && self.form(right, env).reduces() != Some(false)
        {
            return Ok(None);
        }
        let mark = self.b.mark();
        let entries = self.entries;
        self.open();
        let attempt = (|| -> R<Option<CoreVal>> {
            let CoreVal::Static(ls) = self.value(left, env, st)? else {
                return Ok(None);
            };
            let CoreVal::Static(rs) = self.value(right, env, st)? else {
                return Ok(None);
            };
            let (Some(lm), Some(rm)) = (members(&ls), members(&rs)) else {
                return Ok(None);
            };
            if !lm.iter().chain(&rm).all(|m| members(m).is_some()) {
                return Ok(None);
            }
            let empty = self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
            let mut acc = CoreVal::Static(empty);
            for m in lm.into_iter().chain(rm) {
                let benv =
                    self.bind_context(std::slice::from_ref(b), std::slice::from_ref(&m), env, id)?;
                let ok = self.truth(p, &benv, st, "a set filter's predicate")?;
                acc = match static_bool(&ok) {
                    Some(true) => self.union_checked_static(acc, m, id)?,
                    Some(false) => acc,
                    None => self.cond(
                        ok,
                        |s| s.union_checked_static(acc.clone(), m.clone(), id),
                        |_| Ok(acc.clone()),
                    )?,
                };
            }
            Ok(Some(acc))
        })();
        match attempt {
            Ok(Some(res)) => {
                let stmts = self.close();
                for stmt in stmts {
                    self.b.push(stmt);
                }
                Ok(Some(res))
            }
            Ok(None) => {
                self.close();
                self.entries = entries;
                self.forget(mark);
                Ok(None)
            }
            Err(h @ Halt::Halted(_)) => {
                self.close();
                Err(h)
            }
            Err(h @ Halt::Fails(_)) => {
                let stmts = self.close();
                for stmt in stmts {
                    self.b.push(stmt);
                }
                Err(h)
            }
            Err(_) => {
                self.close();
                self.entries = entries;
                self.forget(mark);
                Ok(None)
            }
        }
    }

    fn union_checked_static(
        &mut self,
        acc: CoreVal,
        m: CanonValue,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let CoreVal::Static(a) = acc else {
            return self.set_op(SetOp::Union, acc, CoreVal::Static(m), id);
        };
        match ops::union::<_, OpError>(self.tree, &a, &m) {
            Ok(v) => Ok(CoreVal::Static(v)),
            Err(OpError::Tlc(f)) => self.fail(FaultCause::EvalError, f.to_string(), id),
            Err(OpError::Decline(d)) => {
                let disjoint = |x: &CanonValue, y: &CanonValue| {
                    let class = |v: &CanonValue| match v.node() {
                        Node::Bool(_) => Some(0u8),
                        Node::Int(_) => Some(1),
                        Node::Str(_) => Some(2),
                        Node::Set(_) => Some(3),
                        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Some(4),
                        Node::Model(_) => None,
                    };
                    matches!((class(x), class(y)), (Some(cx), Some(cy)) if cx != cy)
                };
                if let (Some(xs), Some(ys)) = (members(&a), members(&m))
                    && xs.iter().any(|x| ys.iter().any(|y| disjoint(x, y)))
                {
                    return self.fail(FaultCause::EvalError, d.to_string(), id);
                }
                Err(super::decline(d, id).into())
            }
            Err(OpError::Stop(stop)) => Err(DeclineReason::ResourceLimit { expr: id, stop }.into()),
        }
    }

    /// Static `BagUnion(S)` matching TLC's `Bags.BagUnion`
    fn bag_union(&mut self, given: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let CoreVal::Static(s) = given else {
            return unsupported("Bags!BagUnion, a Java method without a proven operand plan");
        };
        let Some(bags) = members(&s) else {
            return self.fail(
                FaultCause::ModuleError,
                "Expected a finite enumerable set in BagUnion".into(),
                id,
            );
        };
        if bags.len() == 1 {
            return Ok(CoreVal::Static(bags[0].clone()));
        }
        let mut entries: Vec<(CanonValue, CanonValue)> = Vec::new();
        for bag in bags {
            let graph = match bag.node() {
                Node::Seq(xs) => xs
                    .iter()
                    .enumerate()
                    .map(|(i, v)| (self.tree.int((i + 1) as i32), v.clone()))
                    .collect::<Vec<_>>(),
                Node::Rec(fs) => fs
                    .iter()
                    .map(|(k, v)| {
                        let s = self
                            .tree
                            .str(k.clone())
                            .map_err(|d| Halt::from(super::decline(d, id)))?;
                        Ok((s, v.clone()))
                    })
                    .collect::<R<Vec<_>>>()?,
                Node::Fun(kvs) => kvs.to_vec(),
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                    return self.fail(
                        FaultCause::ModuleError,
                        "Expected a function with a finite domain in BagUnion".into(),
                        id,
                    );
                }
            };
            'entry: for (key, count) in graph {
                for (old, total) in &mut entries {
                    let same = self.op(self.tree.eq(&key, old), FaultCause::EvalError, id)?;
                    if same {
                        let (Node::Int(a), Node::Int(b)) = (total.node(), count.node()) else {
                            return self.fail(
                                FaultCause::EvalError,
                                "BagUnion expected integer counts".into(),
                                id,
                            );
                        };
                        let sum = self.integer_result(
                            self.input.config.integers.add(i64::from(a), i64::from(b)),
                            id,
                        )?;
                        let CoreVal::Static(sv) = sum else {
                            return unsupported(
                                "Bags!BagUnion, a Java method without a proven operand plan",
                            );
                        };
                        *total = sv;
                        continue 'entry;
                    }
                }
                entries.push((key, count));
            }
        }
        self.op(self.tree.function(entries), FaultCause::EvalError, id)
            .map(CoreVal::Static)
    }

    /// `B1 \sqsubseteq B2` matching TLC's `Bags.SqSubseteq`
    fn bag_subset(
        &mut self,
        left: &'a Expr,
        right: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let zero = CoreVal::Static(self.tree.int(0));
        let (lexpr, lenv) = unwrap_lazy(left, env);
        if let ExprKind::Builtin(BuiltinId::ColonGt, args) = &lexpr.kind
            && let [k, v] = args.as_slice()
        {
            let _kv = self.value(k, &lenv, st)?;
            let vv = self.value(v, &lenv, st)?;
            let rv = self.value(right, env, st)?;
            if let CoreVal::Static(rc) = &rv
                && matches!(rc.node(), Node::Seq(xs) if xs.is_empty())
                && sorts::of(&vv) == Sort::Int
            {
                return self.compare(CoreBinOp::Le, vv, zero, id);
            }
        }
        let lv = self.value(left, env, st)?;
        let rv = self.value(right, env, st)?;
        if let CoreVal::Static(rc) = &rv
            && matches!(rc.node(), Node::Seq(xs) if xs.is_empty())
        {
            // empty right bag: holds iff every count in left is <= 0
            match sorts::of(&lv) {
                Sort::Tuple(es) if es.len() == 1 && es[0] == Sort::Int => {
                    let one = CoreVal::Static(self.tree.int(1));
                    let count = self.apply(lv, one, id)?;
                    return self.compare(CoreBinOp::Le, count, zero, id);
                }
                Sort::Seq(e) if *e == Sort::Int => {
                    let len = self.length(&lv, id)?;
                    if static_int(&len) == Some(1) {
                        let one = CoreVal::Static(self.tree.int(1));
                        let count = self.apply(lv, one, id)?;
                        return self.compare(CoreBinOp::Le, count, zero, id);
                    }
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => {}
            }
        }
        unsupported(r"Bags!\sqsubseteq, a Java method without a proven operand plan")
    }

    /// `Cardinality(S)` with branch-level normalization and infinite-set fault handling
    fn eval_cardinality(
        &mut self,
        arg0: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (arg0, env) = unwrap_lazy(arg0, env);
        if let ExprKind::Let(g, body) = &arg0.kind {
            let env = super::env::let_frame(g, &env);
            return self.eval_cardinality(body, &env, st, id);
        }
        if let ExprKind::If(c, a, b) = &arg0.kind {
            let c = self.truth(c, &env, st, "an IF condition")?;
            return self.cond(
                c,
                |s| s.eval_cardinality(a, &env, st, id),
                |s| s.eval_cardinality(b, &env, st, id),
            );
        }
        if self.is_infinite_set(arg0, &env, 0) {
            return self.fail(
                FaultCause::ModuleError,
                "Attempted to compute the cardinality of an infinite set".into(),
                id,
            );
        }
        if self.is_compound_infinite_set(arg0, &env, 0) {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to enumerate an infinite set".into(),
                id,
            );
        }
        if let ExprKind::SetEnum(xs) = &arg0.kind {
            let mut vs = Vec::with_capacity(xs.len());
            for x in xs {
                vs.push(self.value(x, &env, st)?);
            }
            if self.set_elements_always_clash(xs, &vs) {
                return self.fail(
                    FaultCause::EvalError,
                    "Attempted to normalize a set with incomparable elements".into(),
                    id,
                );
            }
            self.members_compared(xs, &vs, &env, Some(arg0.id()))?;
            let set = self.make_set(vs, Some(arg0.id()))?;
            return match set {
                CoreVal::Static(s) => {
                    let n = ops::cardinality(self.tree, &s);
                    let n = self.op(n, FaultCause::ModuleError, id)?;
                    let Ok(n) = i32::try_from(n) else {
                        return unsupported("a cardinality past 32 bits");
                    };
                    Ok(CoreVal::Static(self.tree.int(n)))
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_) | Sort::Dynamic) => self.cardinality(v, id),
                CoreVal::Dynamic(..) => unsupported("Cardinality of a value whose sort is no set"),
            };
        }
        match self.value(arg0, &env, st)? {
            CoreVal::Static(s) => {
                let n = ops::cardinality(self.tree, &s);
                let n = self.op(n, FaultCause::ModuleError, id)?;
                let Ok(n) = i32::try_from(n) else {
                    return unsupported("a cardinality past 32 bits");
                };
                Ok(CoreVal::Static(self.tree.int(n)))
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_) | Sort::Dynamic) => self.cardinality(v, id),
            CoreVal::Dynamic(..) => unsupported("Cardinality of a value whose sort is no set"),
        }
    }

    /// `BagCardinality(B)` matching TLC's `Bags.BagCardinality`
    fn bag_cardinality(
        &mut self,
        bag: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (bag, env) = unwrap_lazy(bag, env);
        if let ExprKind::Let(g, body) = &bag.kind {
            let env = super::env::let_frame(g, &env);
            return self.bag_cardinality(body, &env, st, id);
        }
        if let ExprKind::If(c, a, b) = &bag.kind {
            let c = self.truth(c, &env, st, "an IF condition")?;
            return self.cond(
                c,
                |s| s.bag_cardinality(a, &env, st, id),
                |s| s.bag_cardinality(b, &env, st, id),
            );
        }
        if self.is_compound_infinite_set(bag, &env, 0) {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to enumerate an infinite set in BagCardinality".into(),
                id,
            );
        }
        if let ExprKind::Tuple(elems) = &bag.kind {
            enum Elem {
                Val(CoreVal),
                LazyInfinite,
            }
            let mut evaluated = Vec::with_capacity(elems.len());
            for elem in elems {
                if self.is_compound_infinite_set(elem, &env, 0) {
                    evaluated.push(Elem::LazyInfinite);
                } else {
                    evaluated.push(Elem::Val(self.value(elem, &env, st)?));
                }
            }
            // TLC formats the whole bag in its error message before throwing; if any element
            // is an unprintable infinite set, printing fails with EvalError (exit 75) instead
            // of ModuleError (exit 255)
            enum PrintKind {
                Unprintable,
                Printable,
                Unknown,
            }
            let print_kind = if evaluated.iter().any(|e| matches!(e, Elem::LazyInfinite)) {
                PrintKind::Unprintable
            } else if evaluated.iter().any(|e| {
                matches!(
                    e,
                    Elem::Val(CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom))
                )
            }) {
                PrintKind::Unknown
            } else {
                PrintKind::Printable
            };
            let invalid_cause = || match print_kind {
                PrintKind::Unprintable => Ok(FaultCause::EvalError),
                PrintKind::Printable => Ok(FaultCause::ModuleError),
                PrintKind::Unknown => {
                    unsupported("Bags!BagCardinality, a Java method without a proven operand plan")
                }
            };
            let mut total = CoreVal::Static(self.tree.int(0));
            for elem in evaluated {
                let Elem::Val(v) = elem else {
                    return self.fail(
                        FaultCause::EvalError,
                        "Attempted to enumerate an infinite set in BagCardinality".into(),
                        id,
                    );
                };
                match &v {
                    CoreVal::Static(_) => {
                        let Some(n) = static_int(&v) else {
                            let cause = invalid_cause()?;
                            return self.fail(
                                cause,
                                "BagCardinality expected positive integer counts".into(),
                                id,
                            );
                        };
                        if n <= 0 {
                            let cause = invalid_cause()?;
                            return self.fail(
                                cause,
                                "BagCardinality expected positive integer counts".into(),
                                id,
                            );
                        }
                        if let Some(cur) = static_int(&total) {
                            let Some(next) = cur.checked_add(n) else {
                                return match self.input.config.integers {
                                    warpspec_sema::IntegerPolicy::Tlc32 => self.fail(
                                        FaultCause::ModuleError,
                                        "BagCardinality overflowed 32-bit integer range".into(),
                                        id,
                                    ),
                                    warpspec_sema::IntegerPolicy::Math => unsupported(
                                        "BagCardinality exceeds 32-bit range in mathematical integer mode",
                                    ),
                                };
                            };
                            total = CoreVal::Static(self.tree.int(next));
                        } else {
                            let room = CoreVal::Static(self.tree.int(i32::MAX - n));
                            let fits = self.compare(CoreBinOp::Le, total.clone(), room, id)?;
                            match self.input.config.integers {
                                warpspec_sema::IntegerPolicy::Tlc32 => self.check(
                                    fits,
                                    FaultCause::ModuleError,
                                    "BagCardinality overflowed 32-bit integer range".into(),
                                    id,
                                )?,
                                warpspec_sema::IntegerPolicy::Math => self.trap_unless(
                                    fits,
                                    TrapReason::Capacity,
                                    "BagCardinality exceeds the canonical width",
                                    id,
                                )?,
                            }
                            total = self.arith(CoreBinOp::Add, total, v, id)?;
                        }
                    }
                    CoreVal::Dynamic(_, Sort::Int) => {
                        let zero = CoreVal::Static(self.tree.int(0));
                        let pos = self.compare(CoreBinOp::Gt, v.clone(), zero, id)?;
                        let cause = invalid_cause()?;
                        self.check(
                            pos,
                            cause,
                            "BagCardinality expected positive integer counts".into(),
                            id,
                        )?;
                        if static_int(&total) == Some(0) {
                            total = v;
                        } else {
                            let max = CoreVal::Static(self.tree.int(i32::MAX));
                            let room = self.arith(CoreBinOp::Sub, max, total.clone(), id)?;
                            let fits = self.compare(CoreBinOp::Le, v.clone(), room, id)?;
                            match self.input.config.integers {
                                warpspec_sema::IntegerPolicy::Tlc32 => self.check(
                                    fits,
                                    FaultCause::ModuleError,
                                    "BagCardinality overflowed 32-bit integer range".into(),
                                    id,
                                )?,
                                warpspec_sema::IntegerPolicy::Math => self.trap_unless(
                                    fits,
                                    TrapReason::Capacity,
                                    "BagCardinality exceeds the canonical width",
                                    id,
                                )?,
                            }
                            total = self.arith(CoreBinOp::Add, total, v, id)?;
                        }
                    }
                    CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                        return unsupported(
                            "Bags!BagCardinality, a Java method without a proven operand plan",
                        );
                    }
                    CoreVal::Dynamic(
                        _,
                        Sort::Bool
                        | Sort::Str
                        | Sort::Model
                        | Sort::Set(_)
                        | Sort::Seq(_)
                        | Sort::Tuple(_)
                        | Sort::Record(_)
                        | Sort::Variants(_)
                        | Sort::Function { .. },
                    ) => {
                        let cause = invalid_cause()?;
                        return self.fail(
                            cause,
                            "BagCardinality expected positive integer counts".into(),
                            id,
                        );
                    }
                }
            }
            return Ok(total);
        }
        let v = self.value(bag, &env, st)?;
        let CoreVal::Static(c) = v else {
            return unsupported("Bags!BagCardinality, a Java method without a proven operand plan");
        };
        let counts: Vec<&CanonValue> = match c.node() {
            Node::Seq(xs) => xs.iter().collect(),
            Node::Rec(fs) => fs.iter().map(|(_, v)| v).collect(),
            Node::Fun(kvs) => kvs.iter().map(|(_, v)| v).collect(),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                return self.fail(
                    FaultCause::ModuleError,
                    "BagCardinality expected a bag".into(),
                    id,
                );
            }
        };
        let mut total = 0i32;
        for count in counts {
            let Node::Int(n) = count.node() else {
                return self.fail(
                    FaultCause::ModuleError,
                    "BagCardinality expected positive integer counts".into(),
                    id,
                );
            };
            if n <= 0 {
                return self.fail(
                    FaultCause::ModuleError,
                    "BagCardinality expected positive integer counts".into(),
                    id,
                );
            }
            let Some(next) = total.checked_add(n) else {
                return match self.input.config.integers {
                    warpspec_sema::IntegerPolicy::Tlc32 => self.fail(
                        FaultCause::ModuleError,
                        "BagCardinality overflowed 32-bit integer range".into(),
                        id,
                    ),
                    warpspec_sema::IntegerPolicy::Math => unsupported(
                        "BagCardinality exceeds 32-bit range in mathematical integer mode",
                    ),
                };
            };
            total = next;
        }
        Ok(CoreVal::Static(self.tree.int(total)))
    }

    /// `CopiesIn(e, B)` matching TLC's `Bags.CopiesIn`
    fn copies_in(
        &mut self,
        key: &'a Expr,
        bag: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let kv = self.value(key, env, st)?;
        let (bag_expr, bag_env) = unwrap_lazy(bag, env);
        if let ExprKind::Tuple(elems) = &bag_expr.kind
            && elems
                .iter()
                .any(|x| self.is_compound_infinite_set(x, &bag_env, 0))
            && let Some(k) = static_int(&kv)
            && let Ok(idx) = usize::try_from(k.saturating_sub(1))
            && k >= 1
            && idx < elems.len()
        {
            let mut target_non_int = false;
            for (i, elem) in elems.iter().enumerate() {
                if self.is_compound_infinite_set(elem, &bag_env, 0) {
                    if i == idx {
                        target_non_int = true;
                    }
                } else {
                    let v = self.value(elem, &bag_env, st)?;
                    if i == idx
                        && static_int(&v).is_none()
                        && !matches!(sorts::of(&v), Sort::Int | Sort::Dynamic | Sort::Bottom)
                    {
                        target_non_int = true;
                    }
                }
            }
            if target_non_int {
                return self.fail(
                    FaultCause::EvalError,
                    "CopiesIn expected an integer count".into(),
                    id,
                );
            }
            return unsupported("Bags!CopiesIn, a Java method without a proven operand plan");
        }
        let bv = self.value(bag, env, st)?;
        if let (CoreVal::Static(kc), CoreVal::Static(bc)) = (&kv, &bv) {
            let entries: Vec<(CanonValue, CanonValue)> = match bc.node() {
                Node::Seq(xs) => xs
                    .iter()
                    .enumerate()
                    .map(|(i, v)| (self.tree.int((i + 1) as i32), v.clone()))
                    .collect(),
                Node::Rec(fs) => fs
                    .iter()
                    .map(|(k, v)| {
                        let s = self
                            .tree
                            .str(k.clone())
                            .map_err(|d| Halt::from(super::decline(d, id)))?;
                        Ok((s, v.clone()))
                    })
                    .collect::<R<Vec<_>>>()?,
                Node::Fun(kvs) => kvs.to_vec(),
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                    return self.fail(
                        FaultCause::ModuleError,
                        "CopiesIn expected a bag".into(),
                        id,
                    );
                }
            };
            for (k, count) in entries {
                if self.op(self.tree.eq(kc, &k), FaultCause::EvalError, id)? {
                    return if let Node::Int(n) = count.node() {
                        Ok(CoreVal::Static(self.tree.int(n)))
                    } else {
                        self.fail(
                            FaultCause::ModuleError,
                            "CopiesIn expected an integer count".into(),
                            id,
                        )
                    };
                }
            }
            return Ok(CoreVal::Static(self.tree.int(0)));
        }
        unsupported("Bags!CopiesIn, a Java method without a proven operand plan")
    }

    /// Bind the Java operands exactly once, including arguments the body never reads
    fn fold(
        &mut self,
        method: FoldMethod,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        site: ExprId,
    ) -> R<CoreVal> {
        let id = Some(site);
        let [op, rest @ ..] = args else {
            return unsupported("a fold without an operator");
        };
        let values = rest
            .iter()
            .map(|a| self.value(a, env, st))
            .collect::<R<Vec<_>>>()?;
        let Some((seed, input, keys)) = method.operands(&values) else {
            return unsupported("invalid fold arity");
        };
        let c = self.callable(op, env)?;
        let (body, outer, literal) = self.method_operand(c);
        if literal {
            return self.fail(
                FaultCause::EvalError,
                "Expected an operator as the first fold argument".into(),
                id,
            );
        }
        let shape = sorts::of(input);
        let varies = shape == Sort::Dynamic && matches!(input, CoreVal::Dynamic(..));
        if varies && method != FoldMethod::Set {
            // the methods refuse a value of another kind than they walk before any step
            let sequence = matches!(
                method,
                FoldMethod::Left
                    | FoldMethod::Right
                    | FoldMethod::LeftDomain
                    | FoldMethod::RightDomain
            );
            let op = match sequence {
                true => ArenaOp::Len,
                false => ArenaOp::Domain,
            };
            self.on_arena(op, [input.clone()], FaultCause::ModuleError, id)?;
        } else if matches!(
            method,
            FoldMethod::Left | FoldMethod::Right | FoldMethod::LeftDomain | FoldMethod::RightDomain
        ) && !is_sequence(&shape)
        {
            return self.fail(
                FaultCause::ModuleError,
                "Expected a sequence as the fold argument".into(),
                id,
            );
        }
        if method != FoldMethod::Set && !varies && !shape.is_function() {
            let name = if method == FoldMethod::Bag {
                "FoldBag"
            } else if method == FoldMethod::OnSet {
                "FoldFunctionOnSet"
            } else {
                "FoldFunction"
            };
            return self.fail(
                FaultCause::ModuleError,
                format!("Invalid third argument of {name}"),
                id,
            );
        }
        let domain = match (method, keys) {
            (FoldMethod::Set, _) => self.enumerable(input.clone(), id)?,
            (_, Some(keys)) => {
                let sort = sorts::of(keys);
                if sort == Sort::Dynamic && matches!(keys, CoreVal::Dynamic(..)) {
                    self.cardinality(keys.clone(), id)?;
                } else if !matches!(sort, Sort::Set(_)) {
                    return self.fail(
                        FaultCause::ModuleError,
                        "Expected a set as the fourth argument of FoldFunctionOnSet".into(),
                        id,
                    );
                }
                keys.clone()
            }
            (_, None) => self.domain(input.clone(), id)?,
        };
        if self.most(&domain) == Some(0) {
            return Ok(seed.clone());
        }
        if let (FoldMethod::Bag, [_, bag]) = (method, rest)
            && !over_interval(self.input, &self.facts.forms, bag, env)
            && !self.free_of_order(body, seed, input, &domain)
        {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "FoldBag over keys TLC walks in the order it built the bag".into(),
            }));
        }
        let step = FoldBody {
            method,
            body,
            outer,
            id: site,
        };
        // Init has no run-time locals. Static keys also let numbered effects and
        // heterogeneous record fields use their ordinary straight-line paths
        if let CoreVal::Static(d) = &domain
            && (matches!(self.phase, EffectPhase::Init | EffectPhase::InitCheck)
                || matches!(&shape, Sort::Record(_) if sorts::has_dynamic(&sorts::apply(&shape)))
                || matches!(&shape, Sort::Tuple(parts) if parts.windows(2).any(|p| p[0] != p[1]))
                || self.facts.effects.at(body.id()).any())
        {
            let mut keys = self.set_members(d, id)?.to_vec();
            if method.reverse() {
                keys.reverse();
            }
            let mut acc = seed.clone();
            for k in keys {
                let k = CoreVal::Static(k);
                if method == FoldMethod::Bag {
                    let count = self.fold_count(input, &k, id)?;
                    let Some(n) = static_int(&count) else {
                        return unsupported("a bag without a static multiplicity");
                    };
                    if n < 1 {
                        return self.fail(
                            FaultCause::ModuleError,
                            "Invalid FoldBag multiplicity".into(),
                            id,
                        );
                    }
                    for _ in 0..n {
                        acc = self.fold_call(&step, st, acc, k.clone())?;
                    }
                } else {
                    let item = self.fold_item(&step, input, k)?;
                    acc = self.fold_call(&step, st, acc, item)?;
                }
            }
            return Ok(acc);
        }
        let (bound, key) = self.bound(Domain::Set(domain));
        let plan = FoldSource::Members(IterPlan {
            bounds: vec![bound],
        });
        self.fold_loop(seed.clone(), plan, id, |s, acc| {
            let mut k = key.clone();
            if method.reverse() {
                let len = s.length(input, id)?;
                let offset = s.arith(CoreBinOp::Sub, len, k, id)?;
                k = s.arith(CoreBinOp::Add, offset, CoreVal::Static(s.tree.int(1)), id)?;
            }
            if method == FoldMethod::Bag {
                let count = s.fold_count(input, &k, id)?;
                let invalid = s.site(
                    FaultCause::ModuleError,
                    "Invalid FoldBag multiplicity".into(),
                    id,
                );
                s.fold_loop(acc, FoldSource::Copies { count, invalid }, id, |s, acc| {
                    s.fold_call(&step, st, acc, k.clone())
                })
            } else {
                let item = s.fold_item(&step, input, k)?;
                s.fold_call(&step, st, acc, item)
            }
        })
    }

    /// Whether folding `body` from `seed` over the bag's keys gives one result, and no failure,
    /// in whatever order they are walked
    fn free_of_order(
        &mut self,
        body: &Expr,
        seed: &CoreVal,
        bag: &CoreVal,
        domain: &CoreVal,
    ) -> bool {
        if self.most(domain).is_some_and(|n| n <= 1) {
            return true;
        }
        let first = LocalSlot { depth: 0, idx: 0 };
        let second = LocalSlot { depth: 0, idx: 1 };
        let pair = |args: &[Expr]| match args {
            [a, b] => match (&a.kind, &b.kind) {
                (ExprKind::Local(a), ExprKind::Local(b)) => {
                    (*a, *b) == (first, second) || (*a, *b) == (second, first)
                }
                _ => false,
            },
            _ => false,
        };
        let (bag, keys) = (self.shape(bag), self.shape(domain));
        let keys = self.shapes.elem(keys);
        let Some(keys) = self.shapes.list(keys, MAX_SET_BITS) else {
            return false;
        };
        let base = self.range_of(seed);
        // the least and greatest sum and the greatest magnitude a prefix of any order reaches
        let (mut lo, mut hi) = (base.lo.map(i128::from), base.hi.map(i128::from));
        let mut magnitude = (lo.zip(hi)).map(|(lo, hi)| lo.abs().max(hi.abs()));
        for key in keys {
            let at = self.shapes.value(key.clone());
            let count = self.shapes.apply(bag, at);
            let Some(Span {
                lo: Some(1..),
                hi: Some(count),
            }) = self.shapes.span(count)
            else {
                return false;
            };
            match (&body.kind, key.node()) {
                (ExprKind::And(args) | ExprKind::Or(args), Node::Bool(_))
                    if pair(args) && sorts::of(seed) == Sort::Bool => {}
                (ExprKind::Builtin(BuiltinId::Plus, args), Node::Int(k)) if pair(args) => {
                    let term = i128::from(k) * i128::from(count);
                    lo = lo.map(|lo| lo + term.min(0));
                    hi = hi.map(|hi| hi + term.max(0));
                }
                (ExprKind::Builtin(BuiltinId::Times, args), Node::Int(k)) if pair(args) => {
                    let times = u32::try_from(count).unwrap_or(u32::MAX);
                    let factor = i128::from(k).abs().max(1).saturating_pow(times);
                    magnitude = magnitude.map(|m| m.saturating_mul(factor));
                }
                _ => return false,
            }
        }
        let range = self.input.config.integers.range();
        let fits = |n: Option<i128>| {
            n.and_then(|n| i64::try_from(n).ok())
                .is_some_and(|n| range.contains(&n))
        };
        if let ExprKind::Builtin(op, _) = &body.kind {
            return match *op == BuiltinId::Times {
                true => fits(magnitude),
                false => fits(lo) && fits(hi),
            };
        }
        true
    }

    fn fold_count(&mut self, bag: &CoreVal, key: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let count = self.apply(bag.clone(), key.clone(), id)?;
        self.integer(count, FaultCause::ModuleError, id)
    }

    fn fold_item(&mut self, step: &FoldBody<'a>, input: &CoreVal, key: CoreVal) -> R<CoreVal> {
        match step.method {
            FoldMethod::Set
            | FoldMethod::LeftDomain
            | FoldMethod::RightDomain
            | FoldMethod::Bag => Ok(key),
            FoldMethod::Function | FoldMethod::OnSet | FoldMethod::Left | FoldMethod::Right => {
                self.apply(input.clone(), key, Some(step.id))
            }
        }
    }

    fn fold_call(
        &mut self,
        step: &FoldBody<'a>,
        st: &St,
        acc: CoreVal,
        item: CoreVal,
    ) -> R<CoreVal> {
        let inner = push(
            &step.outer,
            step.method.arguments(Bound::Val(acc), Bound::Val(item)),
        );
        self.unfold(|s| s.value(step.body, &inner, st))
    }

    /// A fold whose body `f` runs per member of `source`. The body is specialized on wider
    /// accumulators until it gives back no more than it took
    pub(super) fn fold_loop(
        &mut self,
        seed: CoreVal,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let mut held = self.shape(&seed);
        let mut sort = sorts::of(&seed);
        for round in 0..FOLD_ROUNDS {
            let next = self.trial(|s| {
                let acc = CoreVal::Dynamic(s.temp(sort.clone(), held), sort.clone());
                let v = s.looped(|s| f(s, acc))?;
                Ok((s.shape(&v), sorts::of(&v)))
            });
            let (shape, given): (ShapeId, Sort) = match next {
                Ok(next) => next,
                // a body that always fails gives the accumulator nothing
                Err(Halt::Fails(_)) => (Shapes::BOTTOM, Sort::Bottom),
                Err(h) => return Err(h),
            };
            let wider = sorts::join(&sort, &given);
            if sorts::has_dynamic(&wider) && !self.has_arena() {
                return unsupported("a fold whose accumulator has values of different shapes");
            }
            let joined = self.shapes.join(held, shape);
            if joined == held && wider == sort {
                return self.settled_fold(seed, (sort, held), source, f);
            }
            sort = wider;
            // an accumulator that keeps growing is bounded only by its register
            held = match round + 2 < FOLD_ROUNDS {
                true => joined,
                false => self.shapes.widen(held, joined, &[]),
            };
        }
        super::too_large("a fold's accumulator", None, id)
    }

    fn settled_fold(
        &mut self,
        seed: CoreVal,
        (sort, shape): (Sort, ShapeId),
        source: FoldSource,
        f: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let seed = self.convert(seed, &sort, None);
        let acc = self.temp(sort.clone(), shape);
        let value = CoreVal::Dynamic(acc, sort.clone());
        let body = self.looped(|s| {
            s.block(|s| {
                let v = f(s, value.clone())?;
                Ok(s.convert(v, &sort, None))
            })
        })?;
        if let End::Yield(v) = &body.end
            && sorts::join(&sorts::of(v), &sort) != sort
        {
            return unsupported("a fold body wider than its accumulator");
        }
        self.b.push(Stmt::Fold {
            acc,
            plan: FoldPlan::Value { sort, seed, source },
            body,
        });
        Ok(value)
    }

    /// Declines printing a value holding a set: TLC prints a set in the form its Java value
    /// has (`1..2`, a union not yet normalized), which canonical values do not keep
    fn printable(&self, v: &CoreVal) -> R<()> {
        if holds_set(&sorts::of(v)) {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: "a print of a value holding a set, which TLC prints in its Java form".into(),
            }));
        }
        Ok(())
    }

    /// Writes an ordered effect where the walk stands
    fn effect(&mut self, effect: Effect) -> R<()> {
        if self.effects == EffectGrant::Denied {
            let why = match self.input.request.target().is_gpu() {
                true => "a GPU target performs no print, register or random effect",
                false => "the compilation is granted no effects",
            };
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: why.into(),
            }));
        }
        self.effect_gate()?;
        let site = self.b.effect_site(self.phase, self.loops > 0);
        self.b.effect(effect, site);
        Ok(())
    }

    /// Declines an effect where the runtime cannot run it as TLC does: in an invariant or the
    /// VIEW, which TLC evaluates again whenever it checks a state, inside a run-time loop,
    /// whose effects the runtime does not number, or in an entry of a function TLC may leave
    /// unbuilt
    fn effect_gate(&self) -> R<()> {
        let why = match self.phase {
            _ if self.raising == Raising::Entry => {
                "an effect in a function entry, which TLC may never build"
            }
            _ if self.raising == Raising::Unordered => {
                "an effect in a walk of a set whose order the syntax does not tell"
            }
            EffectPhase::State => "an effect in an invariant or the VIEW",
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor
                if self.loops > 0 =>
            {
                "an effect inside a loop over a set known only at run time"
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => return Ok(()),
        };
        Err(Halt::from(DeclineReason::UnsupportedEffect {
            op: None,
            why: why.into(),
        }))
    }

    /// `Assert(ok, msg)`, both evaluated before it tests `ok`
    fn assert(&mut self, ok: CoreVal, msg: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let ok = self.boolean(ok, "the condition of Assert", id)?;
        if static_bool(&ok) == Some(true) {
            return Ok(self.bool(true));
        }
        let text = match msg {
            CoreVal::Static(c) => static_str(c).unwrap_or_else(|| to_tlc_string(&Reader, c)),
            // the message TLC prints is the value, which no check label can hold
            CoreVal::Dynamic(..) => {
                return unsupported("an Assert whose message is known only at run time");
            }
        };
        self.check(ok, FaultCause::AssertFalse, text, id)?;
        Ok(self.bool(true))
    }

    /// The register a TLCGet or TLCSet key names
    fn register(&mut self, key: &CoreVal) -> R<StartupRegister> {
        let CoreVal::Static(k) = key else {
            return unsupported("a register key known only at run time");
        };
        match (static_int(key), static_str(k)) {
            // TLC raises on a negative register, which no statement here models
            (Some(i), _) if i < 0 => unsupported("a negative TLC register"),
            (Some(i), _) => Ok(StartupRegister::Index(i64::from(i))),
            // a named register has no compiled slot; under a dynamic guard (such as a short-
            // circuited invariant or a _POSSIBLE tracker after a raising constraint) it traps
            // if reached, and otherwise declines the check
            (None, Some(name)) => Err(Halt::Decline(super::Doubt::new(
                crate::pipeline::types::TrapReason::Unsupported,
                DeclineReason::UnsupportedEffect {
                    op: None,
                    why: format!("the named TLC register {name:?}"),
                },
            ))),
            (None, None) => unsupported("a register key that is neither an integer nor a string"),
        }
    }

    fn tlc_get(&mut self, key: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(k) = &key
            && let Some(name) = static_str(k)
            && name.starts_with("-D")
        {
            return match self.input.config.jvm.get_tlc(&name) {
                Ok(val) => {
                    let atom = self.tree.names().name(&val);
                    let str_val = self.op(self.tree.str(atom), FaultCause::EvalError, id)?;
                    Ok(CoreVal::Static(str_val))
                }
                Err(warpspec_sema::JvmPropertyError::EmptyKey) => {
                    self.fail(FaultCause::EvalError, "key can't be empty".into(), id)
                }
                Err(warpspec_sema::JvmPropertyError::Unsupported(why)) => {
                    Err(Halt::Decline(super::Doubt::new(
                        crate::pipeline::types::TrapReason::Unsupported,
                        DeclineReason::UnsupportedEffect { op: None, why },
                    )))
                }
            };
        }
        let reg = self.register(&key)?;
        if let Some(regs) = &self.regs {
            self.init_reads = true;
            // Init runs in TLC's order, so the registers it reads are those startup and the
            // Init walk so far left
            return match regs.get(&reg) {
                Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
                Some(Err(err)) => Err(super::admission(format!("register {reg:?}"), err)),
                None => self.fail(
                    FaultCause::EvalError,
                    format!("TLCGet({reg:?}) is not set"),
                    id,
                ),
            };
        }
        // a register Init leaves unset or holding no integer is declined rather than read: TLC
        // would raise on the first or give a value whose sort the walk cannot know. When no
        // reachable expression writes any register and startup left it unset, TLC always raises
        // EvalError if the read is reached
        if !self.int_registers.contains(&reg) {
            if !self.facts.effects.reached().writes_registers
                && !self
                    .input
                    .startup
                    .registers
                    .iter()
                    .any(|(key, _)| key == &reg)
            {
                return self.fail(
                    FaultCause::EvalError,
                    format!("TLCGet({reg:?}) is not set"),
                    id,
                );
            }
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("TLCGet of register {reg:?}, which Init leaves without an integer"),
            }));
        }
        if self.effects == EffectGrant::Denied {
            let why = match self.input.request.target().is_gpu() {
                true => "a GPU target performs no print, register or random effect",
                false => "the compilation is granted no effects",
            };
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: why.into(),
            }));
        }
        self.read_gate(&reg)?;
        let site = self.b.effect_site(self.phase, self.loops > 0);
        Ok(self.b.read_register(reg, site))
    }

    /// Declines a register read where the runtime cannot read as TLC does: inside a loop of
    /// Init or Next over a set known only at run time, whose reads the runtime does not
    /// number. A check of a state reads the registers afresh each time, as TLC does, so its
    /// read needs no number; the lowering declines one in the VIEW
    fn read_gate(&self, reg: &StartupRegister) -> R<()> {
        match self.phase {
            EffectPhase::State => {
                // startup can leave a value which the integer runtime cannot represent, even
                // when Init overwrites it before Next. A missing register is guarded in LIR
                if self.input.startup.registers.iter().any(|(key, value)| {
                    key == reg && !matches!(value, Ok(v) if matches!(v.node(), warpspec_value::canon::Node::Int(_)))
                }) {
                    return Err(Halt::from(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: format!("an invariant reads register {reg:?}, which holds a non-integer at startup"),
                    }));
                }
                Ok(())
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => {
                self.effect_gate()
            }
        }
    }

    fn tlc_set(
        &mut self,
        key: CoreVal,
        value: CoreVal,
        st: &St,
        _id: Option<ExprId>,
    ) -> R<CoreVal> {
        if matches!(
            st.mode,
            Mode::State | Mode::View | Mode::Atom | Mode::Edge | Mode::Post
        ) {
            return unsupported("TLCSet in an invariant, a PROPERTY or the VIEW");
        }
        let reg = self.register(&key)?;
        match (&mut self.regs, &value) {
            (Some(regs), CoreVal::Static(v)) => {
                regs.insert(reg.clone(), Ok(v.clone()));
            }
            (Some(_), CoreVal::Dynamic(..)) => {
                return unsupported("TLCSet in Init of a value known only at run time");
            }
            // a register read as the search runs is read as an integer, which only holds
            // while every write the search makes is one
            (None, _) if sorts::of(&value) != Sort::Int => {
                return Err(Halt::from(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "TLCSet in Next of a value that is no integer".into(),
                }));
            }
            (None, _) => {}
        }
        self.effect(Effect::WriteRegister { key: reg, value })?;
        Ok(self.bool(true))
    }

    /// An operator computed only on values known at compile time
    fn folded(
        &mut self,
        vals: &[CoreVal],
        what: &str,
        id: Option<ExprId>,
        f: impl FnOnce(&Self, &[CanonValue]) -> Result<CanonValue, OpError>,
    ) -> R<CoreVal> {
        let Some(cs) = all_static(vals) else {
            return unsupported(format!("{what} of values known only at run time"));
        };
        let r = f(self, &cs);
        self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static)
    }

    fn set_op(&mut self, op: SetOp, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let listed = members(x).zip(members(y)).map(|(x, y)| match op {
                SetOp::Union => (x.len() + y.len()) as u64,
                SetOp::Intersect | SetOp::Difference => x.len() as u64,
            });
            self.lists(listed.map(|n| n.max(self.entries)), id)?;
            let r = match op {
                SetOp::Union => ops::union::<_, OpError>(self.tree, x, y),
                SetOp::Intersect => ops::intersect::<_, OpError>(self.tree, x, y),
                SetOp::Difference => ops::diff::<_, OpError>(self.tree, x, y),
            };
            return self.op(r, FaultCause::EvalError, id).map(CoreVal::Static);
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        let sort = sorts::join(&sa, &sb);
        let sets = [&sa, &sb].map(|s| matches!(s, Sort::Set(_) | Sort::Dynamic));
        if sets == [true, true]
            && self.has_arena()
            && !super::value::comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            let (n, m) = (self.listed_most(&a, id)?, self.listed_most(&b, id)?);
            let listed = n.zip(m).map(|(n, m)| n + m);
            self.lists(listed.map(|n| n.max(self.entries)), id)?;
            return self.on_arena(ArenaOp::Combine(op), [a, b], FaultCause::EvalError, id);
        }
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !super::value::comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            return super::value::mixed(
                id,
                format!(
                    "a set operation on {sa:?} and {sb:?} whose members TLC may compare by receiver"
                ),
            );
        }
        let (n, m) = (self.most(&a), self.most(&b));
        let listed = match op {
            SetOp::Union => n.zip(m).map(|(n, m)| u64::from(n) + u64::from(m)),
            SetOp::Intersect | SetOp::Difference => n.map(u64::from),
        };
        self.lists(listed.map(|n| n.max(self.entries)), id)?;
        self.produce(SetSource::Combine(op, a, b), sort, id)
    }

    /// `Head(s)` (`head`) or `Tail(s)`, TLC's error on the empty sequence
    fn head_tail(&mut self, head: bool, s: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = &s {
            let r = if head {
                ops::head::<_, OpError>(self.tree, c)
            } else {
                ops::tail::<_, OpError>(self.tree, c)
            };
            return self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static);
        }
        let ss = sorts::of(&s);
        if ss == Sort::Dynamic {
            let op = if head { ArenaOp::Head } else { ArenaOp::Tail };
            return self.on_arena(op, [s], FaultCause::ModuleError, id);
        }
        // the parts of a tuple have forms of their own
        if let Sort::Tuple(xs) = &ss
            && sorts::has_dynamic(&sorts::apply(&ss))
            && !xs.is_empty()
        {
            let first = self.int(1)?;
            if head {
                return self.apply(s, first, id);
            }
            let parts = (2..=xs.len())
                .map(|i| {
                    let at = self.int(i)?;
                    self.apply(s.clone(), at, id)
                })
                .collect::<R<Vec<_>>>()?;
            return self.make_seq(parts, id);
        }
        if !is_sequence(&ss) {
            return unsupported("Head or Tail of a value whose sort is no sequence");
        }
        let len = self.bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int);
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self.bind(CoreExpr::Binary(CoreBinOp::Gt, len, zero), Sort::Bool);
        let what = if head { "Head" } else { "Tail" };
        self.check(
            ok,
            FaultCause::ModuleError,
            format!("Attempted to apply {what} to the empty sequence"),
            id,
        )?;
        // a tuple's tail is shorter than it, so it is a sequence of its parts
        let (op, sort) = if head {
            (CoreUnOp::Head, sorts::apply(&ss))
        } else {
            (CoreUnOp::Tail, Sort::Seq(Box::new(sorts::apply(&ss))))
        };
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported("Head or Tail of a sequence of values of varying shape");
        }
        Ok(self.bind(CoreExpr::Unary(op, s), sort))
    }

    /// `SubSeq(s, m, n)`, its positions walked up to the longest its stored form allows
    fn sub_seq(&mut self, s: CoreVal, m: CoreVal, n: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let vals = [s, m, n];
        if all_static(&vals).is_some() {
            return self.folded(&vals, "SubSeq", id, |s, v| {
                let m = ops::as_int(s.tree, &v[1]).map_err(OpError::Tlc)?;
                let n = ops::as_int(s.tree, &v[2]).map_err(OpError::Tlc)?;
                ops::subseq::<_, OpError>(s.tree, &v[0], i64::from(m), i64::from(n))
            });
        }
        let [s, m, n] = vals;
        if sorts::of(&s) == Sort::Dynamic {
            let m = self.integer(m, FaultCause::ModuleError, id)?;
            let n = self.integer(n, FaultCause::ModuleError, id)?;
            return self.on_arena(ArenaOp::SubSeq, [s, m, n], FaultCause::ModuleError, id);
        }
        if !is_sequence(&sorts::of(&s)) {
            return unsupported("SubSeq of a value whose sort is no sequence");
        }
        let shape = self.shape(&s);
        let cap = self.shapes.run(shape).1;
        let one = CoreVal::Static(self.tree.int(1));
        let len = self.length(&s, id)?;
        // TLC tests that both bounds are integers, in this order, before it returns the empty
        // sequence, and that before it tests either against the domain
        let m = self.integer(m, FaultCause::ModuleError, id)?;
        let n = self.integer(n, FaultCause::ModuleError, id)?;
        let empty = self.compare(CoreBinOp::Gt, m.clone(), n.clone(), id)?;
        let inside = self.short(false, empty.clone(), |b| {
            let from = b.compare(CoreBinOp::Ge, m.clone(), one.clone(), id)?;
            b.short(true, from, |b| b.compare(CoreBinOp::Le, n.clone(), len, id))
        })?;
        self.check(
            inside,
            FaultCause::ModuleError,
            "A bound of SubSeq is outside the domain of its sequence".into(),
            id,
        )?;
        // the bounds of an empty result may lie too far apart to subtract
        let taken = self.cond(
            empty,
            |b| Ok(CoreVal::Static(b.tree.int(0))),
            |b| {
                let span = b.arith(CoreBinOp::Sub, n, m.clone(), id)?;
                b.arith(CoreBinOp::Add, span, one.clone(), id)
            },
        )?;
        self.sequence_walk(taken, cap, id, |b, i, acc| {
            let past = b.arith(CoreBinOp::Add, m.clone(), i, id)?;
            let at = b.arith(CoreBinOp::Sub, past, one.clone(), id)?;
            let x = b.apply(s.clone(), at, id)?;
            b.extend(true, acc, x, id)
        })
    }

    /// `lo..hi` as the set of its members. Bounds known only at run time choose them among the
    /// integers the stored forms allow them, in the ascending order TLC lists an interval in, and
    /// one holding another integer stops the run
    pub(super) fn interval(
        &mut self,
        lo: &CoreVal,
        hi: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let lo = self.integer(lo.clone(), FaultCause::EvalError, id)?;
        let hi = self.integer(hi.clone(), FaultCause::EvalError, id)?;
        if let (Some(lo), Some(hi)) = (static_int(&lo), static_int(&hi)) {
            return self.span(lo.into(), hi.into(), id);
        }
        let (a, b) = (self.range_of(&lo), self.range_of(&hi));
        let (least, most) = match (a.lo, b.hi) {
            (Some(l), Some(h)) if h < l => {
                return self
                    .op(self.tree.set(Vec::new()), FaultCause::EvalError, id)
                    .map(CoreVal::Static);
            }
            (Some(l), Some(h)) => (l, h.min(l.saturating_add(INTERVAL_ROOM - 1))),
            (Some(l), None) => (l, l.saturating_add(INTERVAL_ROOM - 1)),
            (None, Some(h)) => (h.saturating_sub(INTERVAL_ROOM - 1), h),
            (None, None) => (0, INTERVAL_ROOM - 1),
        };
        let int = |s: &Self, i: i64| i32::try_from(i).map(|i| CoreVal::Static(s.tree.int(i)));
        let (Ok(low), Ok(high)) = (int(self, least), int(self, most)) else {
            return super::too_large("an interval", None, id);
        };
        let inside = |s: &mut Self| {
            let from = s.compare(CoreBinOp::Ge, lo.clone(), low, id)?;
            let to = s.compare(CoreBinOp::Le, hi.clone(), high, id)?;
            let fits = s.connect(true, from, to);
            // an empty interval lists nothing, wherever its bounds lie
            let empty = s.compare(CoreBinOp::Gt, lo.clone(), hi.clone(), id)?;
            Ok::<_, Halt>(s.connect(false, empty, fits))
        };
        let covered = Span::new(least, most);
        if a.lo.is_none_or(|l| covered.lo.is_some_and(|c| l < c))
            || b.hi.is_none_or(|h| covered.hi.is_some_and(|c| h > c))
        {
            let fits = inside(self)?;
            self.trap_unless(
                fits,
                TrapReason::IntervalRoom,
                "an interval wider than its register",
                id,
            )?;
        }
        let domain = self.span(least, most, id)?;
        let (bound, x) = self.bound(Domain::Set(domain));
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let body = self.looped(|s| {
            s.block(|s| {
                let from = s.compare(CoreBinOp::Ge, x.clone(), lo, id)?;
                s.short(true, from, |s| s.compare(CoreBinOp::Le, x, hi, id))
            })
        })?;
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Filter,
                plan,
                body,
            },
            Sort::Set(Box::new(Sort::Int)),
            id,
        )
    }

    /// The set of the integers from `lo` to `hi`
    fn span(&mut self, lo: i64, hi: i64, id: Option<ExprId>) -> R<CoreVal> {
        // an empty interval has no members; a length past usize is past the cap too
        match usize::try_from((hi - lo + 1).max(0)) {
            Ok(n) if n <= super::MAX_UNROLL => {}
            Ok(n) => return super::too_large("an interval", Some(n), id),
            Err(_) => return super::too_large("an interval", None, id),
        }
        let xs = (lo..=hi)
            .map(|i| i32::try_from(i).map(|i| self.tree.int(i)))
            .collect::<Result<Vec<_>, _>>();
        let Ok(xs) = xs else {
            return super::too_large("an interval", None, id);
        };
        self.op(self.tree.set(xs), FaultCause::EvalError, id)
            .map(CoreVal::Static)
    }

    /// `Append(s, x)` (`append`) or `s \o t`
    pub(super) fn extend(
        &mut self,
        append: bool,
        x: CoreVal,
        y: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(p), CoreVal::Static(q)) = (&x, &y) {
            let r = if append {
                ops::append::<_, OpError>(self.tree, p, q)
            } else {
                ops::concat::<_, OpError>(self.tree, p, q)
            };
            return self.op(r, FaultCause::ModuleError, id).map(CoreVal::Static);
        }
        let (sx, sy) = (sorts::of(&x), sorts::of(&y));
        if sx == Sort::Dynamic || (!append && sy == Sort::Dynamic) {
            let op = if append {
                ArenaOp::Append
            } else {
                ArenaOp::Concat
            };
            return self.on_arena(op, [x, y], FaultCause::ModuleError, id);
        }
        if !is_sequence(&sx) || (!append && !is_sequence(&sy)) {
            return unsupported("Append or \\o of a value whose sort is no sequence");
        }
        // the result's length is the operands' together, so it is a sequence of the elements
        // of both
        let elem = if append {
            sorts::join(&sorts::apply(&sx), &sy)
        } else {
            sorts::join(&sorts::apply(&sx), &sorts::apply(&sy))
        };
        if sorts::has_dynamic(&elem) && !self.has_arena() {
            return unsupported("a sequence of values of varying shape");
        }
        let whole = Sort::Seq(Box::new(elem.clone()));
        let x = self.convert(x, &whole, id);
        let y = self.convert(y, if append { &elem } else { &whole }, id);
        let op = if append {
            CoreBinOp::Append
        } else {
            CoreBinOp::Concat
        };
        let r = self.bind(CoreExpr::Binary(op, x, y), Sort::Seq(Box::new(elem)));
        if matches!(op, CoreBinOp::Concat | CoreBinOp::Append) {
            let shape = self.shape(&r);
            let most = self.shapes.run(shape).1.filter(|n| *n <= SEQ_ROOM);
            self.joined = self.joined.max(most.unwrap_or(0));
        }
        Ok(r)
    }

    /// `k :> v`: a single-entry function in a register when both key and value have fixed
    /// comparable sorts, avoiding the arena on GPU-eligible specs
    fn single_fun(&mut self, k: CoreVal, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let dk = sorts::of(&k);
        let vr = sorts::of(&v);
        if !sorts::has_dynamic(&dk)
            && !sorts::has_dynamic(&vr)
            && super::value::comparable(&dk, &dk, self.types)
        {
            return Ok(self.bind(
                CoreExpr::Binary(CoreBinOp::Single, k, v),
                sorts::function(dk, vr),
            ));
        }
        self.on_arena(ArenaOp::Single, [k, v], FaultCause::ModuleError, id)
    }

    /// `f @@ g`: merge two functions in registers when both have compatible non-dynamic
    /// function shapes (`f` takes precedence on overlapping keys)
    fn merge_fun(&mut self, f: CoreVal, g: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        fn native_dom(s: &Sort) -> Option<Sort> {
            match s {
                Sort::Function { dom, .. } => Some((**dom).clone()),
                Sort::Record(_) => Some(Sort::Str),
                Sort::Tuple(_) => Some(Sort::Int),
                Sort::Seq(e) if **e == Sort::Bottom => Some(Sort::Bottom),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Variants(_)
                | Sort::Dynamic => None,
            }
        }
        let (sf, sg) = (sorts::of(&f), sorts::of(&g));
        if let (Some(df), Some(dg)) = (native_dom(&sf), native_dom(&sg)) {
            let dom = sorts::join(&df, &dg);
            let range = sorts::join(&sorts::apply(&sf), &sorts::apply(&sg));
            if dom != Sort::Bottom
                && !sorts::has_dynamic(&dom)
                && !sorts::has_dynamic(&range)
                && super::value::comparable(&dom, &dom, self.types)
            {
                let out = sorts::function(dom, range);
                return Ok(self.bind(CoreExpr::Binary(CoreBinOp::Merge, f, g), out));
            }
        }
        self.on_arena(ArenaOp::Merge, [f, g], FaultCause::ModuleError, id)
    }

    /// Fold with the startup policy, or guard the wide result before its next use
    pub(super) fn arith(
        &mut self,
        op: CoreBinOp,
        x: CoreVal,
        y: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        if let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) {
            let (p, q) = (i64::from(p), i64::from(q));
            let integers = self.input.config.integers;
            let r = match op {
                CoreBinOp::Add => integers.add(p, q),
                CoreBinOp::Sub => integers.subtract(p, q),
                CoreBinOp::Mul => integers.multiply(p, q),
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Lt
                | CoreBinOp::Le
                | CoreBinOp::Gt
                | CoreBinOp::Ge
                | CoreBinOp::Div
                | CoreBinOp::Mod
                | CoreBinOp::Pow
                | CoreBinOp::Range
                | CoreBinOp::In
                | CoreBinOp::SubsetEq
                | CoreBinOp::Append
                | CoreBinOp::Concat
                | CoreBinOp::Apply
                | CoreBinOp::Single
                | CoreBinOp::Merge
                | CoreBinOp::And
                | CoreBinOp::Or => return unsupported("arithmetic of another operator"),
            };
            return self.integer_result(r, id);
        }
        let r = self.bind(CoreExpr::Binary(op, x, y), Sort::Int);
        self.in_range(r, id)
    }

    /// Every canonical leaf fits i32, so even a product fits i64. Guard each
    /// intermediate before it can feed another operation on any target
    fn in_range(&mut self, r: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let span = self.range_of(&r);
        let fits = |x: Option<i64>| x.is_some_and(|x| i32::try_from(x).is_ok());
        if fits(span.lo) && fits(span.hi) {
            return Ok(r);
        }
        let lo = CoreVal::Static(self.tree.int(i32::MIN));
        let hi = CoreVal::Static(self.tree.int(i32::MAX));
        let ge = self.bind(CoreExpr::Binary(CoreBinOp::Ge, r.clone(), lo), Sort::Bool);
        let le = self.bind(CoreExpr::Binary(CoreBinOp::Le, r.clone(), hi), Sort::Bool);
        let ok = self.connect(true, ge, le);
        match self.input.config.integers {
            warpspec_sema::IntegerPolicy::Math => self.trap_unless(
                ok,
                TrapReason::Capacity,
                "integer exceeds the canonical width",
                id,
            )?,
            warpspec_sema::IntegerPolicy::Tlc32 => self.check(
                ok,
                FaultCause::ModuleError,
                "Overflow: TLC's integers are 32-bit".into(),
                id,
            )?,
        }
        Ok(r)
    }

    /// `\div` (floor division, an error on 0) or `%` (the floor remainder, an error unless the
    /// divisor is positive)
    fn divide(&mut self, div: Division, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        match (static_int(&x), static_int(&y), div) {
            (Some(p), Some(q), _) => {
                return self.integer_result(
                    self.input
                        .config
                        .integers
                        .divide(div, i64::from(p), i64::from(q)),
                    id,
                );
            }
            // the one quotient that can leave 32 bits is a negation
            (None, Some(-1), Division::Quotient) => {
                let zero = CoreVal::Static(self.tree.int(0));
                return self.arith(CoreBinOp::Sub, zero, x, id);
            }
            (None, Some(_), _) | (_, None, _) => {}
        }
        let (cmp, label) = match div {
            Division::Quotient => (CoreBinOp::Ne, "The second argument of \\div is 0."),
            Division::Modulo => (
                CoreBinOp::Gt,
                "The second argument of % should be a positive number",
            ),
        };
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self.bind(CoreExpr::Binary(cmp, y.clone(), zero), Sort::Bool);
        self.check(ok, FaultCause::ModuleError, label.into(), id)?;
        match div {
            Division::Quotient => {
                let r = self.bind(CoreExpr::Binary(CoreBinOp::Div, x, y), Sort::Int);
                self.in_range(r, id)
            }
            Division::Modulo => Ok(self.bind(CoreExpr::Binary(CoreBinOp::Mod, x, y), Sort::Int)),
        }
    }

    /// `x ^ y` on values known at compile time
    fn power(&mut self, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let x = self.integer(x, FaultCause::EvalError, id)?;
        let y = self.integer(y, FaultCause::EvalError, id)?;
        let (Some(p), Some(q)) = (static_int(&x), static_int(&y)) else {
            return unsupported("an exponent of values known only at run time");
        };
        self.integer_result(
            self.input.config.integers.power(i64::from(p), i64::from(q)),
            id,
        )
    }

    /// The value of an integer operation on known operands, or TLC's error it raises here
    fn integer_result(&mut self, r: Result<i64, Fault>, id: Option<ExprId>) -> R<CoreVal> {
        match r {
            Ok(v) => match i32::try_from(v) {
                Ok(v) => Ok(CoreVal::Static(self.tree.int(v))),
                Err(_) => Err(DeclineReason::IntegerWidth.into()),
            },
            Err(f) if f.is_refusal() => Err(DeclineReason::IntegerWidth.into()),
            Err(Fault::Overflow(_)) if self.phase == EffectPhase::State => {
                Err(DeclineReason::StateArithmetic.into())
            }
            Err(f) => match f.class() {
                FaultClass::Internal => {
                    unreachable!("pure integer operations have no engine state")
                }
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

/// How many arguments built-in `b` takes, none for one this pass never computes
fn arity(b: BuiltinId) -> Option<usize> {
    use BuiltinId as B;
    Some(match b {
        B::Boolean => 0,
        B::Neg
        | B::Subset
        | B::BigUnion
        | B::Domain
        | B::Cardinality
        | B::IsFiniteSet
        | B::Len
        | B::Head
        | B::Tail
        | B::TlcEval
        | B::PrintT
        | B::TlcGet
        | B::RandomElement
        | B::Permutations => 1,
        B::Plus
        | B::Minus
        | B::Times
        | B::Div
        | B::Mod
        | B::Pow
        | B::Lt
        | B::Gt
        | B::Le
        | B::Ge
        | B::Range
        | B::Union
        | B::Intersect
        | B::SetMinus
        | B::Subseteq
        | B::Append
        | B::Concat
        | B::ColonGt
        | B::AtAt
        | B::Print
        | B::Assert
        | B::TlcSet => 2,
        B::SubSeq => 3,
        B::Nat
        | B::IntSet
        | B::Real
        | B::Strings
        | B::Seq
        | B::JavaTime
        | B::Any
        | B::ToString
        | B::SortSeq
        | B::SelectSeq
        | B::FoldSet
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
        | B::Java(_) => return None,
    })
}

/// Whether a value of sort `s` is a sequence whose length a run-time `Len` reads
fn is_sequence(s: &Sort) -> bool {
    matches!(s, Sort::Seq(_) | Sort::Tuple(_))
}

/// Unwrap labels and lazy parameter bindings to reach the underlying argument expression
fn unwrap_lazy<'a>(mut e: &'a Expr, env: &Env<'a>) -> (&'a Expr, Env<'a>) {
    let mut cur = env.clone();
    for _ in 0..16 {
        if let ExprKind::Label(inner) = &e.kind {
            e = inner;
        } else if let ExprKind::Local(slot) = &e.kind
            && let Some((Bound::Lazy(inner, inner_env), _)) = super::env::lookup(&cur, *slot)
        {
            e = inner;
            cur = inner_env;
        } else {
            break;
        }
    }
    (e, cur)
}

/// Whether a value of sort `s` may hold a set anywhere, or a value of varying shape that may
pub(super) fn holds_set(s: &Sort) -> bool {
    match s {
        Sort::Set(_) | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model => false,
        Sort::Seq(e) => holds_set(e),
        Sort::Tuple(xs) => xs.iter().any(holds_set),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(holds_set)),
        Sort::Record(fs) => fs.values().any(holds_set),
        Sort::Function { dom, range } => holds_set(dom) || holds_set(range),
    }
}
