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
use warpspec_sema::evaluation::JavaOperator;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::Reader;
use warpspec_value::canon::{CanonValue, OpError, ops, to_tlc_string};
use warpspec_value::integer::Division;
use warpspec_value::{Fault, FaultClass};

use super::env::{Bound, Callable, Env, push};
use super::value::all_static;
use crate::pipeline::analysis::fixed::{self, Get};
use crate::pipeline::analysis::{
    FoldMethod, FoldProof, FoldWalk, LazyForm, Listing, SetClass, member_shape,
};

use super::{
    Halt, Mode, R, Spec, St, members, sorts, static_bool, static_int, static_str, unsupported,
};
use crate::pipeline::core_ir::{
    Bound as PlanBound, Collect, Domain, FoldPlan, FoldSource, IterPlan, SetOp, SetSource, Stmt,
};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Effect, EffectPhase, Sort};
use crate::pipeline::schema::repr::{Maps, project};
use crate::pipeline::types::{DeclineReason, EffectGrant};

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
        // higher-order Java calls require an operand proof, not eager value arguments
        if let Some(proof) = self.applications.folds.get(&e.id()) {
            return self.fold(proof, args, env, st, e.id());
        }
        if let (B::BagMethod(check), [operands @ .., body]) = (b, args) {
            return self.bag_method(check, operands, body, env, st, e.id());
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
            let shape = member_shape(self.input, right, env.clone());
            if matches!(
                right.kind,
                ExprKind::Builtin(B::Range, _) | ExprKind::Product(_)
            ) || shape.walks_fields()
                || self.tests_subsets(&shape)
                || self.set_facts(right).class == SetClass::Lazy(LazyForm::Infinite)
                || self.set_facts(left).listing != Listing::Canonical
            {
                return self.subset_of(left, right, env, st, id);
            }
        }
        // `\cap` tests either operand's members in the other and `\` its left operand's in
        // its right, canonically
        if let (B::Intersect | B::SetMinus, [left, right]) = (b, args) {
            let (l, r) = (self.set_facts(left), self.set_facts(right));
            if l.tests_unordered_in(&r) || (b == B::Intersect && r.tests_unordered_in(&l)) {
                return super::sets::unordered_powerset(id);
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
            B::Union => self.set_op(SetOp::Union, arg(0), arg(1), id),
            B::Intersect => self.set_op(SetOp::Intersect, arg(0), arg(1), id),
            B::SetMinus => self.set_op(SetOp::Difference, arg(0), arg(1), id),
            B::Subseteq => self.subseteq(arg(0), arg(1), id),
            B::Subset => match arg(0) {
                CoreVal::Static(s) => {
                    // the compiled path lists fewer subsets than the store would build
                    if let Some(n) = members(&s).map(|m| m.len()).filter(|&n| n > 16) {
                        return super::too_large("SUBSET of a set", Some(n), id);
                    }
                    self.bounded(id)?;
                    let r = ops::subset::<_, OpError>(self.tree, &s);
                    let r = self.op(r, FaultCause::EvalError, id)?;
                    self.built(id)?;
                    Ok(CoreVal::Static(r))
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                    self.built(id)?;
                    let sort = Sort::Set(Box::new(sorts::of(&v)));
                    self.produce(SetSource::Power(v), sort, id)
                }
                CoreVal::Dynamic(..) => unsupported("SUBSET of a non-set"),
            },
            B::BigUnion => match arg(0) {
                CoreVal::Static(s) => {
                    self.bounded(id)?;
                    let r = ops::big_union::<_, OpError>(self.tree, &s);
                    let r = self.op(r, FaultCause::EvalError, id)?;
                    self.built(id)?;
                    Ok(CoreVal::Static(r))
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_))
                    if matches!(sorts::elem(&sorts::of(&v)), Sort::Set(_)) =>
                {
                    self.built(id)?;
                    let sort = sorts::elem(&sorts::of(&v));
                    self.produce(SetSource::Flatten(v), sort, id)
                }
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
                v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                    Ok(self.b.bind(CoreExpr::Unary(CoreUnOp::Card, v), Sort::Int))
                }
                CoreVal::Dynamic(..) => unsupported("Cardinality of a value whose sort is no set"),
            },
            B::IsFiniteSet => match arg(0) {
                CoreVal::Static(s) if members(&s).is_some() => Ok(self.bool(true)),
                CoreVal::Dynamic(_, Sort::Set(_)) => Ok(self.bool(true)),
                CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                    unsupported("IsFiniteSet of a value that is no listed set")
                }
            },
            B::Len => match arg(0) {
                CoreVal::Static(s) => {
                    let n = ops::len(self.tree, &s);
                    let n = self.op(n, FaultCause::ModuleError, id)?;
                    let Ok(n) = i32::try_from(n) else {
                        return unsupported("a length past 32 bits");
                    };
                    Ok(CoreVal::Static(self.tree.int(n)))
                }
                v => {
                    if !is_sequence(&sorts::of(&v)) {
                        return unsupported("Len of a value whose sort is no sequence");
                    }
                    Ok(self.b.bind(CoreExpr::Unary(CoreUnOp::Len, v), Sort::Int))
                }
            },
            B::Head | B::Tail => self.head_tail(b == B::Head, arg(0), id),
            B::Append | B::Concat => self.extend(b == B::Append, arg(0), arg(1), id),
            B::ColonGt => self.computed(&vals, "a function of one key", id, |s, v| {
                ops::single::<_, OpError>(s.tree, &v[0], &v[1])
            }),
            B::AtAt => self.computed(&vals, "a merge of functions", id, |s, v| {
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
            B::RandomElement => Err(Halt::Decline(DeclineReason::UnsupportedEffect {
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

    /// A Bags operator TLC computes in Java, whose operand checks the analysis proved the
    /// outcome of: a method whose checks pass gives its source body's result, which reads each
    /// operand's one value
    fn bag_method(
        &mut self,
        check: BagCheck,
        operands: &'a [Expr],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        site: ExprId,
    ) -> R<CoreVal> {
        let mut vals = Vec::with_capacity(operands.len());
        for x in operands {
            vals.push(self.value(x, env, st)?);
        }
        // one body serves every call of the operator, so a kind the operand's own sort shows
        // decides before the outcome proven of all of them
        let Some(&proven) = self.applications.bags.get(&site) else {
            // an operand raises on every call, so no method ever checks them
            return Err(Halt::Unreached(site));
        };
        let kind = |v: &CoreVal, fits: fn(&Sort) -> bool| {
            let sort = sorts::of(v);
            if matches!(sort, Sort::Bottom | Sort::Dynamic) {
                proven
            } else {
                Some(fits(&sort))
            }
        };
        let passes = match (check, vals.as_slice()) {
            (BagCheck::Set, [s]) => kind(s, |s| matches!(s, Sort::Set(_))),
            (BagCheck::Function, [f]) | (BagCheck::Member | BagCheck::Copies, [_, f]) => {
                kind(f, Sort::is_function)
            }
            (BagCheck::Sum | BagCheck::Difference, _) => proven,
            _ => return unsupported("a Bags operator without a proven operand plan"),
        };
        match passes {
            Some(true) => {
                let slots = vals.into_iter().map(Bound::Val).collect();
                let frame = push(&env.as_ref().and_then(|f| f.next.clone()), slots);
                self.raising(self.raising.method(), |s| s.value(body, &frame, st))
            }
            Some(false) => {
                let op = check.method().operator().name;
                self.fail(
                    FaultCause::ModuleError,
                    format!("The Java method of the Bags operator {op} rejects its operands"),
                    Some(site),
                )
            }
            None => unsupported("a Bags operator on a value whose shape varies across states"),
        }
    }

    /// Bind the Java operands exactly once, including arguments the body never reads
    fn fold(
        &mut self,
        proof: &FoldProof,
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
        let method = proof.method;
        let Some((seed, input, keys)) = method.operands(&values) else {
            return unsupported("invalid fold arity");
        };
        if proof.operator == JavaOperator::Literal {
            return self.fail(
                FaultCause::EvalError,
                "Expected an operator as the first fold argument".into(),
                id,
            );
        }
        let shape = sorts::of(input);
        if matches!(
            method,
            FoldMethod::Left | FoldMethod::Right | FoldMethod::LeftDomain | FoldMethod::RightDomain
        ) && !is_sequence(&shape)
        {
            if matches!(shape, Sort::Dynamic) {
                return unsupported("a fold without a proven sequence shape");
            }
            return self.fail(
                FaultCause::ModuleError,
                "Expected a sequence as the fold argument".into(),
                id,
            );
        }
        if method != FoldMethod::Set && !shape.is_function() {
            if matches!(shape, Sort::Dynamic) {
                return unsupported("a fold without a proven function shape");
            }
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
                if matches!(sort, Sort::Dynamic | Sort::Bottom) {
                    return unsupported("a fold with varying key set shape");
                }
                if !matches!(sort, Sort::Set(_)) {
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
        let cover = match &proof.walk {
            FoldWalk::NotEntered => return unsupported("a fold without a returning input"),
            FoldWalk::Empty => return Ok(seed.clone()),
            FoldWalk::Iterates(cover) => cover,
        };
        let (body, outer) = match self.callable(op, env)? {
            Callable::Global(id) => (&self.input.program.ops[id].body, None),
            Callable::Lambda(l, outer) => (&l.body, outer),
            Callable::Let(def, outer) => (&def.body, outer),
        };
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
                || !self.analysis.expr_classes.contains_key(&body.id())
                || self.has_effects(body)?)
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
        let sort = sorts::join(
            &sorts::of(seed),
            &project(cover, self.tree, Maps::Interned).0,
        );
        let elem_sort = sorts::elem(&sorts::of(&domain));
        let elem = self.b.fresh_temp(elem_sort.clone());
        let plan = FoldSource::Members(IterPlan {
            bounds: vec![PlanBound {
                elem,
                sort: elem_sort.clone(),
                domain: Domain::Set(domain),
            }],
        });
        self.fold_loop(seed.clone(), &sort, plan, |s, acc| {
            let mut k = CoreVal::Dynamic(elem, elem_sort);
            if method.reverse() {
                let len =
                    s.b.bind(CoreExpr::Unary(CoreUnOp::Len, input.clone()), Sort::Int);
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
                s.fold_loop(
                    acc,
                    &sort,
                    FoldSource::Copies { count, invalid },
                    |s, acc| s.fold_call(&step, st, acc, k),
                )
            } else {
                let item = s.fold_item(&step, input, k)?;
                s.fold_call(&step, st, acc, item)
            }
        })
    }

    fn fold_count(&mut self, bag: &CoreVal, key: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let count = self.apply(bag.clone(), key.clone(), id)?;
        let sort = sorts::of(&count);
        if matches!(sort, Sort::Dynamic | Sort::Bottom) {
            return unsupported("a bag with varying multiplicity shape");
        }
        if sort != Sort::Int {
            return self.fail(
                FaultCause::ModuleError,
                "Invalid FoldBag multiplicity".into(),
                id,
            );
        }
        Ok(count)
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

    fn fold_loop(
        &mut self,
        seed: CoreVal,
        sort: &Sort,
        source: FoldSource,
        f: impl FnOnce(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let acc = self.b.fresh_temp(sort.clone());
        let value = CoreVal::Dynamic(acc, sort.clone());
        self.loops += 1;
        let body = self.block(|s| f(s, value.clone()));
        self.loops -= 1;
        let body = body?;
        if let crate::pipeline::core_ir::End::Yield(v) = &body.end
            && sorts::join(&sorts::of(v), sort) != *sort
        {
            return unsupported("a fold body wider than its solved accumulator");
        }
        self.b.push(Stmt::Fold {
            acc,
            plan: FoldPlan::Value {
                sort: sort.clone(),
                seed,
                source,
            },
            body,
        });
        Ok(value)
    }

    /// Declines printing a value holding a set: TLC prints a set in the form its Java value
    /// has (`1..2`, a union not yet normalized), which canonical values do not keep
    fn printable(&self, v: &CoreVal) -> R<()> {
        if holds_set(&sorts::of(v)) {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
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
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: "an effect on a target that allows none".into(),
            }));
        }
        self.effect_gate()?;
        let site = self.b.effect_site(self.phase, self.loops > 0);
        self.b.effect(effect, site);
        Ok(())
    }

    /// Declines an effect where the runtime cannot run it as TLC does: in an invariant or the
    /// VIEW, which TLC evaluates again whenever it checks a state, or inside a run-time loop,
    /// whose effects the runtime does not number
    fn effect_gate(&self) -> R<()> {
        let why = match self.phase {
            EffectPhase::State => "an effect in an invariant or the VIEW",
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor
                if self.loops > 0 =>
            {
                "an effect inside a loop over a set known only at run time"
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => return Ok(()),
        };
        Err(Halt::Decline(DeclineReason::UnsupportedEffect {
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
            (None, Some(name)) => Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("the named TLC register {name:?}"),
            })),
            (None, None) => unsupported("a register key that is neither an integer nor a string"),
        }
    }

    fn tlc_get(&mut self, key: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let get = match &key {
            CoreVal::Static(c) => fixed::get(&self.input.config.jvm, c),
            CoreVal::Dynamic(_, Sort::Int | Sort::Str | Sort::Bottom | Sort::Dynamic) => {
                Get::Varies
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Record(_)
                | Sort::Function { .. },
            ) => Get::Invalid,
        };
        match get {
            Get::Invalid => {
                return self.fail(
                    FaultCause::EvalError,
                    "The argument of TLCGet is no register, statistic or property".into(),
                    id,
                );
            }
            Get::Property(text) => return self.text(&text).map(CoreVal::Static),
            Get::Unknown(why) => return unsupported(why),
            Get::Varies => {}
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
        // would raise on the first or give a value whose sort the walk cannot know
        if !self.int_registers.contains(&reg) {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("TLCGet of register {reg:?}, which Init leaves without an integer"),
            }));
        }
        if self.effects == EffectGrant::Denied {
            return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a register read on a target that allows no effects".into(),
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
                    return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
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
                return Err(Halt::Decline(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "TLCSet in Next of a value that is no integer".into(),
                }));
            }
            (None, _) => {}
        }
        if matches!(st.mode, Mode::State | Mode::Atom | Mode::Edge | Mode::Post) {
            return unsupported("TLCSet in an invariant, a PROPERTY or the VIEW");
        }
        self.effect(Effect::WriteRegister { key: reg, value })?;
        Ok(self.bool(true))
    }

    /// An operator computed only on values known at compile time
    fn computed(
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
            self.bounded(id)?;
            let r = match op {
                SetOp::Union => ops::union::<_, OpError>(self.tree, x, y),
                SetOp::Intersect => ops::intersect::<_, OpError>(self.tree, x, y),
                SetOp::Difference => ops::diff::<_, OpError>(self.tree, x, y),
            };
            let r = self.op(r, FaultCause::EvalError, id)?;
            self.built(id)?;
            return Ok(CoreVal::Static(r));
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        let sort = sorts::join(&sa, &sb);
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !super::value::comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.typed_models)
        {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: format!(
                    "a set operation on {sa:?} and {sb:?} whose members TLC may compare by receiver"
                ),
            }));
        }
        self.built(id)?;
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
        if !is_sequence(&ss) {
            return unsupported("Head or Tail of a value whose sort is no sequence");
        }
        let len = self
            .b
            .bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int);
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self
            .b
            .bind(CoreExpr::Binary(CoreBinOp::Gt, len, zero), Sort::Bool);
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
        if sorts::has_dynamic(&sort) {
            return unsupported("Head or Tail of a sequence of values of varying shape");
        }
        Ok(self.b.bind(CoreExpr::Unary(op, s), sort))
    }

    /// `SubSeq(s, m, n)`, its positions walked up to the longest result the analysis proved
    fn sub_seq(&mut self, s: CoreVal, m: CoreVal, n: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let vals = [s, m, n];
        if all_static(&vals).is_some() {
            return self.computed(&vals, "SubSeq", id, |s, v| {
                let m = ops::as_int(s.tree, &v[1]).map_err(OpError::Tlc)?;
                let n = ops::as_int(s.tree, &v[2]).map_err(OpError::Tlc)?;
                ops::subseq::<_, OpError>(s.tree, &v[0], i64::from(m), i64::from(n))
            });
        }
        let [s, m, n] = vals;
        if !is_sequence(&sorts::of(&s)) {
            return unsupported("SubSeq of a value whose sort is no sequence");
        }
        let Some(&cap) = id.and_then(|id| self.applications.sequence_walks.get(&id)) else {
            return unsupported("SubSeq without a proved result length");
        };
        let one = CoreVal::Static(self.tree.int(1));
        let len = match &s {
            CoreVal::Static(v) => {
                let n = self.op(ops::len(self.tree, v), FaultCause::ModuleError, id)?;
                let Ok(n) = i32::try_from(n) else {
                    return unsupported("a length past 32 bits");
                };
                CoreVal::Static(self.tree.int(n))
            }
            CoreVal::Dynamic(..) => self
                .b
                .bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int),
        };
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
    /// integers the analysis proved the interval `id` may hold, in the ascending order TLC
    /// lists an interval in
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
        let span = id.and_then(|id| self.applications.interval_spans.get(&id));
        let Some(&(least, most)) = span else {
            return unsupported("an interval with bounds known only at run time");
        };
        let domain = self.span(least, most, id)?;
        let elem = self.b.fresh_temp(Sort::Int);
        let x = CoreVal::Dynamic(elem, Sort::Int);
        let plan = IterPlan {
            bounds: vec![PlanBound {
                elem,
                sort: Sort::Int,
                domain: Domain::Set(domain),
            }],
        };
        self.loops += 1;
        let body = self.block(|s| {
            let from = s.compare(CoreBinOp::Ge, x.clone(), lo, id)?;
            s.short(true, from, |s| s.compare(CoreBinOp::Le, x, hi, id))
        });
        self.loops -= 1;
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Filter,
                plan,
                body: body?,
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
        if sorts::has_dynamic(&elem) {
            return unsupported("a sequence of values of varying shape");
        }
        let op = if append {
            CoreBinOp::Append
        } else {
            CoreBinOp::Concat
        };
        Ok(self
            .b
            .bind(CoreExpr::Binary(op, x, y), Sort::Seq(Box::new(elem))))
    }

    /// Fold with the startup policy, or guard the wide result before its next use
    fn arith(&mut self, op: CoreBinOp, x: CoreVal, y: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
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
                | CoreBinOp::And
                | CoreBinOp::Or => return unsupported("arithmetic of another operator"),
            };
            return self.integer_result(r, id);
        }
        let r = self.b.bind(CoreExpr::Binary(op, x, y), Sort::Int);
        self.in_range(r, id)
    }

    /// Every canonical leaf fits i32, so even a product fits i64. Guard each
    /// intermediate before it can feed another operation on any target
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
        let (cause, label) = match self.input.config.integers {
            warpspec_sema::IntegerPolicy::Math => (
                FaultCause::EncodingLimit,
                "integer exceeds the canonical width",
            ),
            warpspec_sema::IntegerPolicy::Tlc32 => (
                FaultCause::ModuleError,
                "Overflow: TLC's integers are 32-bit",
            ),
        };
        self.check(ok, cause, label.into(), id)?;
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
        | B::RandomElement => 1,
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
        | B::Java(_) => return None,
    })
}

/// Whether a value of sort `s` is a sequence whose length a run-time `Len` reads
fn is_sequence(s: &Sort) -> bool {
    matches!(s, Sort::Seq(_) | Sort::Tuple(_))
}

/// Whether a value of sort `s` may hold a set anywhere, or a value of varying shape that may
fn holds_set(s: &Sort) -> bool {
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
