//! Folds over sets, sequences and bags, with the proof that their order does not matter

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LocalSlot};
use warpspec_value::canon::Node;

use super::super::entries::{Evaluated, Repeats};
use super::super::env::{Bound, Env};
use super::super::value::Demand;
use super::super::{Halt, R, Spec, St, sorts, static_int, unsupported};
use super::sequence::is_sequence;
use crate::pipeline::analysis::{
    FoldMethod, FuncKind, MAX_SET_BITS, ShapeId, Shapes, Span, over_interval,
};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreVal, Domain, EffectPhase, End, FoldPlan, FoldSource, IterPlan, Sort,
    Stmt,
};
use crate::pipeline::types::DeclineReason;

/// Most times the body of a fold is specialized to settle what its accumulator holds
const FOLD_ROUNDS: usize = 8;

/// A resolved binary operator with its lexical frame, not the caller's
struct FoldBody<'a> {
    method: FoldMethod,
    body: &'a Expr,
    outer: Env<'a>,
    id: ExprId,
    /// The repeats in each set the fold hands `body`
    items: Repeats,
    /// Whether TLC enumerates each of them
    enumerated: bool,
}

/// What every value of a fold's accumulator is
pub(super) struct Held {
    sort: Sort,
    shape: ShapeId,
    repeats: Repeats,
    reduces: bool,
    func: FuncKind,
}

impl Held {
    /// The accumulator `value` as a step reads it
    pub(super) fn entries(&self, value: CoreVal) -> Evaluated {
        self.repeats
            .of(value)
            .reducible(self.reduces)
            .held_as(self.func)
    }
}

impl<'a> Spec<'a> {
    /// Bind the Java operands exactly once, including arguments the body never reads
    pub(in crate::pipeline::specialize) fn fold(
        &mut self,
        method: FoldMethod,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        site: ExprId,
    ) -> R<Evaluated> {
        let id = Some(site);
        let [op, rest @ ..] = args else {
            return unsupported(DeclineRule::UnprovenOperation, "a fold without an operator");
        };
        let Some((_, source, _)) = method.operands(rest) else {
            return unsupported(DeclineRule::UnprovenOperation, "invalid fold arity");
        };
        let values = rest
            .iter()
            .map(|a| {
                let lists = method == FoldMethod::Set && std::ptr::eq(a, source);
                let demand = if lists { Demand::Listed } else { Demand::Value };
                self.operand_by(a, env, st, demand)
            })
            .collect::<R<Vec<_>>>()?;
        let Some((base, input, keys)) = method.operands(&values) else {
            return unsupported(DeclineRule::UnprovenOperation, "invalid fold arity");
        };
        let (seed, input, keys) = (&base.value, &input.value, keys.map(|k| &k.value));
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
                false => ArenaOp::ModuleDomain,
            };
            self.on_arena(op, [input.clone()], id)?;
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
            return Ok(base.clone());
        }
        if let (FoldMethod::Bag, [_, bag]) = (method, rest)
            && !over_interval(
                self.input,
                self.form_scope(st),
                self.active_frozen(),
                bag,
                env,
            )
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
            items: self.part_repeats(source, env, st),
            // the keys of a function are not part of what its enumerated form tells of
            enumerated: method != FoldMethod::Bag
                && self.form_scope(st).enumerated(self.input, source, env),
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
            let mut acc = base.clone();
            for k in keys {
                let k = CoreVal::Static(k);
                if method == FoldMethod::Bag {
                    let count = self.bag_count(input, &k, id)?;
                    let Some(n) = static_int(&count) else {
                        return unsupported(
                            DeclineRule::RuntimeOperand,
                            "a bag without a static multiplicity",
                        );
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
        self.fold_steps(base.clone(), plan, id, |s, acc| {
            let mut k = key.clone();
            if method.reverse() {
                let len = s.length(input, id)?;
                let offset = s.arith(CoreBinOp::Sub, len, k, id)?;
                k = s.arith(CoreBinOp::Add, offset, CoreVal::Static(s.tree.int(1)), id)?;
            }
            if method == FoldMethod::Bag {
                let count = s.bag_count(input, &k, id)?;
                let invalid = s.site(
                    FaultCause::ModuleError,
                    "Invalid FoldBag multiplicity".into(),
                    id,
                );
                s.fold_steps(acc, FoldSource::Copies { count, invalid }, id, |s, acc| {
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

    pub(in crate::pipeline::specialize) fn bag_count(
        &mut self,
        bag: &CoreVal,
        key: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let count = self.apply(bag.clone(), key.clone(), id)?;
        self.integer(count, ArenaOp::ModuleDomain.fault_cause(), id)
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
        acc: Evaluated,
        item: CoreVal,
    ) -> R<Evaluated> {
        let item = step.items.of(item).reducible(step.enumerated);
        let inner = self.push_env(
            &step.outer,
            step.method.arguments(Bound::Val(acc), Bound::Val(item)),
        );
        self.callback(|s| s.unfold(|s| s.operand(step.body, &inner, st)))
    }

    /// [`Spec::fold_steps`] of an accumulator whose entries no reader counts
    pub(in crate::pipeline::specialize) fn fold_loop(
        &mut self,
        seed: CoreVal,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        self.fold_loop_as(sorts::of(&seed), seed, source, id, f)
    }

    /// [`Spec::fold_loop`] of an accumulator that starts out in the sort `sort`, which covers
    /// the seed
    pub(in crate::pipeline::specialize) fn fold_loop_as(
        &mut self,
        sort: Sort,
        seed: CoreVal,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let folded = self.fold_steps_as(sort, seed.into(), source, id, |s, acc| {
            f(s, acc.value).map(Evaluated::from)
        })?;
        Ok(folded.value)
    }

    fn fold_steps(
        &mut self,
        seed: Evaluated,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, Evaluated) -> R<Evaluated>,
    ) -> R<Evaluated> {
        self.fold_steps_as(sorts::of(&seed.value), seed, source, id, f)
    }

    /// A fold whose body `f` runs per member of `source`. The body is specialized on wider
    /// accumulators, and on ones that may repeat more entries, until it gives back no more than
    /// it took
    fn fold_steps_as(
        &mut self,
        sort: Sort,
        seed: Evaluated,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, Evaluated) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let mut held = Held {
            repeats: seed.repeats(),
            reduces: seed.reduces,
            func: seed.func,
            sort,
            shape: self.shape(&seed.value),
        };
        let mut round = 0;
        while round < FOLD_ROUNDS {
            let next = self.trial(|s| {
                let acc =
                    CoreVal::Dynamic(s.temp(held.sort.clone(), held.shape), held.sort.clone());
                let v = s.looped(|s| f(s, held.entries(acc)))?;
                Ok((
                    s.shape(&v.value),
                    sorts::of(&v.value),
                    v.repeats(),
                    v.reduces,
                    v.func,
                ))
            });
            let (shape, given, repeats, reduces, func): (ShapeId, Sort, Repeats, bool, FuncKind) =
                match next {
                    Ok(next) => next,
                    // a body that always fails gives the accumulator nothing
                    Err(Halt::Fails(_)) => (
                        Shapes::BOTTOM,
                        Sort::Bottom,
                        Repeats::None,
                        true,
                        FuncKind::NotFunction,
                    ),
                    Err(h) => return Err(h),
                };
            let wider = sorts::join(&held.sort, &given);
            if sorts::has_dynamic(&wider) && !self.has_arena() {
                return unsupported(
                    DeclineRule::VaryingShape,
                    "a fold whose accumulator has values of different shapes",
                );
            }
            let joined = self.shapes.join(held.shape, shape);
            let grown = joined != held.shape || wider != held.sort;
            let func = held.func.join(func);
            if !grown && repeats <= held.repeats && reduces >= held.reduces && func == held.func {
                return self.settled_fold(seed.value, held, source, f);
            }
            held.repeats = held.repeats.max(repeats);
            held.reduces &= reduces;
            held.func = func;
            if !grown {
                continue;
            }
            held.sort = wider;
            // an accumulator that keeps growing is bounded only by its register
            held.shape = match round + 2 < FOLD_ROUNDS {
                true => joined,
                false => self.shapes.widen(held.shape, joined, &[]),
            };
            round += 1;
        }
        super::super::too_large("a fold's accumulator", None, id)
    }

    fn settled_fold(
        &mut self,
        seed: CoreVal,
        held: Held,
        source: FoldSource,
        f: impl Fn(&mut Self, Evaluated) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let sort = held.sort.clone();
        let seed = self.convert(seed, &sort, None);
        let acc = self.temp(sort.clone(), held.shape);
        let value = CoreVal::Dynamic(acc, sort.clone());
        let mut kept = true;
        let body = self.looped(|s| {
            s.block(|s| {
                let v = f(s, held.entries(value.clone()))?;
                kept = v.repeats() <= held.repeats
                    && v.reduces >= held.reduces
                    && held.func.join(v.func) == held.func;
                Ok(s.convert(v.value, &sort, None))
            })
        })?;
        if let End::Yield(v) = &body.end
            && (sorts::join(&sorts::of(v), &sort) != sort || !kept)
        {
            return unsupported(
                DeclineRule::VaryingShape,
                "a fold body wider than its accumulator",
            );
        }
        self.b.push(Stmt::Fold {
            acc,
            plan: FoldPlan::Value { sort, seed, source },
            body,
        });
        Ok(held.entries(value))
    }
}
