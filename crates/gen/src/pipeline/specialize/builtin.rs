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
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, JavaNative, LocalSlot};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::Reader;
use warpspec_value::canon::{CanonValue, Node, OpError, OpErrorClass, ops, to_tlc_string};
use warpspec_value::integer::Division;
use warpspec_value::{Fault, FaultClass};

use super::bags::Combine;
use super::entries::{Evaluated, RawEntries, Repeats};
use super::env::{Bound, Env};
use super::lexical::StateRead;
use super::sets::TupleWidth;
use super::value::{Demand, SEQ_ROOM, all_static, comparable};
use super::varying::ModelTypes;
use crate::pipeline::analysis::{
    Application, BagCall, BitCall, FoldMethod, FuncKind, MAX_SET_BITS, SetClass, ShapeId, Shapes,
    Span, application, over_interval, unplanned_builtin,
};

use super::{
    Fails, Halt, Mode, R, Raising, Spec, St, members, sorts, static_bool, static_int, static_str,
    unsupported,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, Domain, End, FoldPlan, FoldSource, IterPlan, SetOp, SetSource, Stmt,
};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Effect, EffectPhase, Sort};
use crate::pipeline::types::{DeclineReason, EffectGrant, FaultSite, TrapReason};

/// Most integers an interval whose bounds are known only at run time is listed over
const INTERVAL_ROOM: i64 = 256;

/// Most times the body of a fold is specialized to settle what its accumulator holds
const FOLD_ROUNDS: usize = 8;

/// Whether a set operation still has to count the members of its operands
#[derive(Clone, Copy)]
enum Listing {
    Counted,
    Settled,
}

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
struct Held {
    sort: Sort,
    shape: ShapeId,
    repeats: Repeats,
    reduces: bool,
    func: FuncKind,
}

impl Held {
    /// The accumulator `value` as a step reads it
    fn entries(&self, value: CoreVal) -> Evaluated {
        self.repeats
            .of(value)
            .reducible(self.reduces)
            .held_as(self.func)
    }
}

fn unplanned(b: BuiltinId, id: Option<ExprId>) -> Halt {
    Halt::Decline(super::Doubt {
        trap: Some((TrapReason::UnsupportedBuiltin, id)),
        reason: DeclineReason::UnsupportedFeature {
            why: unplanned_builtin(b),
        },
    })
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
        if let Some(method) = FoldMethod::of(b) {
            return self
                .fold(method, args, env, st, e.id())
                .map(|folded| folded.value);
        }
        if let (B::SelectSeq, [seq, test]) = (b, args) {
            return self.select_sequence(seq, test, env, st, id);
        }
        if let (B::BagMethod(check @ (BagCheck::Set | BagCheck::Function)), [operand, body]) =
            (b, args)
        {
            return self.bag_method(check, operand, body, env, st, id);
        }
        if let (B::Java(JavaNative::BagCup), [a, b]) = (b, args) {
            return self.combine_bags(Combine::Sum, [a, b], env, st, id);
        }
        if let (B::BagMethod(BagCheck::Difference), [a, b, _]) = (b, args) {
            return self.combine_bags(Combine::Difference, [a, b], env, st, id);
        }
        if let Some(call) = BagCall::of(b, args) {
            return self.bag_query(call, env, st, id);
        }
        if let (B::Domain, [operand]) = (b, args) {
            return self.function_domain(operand, env, st, id);
        }
        if let (B::Java(JavaNative::IsInjective), [operand]) = (b, args) {
            return self.value_by(operand, env, st, Demand::Injectivity(e.id()));
        }
        if let (B::Permutations, [set]) = (b, args) {
            return self.permutations(set, env, st, id);
        }
        if arity(b, args) != Some(args.len()) {
            return Err(unplanned(b, id));
        }
        // a subset test against a non-reducible set, an interval, or of a set TLC lists in an
        // order of its own, walks the left set's members one at a time in TLC's order through
        // the single SetForm owner
        if let (B::Subseteq, [left, right]) = (b, args) {
            let right_class = self.form(st, right, env);
            if right_class.reduces() != Some(true)
                || right_class == SetClass::Interval
                || !self.form(st, left, env).lists_canonically()
            {
                return self.subset_of(left, right, env, st, id);
            }
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(if b == B::BigUnion {
                self.union_operand(a, env, st)?
            } else {
                self.value(a, env, st)?
            });
        }
        self.builtin_of(b, args, vals, env, st, id)
    }

    /// `Permutations(set)`, which has a plan only for the empty set
    fn permutations(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let v = self.value(set, env, st)?;
        if let CoreVal::Static(c) = &v
            && matches!(c.node(), Node::Set(xs) if xs.is_empty())
        {
            let empty_fn = self.op(self.tree.seq(Vec::new()), id)?;
            return self
                .op(self.tree.set(vec![empty_fn]), id)
                .map(CoreVal::Static);
        }
        Err(unplanned(BuiltinId::Permutations, id))
    }

    /// The built-in `b` of `vals`, the values of `args`
    fn builtin_of(
        &mut self,
        b: BuiltinId,
        args: &'a [Expr],
        vals: Vec<CoreVal>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        use BuiltinId as B;
        let arg = |i: usize| vals[i].clone();
        match b {
            B::Java(JavaNative::IsPrefix) => self.is_prefix(arg(0), arg(1), id),
            B::Java(
                method @ (JavaNative::AreConnectedIn | JavaNative::UndirectedAreConnectedIn),
            ) => self.connected(
                arg(0),
                arg(1),
                arg(2),
                method == JavaNative::UndirectedAreConnectedIn,
                st.mode,
                id,
            ),
            B::Java(_) => {
                // Java casts only after evaluating every argument, including the two
                // recursion parameters its And, Or and Xor implementations ignore
                let mut int = |v: &CoreVal| self.integer(v.clone(), FaultCause::EvalError, id);
                let expr = match BitCall::of(b, &vals) {
                    Some(BitCall::Not(x)) => CoreExpr::Unary(CoreUnOp::BitNot, int(x)?),
                    Some(BitCall::Binary(op, x, y)) => {
                        let expr = CoreExpr::Binary(CoreBinOp::Bit(op), int(x)?, int(y)?);
                        for v in &vals[2..] {
                            int(v)?;
                        }
                        expr
                    }
                    None => return Err(unplanned(b, id)),
                };
                Ok(self.bind(expr, Sort::Int))
            }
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
                self.op(self.tree.set(xs), id).map(CoreVal::Static)
            }
            B::Union | B::Intersect | B::SetMinus => unreachable!("handled by combine_sets"),
            B::Subseteq => {
                let sorts = [arg(0), arg(1)].map(|v| sorts::of(&v));
                self.compared(&sorts[0], &sorts[1], id, |s| {
                    !args
                        .iter()
                        .zip(&vals)
                        .all(|(a, v)| s.computed_val(st, a, env, v))
                })?;
                self.subseteq(arg(0), arg(1), id)
            }
            B::Subset => match arg(0) {
                CoreVal::Static(s) => self.static_power(&s, id).map(CoreVal::Static),
                v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                    if self.most(&v).is_none_or(|n| n >= 31) {
                        return unsupported(
                            "a powerset whose size may exceed a signed 32-bit count",
                        );
                    }
                    let sort = Sort::Set(Box::new(sorts::of(&v)));
                    self.produce(SetSource::Power(v), sort, id)
                }
                v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_power(v, id),
                CoreVal::Dynamic(..) => unsupported("SUBSET of a non-set"),
            },
            B::BigUnion => self
                .big_union(arg(0), &args[0], env, st, id)
                .map(|v| v.value),
            B::Domain => self.domain(arg(0), id),
            B::Cardinality => match arg(0) {
                CoreVal::Static(s) => {
                    let n = ops::cardinality(self.tree, &s);
                    let n = self.op(n, id)?;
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
                if matches!(&v, CoreVal::Dynamic(_, s) if !is_sequence(s) && !matches!(s, Sort::Dynamic | Sort::Symbol))
                {
                    return unsupported("Len of a value whose sort is no sequence");
                }
                self.length(&v, id)
            }
            B::Head | B::Tail => self.head_tail(b == B::Head, arg(0), id),
            B::Append | B::Concat => self.extend(b == B::Append, arg(0), arg(1), id),
            B::AtAt => self.merge(args, [arg(0), arg(1)], id),
            B::ColonGt if all_static(&vals).is_none() => {
                self.on_arena(ArenaOp::Single, [arg(0), arg(1)], id)
            }
            B::ColonGt => self.folded(&vals, "a function of one key", id, |s, v| {
                ops::single::<_, OpError>(s.tree, &v[0], &v[1])
            }),
            B::SubSeq => self.sub_seq(arg(0), arg(1), arg(2), id),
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
            B::Nat | B::IntSet | B::Real | B::Strings | B::Seq => Err(unplanned(b, id)),
            B::JavaTime
            | B::TlcEval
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
            | B::BagMethod(_) => Err(unplanned(b, id)),
        }
    }

    /// AbstractGraphs validates both sets before looking up the endpoints.
    /// Growing the reachable subset of node for |node| rounds covers every
    /// simple path and excludes edges through vertices outside the graph.
    fn connected(
        &mut self,
        start: CoreVal,
        goal: CoreVal,
        graph: CoreVal,
        undirected: bool,
        mode: Mode,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let invalid = "AreConnectedIn expected a graph record with node and edge sets";
        let sort = sorts::of(&graph);
        let rows = sorts::rows(&sort);
        if rows.is_empty() {
            if matches!(sort, Sort::Dynamic)
                || matches!(sort, Sort::Function { dom, .. }
                    if matches!(*dom, Sort::Str | Sort::Symbol | Sort::Dynamic))
            {
                return unsupported_builtin("AreConnectedIn needs a known graph record", id);
            }
            return self.fail(FaultCause::ModuleError, invalid.into(), id);
        }
        let mut field = |name| {
            if rows
                .iter()
                .all(|row| !matches!(row.get(name), Some(Sort::Set(_) | Sort::Dynamic)))
            {
                return self.fail(FaultCause::ModuleError, invalid.into(), id);
            }
            if !rows
                .iter()
                .all(|row| matches!(row.get(name), Some(Sort::Set(_))))
            {
                return unsupported_builtin("AreConnectedIn needs two known set fields", id);
            }
            let key = CoreVal::Static(self.op(self.tree.str(self.ranked_name(name)?), id)?);
            let value = self.apply(graph.clone(), key, id)?;
            if !matches!(sorts::of(&value), Sort::Set(_)) {
                return unsupported_builtin("AreConnectedIn needs a known set element sort", id);
            }
            Ok(value)
        };
        let nodes = field("node")?;
        let edges = field("edge")?;
        let node = sorts::elem(&sorts::of(&nodes));
        if !comparison_is_total(&node, self.types) {
            return unsupported_builtin("AreConnectedIn may fail to normalize graph nodes", id);
        }
        let present = self.contains(start.clone(), nodes.clone(), id)?;
        let both = self.short(true, present, |s| {
            s.contains(goal.clone(), nodes.clone(), id)
        })?;
        self.short(true, both, |s| {
            let same = s.eq(start.clone(), goal.clone(), id)?;
            if s.most(&edges) == Some(0) {
                return Ok(same);
            }
            s.short(false, same, |s| {
                let edge = sorts::elem(&sorts::of(&edges));
                if !comparison_is_total(&edge, s.types) {
                    return unsupported_builtin(
                        "AreConnectedIn may fail to normalize graph edges",
                        id,
                    );
                }
                let ends = match (&edge, undirected) {
                    (Sort::Set(elem), true) | (Sort::Seq(elem), false) => vec![elem.as_ref()],
                    (Sort::Tuple(items), false) if items.len() == 2 => items.iter().collect(),
                    (Sort::Function { dom, range }, false) if **dom == Sort::Int => {
                        // Membership in the edge set also handles a function on 1..2.
                        vec![range.as_ref()]
                    }
                    _ => return Ok(s.bool(false)),
                };
                // TLC checks every parsed edge before searching. The pairwise
                // reachability walk can skip that work only if those checks cannot fault.
                if ends
                    .iter()
                    .any(|end| !comparison_is_total(&sorts::join(&node, end), s.types))
                {
                    return unsupported_builtin(
                        "AreConnectedIn may compare incompatible edge endpoints",
                        id,
                    );
                }
                let linked = |s: &mut Self, from, to| {
                    let pair = if undirected {
                        s.make_set(vec![from, to], id)?
                    } else {
                        s.make_seq(vec![from, to], id)?
                    };
                    s.contains(pair, edges.clone(), id)
                };
                // Init needs a static result when all arguments are already known.
                if mode == Mode::Init
                    && let (
                        CoreVal::Static(start),
                        CoreVal::Static(goal),
                        CoreVal::Static(nodes),
                        CoreVal::Static(_),
                    ) = (&start, &goal, &nodes, &edges)
                    && let Some(nodes) = members(nodes)
                {
                    use std::collections::{HashSet, VecDeque};

                    s.charge(nodes.len().saturating_mul(nodes.len()))?;
                    let mut reached = HashSet::from([start.clone()]);
                    let mut queue = VecDeque::from([start.clone()]);
                    while let Some(from) = queue.pop_front() {
                        let at_goal = s.eq(
                            CoreVal::Static(from.clone()),
                            CoreVal::Static(goal.clone()),
                            id,
                        )?;
                        if static_bool(&at_goal).expect("equality of static values") {
                            return Ok(s.bool(true));
                        }
                        for to in &nodes {
                            if !reached.contains(to) {
                                let linked = linked(
                                    s,
                                    CoreVal::Static(from.clone()),
                                    CoreVal::Static(to.clone()),
                                )?;
                                if static_bool(&linked).expect("membership of static values") {
                                    reached.insert(to.clone());
                                    queue.push_back(to.clone());
                                }
                            }
                        }
                    }
                    return Ok(s.bool(false));
                }
                let seed = s.make_set(vec![start], id)?;
                let (rounds, _) = s.plan(vec![Domain::Set(nodes.clone())]);
                let reached = s.fold_loop(seed, FoldSource::Members(rounds), id, |s, seen| {
                    let (bound, to) = s.bound(Domain::Set(nodes.clone()));
                    let sort = sorts::set(bound.sort.clone());
                    let plan = IterPlan {
                        bounds: vec![bound],
                    };
                    let body = s.looped(|s| {
                        s.block(|s| {
                            let known = s.contains(to.clone(), seen.clone(), id)?;
                            s.short(false, known, |s| {
                                s.test_members(false, Domain::Set(seen), |s, from| {
                                    linked(s, from, to)
                                })
                            })
                        })
                    })?;
                    s.produce(
                        SetSource::Comprehension {
                            kind: Collect::Filter,
                            plan,
                            body,
                        },
                        sort,
                        id,
                    )
                })?;
                s.contains(goal, reached, id)
            })
        })
    }

    /// Short-circuit over a domain without constructing a set of results.
    fn test_members(
        &mut self,
        all: bool,
        domain: Domain,
        test: impl FnOnce(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let (bound, item) = self.bound(domain);
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self.looped(|s| s.block(|s| test(s, item)))?;
        self.b.push(Stmt::quantifier(acc, all, plan, body));
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    fn is_prefix(&mut self, prefix: CoreVal, seq: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let p = sorts::of(&prefix);
        let q = sorts::of(&seq);
        if [&p, &q]
            .iter()
            .any(|s| matches!(s, Sort::Dynamic | Sort::Symbol))
        {
            return unsupported_builtin("IsPrefix needs known string or sequence kinds", id);
        }
        match (p == Sort::Str, q == Sort::Str) {
            (true, true) => self.string_prefix(&prefix, &seq, id),
            (false, false) => self.sequence_prefix(&prefix, &seq, id),
            _ => self.fail(
                FaultCause::ModuleError,
                "IsPrefix expected two sequences or two strings".into(),
                id,
            ),
        }
    }

    /// Strings are interned atoms. Compare their text at specialization time
    /// and emit only the matching pairs from the two finite domains.
    fn string_prefix(&mut self, prefix: &CoreVal, seq: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let p = self.shape(prefix);
        let q = self.shape(seq);
        let Some((ps, qs)) = self.shapes.list(p, 64).zip(self.shapes.list(q, 64)) else {
            return unsupported("IsPrefix on strings without a finite alphabet");
        };
        self.charge(ps.len() * qs.len())?;
        let mut result = self.bool(false);
        for x in ps {
            let Node::Str(a) = x.node() else { continue };
            for y in &qs {
                if let Node::Str(b) = y.node()
                    && b.as_str().starts_with(a.as_str())
                {
                    let left = self.eq(prefix.clone(), CoreVal::Static(x.clone()), id)?;
                    let right = self.eq(seq.clone(), CoreVal::Static(y.clone()), id)?;
                    let both = self.connect(true, left, right);
                    result = self.connect(false, result, both);
                }
            }
        }
        Ok(result)
    }

    fn sequence_prefix(
        &mut self,
        prefix: &CoreVal,
        seq: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let sequence_len = |s: &mut Self, v: &CoreVal| {
            let sort = sorts::of(v);
            if is_sequence(&sort) {
                s.length(v, id)
            } else if let Sort::Function { dom, .. } = sort {
                // A packed function need not have an arena handle. Its domain
                // is 1..n exactly when all n distinct keys lie in that range.
                let keys = s.domain(v.clone(), id)?;
                let (n, valid) = if let CoreVal::Static(set) = &keys
                    && let Some(xs) = members(set)
                {
                    let valid = xs.iter().enumerate().all(|(i, x)| {
                        matches!(x.node(), Node::Int(k) if usize::try_from(k) == Ok(i + 1))
                    });
                    (s.int(xs.len())?, s.bool(valid))
                } else {
                    let n = s.cardinality(keys.clone(), id)?;
                    let valid = if *dom == Sort::Int {
                        s.test_members(true, Domain::Set(keys), |s, key| {
                            let lo = s.compare(CoreBinOp::Le, s.int(1)?, key.clone(), id)?;
                            let hi = s.compare(CoreBinOp::Le, key, n.clone(), id)?;
                            Ok(s.connect(true, lo, hi))
                        })?
                    } else {
                        s.eq(n.clone(), s.int(0)?, id)?
                    };
                    (n, valid)
                };
                s.check(
                    valid,
                    FaultCause::ModuleError,
                    "IsPrefix expected a sequence".into(),
                    id,
                )?;
                Ok(n)
            } else {
                s.fail(
                    FaultCause::ModuleError,
                    "IsPrefix expected two sequences or two strings".into(),
                    id,
                )
            }
        };
        let n = sequence_len(self, prefix)?;
        let len = sequence_len(self, seq)?;
        let fits = self.compare(CoreBinOp::Le, n.clone(), len, id)?;
        self.short(true, fits, |s| {
            let same = |s: &mut Self, i: CoreVal| {
                let a = s.apply(prefix.clone(), i.clone(), id)?;
                let b = s.apply(seq.clone(), i, id)?;
                s.eq(a, b, id)
            };
            // Constant positions also preserve the individual sorts of a tuple.
            if let Some(count) = static_int(&n).filter(|&n| n <= 32) {
                let mut ok = s.bool(true);
                for i in 1..=count {
                    ok = s.short(true, ok, |s| same(s, CoreVal::Static(s.tree.int(i))))?;
                }
                return Ok(ok);
            }
            s.test_members(
                true,
                Domain::Interval {
                    lo: s.int(1)?,
                    hi: n,
                },
                same,
            )
        })
    }

    /// The Java override compares each field set as an image in its own right.
    pub(super) fn record_set_injective(
        &mut self,
        fields: &'a [(warpspec_sema::hir::Name, Expr)],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let mut images = Vec::with_capacity(fields.len());
        for (_, value) in fields {
            if self.form(st, value, env).reduces() != Some(true) {
                return unsupported_builtin("IsInjective on a record set with lazy fields", id);
            }
            images.push(self.value(value, env, st)?);
        }
        let sort = sorts::join_all(images.iter().map(sorts::of));
        if !comparison_is_total(&sort, self.types) {
            return unsupported_builtin(
                "IsInjective may compare incompatible record-set fields",
                id,
            );
        }
        self.pairwise_injective(&images, id)
    }

    pub(super) fn pairwise_injective(
        &mut self,
        images: &[CoreVal],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.charge(images.len().saturating_mul(images.len()))?;
        let mut ok = self.bool(true);
        for (i, a) in images.iter().enumerate() {
            for b in &images[i + 1..] {
                ok = self.short(true, ok, |s| {
                    let equal = s.eq(a.clone(), b.clone(), id)?;
                    Ok(s.not(equal))
                })?;
            }
        }
        Ok(ok)
    }

    /// A canonical function loses the original order of a merge and the
    /// distinction between tuple, interval and listed domains. TLC can sort
    /// the images or stop at the first repeated image, depending on that
    /// representation. Compile only when comparing images cannot fail.
    pub(super) fn is_injective(&mut self, f: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let sort = sorts::of(&f);
        // An empty set may have lost the element sort of a record set.
        let possible_record_set = matches!(&sort, Sort::Set(elem)
            if matches!(**elem, Sort::Bottom | Sort::Dynamic | Sort::Record(_) | Sort::Variants(_)));
        if sort == Sort::Dynamic || possible_record_set {
            return unsupported_builtin("IsInjective needs a known function or record set", id);
        }
        if !sort.is_function() {
            return self.fail(
                FaultCause::ModuleError,
                "IsInjective expected a function".into(),
                id,
            );
        }
        let image = sorts::apply(&sort);
        if !comparison_is_total(&image, self.types) {
            return unsupported_builtin("IsInjective may compare incompatible function images", id);
        }
        let different = |s: &mut Self, i, j| {
            let a = s.apply(f.clone(), i, id)?;
            let b = s.apply(f.clone(), j, id)?;
            let equal = s.eq(a, b, id)?;
            Ok(s.not(equal))
        };
        // Visit each pair once in position order for a variable-length sequence.
        if let CoreVal::Dynamic(_, Sort::Seq(_)) = &f {
            let n = self.length(&f, id)?;
            let one = self.int(1)?;
            let shape = self.shape(&f);
            if self.shapes.run(shape).1.is_some_and(|max| max <= 2) {
                if self.range_of(&n).hi.is_some_and(|max| max < 2) {
                    return Ok(self.bool(true));
                }
                let short = self.compare(CoreBinOp::Lt, n, self.int(2)?, id)?;
                return self.short(false, short, |s| different(s, one, s.int(2)?));
            }
            let last = self.arith(CoreBinOp::Sub, n.clone(), one.clone(), id)?;
            return self.test_members(
                true,
                Domain::Interval {
                    lo: one.clone(),
                    hi: last,
                },
                |s, i| {
                    let lo = s.arith(CoreBinOp::Add, i.clone(), one, id)?;
                    s.test_members(true, Domain::Interval { lo, hi: n }, |s, j| {
                        different(s, i, j)
                    })
                },
            );
        }
        let keys = self.domain(f.clone(), id)?;
        if let CoreVal::Static(d) = &keys
            && let Some(xs) = members(d)
            && xs.len() <= 16
        {
            let mut ok = self.bool(true);
            for (i, x) in xs.iter().enumerate() {
                for y in &xs[i + 1..] {
                    ok = self.short(true, ok, |s| {
                        different(s, CoreVal::Static(x.clone()), CoreVal::Static(y.clone()))
                    })?;
                }
            }
            return Ok(ok);
        }
        self.test_members(true, Domain::Set(keys.clone()), |s, i| {
            s.test_members(true, Domain::Set(keys), |s, j| {
                let same_key = s.eq(i.clone(), j.clone(), id)?;
                s.short(false, same_key, |s| different(s, i, j))
            })
        })
    }

    /// In UNION {f[x] : x \in S}, a local f == [x \in S |-> body] needs no
    /// membership test against S. The two references must name the very same
    /// binding in the defining frame, even when its lazy set form is unknown.
    fn union_operand(&mut self, a: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        if let ExprKind::SetMap(map, binds) = &a.kind
            && let [bind] = binds.as_slice()
            && !bind.tuple
            && let ExprKind::Local(domain) = bind.set.kind
            && let ExprKind::App(f, keys) = &map.kind
            && let [key] = keys.as_slice()
            && matches!(key.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 }))
            && let ExprKind::Local(LocalSlot { depth: 1, idx }) = f.kind
            && let Some(Bound::Let(def)) =
                env.as_ref().and_then(|frame| frame.slots.get(idx as usize))
            && def.params.is_empty()
            && !def.recursive
            && let ExprKind::FuncCons(params, body) = &def.body.kind
            && let [param] = params.as_slice()
            && !param.tuple
            && matches!(param.set.kind, ExprKind::Local(slot) if slot == domain)
            && !self.facts.effects.at(def.body.id()).any()
            && self.form(st, &bind.set, env).reduces().is_none()
        {
            let id = Some(a.id());
            let sets = self.bind_sets(binds, env, st, id)?;
            let listed = self.listed_contexts(st, binds, &sets, env, id)?;
            self.lists(listed, id)?;
            return self.collect_set(
                (Collect::Map, TupleWidth::Exact),
                (params, sets),
                body,
                env,
                st,
                id,
            );
        }
        self.value(a, env, st)
    }

    /// TLC's EvaluatingValue wraps errors evaluating the operand as core evaluator errors
    pub(super) fn tlc_eval(&mut self, operand: &'a Expr, env: &Env<'a>, st: &St) -> R<Evaluated> {
        // TLCEval evaluates a lexical constant in an empty context without a state.
        // a bound name gives TLC a real context even when its actual value is constant
        let bound = std::iter::successors(env.as_deref(), |f| f.next.as_deref())
            .any(|f| f.slots.iter().any(|slot| matches!(slot, Bound::Val(_))));
        let read = self.state_read(operand, env)?;
        if !bound && read == StateRead::Hidden {
            return unsupported("a TLCEval override that can hide a state read from SANY");
        }
        // keep fingerprint mode for VIEW keys (including symmetry and forced
        // entries), but wrap their checks at the site like any other operand
        let first = self.b.sites().len();
        let start = self.b.top_stmts().len();
        let result = self.raising(self.raising.caught(), |s| s.operand(operand, env, st));
        // ordinary demotion leaves undefined identifiers unchanged. only a
        // terminal raise can be replaced without changing the operand's branches
        let wraps = |site: &FaultSite| {
            matches!(
                site.fault().cause(),
                FaultCause::UndefinedIdent | FaultCause::ModuleError | FaultCause::AssertFalse
            )
        };
        if matches!(result, Err(Halt::Decline(_) | Halt::Halted(_))) {
            return result;
        }
        if (self.b.top_stmts().len() != start
            || matches!(result, Err(Halt::Fails(Fails::If { .. }))))
            && self.b.sites()[first..].iter().any(wraps)
        {
            return unsupported("a conditional error inside TLCEval");
        }
        if let Err(Halt::Fails(Fails::Raise(id))) = &result {
            let site = &self.b.sites()[usize::try_from(id.0).expect("site index fits usize")];
            if wraps(site) {
                return self.fail(FaultCause::EvalError, site.label.clone(), site.expr);
            }
        }
        let mut converted = result?.converted(read == StateRead::Visible);
        // Two lazy operands always build a SetCupValue. Its conversion appends
        // at most the entries counted by the union, even if TLC normalizes it.
        if matches!(converted.raw, RawEntries::Unknown)
            && let ExprKind::Builtin(BuiltinId::Union, args) = &operand.kind
            && args
                .iter()
                .all(|a| self.form(st, a, env).reduces() == Some(false))
        {
            converted.raw = self.entries.bound();
        }
        Ok(converted)
    }

    /// DOMAIN reads an unbuilt constructor's bound without forcing any entry
    fn function_domain(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(c) = self.selected_constructor(f, env, st)?
            && c.binds.len() == 1
        {
            // A receiver never needs to build an entry for DOMAIN. If the
            // name already holds a graph, its entries already succeeded.
            if self.target == FunctionTarget::KeepLazy
                || c.recursive
                || matches!(f.kind, ExprKind::App(..))
                || c.binds
                    .iter()
                    .any(|b| self.form(st, &b.set, &c.env).reduces() == Some(false))
            {
                let mut sets = self.bind_sets(c.binds, &c.env, st, id)?;
                return Ok(sets.remove(0));
            }
            if !c.fresh_at(f, env) && !self.func_kind(st, f, env).is_built() {
                let value = self.raising(self.raising.entry(), |s| s.value(f, env, st))?;
                return self.domain(value, id);
            }
        }
        if let ExprKind::If(test, yes, no) = &f.kind {
            let cond = self.truth(test, env, st, "an IF condition")?;
            return self.cond(
                cond,
                |s| s.function_domain(yes, env, st, id),
                |s| s.function_domain(no, env, st, id),
            );
        }
        let value = self.value(f, env, st)?;
        self.domain(value, id)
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
                false => ArenaOp::ModuleDomain,
            };
            self.on_arena(op, [given], id)?;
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

    /// `UNION sets`, which lists every member of each set in `sets`
    pub(super) fn union_of(
        &mut self,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let v = self.union_operand(sets, env, st)?;
        self.big_union(v, sets, env, st, id)
    }

    /// A lazy UNION can repeat both entire component sets and members within each one.
    fn big_union(
        &mut self,
        v: CoreVal,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let enumerated = self.form_scope(st).enumerated(self.input, sets, env);
        let distinct = enumerated || self.enumerates_distinct(st, sets, env);
        let listed_parts = enumerated || self.computed(st, sets, env);
        let previous = self.entries;
        let inner = |n| {
            if listed_parts {
                n
            } else {
                previous.including(n)
            }
        };
        let product = |(n, m)| {
            let outer = if distinct { n } else { previous.including(n) };
            outer.checked_mul(inner(m))
        };
        let charge = |s: &mut Self, listed| {
            if enumerated {
                s.lists(listed, id)
            } else {
                s.lists_lazy(listed, id)
            }
        };
        let (value, listed) = match v {
            CoreVal::Static(s) => {
                let listed = if let Node::Set(parts) = s.node() {
                    let mut sizes = parts.iter().map(|part| match part.node() {
                        Node::Set(xs) => Some(xs.len() as u64),
                        Node::Bool(_)
                        | Node::Int(_)
                        | Node::Str(_)
                        | Node::Model(_)
                        | Node::Seq(_)
                        | Node::Rec(_)
                        | Node::Fun(_) => None,
                    });
                    if distinct {
                        sizes.try_fold(0u64, |sum, n| sum.checked_add(inner(n?)))
                    } else {
                        sizes
                            .try_fold(0u64, |max, n| Some(max.max(n?)))
                            .and_then(|largest| product((parts.len() as u64, largest)))
                    }
                } else {
                    None
                };
                charge(self, listed)?;
                let r = ops::big_union::<_, OpError>(self.tree, &s);
                (CoreVal::Static(self.op(r, id)?), listed)
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_))
                if matches!(sorts::elem(&sorts::of(&v)), Sort::Set(_)) =>
            {
                let shape = self.shape(&v);
                let member = self.shapes.elem(shape);
                let listed = (self.capacity(shape))
                    .zip(self.capacity(member))
                    .and_then(|(n, m)| product((u64::from(n), u64::from(m))));
                charge(self, listed)?;
                let sort = sorts::elem(&sorts::of(&v));
                (self.produce(SetSource::Flatten(v), sort, id)?, listed)
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => {
                let outer = self.listed_most(&v, id)?;
                let all = self.on_arena(ArenaOp::Flatten, [v], id)?;
                let each = self.listed_most(&all, id)?;
                let listed = outer.zip(each).and_then(product);
                charge(self, listed)?;
                (all, listed)
            }
            CoreVal::Dynamic(..) => {
                return unsupported("UNION of a value other than a set of sets");
            }
        };
        Ok(Evaluated::bounded(value, listed.filter(|_| enumerated)).reducible(enumerated))
    }

    /// Bind the Java operands exactly once, including arguments the body never reads
    pub(super) fn fold(
        &mut self,
        method: FoldMethod,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        site: ExprId,
    ) -> R<Evaluated> {
        let id = Some(site);
        let [op, rest @ ..] = args else {
            return unsupported("a fold without an operator");
        };
        let values = rest
            .iter()
            .map(|a| self.operand(a, env, st))
            .collect::<R<Vec<_>>>()?;
        let (Some((base, input, keys)), Some((_, source, _))) =
            (method.operands(&values), method.operands(rest))
        else {
            return unsupported("invalid fold arity");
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

    pub(super) fn bag_count(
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
    pub(super) fn fold_loop(
        &mut self,
        seed: CoreVal,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let folded = self.fold_steps(seed.into(), source, id, |s, acc| {
            f(s, acc.value).map(Evaluated::from)
        })?;
        Ok(folded.value)
    }

    /// A fold whose body `f` runs per member of `source`. The body is specialized on wider
    /// accumulators, and on ones that may repeat more entries, until it gives back no more than
    /// it took
    fn fold_steps(
        &mut self,
        seed: Evaluated,
        source: FoldSource,
        id: Option<ExprId>,
        f: impl Fn(&mut Self, Evaluated) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let mut held = Held {
            repeats: seed.repeats(),
            reduces: seed.reduces,
            func: seed.func,
            sort: sorts::of(&seed.value),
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
                return unsupported("a fold whose accumulator has values of different shapes");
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
        super::too_large("a fold's accumulator", None, id)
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
            return unsupported("a fold body wider than its accumulator");
        }
        self.b.push(Stmt::Fold {
            acc,
            plan: FoldPlan::Value { sort, seed, source },
            body,
        });
        Ok(held.entries(value))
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

    pub(super) fn require_effects(&self) -> R<()> {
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
        Ok(())
    }

    /// Writes an ordered effect where the walk stands
    fn effect(&mut self, effect: Effect) -> R<()> {
        self.require_effects()?;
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
        if static_bool(&ok) == Some(true) {
            return Ok(self.bool(true));
        }
        self.printable(msg)?;
        let text = match msg {
            CoreVal::Static(c) => static_str(c).unwrap_or_else(|| to_tlc_string(&Reader, c)),
            // the message TLC prints is the value, which no check label can hold
            CoreVal::Dynamic(..) => {
                return unsupported("an Assert whose message is known only at run time");
            }
        };
        // TLC.Assert accepts only Boolean TRUE. A value of another kind raises
        // the same assertion with the same message as FALSE
        let ok = if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic)) && self.has_arena() {
            self.of_kind(ok, Sort::Bool, (FaultCause::AssertFalse, text.clone()), id)
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom)) {
            return unsupported("an Assert condition whose shape varies across states");
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Bool)) {
            ok
        } else {
            return self.fail(FaultCause::AssertFalse, text, id);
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
        match (&self.regs, &value) {
            (Some(_), CoreVal::Static(v)) => {
                self.effect(Effect::WriteRegister {
                    key: reg.clone(),
                    value: value.clone(),
                })?;
                let regs = self.regs.as_mut().expect("Init register write");
                let previous = regs.insert(reg.clone(), Ok(v.clone()));
                if let Some(log) = &mut self.changes {
                    log.registers.push((reg, previous));
                }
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
            (None, _) => self.effect(Effect::WriteRegister { key: reg, value })?,
        }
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
        self.op(r, id).map(CoreVal::Static)
    }

    /// `f @@ g`, whose keys TLC lists into a growing vector: each of `f`, then each `f` lacks.
    /// Where the two together may pass `-maxSetSize`, TLC may reach that before it compares
    /// keys that fail
    fn merge(&mut self, args: &'a [Expr], [f, g]: [CoreVal; 2], id: Option<ExprId>) -> R<CoreVal> {
        let limit = self.vector_limit();
        if let (CoreVal::Static(left), CoreVal::Static(right)) = (&f, &g) {
            let size = |v: &CanonValue| {
                let keys = ops::domain::<_, OpError>(self.tree, v).ok()?;
                members(&keys).map(|xs| xs.len() as u64)
            };
            let most = size(left).zip(size(right)).map(|(n, m)| n + m);
            if most.is_some_and(|n| n > limit) {
                let merged = ops::merge_fcn::<_, OpError>(self.tree, left, right).ok();
                let entries = merged.as_ref().and_then(size);
                if entries.is_none_or(|n| n > limit) {
                    return Err(DeclineReason::UnboundedSet {
                        expr: id,
                        entries,
                        limit,
                    }
                    .into());
                }
            }
            return self.folded(&[f, g], "a merge of functions", id, |s, v| {
                ops::merge_fcn::<_, OpError>(s.tree, &v[0], &v[1])
            });
        }
        let Some(entries) = self.merged_most(args, [&f, &g], id)? else {
            return self.on_arena(ArenaOp::Merge, [f, g], id);
        };
        let max = self.int(usize::try_from(limit).unwrap_or(usize::MAX))?;
        let fits = self.compare(CoreBinOp::Le, entries, max, id)?;
        self.cond(
            fits,
            |s| s.on_arena(ArenaOp::Merge, [f.clone(), g.clone()], id),
            |s| {
                let merged = s.on_arena_or_trap(ArenaOp::Merge, [f.clone(), g.clone()], id)?;
                let keys = s.domain(merged.clone(), id)?;
                s.check_keys(&keys, id)?;
                Ok(merged)
            },
        )
    }

    /// The keys of `f` and of `g` counted together, none where that is certainly within
    /// `-maxSetSize`
    fn merged_most(
        &mut self,
        args: &'a [Expr],
        operands: [&CoreVal; 2],
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let limit = self.vector_limit();
        let written: Vec<_> = args.iter().map(|e| self.written_keys(e)).collect();
        if limit > i32::MAX as u64
            || written
                .iter()
                .copied()
                .sum::<Option<u64>>()
                .is_some_and(|n| n <= limit)
        {
            return Ok(None);
        }
        let mut most = Some(0u64);
        let mut entries = self.int(0)?;
        for (written, v) in written.into_iter().zip(operands) {
            let (n, count) = match written {
                Some(n) => (Some(n), self.int(usize::try_from(n).unwrap_or(usize::MAX))?),
                None => {
                    let keys = match sorts::of(v) {
                        Sort::Dynamic => self.on_arena(ArenaOp::ModuleDomain, [v.clone()], id)?,
                        sort if sort.is_function() => self.domain(v.clone(), id)?,
                        // the merge itself raises TLC's error
                        Sort::Bottom
                        | Sort::Bool
                        | Sort::Int
                        | Sort::Str
                        | Sort::Model
                        | Sort::Symbol
                        | Sort::Set(_)
                        | Sort::Seq(_)
                        | Sort::Tuple(_)
                        | Sort::Record(_)
                        | Sort::Variants(_)
                        | Sort::Function { .. } => return Ok(None),
                    };
                    (self.most(&keys).map(u64::from), self.set_count(&keys, id)?)
                }
            };
            most = most.zip(n).and_then(|(m, n)| m.checked_add(n));
            entries = self.arith(CoreBinOp::Add, entries, count, id)?;
        }
        Ok(most.is_none_or(|n| n > limit).then_some(entries))
    }

    /// The most keys `e` has as a chain of `:>` and `@@`
    fn written_keys(&self, e: &'a Expr) -> Option<u64> {
        match application(self.input, e, Entry::Value) {
            Ok(Application::Builtin(BuiltinId::ColonGt, [_, _])) => Some(1),
            Ok(Application::Builtin(BuiltinId::AtAt, [l, r])) => {
                self.written_keys(l)?.checked_add(self.written_keys(r)?)
            }
            _ => None,
        }
    }

    pub(super) fn static_power(&mut self, set: &CanonValue, id: Option<ExprId>) -> R<CanonValue> {
        let width = self.set_members(set, id)?.len();
        if width > 16 {
            return super::too_large("SUBSET of a set", Some(width), id);
        }
        self.op(ops::subset::<_, OpError>(self.tree, set), id)
    }

    pub(super) fn is_empty_set(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match v {
            CoreVal::Static(c) => Ok(self.bool(matches!(c.node(), Node::Set(xs) if xs.is_empty()))),
            CoreVal::Dynamic(_, Sort::Set(_)) => {
                let n = self.bind(CoreExpr::Unary(CoreUnOp::Card, v.clone()), Sort::Int);
                let zero = CoreVal::Static(self.tree.int(0));
                self.eq(n, zero, id)
            }
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
                self.on_arena(ArenaOp::IsEmptySet, [v.clone(), empty], id)
            }
            CoreVal::Dynamic(..) => Ok(self.bool(false)),
        }
    }

    pub(super) fn set_op(
        &mut self,
        op: SetOp,
        a: CoreVal,
        b: CoreVal,
        reduces: [bool; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.combined(op, [a, b], reduces, Listing::Counted, id)
    }

    pub(super) fn canonical_set_op(
        &mut self,
        op: SetOp,
        a: CoreVal,
        b: CoreVal,
        reduces: [bool; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.combined(op, [a, b], reduces, Listing::Settled, id)
    }

    /// Stops a run whose operands have more members than TLC may list
    fn count_operands(
        &mut self,
        op: SetOp,
        [a, b]: [&CoreVal; 2],
        reduces: [bool; 2],
        listing: Listing,
        id: Option<ExprId>,
    ) -> R<()> {
        match listing {
            Listing::Settled => return Ok(()),
            Listing::Counted => {}
        }
        let (n, m) = (self.listed_most(a, id)?, self.listed_most(b, id)?);
        let [n, m] = std::array::from_fn(|i| {
            [n, m][i].map(|size| {
                if reduces[i] {
                    size
                } else {
                    self.entries.including(size)
                }
            })
        });
        let listed = match op {
            SetOp::Union => n.zip(m).and_then(|(n, m)| n.checked_add(m)),
            SetOp::Intersect | SetOp::Difference => n,
        };
        if reduces == [true, true] {
            self.lists(listed, id)
        } else {
            self.lists_lazy(listed, id)
        }
    }

    fn combined(
        &mut self,
        op: SetOp,
        [a, b]: [CoreVal; 2],
        reduces: [bool; 2],
        listing: Listing,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC's Reducible (SetEnumValue / IntervalValue) cup/cap/diff short-circuit on empty
        // sets without inspecting the other operand (`{} \cup 3 = 3`, `3 \cup {} = 3`,
        // `{} \cap 3 = {}`, `3 \cap {} = {}`, `{} \ 3 = {}`; `3 \ {}` still fails with TLC's
        // core error). Lazy empty sets (`[{1} -> {}]`, `{} \X {1}`, `[a : {}]`, ...) do not
        // short-circuit, so only take the empty-set shortcut when the empty side is proven
        // Reducible (`SetClass::reduces() == Some(true)`).
        let is_static_empty = |v: &CoreVal| matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()));
        let static_a_empty = reduces[0] && is_static_empty(&a);
        let static_b_empty = reduces[1] && is_static_empty(&b);
        match op {
            SetOp::Union if static_a_empty => return Ok(b),
            SetOp::Union if static_b_empty => return Ok(a),
            SetOp::Intersect if static_a_empty => return Ok(a),
            SetOp::Intersect if static_b_empty => return Ok(b),
            SetOp::Difference if static_a_empty => return Ok(a),
            SetOp::Union | SetOp::Intersect | SetOp::Difference => {}
        }
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            self.count_operands(op, [&a, &b], reduces, listing, id)?;
            let r = match op {
                SetOp::Union => ops::union::<_, OpError>(self.tree, x, y),
                SetOp::Intersect => ops::intersect::<_, OpError>(self.tree, x, y),
                SetOp::Difference => ops::diff::<_, OpError>(self.tree, x, y),
            };
            return self.op(r, id).map(CoreVal::Static);
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        let sort = sorts::join(&sa, &sb);
        let sets = [&sa, &sb].map(|s| matches!(s, Sort::Set(_) | Sort::Dynamic));
        if self.has_arena()
            && (sets != [true, true]
                || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types))
        {
            let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
            let combine = |s: &mut Self| {
                s.count_operands(op, [&a, &b], reduces, listing, id)?;
                s.on_arena(ArenaOp::Combine(op), [a.clone(), b.clone()], id)
            };
            let a_empty = match reduces[0] {
                true => self.is_empty_set(&a, id)?,
                false => self.bool(false),
            };
            return match op {
                SetOp::Union => self.cond(
                    a_empty,
                    |_| Ok(b.clone()),
                    |s| {
                        let b_empty = match reduces[1] {
                            true => s.is_empty_set(&b, id)?,
                            false => s.bool(false),
                        };
                        s.cond(b_empty, |_| Ok(a.clone()), combine)
                    },
                ),
                SetOp::Intersect => self.cond(
                    a_empty,
                    |_| Ok(empty.clone()),
                    |s| {
                        let b_empty = match reduces[1] {
                            true => s.is_empty_set(&b, id)?,
                            false => s.bool(false),
                        };
                        s.cond(b_empty, |_| Ok(empty.clone()), combine)
                    },
                ),
                SetOp::Difference => self.cond(a_empty, |_| Ok(empty.clone()), combine),
            };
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
        self.count_operands(op, [&a, &b], reduces, listing, id)?;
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
            return self.op(r, id).map(CoreVal::Static);
        }
        let ss = sorts::of(&s);
        if matches!(ss, Sort::Dynamic | Sort::Symbol) {
            let op = if head { ArenaOp::Head } else { ArenaOp::Tail };
            return self.on_arena(op, [s], id);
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
                let m = ops::as_int_in(s.tree, &v[1], "SubSeq", OpErrorClass::Module)
                    .map_err(OpError::Tlc)?;
                let n = ops::as_int_in(s.tree, &v[2], "SubSeq", OpErrorClass::Module)
                    .map_err(OpError::Tlc)?;
                ops::subseq::<_, OpError>(s.tree, &v[0], i64::from(m), i64::from(n))
            });
        }
        let [s, m, n] = vals;
        if matches!(sorts::of(&s), Sort::Dynamic | Sort::Symbol) {
            let m = self.integer(m, FaultCause::ModuleError, id)?;
            let n = self.integer(n, FaultCause::ModuleError, id)?;
            return self.on_arena(ArenaOp::SubSeq, [s, m, n], id);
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
            return self.span(lo.into(), hi.into(), id).map(CoreVal::Static);
        }
        let (a, b) = (self.range_of(&lo), self.range_of(&hi));
        let (least, most) = match (a.lo, b.hi) {
            (Some(l), Some(h)) if h < l => {
                return self.op(self.tree.set(Vec::new()), id).map(CoreVal::Static);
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
        let domain = CoreVal::Static(self.span(least, most, id)?);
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
    pub(super) fn span(&mut self, lo: i64, hi: i64, id: Option<ExprId>) -> R<CanonValue> {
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
        self.op(self.tree.set(xs), id)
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
            let added = if append {
                Ok(1)
            } else {
                ops::len(self.tree, q)
            };
            // doubling a constant a few times over fills memory. an operand that has no
            // length fails below
            if let (Ok(n), Ok(added)) = (ops::len(self.tree, p), added)
                && n + added > super::MAX_UNROLL
            {
                return super::too_large("a sequence", Some(n + added), id);
            }
            let r = if append {
                ops::append::<_, OpError>(self.tree, p, q)
            } else {
                ops::concat::<_, OpError>(self.tree, p, q)
            };
            return self.op(r, id).map(CoreVal::Static);
        }
        let (sx, sy) = (sorts::of(&x), sorts::of(&y));
        if matches!(sx, Sort::Dynamic | Sort::Symbol)
            || (!append && matches!(sy, Sort::Dynamic | Sort::Symbol))
        {
            let op = if append {
                ArenaOp::Append
            } else {
                ArenaOp::Concat
            };
            return self.on_arena(op, [x, y], id);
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
                | CoreBinOp::Bit(_)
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
fn arity(b: BuiltinId, args: &[Expr]) -> Option<usize> {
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
        | B::BagMethod(_) => return None,
        B::Java(method)
            if matches!(
                method,
                JavaNative::IsPrefix
                    | JavaNative::IsInjective
                    | JavaNative::AreConnectedIn
                    | JavaNative::UndirectedAreConnectedIn
            ) || BitCall::of(b, args).is_some() =>
        {
            method.id().operator().arity
        }
        B::Java(_) => return None,
    })
}

/// A Symbol sort can include both strings and typed model values.
fn comparison_is_total(sort: &Sort, types: ModelTypes) -> bool {
    comparable(sort, sort, types) && !(types.typed() && sorts::contains(sort, &Sort::Symbol))
}

fn unsupported_builtin<T>(why: &str, id: Option<ExprId>) -> R<T> {
    Err(Halt::Decline(super::Doubt {
        trap: Some((TrapReason::UnsupportedBuiltin, id)),
        reason: DeclineReason::UnsupportedFeature { why: why.into() },
    }))
}

/// Whether a value of sort `s` is a sequence whose length a run-time `Len` reads
fn is_sequence(s: &Sort) -> bool {
    matches!(s, Sort::Seq(_) | Sort::Tuple(_))
}

/// Whether a value of sort `s` may hold a set anywhere, or a value of varying shape that may
pub(super) fn holds_set(s: &Sort) -> bool {
    match s {
        Sort::Set(_) | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => false,
        Sort::Seq(e) => holds_set(e),
        Sort::Tuple(xs) => xs.iter().any(holds_set),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(holds_set)),
        Sort::Record(fs) => fs.values().any(holds_set),
        Sort::Function { dom, range } => holds_set(dom) || holds_set(range),
    }
}
