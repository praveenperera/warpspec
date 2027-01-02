//! The built-in operators of the standard modules: computed by `warpspec_value::canon::ops`
//! where every operand is known, otherwise written as ANF nodes behind the explicit checks TLC
//! makes (a zero divisor, an overflow past 32 bits, `Head` of `<<>>`), and the TLC module's
//! effects as ordered [`Effect`]s
//!
//! Every argument is evaluated first, in order, as TLC evaluates the arguments of an operator
//! its Java code implements. Integer division, remainder and exponentiation on known operands
//! come from `warpspec_value::integer`, the one owner the interpreter also uses

#![deny(clippy::wildcard_enum_match_arm)]

mod arithmetic;
mod effects;
mod fold;
mod injective;
mod search;
mod sequence;
mod union;

use crate::pipeline::DeclineRule;
pub(super) use arithmetic::LISTED_POWER;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, JavaNative};
use warpspec_sema::overrides::BagCheck;
use warpspec_value::canon::{CanonValue, Node, OpError, ops};
use warpspec_value::integer::Division;

use super::bags::Combine;
use super::env::Env;
use super::operand::Reads;
use super::value::{Demand, all_static, comparable, is_always_set};
use super::varying::{ModelTypes, NO_SET};
use super::{
    Halt, Mode, R, Spec, St, is_set, members, sorts, static_bool, static_int, unsupported,
};
use crate::pipeline::admission::Decline;
use crate::pipeline::analysis::{
    BagCall, BitCall, FoldMethod, SearchCall, SetClass, unplanned_builtin,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, Effect, FoldSource, IterPlan,
    SetSource, Sort, Stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Whether a set operation still has to count the members of its operands
#[derive(Clone, Copy)]
enum Listing {
    Counted,
    Settled,
}

fn unplanned(b: BuiltinId, id: Option<ExprId>) -> Halt {
    Halt::Decline(Decline::path_at(
        TrapReason::UnsupportedBuiltin,
        id,
        DeclineRule::UnprovenOperation.with_detail(unplanned_builtin(b)),
    ))
}

/// `e` under its label, where it has one
fn unlabeled(e: &Expr) -> &Expr {
    if let ExprKind::Label(x) = &e.kind {
        x
    } else {
        e
    }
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
        if let Some(call) = SearchCall::of(b, args) {
            return self.search(call, env, st, id);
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
        if let (B::BagMethod(BagCheck::Subset), [a, b, _]) = (b, args) {
            return self.combine_bags(Combine::Subset, [a, b], env, st, id);
        }
        if let Some(call) = BagCall::of(b, args) {
            return self.bag_query(call, env, st, id);
        }
        if let (B::Domain, [operand]) = (b, args) {
            return self.function_domain(operand, env, st, Demand::Value, id);
        }
        if let (B::Java(JavaNative::IsInjective), [operand]) = (b, args) {
            let held = self.held(st, operand, env);
            return self.value_by(operand, env, st, Demand::Injectivity(e.id(), held));
        }
        if let (B::Permutations, [set]) = (b, args) {
            return self.permutations(set, env, st, id);
        }
        if let (B::IsFiniteSet, [set]) = (b, args)
            && let Some(finite) = self.finite_lazy(set, env, st, e)?
        {
            return Ok(finite);
        }
        if let (B::Cardinality, [set]) = (b, args)
            && let Some(one) = self.one_function(set, env, st)?
        {
            return Ok(one);
        }
        if arity(b, args) != Some(args.len()) {
            return Err(unplanned(b, id));
        }
        if let (B::Cardinality, [set]) = (b, args)
            && let Some(count) = self.unlisted_count(set, env, st, e)?
        {
            return Ok(count);
        }
        // a subset test against a set TLC may not hold reduced, an interval, or of a set TLC
        // lists in an order of its own, walks the left set's members one at a time in TLC's order through
        // the single SetForm owner
        if let (B::Subseteq, [left, right]) = (b, args) {
            if let Some(inside) = self.wide_subset_of((left, env), (right, env), st, id)? {
                return Ok(inside);
            }
            let right_class = self.form(st, right, env);
            if right_class.reduces() != Some(true)
                || right_class == SetClass::Interval
                || !self.form(st, left, env).lists_canonically()
                || self.may_stay_lazy(right, env, st)?
            {
                return self.subset_of(left, right, env, st, id);
            }
        }
        let mut vals = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let val = if b == B::BigUnion {
                self.union_operand(a, env, st, Demand::Value)?
            } else if b == B::Cardinality || self.converts_operand(b, i, args, st) {
                self.value_by(a, env, st, Demand::Normalized)?
            } else if b == B::Subseteq && i == 0 {
                match self.or_declined(|s| s.listed(a, env, st))? {
                    Some(left) => left,
                    None => return self.subset_of(a, &args[1], env, st, id),
                }
            } else {
                self.value(a, env, st)?
            };
            vals.push(val);
        }
        self.builtin_of(b, args, vals, env, st, id)
    }

    /// Whether TLC takes operand `i` of `b` for a sequence, converting a function, and nothing an
    /// operand after it raises comes first
    fn converts_operand(&self, b: BuiltinId, i: usize, args: &'a [Expr], st: &St) -> bool {
        let sequence = match i {
            0 => matches!(
                b,
                BuiltinId::Len
                    | BuiltinId::Head
                    | BuiltinId::Tail
                    | BuiltinId::Append
                    | BuiltinId::Concat
                    | BuiltinId::SubSeq
            ),
            _ => b == BuiltinId::Concat,
        };
        sequence && args[i + 1..].iter().all(|x| self.quiet(x, st))
    }

    /// `SUBSET set`: TLC constructs a lazy `SubsetValue` without checking whether `set` is a
    /// set until an operation lists or tests it, so an unlisted non-set traps rather than
    /// raising TLC's enumeration error. `SubsetValue.isEmpty()` returns `false` without
    /// inspecting `set`, so `Demand::SameKind` also keeps it unlisted
    pub(super) fn power_of(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if d.is_evaluated() {
            self.value_by(set, env, st, Demand::Evaluated)?;
            return self.discarded_set(id);
        }
        // TLC sorts the set before it lists its subsets
        let sub_demand = match d.lists() {
            true => Demand::Sorted,
            false => Demand::Value,
        };
        let v = self.value_by(set, env, st, sub_demand)?;
        let is_set = self.is_set(&v, id)?;
        self.kept_at_once(is_set, sub_demand, id)?;
        match v {
            CoreVal::Static(s) => self.static_power(&s, id).map(CoreVal::Static),
            v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                if self.most(&v).is_none_or(|n| n >= 31) {
                    return unsupported(
                        DeclineRule::LoweringCapacityLimit,
                        "a powerset whose size may exceed a signed 32-bit count",
                    );
                }
                let sort = Sort::Set(Box::new(sorts::of(&v)));
                self.produce(SetSource::Power(v), sort, id)
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_power(v, id),
            CoreVal::Dynamic(..) => unsupported(DeclineRule::OperandSort, "SUBSET of a non-set"),
        }
    }

    /// `Len(s)`: when `s` is a literal tuple, TLC builds a `TupleValue` without listing any
    /// lazy sets in its elements and returns its arity
    pub(super) fn len_of(
        &mut self,
        operand: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let inner = unlabeled(operand);
        if let ExprKind::Tuple(xs) = &inner.kind {
            for x in xs {
                self.value_by(x, env, st, Demand::Evaluated)?;
            }
            return self.int(xs.len());
        }
        if is_always_set(inner) || kept_by(inner).is_some() {
            let mut listed = Vec::new();
            self.printed_operands(inner, env, st, &mut listed)?;
            for v in &listed {
                self.sort_whole(v)?;
            }
            return self.fail(
                FaultCause::ModuleError,
                "Attempted to apply Len to a non-sequence".into(),
                id,
            );
        }
        let v = self.value_by(operand, env, st, Demand::Normalized)?;
        self.length_of(v, id)
    }

    /// Adds to `listed` the values TLC lists to print the set `e`. It prints a set it keeps by
    /// its operands, such as `[S -> T]`, without reading whether they are sets
    fn printed_operands(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        listed: &mut Vec<CoreVal>,
    ) -> R<()> {
        let inner = unlabeled(e);
        if let Some(operands) = kept_by(inner) {
            return (operands.into_iter())
                .try_for_each(|x| self.printed_operands(x, env, st, listed));
        }
        let demand = match is_always_set(inner) {
            true => Demand::Normalized,
            false => Demand::Value,
        };
        listed.push(self.value_by(inner, env, st, demand)?);
        Ok(())
    }

    fn length_of(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match v {
            CoreVal::Static(_) => self.length(&v, id),
            CoreVal::Dynamic(..) => self.sequence_len(&v, Reads::TupleOrString, "Len", id),
        }
    }

    /// `IsFiniteSet(v)` of a value that is not one of TLC's infinite sets. TLC takes a tuple, a
    /// record and a function it listed for finite, and fails on a function it keeps lazily
    fn is_finite(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match (v, sorts::of(v)) {
            (CoreVal::Static(s), _) if is_set(s) => Ok(self.bool(true)),
            _ if sorts::kind_of(v) == Some(sorts::Kind::Function) => unsupported(
                DeclineRule::LazyValue,
                "IsFiniteSet of a function, which TLC tells by the form it holds",
            ),
            (CoreVal::Dynamic(..), Sort::Set(_)) => Ok(self.bool(true)),
            (CoreVal::Dynamic(..), Sort::Dynamic) => {
                let is_set = self.is_set(v, id)?;
                self.trap_unless(
                    is_set,
                    TrapReason::Unsupported,
                    "IsFiniteSet of a value that is no set",
                    id,
                )?;
                Ok(self.bool(true))
            }
            (CoreVal::Dynamic(..), Sort::Bottom) => self.no_value("IsFiniteSet", id),
            _ => self.fail(
                FaultCause::EvalError,
                "Attempted to check if a value that is no set is a finite set".into(),
                id,
            ),
        }
    }

    /// `Permutations(set)`, which has a plan only for the empty set. TLC lists and sorts the set
    /// before it permutes it
    fn permutations(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let v = self.value_by(set, env, st, Demand::Normalized)?;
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
                let members = sorts.map(|sort| sorts::elem(&sort));
                match comparable(&members[0], &members[1], self.types) {
                    true => self.subseteq(arg(0), arg(1), id),
                    false => self.holding(args, env, st, |s| s.subseteq(arg(0), arg(1), id)),
                }
            }
            B::Subset => unreachable!("handled by power_of"),
            B::BigUnion => self
                .big_union(arg(0), &args[0], env, st, Demand::Value, id)
                .map(|v| v.value),
            B::Domain => self.domain(arg(0), id),
            B::Cardinality => match arg(0) {
                v @ CoreVal::Static(_) if !self.always_a_set(&v) => {
                    self.fail_printed(&v, NO_SET.into(), id)
                }
                CoreVal::Static(s) => {
                    let n = ops::cardinality(self.tree, &s);
                    let n = self.op(n, id)?;
                    let Ok(n) = i32::try_from(n) else {
                        return unsupported(
                            DeclineRule::LoweringCapacityLimit,
                            "a cardinality past 32 bits",
                        );
                    };
                    Ok(CoreVal::Static(self.tree.int(n)))
                }
                v @ CoreVal::Dynamic(_, Sort::Set(_) | Sort::Dynamic) => self.cardinality(v, id),
                v @ CoreVal::Dynamic(
                    _,
                    Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Symbol
                    | Sort::Model
                    | Sort::Seq(_)
                    | Sort::Tuple(_)
                    | Sort::Record(_)
                    | Sort::Variants(_)
                    | Sort::Function { .. },
                ) => self.fail_printed(&v, NO_SET.into(), id),
                CoreVal::Dynamic(_, Sort::Bottom) => unsupported(
                    DeclineRule::OperandSort,
                    "Cardinality of a value with no sort",
                ),
            },
            B::IsFiniteSet => self.is_finite(&arg(0), id),
            B::Len => self.length_of(arg(0), id),
            B::Head | B::Tail => self.head_tail(b == B::Head, arg(0), id),
            B::Append | B::Concat => self.extend(b == B::Append, arg(0), arg(1), id),
            B::AtAt => self.merge(args, [arg(0), arg(1)], env, st, id),
            B::ColonGt if all_static(&vals).is_none() => {
                match self.packed_single(&arg(0), &arg(1), id)? {
                    Some(f) => Ok(f),
                    None => self.on_arena(ArenaOp::Single, [arg(0), arg(1)], id),
                }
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
                return unsupported_builtin(
                    DeclineRule::RuntimeOperand,
                    "AreConnectedIn needs a known graph record",
                    id,
                );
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
                return unsupported_builtin(
                    DeclineRule::RuntimeOperand,
                    "AreConnectedIn needs two known set fields",
                    id,
                );
            }
            let key = CoreVal::Static(self.op(self.tree.str(self.ranked_name(name)?), id)?);
            let value = self.apply(graph.clone(), key, id)?;
            if !matches!(sorts::of(&value), Sort::Set(_)) {
                return unsupported_builtin(
                    DeclineRule::RuntimeOperand,
                    "AreConnectedIn needs a known set element sort",
                    id,
                );
            }
            Ok(value)
        };
        let nodes = field("node")?;
        let edges = field("edge")?;
        let node = sorts::elem(&sorts::of(&nodes));
        if !comparison_is_total(&node, self.types) {
            return unsupported_builtin(
                DeclineRule::IncomparableOperands,
                "AreConnectedIn may fail to normalize graph nodes",
                id,
            );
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
                        DeclineRule::IncomparableOperands,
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
                        DeclineRule::IncomparableOperands,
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
                            if reached.contains(to) {
                                continue;
                            }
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
                    let reachable = |s: &mut Self| {
                        let known = s.contains(to.clone(), seen.clone(), id)?;
                        s.short(false, known, |s| {
                            s.test_members(false, Domain::Set(seen), |s, from| linked(s, from, to))
                        })
                    };
                    let body = s.looped(|s| s.block(reachable))?;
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
    pub(super) fn test_members(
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

    /// DOMAIN reads an unbuilt constructor's bound without forcing any entry, and rejects
    /// syntactic sets without listing their operands
    pub(super) fn function_domain(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if is_always_set(f) {
            self.value_by(f, env, st, Demand::Evaluated)?;
            return self.fail(
                FaultCause::EvalError,
                "Attempted to apply the operator DOMAIN to a non-function".into(),
                id,
            );
        }
        if let Some(c) = self.selected_constructor(f, env, st)?
            && c.binds.len() == 1
        {
            let class = self.value_class(st, &c.binds[0].set, &c.env);
            // A receiver never needs to build an entry for DOMAIN. If the
            // name already holds a graph, its entries already succeeded.
            if self.target == FunctionTarget::KeepLazy
                || c.recursive
                || matches!(f.kind, ExprKind::App(..))
                || class.class.reduces() == Some(false)
            {
                return self.value_by(&c.binds[0].set, &c.env, st, d);
            }
            if d.is_evaluated()
                && class.class.reduces() == Some(true)
                && !class.always_reduces()
                && !self.facts.effects.at(c.binds[0].set.id()).any()
            {
                // TLC builds the function, whose body may fail, only over a set it holds reduced
                let set = self.set_val(&c.binds[0].set, &c.env, st)?;
                let built = self.reducible(&set, id)?;
                return self.cond(
                    built,
                    |s| {
                        s.value(f, env, st)?;
                        s.discarded_set(id)
                    },
                    |s| s.discarded_set(id),
                );
            }
            if !class.always_reduces() && !self.facts.effects.at(c.binds[0].set.id()).any() {
                let dom = self.value_by(&c.binds[0].set, &c.env, st, d)?;
                let is_set = self.is_set(&dom, id)?;
                if static_bool(&is_set) == Some(false) {
                    // A non-set domain is never Reducible, so TLC builds a lazy FcnLambdaValue
                    // without evaluating the body and DOMAIN returns the domain value itself.
                    // If the caller is immediately listing it, fail here rather than widening an
                    // enclosing conditional join to Sort::Dynamic.
                    return match d.needs_set() {
                        true => self.enumerable(dom, id),
                        false => Ok(dom),
                    };
                }
                if class.class.reduces() == Some(true) && static_bool(&is_set).is_none() {
                    return self.cond(
                        is_set,
                        |s| {
                            let value = s.value(f, env, st)?;
                            s.domain(value, id)
                        },
                        |_| Ok(dom),
                    );
                }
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
                |s| s.function_domain(yes, env, st, d, id),
                |s| s.function_domain(no, env, st, d, id),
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
                return unsupported(
                    DeclineRule::UnprovenOperation,
                    "a Bags operator without a proven operand plan",
                );
            }
        };
        let refused = || format!("A Bags operator was applied to a value that is not {what}");
        if sort == Sort::Dynamic && matches!(given, CoreVal::Dynamic(..)) {
            // counting the set or listing the keys fails on just the values TLC does not convert
            if check == BagCheck::Set {
                self.cardinality(given, id)?;
            } else {
                self.refuse_set(&given, refused(), id)?;
                self.on_arena(ArenaOp::ModuleDomain, [given], id)?;
            }
            return self.value(body, env, st);
        }
        if converts {
            return self.value(body, env, st);
        }
        if matches!(sort, Sort::Bottom | Sort::Dynamic) {
            return unsupported(
                DeclineRule::VaryingShape,
                "a Bags operator on a value whose shape varies across states",
            );
        }
        self.fail_printed(&given, refused(), id)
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
            return unsupported(
                DeclineRule::RuntimeOperand,
                format!("{what} of values known only at run time"),
            );
        };
        let r = f(self, &cs);
        self.op(r, id).map(CoreVal::Static)
    }
}

/// The operands by which TLC keeps the set `e`, none for a value it lists. It lists a union of
/// two sets where it has listed both, and an intersection or a difference where it has listed
/// either
fn kept_by(e: &Expr) -> Option<Vec<&Expr>> {
    use BuiltinId as B;
    let is_kept = |x: &Expr| kept_by(x).is_some();
    let e = unlabeled(e);
    if let ExprKind::FuncSet(from, to) = &e.kind {
        return Some(vec![from, to]);
    }
    if let ExprKind::RecordSet(fields) = &e.kind {
        return Some(fields.iter().map(|(_, x)| x).collect());
    }
    if let ExprKind::Product(xs) = &e.kind {
        return Some(xs.iter().collect());
    }
    let ExprKind::Builtin(b, xs) = &e.kind else {
        return None;
    };
    let kept = match *b == B::Union {
        true => xs.iter().any(is_kept) && xs.iter().all(|x| is_kept(x) || is_always_set(x)),
        false if matches!(b, B::Intersect | B::SetMinus) => xs.iter().all(is_kept),
        false => matches!(b, B::Subset | B::Seq | B::Nat | B::IntSet | B::Strings),
    };
    kept.then(|| xs.iter().collect())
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

fn unsupported_builtin<T>(rule: DeclineRule, why: &str, id: Option<ExprId>) -> R<T> {
    Err(Halt::Decline(Decline::path_at(
        TrapReason::UnsupportedBuiltin,
        id,
        rule.with_detail(why),
    )))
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
