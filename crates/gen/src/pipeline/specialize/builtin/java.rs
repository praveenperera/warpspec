//! The library operators TLC computes in Java: their operands evaluated and checked as the one
//! table of Java calls states ([`JavaCall`]), then computed by the [`JavaPlan`] of the method

use warpspec_abi::FaultCause;
use warpspec_sema::IntegerPolicy;
use warpspec_sema::hir::{Expr, ExprId};
use warpspec_sema::overrides::call::{Check, Fails, JavaCall, Wants};
use warpspec_value::canon::method::ValueMethod;
use warpspec_value::canon::{CanonValue, OpError};

use super::super::entries::Evaluated;
use super::super::env::{Bound, Env};
use super::super::sets::{INFINITE, UNLISTED, Unheld};
use super::super::value::{SEQ_ROOM, all_static};
use super::super::{MAX_UNROLL, R, Spec, St, sorts, unsupported};
use super::is_sequence;
use crate::pipeline::analysis::{FuncKind, JavaPlan, over_interval};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreVal, Domain, EffectPhase, FoldSource, IterPlan, Sort,
};

/// An operator argument, with the frames outside its own parameters
#[derive(Clone)]
pub(in crate::pipeline::specialize) struct Operator<'a> {
    pub(in crate::pipeline::specialize) body: &'a Expr,
    pub(in crate::pipeline::specialize) outer: Env<'a>,
    /// Whether startup left a literal, which the method cannot call
    literal: bool,
}

/// One argument of a Java method as TLC passes it
pub(in crate::pipeline::specialize) enum Operand<'a> {
    Value(&'a Expr, Evaluated),
    Operator(Operator<'a>),
    /// What no compiled value holds, its parts evaluated
    Unheld(Unheld),
}

impl<'a> Operand<'a> {
    fn value(&self) -> R<&CoreVal> {
        match self {
            Self::Value(_, v) => Ok(&v.value),
            Self::Unheld(_) => unsupported(INFINITE),
            Self::Operator(_) => unsupported("an operator where a Java method takes a value"),
        }
    }

    pub(in crate::pipeline::specialize) fn operator(&self) -> R<&Operator<'a>> {
        match self {
            Self::Operator(op) => Ok(op),
            Self::Value(..) | Self::Unheld(_) => {
                unsupported("a value where a Java method takes an operator")
            }
        }
    }
}

/// A sequence a method walks, with its length and the most its stored form allows
struct Walked {
    value: CoreVal,
    len: CoreVal,
    cap: Option<u32>,
    /// Whether each position is written apart, and not as the body of a loop
    apart: bool,
}

impl<'a> Spec<'a> {
    /// The value of a library operator by the Java method `call`
    pub(in crate::pipeline::specialize) fn java_method(
        &mut self,
        (call, plan): (&JavaCall, JavaPlan),
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let operands = self.java_operands(call, args, env, st, id)?;
        let shapes = (operands.iter())
            .map_while(|operand| operand.value().ok())
            .map(|v| self.shape(v))
            .collect::<Vec<_>>();
        let value = self.java_computed((call, plan), &operands, env, st, id)?;
        let shape = self.shapes.java(plan, &shapes);
        let value = self.held_as(value, shape);
        if matches!(sorts::of(&value), Sort::Seq(_)) {
            // a loop that appends has no bound of its own for the register it appends to
            let shape = self.shape(&value);
            let most = self.shapes.run(shape).1.unwrap_or(SEQ_ROOM);
            self.joined = self.joined.max(most.min(SEQ_ROOM));
        }
        Ok(value)
    }

    /// What `plan` computes of `operands`, which passed the checks of `call`
    fn java_computed(
        &mut self,
        (call, plan): (&JavaCall, JavaPlan),
        operands: &[Operand<'a>],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match (plan, operands) {
            (JavaPlan::Find { last, slice: false }, [seq, test]) => {
                let (seq, test) = (seq.value()?, test.operator()?);
                let walked = self.walked(seq, Some(test.body), id)?;
                self.find(&walked, None, last, id, |s, x| {
                    s.test_holds(call, test, x, st, id)
                })
            }
            (JavaPlan::Find { last, slice: true }, [seq, from, to, test]) => {
                let (seq, test) = (seq.value()?, test.operator()?);
                let (from, to) = (from.value()?, to.value()?);
                let walked = self.walked(seq, Some(test.body), id)?;
                let none = self.compare(CoreBinOp::Gt, from.clone(), to.clone(), id)?;
                self.cond(
                    none,
                    |s| s.int(0),
                    |s| {
                        for (place, at) in [("second", from), ("third", to)] {
                            let low = s.compare(CoreBinOp::Ge, at.clone(), s.int(1)?, id)?;
                            let len = walked.len.clone();
                            let inside = s.short(true, low, |s| {
                                s.compare(CoreBinOp::Le, at.clone(), len, id)
                            })?;
                            s.check(
                                inside,
                                FaultCause::ModuleError,
                                format!("The {place} argument must be in the domain of the first"),
                                id,
                            )?;
                        }
                        s.find(&walked, Some((from, to)), last, id, |s, x| {
                            s.test_holds(call, test, x, st, id)
                        })
                    },
                )
            }
            (JavaPlan::Contains, [Operand::Value(source, seq), Operand::Value(given, item)]) => {
                let (seq, item) = (&seq.value, &item.value);
                self.compares_elements((source, seq), (given, item), env, st, id)?;
                let walked = self.walked(seq, None, id)?;
                let at = self.find(&walked, None, false, id, |s, x| s.eq(x, item.clone(), id))?;
                self.compare(CoreBinOp::Gt, at, self.int(0)?, id)
            }
            (JavaPlan::RemoveFirst, [Operand::Value(source, seq), Operand::Value(given, item)]) => {
                let (seq, item) = (&seq.value, &item.value);
                self.compares_elements((source, seq), (given, item), env, st, id)?;
                let walked = self.walked(seq, None, id)?;
                let at = self.find(&walked, None, false, id, |s, x| s.eq(x, item.clone(), id))?;
                self.without(&walked, &at, id)
            }
            (JavaPlan::RemoveMatch, [seq, test]) => {
                let (seq, test) = (seq.value()?, test.operator()?);
                let walked = self.walked(seq, Some(test.body), id)?;
                let at = self.find(&walked, None, false, id, |s, x| {
                    s.test_holds(call, test, x, st, id)
                })?;
                self.without(&walked, &at, id)
            }
            (JavaPlan::Count, [set, test]) => {
                let (set, test) = (set.value()?, test.operator()?);
                let apart = self.apart(None, Some(test.body));
                let zero = self.int(0)?;
                self.each_member(set.clone(), apart, zero, id, |s, x, n| {
                    let holds = s.test_holds(call, test, x, st, id)?;
                    s.cond(
                        holds,
                        |s| s.arith(CoreBinOp::Add, n.clone(), s.int(1)?, id),
                        |_| Ok(n.clone()),
                    )
                })
            }
            (JavaPlan::List, [set]) => {
                let set = set.value()?.clone();
                let empty = self.make_seq(Vec::new(), id)?;
                let apart = self.apart(None, None);
                self.each_member(set, apart, empty, id, |s, x, acc| {
                    s.extend(true, acc, x, id)
                })
            }
            (JavaPlan::Sort, [seq, before]) => {
                let (seq, before) = (seq.value()?, before.operator()?);
                let walked = self.walked(seq, Some(before.body), id)?;
                self.insertion_sort(
                    walked,
                    |s, x, y| {
                        let args = vec![Bound::value(x), Bound::value(y)];
                        s.asked(call, before, args, st, id)
                    },
                    id,
                )
            }
            (JavaPlan::BagImage, [op, Operand::Value(source, bag)]) => {
                let ordered = self.keys_in_order(source, &bag.value, env, st);
                let op = op.operator()?;
                if !ordered && self.facts.effects.at(op.body.id()).any() {
                    return unsupported("effects in the order TLC built a bag in");
                }
                self.order_free(ordered, id, |s| s.bag_image(op, &bag.value, st, id))
            }
            (JavaPlan::SubBag, [Operand::Value(l, left), Operand::Value(r, right)]) => {
                let ordered = self.keys_in_order(l, &left.value, env, st)
                    && self.keys_in_order(r, &right.value, env, st);
                let keys = [&left.value, &right.value].map(|bag| sorts::domain(&sorts::of(bag)));
                self.compared(&keys[0], &keys[1], id, |s| {
                    s.may_be_unlisted(st, l, env, &left.value)
                        || s.may_be_unlisted(st, r, env, &right.value)
                })?;
                self.order_free(ordered, id, |s| {
                    s.sub_bag(&left.value, &right.value, ordered, id)
                })
            }
            (JavaPlan::Value(method), [Operand::Value(source, v)]) => {
                // a RecordValue is what the method casts to, not a function that equals one
                if method == ValueMethod::DyadicReduce
                    && self.func_kind(st, source, env) != FuncKind::Record
                {
                    return super::unsupported_builtin(
                        "Reduce of a value the syntax does not show TLC holds as a record",
                        id,
                    );
                }
                self.value_method(method, v.value.clone(), id)
            }
            _ => unsupported("a Java method applied to other operands than its table states"),
        }
    }

    /// The operands of `call`, evaluated left to right and then checked in the table's order
    pub(in crate::pipeline::specialize) fn java_operands(
        &mut self,
        call: &JavaCall,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<Operand<'a>>> {
        let Some(args) = args.get(..call.params.len()) else {
            return unsupported("a Java method with too few arguments");
        };
        let mut operands = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(call.params) {
            operands.push(if param.takes_operator() {
                let c = self.callable(arg, env)?;
                let (body, outer, literal) = self.method_operand(c);
                Operand::Operator(Operator {
                    body,
                    outer,
                    literal,
                })
            } else if let Some(unheld) = self.unheld(arg, env, st) {
                // its parts may fail before the method is called
                self.unheld_parts(arg, env, st)?;
                Operand::Unheld(unheld)
            } else {
                Operand::Value(arg, self.operand(arg, env, st)?)
            });
        }
        for check in call.checks() {
            let first = operands.first().and_then(|o| o.value().ok().cloned());
            match &mut operands[check.operand] {
                Operand::Value(_, v) => {
                    v.value = self.java_checked(check, v.value.clone(), id)?;
                }
                Operand::Operator(op) if op.literal => match (check.wants, first) {
                    (Wants::OperatorUnlessEmpty, Some(seq)) => {
                        let len = self.length(&seq, id)?;
                        let empty = self.eq(len, self.int(0)?, id)?;
                        self.check(empty, check.fails.cause(), check.fails.label(), id)?;
                    }
                    _ => return self.java_fails(check.fails, id),
                },
                Operand::Operator(_) => {}
                Operand::Unheld(unheld) => {
                    let unheld = *unheld;
                    self.unheld_checked(check, unheld, id)?;
                }
            }
        }
        Ok(operands)
    }

    /// Whether an argument `call` takes a value for is a set no compiled value holds
    pub(in crate::pipeline::specialize) fn takes_unheld(
        &self,
        call: &JavaCall,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> bool {
        (args.iter().zip(call.params))
            .any(|(arg, param)| !param.takes_operator() && self.unheld(arg, env, st).is_some())
    }

    /// Makes `check` of what no compiled value holds
    fn unheld_checked(&mut self, check: Check, set: Unheld, id: Option<ExprId>) -> R<()> {
        let passes = match check.wants {
            // the conversion lists the set
            Wants::Set | Wants::NonemptySet if set.enumerable => {
                return self.fail(FaultCause::EvalError, UNLISTED.into(), id);
            }
            Wants::Enumerable => set.enumerable,
            Wants::Sequence
            | Wants::Tuple
            | Wants::Function
            | Wants::Record
            | Wants::Fields
            | Wants::SetField(_)
                if set.function =>
            {
                return unsupported(INFINITE);
            }
            Wants::FiniteSet if set.enumerable && set.prints && !set.infinite => {
                return unsupported("whether a set TLC cannot list is finite");
            }
            Wants::Set
            | Wants::NonemptySet
            | Wants::FiniteSet
            | Wants::Sequence
            | Wants::Tuple
            | Wants::Function
            | Wants::Integer
            | Wants::Natural
            | Wants::Text
            | Wants::CounterExample
            | Wants::Record
            | Wants::Fields
            | Wants::SetField(_) => false,
            Wants::Operator | Wants::OperatorUnlessEmpty => {
                return unsupported("a value where a Java method takes an operator");
            }
        };
        if passes {
            Ok(())
        } else if check.fails.prints() && !set.prints {
            self.fail(FaultCause::EvalError, UNLISTED.into(), id)
        } else {
            self.java_fails(check.fails, id)
        }
    }

    fn java_fails<T>(&mut self, fails: Fails, id: Option<ExprId>) -> R<T> {
        self.fail(fails.cause(), fails.label(), id)
    }

    /// The operand `v` in a form that is what `check` wants, or the check's error
    fn java_checked(&mut self, check: Check, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let sort = sorts::of(&v);
        let fails = check.fails;
        let varies = match (&v, &sort) {
            (CoreVal::Dynamic(..), Sort::Dynamic) => true,
            (CoreVal::Dynamic(..), Sort::Bottom) => {
                return unsupported("a Java operand of no known kind");
            }
            _ => false,
        };
        match check.wants {
            Wants::Sequence | Wants::Tuple => match (&v, &sort) {
                (_, sort) if is_sequence(sort) => Ok(v),
                (CoreVal::Static(_), _) => self.java_fails(fails, id),
                // one of these is a sequence where its keys are 1..n
                (_, Sort::Function { .. } | Sort::Variants(_) | Sort::Dynamic) => {
                    let whole = self.whole(v, id);
                    self.java_probe(ArenaOp::TupleLen, whole.clone(), fails, id)?;
                    Ok(whole)
                }
                _ => self.java_fails(fails, id),
            },
            Wants::Set | Wants::NonemptySet => {
                let n = if varies {
                    self.java_probe(ArenaOp::Card, v.clone(), fails, id)?
                } else if matches!(sort, Sort::Set(_)) {
                    match (&v, check.wants) {
                        (_, Wants::Set) => return Ok(v),
                        (CoreVal::Static(set), _) => {
                            let n = self.set_members(set, id)?.len();
                            self.int(n)?
                        }
                        (CoreVal::Dynamic(..), _) => self.cardinality(v.clone(), id)?,
                    }
                } else {
                    return self.java_fails(fails, id);
                };
                if check.wants == Wants::NonemptySet {
                    let some = self.compare(CoreBinOp::Gt, n, self.int(0)?, id)?;
                    self.check(some, fails.cause(), fails.label(), id)?;
                }
                Ok(v)
            }
            Wants::Enumerable => self.enumerable(v, id),
            Wants::Function => {
                if varies {
                    self.java_probe(ArenaOp::ModuleDomain, v.clone(), fails, id)?;
                } else if !sort.is_function() {
                    return self.java_fails(fails, id);
                }
                Ok(v)
            }
            Wants::Integer => self.java_integer(fails, v, varies, id),
            Wants::Natural => {
                let v = self.java_integer(fails, v, varies, id)?;
                let natural = self.compare(CoreBinOp::Ge, v.clone(), self.int(0)?, id)?;
                self.check(natural, fails.cause(), fails.label(), id)?;
                Ok(v)
            }
            Wants::FiniteSet | Wants::Text | Wants::CounterExample if sort == Sort::Dynamic => {
                unsupported("a Java operand whose shape varies")
            }
            Wants::FiniteSet if matches!(sort, Sort::Set(_)) => Ok(v),
            Wants::Text if sort == Sort::Str => Ok(v),
            Wants::CounterExample if sort.is_function() => {
                unsupported("a record that may be the counterexample")
            }
            Wants::FiniteSet | Wants::Text | Wants::CounterExample => self.java_fails(fails, id),
            Wants::Record => match sort {
                Sort::Record(_) | Sort::Variants(_) => Ok(v),
                Sort::Dynamic => unsupported("a record operand whose shape varies"),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Symbol
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Function { .. } => self.java_fails(fails, id),
            },
            // the check of a field that follows raises the same error for what is no record
            Wants::Fields => Ok(v),
            Wants::SetField(name) => {
                let rows = sorts::rows(&sort);
                if !rows.is_empty() {
                    if (rows.iter()).all(|row| matches!(row.get(name), Some(Sort::Set(_)))) {
                        return Ok(v);
                    }
                    if (rows.iter())
                        .all(|row| !matches!(row.get(name), Some(Sort::Set(_) | Sort::Dynamic)))
                    {
                        return self.java_fails(fails, id);
                    }
                } else if !matches!(sort, Sort::Dynamic | Sort::Function { .. }) {
                    return self.java_fails(fails, id);
                }
                let whole = self.whole(v, id);
                let keys = self.java_probe(ArenaOp::ModuleDomain, whole.clone(), fails, id)?;
                let key = CoreVal::Static(self.op(self.tree.str(self.ranked_name(name)?), id)?);
                let has = self.on_arena_or_trap(ArenaOp::In, [key.clone(), keys], id)?;
                self.check(has, fails.cause(), fails.label(), id)?;
                let field = self.whole_apply(whole.clone(), key, id)?;
                self.java_probe(ArenaOp::Card, field, fails, id)?;
                Ok(whole)
            }
            Wants::Operator | Wants::OperatorUnlessEmpty => {
                unsupported("a value where a Java method takes an operator")
            }
        }
    }

    /// The operand `v` as an integer, or the error of a check that wants one
    fn java_integer(
        &mut self,
        fails: Fails,
        v: CoreVal,
        varies: bool,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match sorts::of(&v) {
            Sort::Int => Ok(v),
            Sort::Dynamic if varies && self.has_arena() => {
                Ok(self.of_kind(v, Sort::Int, (fails.cause(), fails.label()), id))
            }
            Sort::Dynamic => unsupported("an integer operand whose shape varies"),
            Sort::Bottom
            | Sort::Bool
            | Sort::Str
            | Sort::Model
            | Sort::Symbol
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. } => self.java_fails(fails, id),
        }
    }

    /// `op` of the value `v` held whole, where it fails on just the values that fail a check
    fn java_probe(
        &mut self,
        op: ArenaOp,
        v: CoreVal,
        fails: Fails,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if !self.has_arena() {
            return unsupported("a Java operand of varying shape on this target");
        }
        let v = self.whole(v, id);
        let site = self.site(fails.cause(), fails.label(), id);
        let (_, result) = op.sorts();
        Ok(self.bind(
            CoreExpr::Arena {
                op,
                args: vec![v],
                site,
            },
            result,
        ))
    }

    // the callbacks

    /// `test(x)`, which a method asks for a Boolean
    fn test_holds(
        &mut self,
        call: &JavaCall,
        test: &Operator<'a>,
        x: CoreVal,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.asked(call, test, vec![Bound::value(x)], st, id)
    }

    /// What `test` gives for `args`, a module's error for a value that is no Boolean, which the
    /// method raises after the operator has returned
    pub(in crate::pipeline::specialize) fn asked(
        &mut self,
        call: &JavaCall,
        test: &Operator<'a>,
        args: Vec<Bound<'a>>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if test.literal {
            // a check let the literal pass, as the method never calls it
            return Ok(self.bool(false));
        }
        let inner = self.push_env(&test.outer, args);
        let holds = self.callback(|s| s.unfold(|s| s.value(test.body, &inner, st)))?;
        let fails = call.no_boolean();
        match sorts::of(&holds) {
            Sort::Bool => Ok(holds),
            Sort::Dynamic if self.has_arena() => {
                Ok(self.of_kind(holds, Sort::Bool, (fails.cause(), fails.label()), id))
            }
            Sort::Dynamic | Sort::Bottom => {
                unsupported("an unknown result of an operator argument")
            }
            Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. } => self.java_fails(fails, id),
        }
    }

    // the walks

    /// Whether the steps of a walk are written apart. Init has no run-time locals, each part of
    /// a tuple has a form of its own, and effects are numbered in straight-line code
    pub(in crate::pipeline::specialize) fn apart(
        &self,
        walked: Option<&Sort>,
        body: Option<&Expr>,
    ) -> bool {
        matches!(self.phase, EffectPhase::Init | EffectPhase::InitCheck)
            || match walked {
                Some(sort @ Sort::Record(_)) => sorts::has_dynamic(&sorts::apply(sort)),
                Some(Sort::Tuple(parts)) => parts.windows(2).any(|p| p[0] != p[1]),
                _ => false,
            }
            || body.is_some_and(|body| self.facts.effects.at(body.id()).any())
    }

    fn walked(&mut self, seq: &CoreVal, body: Option<&Expr>, id: Option<ExprId>) -> R<Walked> {
        let shape = self.shape(seq);
        let cap = self.shapes.run(shape).1;
        Ok(Walked {
            value: seq.clone(),
            len: self.length(seq, id)?,
            cap,
            apart: self.apart(Some(&sorts::of(seq)), body),
        })
    }

    /// Runs `step` at each position up to `len`, at most `walked`'s own length, in order
    fn positions(
        &mut self,
        walked: &Walked,
        len: CoreVal,
        seed: CoreVal,
        id: Option<ExprId>,
        step: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let cap = walked
            .cap
            .filter(|cap| walked.apart || *cap <= 1 && *cap as usize <= MAX_UNROLL);
        self.position_walk(seed, len, cap, id, step)
    }

    /// Runs `step` on each member of `set` in TLC's order
    pub(in crate::pipeline::specialize) fn each_member(
        &mut self,
        set: CoreVal,
        apart: bool,
        seed: CoreVal,
        id: Option<ExprId>,
        step: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        if let CoreVal::Static(listed) = &set
            && apart
        {
            let members = self.set_members(listed, id)?;
            self.charge(members.len())?;
            return (members.iter())
                .try_fold(seed, |acc, x| step(self, CoreVal::Static(x.clone()), acc));
        }
        let (bound, x) = self.bound(Domain::Set(set));
        let bounds = vec![bound];
        let source = FoldSource::Members(IterPlan { bounds });
        self.fold_loop(seed, source, id, |s, acc| step(s, x.clone(), acc))
    }

    /// The first position of the sequence, or the `last`, at which `test` holds, 0 for none. It
    /// asks no more once one does. `slice` has the first and last positions to ask, both inside
    fn find(
        &mut self,
        seq: &Walked,
        slice: Option<(&CoreVal, &CoreVal)>,
        last: bool,
        id: Option<ExprId>,
        test: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let one = self.int(1)?;
        let asked = match slice {
            None => seq.len.clone(),
            Some((from, to)) => {
                let past = self.arith(CoreBinOp::Sub, to.clone(), from.clone(), id)?;
                self.arith(CoreBinOp::Add, past, one.clone(), id)?
            }
        };
        let zero = self.int(0)?;
        self.positions(seq, asked, zero, id, |s, i, found| {
            let none = s.eq(found.clone(), s.int(0)?, id)?;
            s.cond(
                none,
                |s| {
                    let at = match (slice, last) {
                        (None, false) => i,
                        (None, true) => s.offset(&seq.len, CoreBinOp::Sub, &i, id)?,
                        (Some((from, _)), false) => s.offset(from, CoreBinOp::Add, &i, id)?,
                        (Some((_, to)), true) => s.offset(to, CoreBinOp::Sub, &i, id)?,
                    };
                    let x = s.apply(seq.value.clone(), at.clone(), id)?;
                    let holds = test(s, x)?;
                    s.cond(holds, |_| Ok(at), |s| s.int(0))
                },
                |_| Ok(found.clone()),
            )
        })
    }

    /// The position `i - 1` past `base`, or before it
    fn offset(
        &mut self,
        base: &CoreVal,
        op: CoreBinOp,
        i: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let steps = self.arith(CoreBinOp::Sub, i.clone(), self.int(1)?, id)?;
        self.arith(op, base.clone(), steps, id)
    }

    /// The sequence without its element `at`, or whole where that is 0
    fn without(&mut self, seq: &Walked, at: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let none = self.eq(at.clone(), self.int(0)?, id)?;
        self.cond(
            none,
            |_| Ok(seq.value.clone()),
            |s| {
                let empty = s.make_seq(Vec::new(), id)?;
                let kept = s.positions(seq, seq.len.clone(), empty, id, |s, i, acc| {
                    let gone = s.eq(i.clone(), at.clone(), id)?;
                    s.cond(
                        gone,
                        |_| Ok(acc.clone()),
                        |s| {
                            let x = s.apply(seq.value.clone(), i, id)?;
                            s.extend(true, acc.clone(), x, id)
                        },
                    )
                })?;
                Ok(kept)
            },
        )
    }

    /// TLC's insertion sort: each element in turn moves before its left neighbour for as long
    /// as `before` holds of the two
    fn insertion_sort(
        &mut self,
        seq: Walked,
        before: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let len = seq.len.clone();
        let seed = seq.value.clone();
        self.positions(&seq, len.clone(), seed, id, |s, i, held| {
            let first = s.eq(i.clone(), s.int(1)?, id)?;
            s.cond(
                first,
                |_| Ok(held.clone()),
                |s| {
                    let x = s.apply(held.clone(), i.clone(), id)?;
                    let steps = s.arith(CoreBinOp::Sub, i.clone(), s.int(1)?, id)?;
                    // the place of `x`, which the step that stops moving it settles
                    let place = s.positions(&seq, steps, i.clone(), id, |s, k, place| {
                        let left = s.arith(CoreBinOp::Sub, i.clone(), k, id)?;
                        let after = s.arith(CoreBinOp::Add, left.clone(), s.int(1)?, id)?;
                        let moving = s.eq(place.clone(), after, id)?;
                        s.cond(
                            moving,
                            |s| {
                                let y = s.apply(held.clone(), left.clone(), id)?;
                                let moves = before(s, x.clone(), y)?;
                                s.cond(moves, |_| Ok(left), |_| Ok(place.clone()))
                            },
                            |_| Ok(place.clone()),
                        )
                    })?;
                    let stays = s.eq(place.clone(), i.clone(), id)?;
                    s.cond(
                        stays,
                        |_| Ok(held.clone()),
                        |s| {
                            let empty = s.make_seq(Vec::new(), id)?;
                            s.positions(&seq, len.clone(), empty, id, |s, k, acc| {
                                let here = s.eq(k.clone(), place.clone(), id)?;
                                let y = s.cond(
                                    here,
                                    |_| Ok(x.clone()),
                                    |s| {
                                        let over =
                                            s.compare(CoreBinOp::Gt, k.clone(), place.clone(), id)?;
                                        let moved = s.short(true, over, |s| {
                                            s.compare(CoreBinOp::Le, k.clone(), i.clone(), id)
                                        })?;
                                        let from = s.cond(
                                            moved,
                                            |s| s.arith(CoreBinOp::Sub, k.clone(), s.int(1)?, id),
                                            |_| Ok(k.clone()),
                                        )?;
                                        s.apply(held.clone(), from, id)
                                    },
                                )?;
                                s.extend(true, acc, y, id)
                            })
                        },
                    )
                },
            )
        })
    }

    /// Refuses to compare the elements of `seq` with `item` where TLC may hold a set in one
    /// unlisted and fail
    fn compares_elements(
        &mut self,
        (source, seq): (&'a Expr, &CoreVal),
        (given, item): (&'a Expr, &CoreVal),
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        let sort = sorts::of(seq);
        let elem = if sort == Sort::Dynamic {
            sort
        } else {
            sorts::apply(&sort)
        };
        self.compared(&elem, &sorts::of(item), id, |s| {
            s.may_be_unlisted(st, source, env, seq) || s.may_be_unlisted(st, given, env, item)
        })
    }

    // bags

    /// Whether TLC walks the keys of `bag` in the order of its domain, and not in the one it
    /// built the bag in
    pub(in crate::pipeline::specialize) fn keys_in_order(
        &mut self,
        source: &'a Expr,
        bag: &CoreVal,
        env: &Env<'a>,
        st: &St,
    ) -> bool {
        over_interval(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            source,
            env,
        ) || self.func_kind(st, source, env) == FuncKind::Record
            || {
                let shape = self.shape(bag);
                let keys = self
                    .shapes
                    .builtin(warpspec_sema::hir::BuiltinId::Domain, &[shape]);
                self.capacity(keys).is_some_and(|n| n <= 1)
            }
    }

    /// The bag of `op(k)` for each key `k`. A count is copied as it is, and cast only where it
    /// is added to another
    fn bag_image(
        &mut self,
        op: &Operator<'a>,
        bag: &CoreVal,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let image = |s: &mut Self, k: CoreVal| {
            let inner = s.push_env(&op.outer, vec![Bound::value(k)]);
            s.callback(|s| s.unfold(|s| s.value(op.body, &inner, st)))
        };
        let sum = |s: &mut Self, held: CoreVal, n: CoreVal| {
            let held = s.integer(held, FaultCause::EvalError, id)?;
            let n = s.integer(n, FaultCause::EvalError, id)?;
            s.arith(CoreBinOp::Add, held, n, id)
        };
        let domain = self.domain(bag.clone(), id)?;
        if let CoreVal::Static(keys) = &domain {
            let keys = self.set_members(keys, id)?;
            self.charge(keys.len())?;
            let known = self.trial(|s| {
                let images = (keys.iter()).map(|k| image(s, CoreVal::Static(k.clone())));
                let images = images.collect::<R<Vec<_>>>()?;
                Ok(all_static(&images).is_some())
            })?;
            if known || !self.has_arena() {
                let mut entries: Vec<(CanonValue, CoreVal)> = Vec::new();
                for k in keys {
                    let CoreVal::Static(to) = image(self, CoreVal::Static(k.clone()))? else {
                        return unsupported("BagOfAll of keys known only at run time");
                    };
                    let n = self.apply(bag.clone(), CoreVal::Static(k.clone()), id)?;
                    let mut at = None;
                    for (i, (held, _)) in entries.iter().enumerate() {
                        let same = self.eq(
                            CoreVal::Static(to.clone()),
                            CoreVal::Static(held.clone()),
                            id,
                        )?;
                        if super::super::static_bool(&same) == Some(true) {
                            at = Some(i);
                            break;
                        }
                    }
                    match at {
                        Some(i) => entries[i].1 = sum(self, entries[i].1.clone(), n)?,
                        None => entries.push((to, n)),
                    }
                }
                return self.make_function(entries, id);
            }
        }
        let empty = self.make_seq(Vec::new(), id)?;
        self.each_member(domain, false, empty, id, |s, k, acc| {
            let to = image(s, k.clone())?;
            let n = s.apply(bag.clone(), k, id)?;
            let whole = s.whole(acc.clone(), id);
            let keys = s.on_arena(ArenaOp::Domain, [whole.clone()], id)?;
            let again = s.contains(to.clone(), keys, id)?;
            let n = s.cond(
                again,
                |s| {
                    let held = s.whole_apply(whole.clone(), to.clone(), id)?;
                    sum(s, held, n.clone())
                },
                |_| Ok(n.clone()),
            )?;
            let one = s.on_arena(ArenaOp::Single, [to, n], id)?;
            s.on_arena(ArenaOp::Merge, [one, whole], id)
        })
    }

    /// Whether no count of `left` exceeds `right`'s. TLC stops at the first that does, so one
    /// that is no integer after it fails nothing where the keys come `ordered`
    fn sub_bag(
        &mut self,
        left: &CoreVal,
        right: &CoreVal,
        ordered: bool,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let domain = self.domain(left.clone(), id)?;
        let others = self.domain(right.clone(), id)?;
        let apart = self.apart(Some(&sorts::of(left)), None);
        let held = self.bool(true);
        self.each_member(domain, apart, held, id, |s, k, held| {
            let fits = |s: &mut Self| {
                let n = s.apply(left.clone(), k.clone(), id)?;
                let n = s.integer(n, FaultCause::EvalError, id)?;
                let has = s.contains(k.clone(), others.clone(), id)?;
                let more = s.cond(
                    has,
                    |s| {
                        let m = s.apply(right.clone(), k.clone(), id)?;
                        s.integer(m, FaultCause::EvalError, id)
                    },
                    |s| s.int(0),
                )?;
                let over = s.exceeds(n, more, id)?;
                Ok(s.not(over))
            };
            if ordered {
                s.short(true, held, fits)
            } else {
                let fits = fits(s)?;
                Ok(s.connect(true, held, fits))
            }
        })
    }

    /// Whether `n - m > 0`. The run stops where the difference leaves the range of integers,
    /// but under TLC's own integers it wraps as in Java
    fn exceeds(&mut self, n: CoreVal, m: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let (ns, ms) = (self.range_of(&n).lo, self.range_of(&m).lo);
        if ns.is_some_and(|lo| lo >= 0) && ms.is_some_and(|lo| lo >= 0) {
            return self.compare(CoreBinOp::Gt, n, m, id);
        }
        if self.input.config.integers == IntegerPolicy::Tlc32 {
            return self.wrapped_exceeds(n, m, id);
        }
        let difference =
            self.raising(self.raising.entry(), |s| s.arith(CoreBinOp::Sub, n, m, id))?;
        self.compare(CoreBinOp::Gt, difference, self.int(0)?, id)
    }

    /// Whether the 32-bit `n - m`, which wraps, is positive. A difference can only pass the
    /// largest integer where `m` is negative, and is then no longer positive. It can only pass
    /// the smallest where `m` is not, and is then positive. Neither bound below overflows
    fn wrapped_exceeds(&mut self, n: CoreVal, m: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let [least, most] = [i32::MIN, i32::MAX].map(|i| CoreVal::Static(self.tree.int(i)));
        let more = self.compare(CoreBinOp::Gt, n.clone(), m.clone(), id)?;
        let negative = self.compare(CoreBinOp::Lt, m.clone(), self.int(0)?, id)?;
        self.cond(
            negative,
            |s| {
                let last = s.arith(CoreBinOp::Add, most, m.clone(), id)?;
                let fits = s.compare(CoreBinOp::Le, n.clone(), last, id)?;
                Ok(s.connect(true, more.clone(), fits))
            },
            |s| {
                let first = s.arith(CoreBinOp::Add, least, m.clone(), id)?;
                let wraps = s.compare(CoreBinOp::Lt, n.clone(), first, id)?;
                Ok(s.connect(false, more.clone(), wraps))
            },
        )
    }

    // whole values

    /// `method` of the whole value `v`, in registers where the sort of `v` gives the result one
    pub(in crate::pipeline::specialize) fn value_method(
        &mut self,
        method: ValueMethod,
        v: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(known) = all_static(std::slice::from_ref(&v)) {
            let value = method.run::<_, OpError>(self.tree, &known[0]);
            return self.op(value, id).map(CoreVal::Static);
        }
        let to = match (method, sorts::of(&v)) {
            (ValueMethod::StronglyConnected | ValueMethod::InStrings, _) => Sort::Bool,
            // no larger than the operand
            (ValueMethod::DyadicReduce, sort @ Sort::Record(_)) => sort,
            _ => Sort::Dynamic,
        };
        let made = self.on_arena(ArenaOp::Method(method), [v], id)?;
        Ok(self.convert(made, &to, id))
    }
}
