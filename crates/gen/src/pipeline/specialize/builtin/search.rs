//! Java methods that search a sequence for the first element that passes a test

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Expr, ExprId, ExprKind};

use super::super::entries::{Evaluated, Repeats};
use super::super::env::{Bound, Env};
use super::super::operand::Reads;
use super::super::value::{Demand, SEQ_ROOM};
use super::super::{R, Spec, St, sorts, static_bool, static_int, unsupported};
use super::unlabeled;
use crate::pipeline::analysis::{SearchCall, SearchGives, SearchOrder, SearchTest};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, Domain, FoldSource, IterPlan, Sort};

/// The elements searched
enum Elements<'a> {
    /// A written tuple whose elements are compared as `=` compares them
    Written(&'a [Expr]),
    /// The elements of a written tuple, each with what is known of it
    Each(Vec<Evaluated>),
    Whole {
        value: CoreVal,
        repeats: Repeats,
        enumerated: bool,
    },
}

enum Test<'a> {
    Equals {
        sought: &'a Expr,
        value: Option<CoreVal>,
    },
    Holds {
        body: &'a Expr,
        outer: Env<'a>,
    },
}

struct Search<'a> {
    call: SearchCall<'a>,
    elements: Elements<'a>,
    test: Test<'a>,
    env: Env<'a>,
    len: CoreVal,
    id: Option<ExprId>,
}

impl<'a> Spec<'a> {
    /// TLC evaluates every operand before the method runs, casts the operator, converts the
    /// sequence, checks the bounds and then tests elements in order up to the first that passes
    pub(super) fn search(
        &mut self,
        call: SearchCall<'a>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let operands = call.operands();
        let pure = !operands.iter().any(|e| self.facts.effects.at(e.id()).any());
        let written = match &unlabeled(call.sequence).kind {
            ExprKind::Tuple(xs) if xs.len() <= SEQ_ROOM as usize => Some(xs.as_slice()),
            _ => None,
        };
        if let (SearchTest::Equals(sought), Some(xs), true) = (call.test, written, pure) {
            for x in xs.iter().chain([sought]) {
                self.evaluated_operand(x, env, st)?;
            }
            let search = Search {
                call,
                elements: Elements::Written(xs),
                test: Test::Equals {
                    sought,
                    value: None,
                },
                env: env.clone(),
                len: self.int(xs.len())?,
                id,
            };

            let span = [self.int(1)?, search.len.clone()];
            return self.searched(&search, span, st);
        }
        let elements = match (call.test, written) {
            (SearchTest::Holds(_), Some(xs)) => Elements::Each(
                (xs.iter())
                    .map(|x| self.operand(x, env, st))
                    .collect::<R<_>>()?,
            ),
            (SearchTest::Equals(_) | SearchTest::Holds(_), _) => {
                let demand = match operands[1..].iter().all(|e| self.quiet(e, st)) {
                    true => Demand::Normalized,
                    false => Demand::Value,
                };
                Elements::Whole {
                    value: self.value_by(call.sequence, env, st, demand)?,
                    repeats: self.part_repeats(call.sequence, env, st),
                    enumerated: (self.form_scope(st)).enumerated(self.input, call.sequence, env),
                }
            }
        };
        let bounds = match call.bounds {
            Some([from, to]) => Some([self.value(from, env, st)?, self.value(to, env, st)?]),
            None => None,
        };
        let name = call.name();
        let test = match call.test {
            SearchTest::Equals(sought) => Test::Equals {
                sought,
                value: Some(self.value(sought, env, st)?),
            },
            SearchTest::Holds(op) => {
                let c = self.callable(op, env)?;
                let (body, outer, literal) = self.method_operand(c);
                if literal {
                    return self.fail(
                        FaultCause::EvalError,
                        format!("Expected an operator as the last argument of {name}"),
                        id,
                    );
                }
                Test::Holds { body, outer }
            }
        };
        let len = match &elements {
            Elements::Written(xs) => self.int(xs.len())?,
            Elements::Each(xs) => self.int(xs.len())?,
            Elements::Whole { value, .. } => self.sequence_len(value, Reads::Tuple, name, id)?,
        };
        let search = Search {
            call,
            elements,
            test,
            env: env.clone(),
            len,
            id,
        };
        let one = self.int(1)?;
        let Some([from, to]) = bounds else {
            let span = [one, search.len.clone()];
            return self.searched(&search, span, st);
        };
        let from = self.integer_printed(from.clone(), &from, id)?;
        let to = self.integer_printed(to.clone(), &to, id)?;
        let empty = self.compare(CoreBinOp::Gt, from.clone(), to.clone(), id)?;
        self.cond(
            empty,
            |s| s.int(0),
            |s| {
                let above = s.compare(CoreBinOp::Ge, from.clone(), one, id)?;
                let inside = s.short(true, above, |s| {
                    s.compare(CoreBinOp::Le, to.clone(), search.len.clone(), id)
                })?;
                let label = format!("A bound of {name} is outside the domain of its sequence");
                match &search.elements {
                    Elements::Whole { value, .. } => s.check_printed(inside, value, label, id)?,
                    Elements::Each(_) if static_bool(&inside) == Some(true) => {}
                    Elements::Each(xs) => {
                        let whole = s.make_seq(xs.iter().map(|x| x.value.clone()).collect(), id)?;
                        s.check_printed(inside, &whole, label, id)?;
                    }
                    Elements::Written(_) => s.check(inside, FaultCause::ModuleError, label, id)?,
                }
                s.searched(&search, [from, to], st)
            },
        )
    }

    /// Evaluates `e` for what evaluating it raises, leaving every set in a written tuple unlisted
    fn evaluated_operand(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<()> {
        if let ExprKind::Tuple(xs) = &unlabeled(e).kind {
            return xs
                .iter()
                .try_for_each(|x| self.evaluated_operand(x, env, st));
        }
        self.value_by(e, env, st, Demand::Evaluated).map(drop)
    }

    fn searched(&mut self, search: &Search<'a>, [from, to]: [CoreVal; 2], st: &St) -> R<CoreVal> {
        let id = search.id;
        let none = self.int(0)?;
        let known = (static_int(&from), static_int(&to), static_int(&search.len));
        let unrolled = match known {
            (Some(from), Some(to), Some(len))
                if len <= SEQ_ROOM as i32 || !matches!(search.elements, Elements::Whole { .. }) =>
            {
                Some((from, to, len))
            }
            _ => None,
        };
        let Some((lo, hi, len)) = unrolled else {
            return match (&search.elements, known.2) {
                (Elements::Each(_), Some(len)) => self.searched_within(search, len, [from, to], st),
                _ => self.searched_in_loop(search, [from, to], st),
            };
        };
        self.charge(len as usize)?;
        let mut order: Vec<i32> = (lo..=hi).collect();
        if search.call.order == SearchOrder::Backward {
            order.reverse();
        }
        let at = |s: &Self, i: i32| CoreVal::Static(s.tree.int(i));
        if search.call.gives == SearchGives::Found {
            let mut found = self.bool(false);
            for i in order {
                let i = at(self, i);
                found = self.short(false, found, |s| s.passes(search, i, st))?;
            }
            return Ok(found);
        }
        let mut found = none.clone();
        for i in order {
            let i = at(self, i);
            let open = self.eq(found.clone(), none.clone(), id)?;
            found = self.cond(
                open,
                |s| {
                    let hit = s.passes(search, i.clone(), st)?;
                    s.select(hit, i, none.clone())
                },
                |_| Ok(found.clone()),
            )?;
        }
        match search.call.gives {
            SearchGives::Found | SearchGives::Position => Ok(found),
            SearchGives::Rest => {
                let mut xs = Vec::with_capacity(len as usize);
                for i in 1..=len {
                    let i = at(self, i);
                    xs.push(self.element(search, i, st)?.value);
                }
                let without = |s: &mut Self, gone: usize| {
                    let mut kept = xs.clone();
                    kept.remove(gone);
                    s.make_seq(kept, id)
                };
                if let Some(gone) = static_int(&found) {
                    return match usize::try_from(gone) {
                        Ok(gone @ 1..) => without(self, gone - 1),
                        _ => self.make_seq(xs, id),
                    };
                }
                let mut rest = self.make_seq(xs.clone(), id)?;
                for i in lo..=hi {
                    let i_at = at(self, i);
                    let here = self.eq(found.clone(), i_at, id)?;
                    let kept = without(self, (i - 1) as usize)?;
                    rest = self.select(here, kept, rest)?;
                }
                Ok(rest)
            }
        }
    }

    /// The position found among `len` written elements where the bounds vary
    fn searched_within(
        &mut self,
        search: &Search<'a>,
        len: i32,
        [from, to]: [CoreVal; 2],
        st: &St,
    ) -> R<CoreVal> {
        let id = search.id;
        let none = self.int(0)?;
        let mut order: Vec<i32> = (1..=len).collect();
        if search.call.order == SearchOrder::Backward {
            order.reverse();
        }
        let mut found = none.clone();
        for i in order {
            let i = CoreVal::Static(self.tree.int(i));
            let open = self.eq(found.clone(), none.clone(), id)?;
            let above = self.compare(CoreBinOp::Ge, i.clone(), from.clone(), id)?;
            let below = self.compare(CoreBinOp::Le, i.clone(), to.clone(), id)?;
            let inside = self.connect(true, above, below);
            let open = self.connect(true, open, inside);
            found = self.cond(
                open,
                |s| {
                    let hit = s.passes(search, i.clone(), st)?;
                    s.select(hit, i, none.clone())
                },
                |_| Ok(found.clone()),
            )?;
        }
        Ok(found)
    }

    fn searched_in_loop(
        &mut self,
        search: &Search<'a>,
        [from, to]: [CoreVal; 2],
        st: &St,
    ) -> R<CoreVal> {
        let id = search.id;
        let domain = Domain::Interval {
            lo: from.clone(),
            hi: to.clone(),
        };
        if search.call.gives == SearchGives::Found && search.call.order == SearchOrder::Forward {
            return self.test_members(false, domain, |s, i| s.passes(search, i, st));
        }
        let (bound, key) = self.bound(domain);
        let source = FoldSource::Members(IterPlan {
            bounds: vec![bound],
        });
        let none = self.int(0)?;
        let found = self.fold_loop(none.clone(), source, id, |s, acc| {
            let open = s.eq(acc.clone(), none.clone(), id)?;
            s.cond(
                open,
                |s| {
                    let i = match search.call.order {
                        SearchOrder::Forward => key.clone(),
                        SearchOrder::Backward => {
                            let past = s.arith(CoreBinOp::Sub, to.clone(), key.clone(), id)?;
                            s.arith(CoreBinOp::Add, from.clone(), past, id)?
                        }
                    };
                    let hit = s.passes(search, i.clone(), st)?;
                    s.select(hit, i, none.clone())
                },
                |_| Ok(acc.clone()),
            )
        })?;
        match search.call.gives {
            SearchGives::Position => Ok(found),
            SearchGives::Found => {
                let missed = self.eq(found, none, id)?;
                Ok(self.not(missed))
            }
            SearchGives::Rest => {
                let Elements::Whole { value, .. } = &search.elements else {
                    return unsupported(DeclineRule::OperandSort, "a search without a sequence");
                };
                let most = self.longest(value, id)?;
                let room = self.room_for(most);
                self.sequence_walk(search.len.clone(), room, id, |s, i, acc| {
                    let gone = s.eq(i.clone(), found.clone(), id)?;
                    s.cond(
                        gone,
                        |_| Ok(acc.clone()),
                        |s| {
                            let x = s.apply(value.clone(), i, id)?;
                            s.extend(true, acc.clone(), x, id)
                        },
                    )
                })
            }
        }
    }

    fn element(&mut self, search: &Search<'a>, i: CoreVal, st: &St) -> R<Evaluated> {
        let index = || {
            static_int(&i)
                .and_then(|i| usize::try_from(i - 1).ok())
                .map_or_else(
                    || unsupported(DeclineRule::RuntimeOperand, "a varying position"),
                    Ok,
                )
        };
        match &search.elements {
            Elements::Written(xs) => self.operand(&xs[index()?], &search.env, st),
            Elements::Each(xs) => Ok(xs[index()?].clone()),
            Elements::Whole {
                value,
                repeats,
                enumerated,
            } => {
                let x = self.apply(value.clone(), i, search.id)?;
                Ok(repeats.of(x).reducible(*enumerated))
            }
        }
    }

    fn passes(&mut self, search: &Search<'a>, i: CoreVal, st: &St) -> R<CoreVal> {
        let id = search.id;
        match &search.test {
            Test::Equals { sought, value } => {
                if let (Elements::Written(xs), Some(i)) = (&search.elements, static_int(&i)) {
                    return self.equal([&xs[(i - 1) as usize], sought], &search.env, st, id);
                }
                let Some(sought_value) = value.clone() else {
                    return unsupported(DeclineRule::RuntimeOperand, "a varying position");
                };
                let x = self.element(search, i, st)?.value;
                self.equal_values(
                    [search.call.sequence, sought],
                    [x, sought_value],
                    &search.env,
                    st,
                    id,
                )
            }
            Test::Holds { body, outer } => {
                let x = self.element(search, i, st)?;
                let inner = self.push_env(outer, vec![Bound::Val(x)]);
                let given = self.callback(|s| s.unfold(|s| s.value(body, &inner, st)))?;
                self.method_test(given, search.call.name(), id)
            }
        }
    }

    /// The result of an operator a module's method tests with. The method checks its kind
    /// after the operator has returned
    pub(in crate::pipeline::specialize) fn method_test(
        &mut self,
        given: CoreVal,
        method: &str,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let error = (
            FaultCause::ModuleError,
            format!("{method} expected a Boolean result"),
        );
        match sorts::of(&given) {
            Sort::Bool => Ok(given),
            Sort::Dynamic if self.has_arena() => Ok(self.of_kind(given, Sort::Bool, error, id)),
            Sort::Dynamic | Sort::Bottom => unsupported(
                DeclineRule::RuntimeOperand,
                format!("an unknown {method} predicate result"),
            ),
            Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. } => self.fail(error.0, error.1, id),
        }
    }
}
