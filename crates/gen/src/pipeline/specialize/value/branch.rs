//! Boolean operators and the values a condition picks between, each operand evaluated only where
//! TLC evaluates it

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, Literal, Name};

use super::super::entries::Evaluated;
use super::super::env::Env;
use super::super::{Failing, Fails, Halt, R, Spec, St, sorts, static_bool, unsupported};
use super::Demand;
use crate::pipeline::analysis::{ShapeId, same_call};
use crate::pipeline::core_ir::{Block, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, End, Sort, Stmt};

/// How an arm of a conditional ended: the statements it wrote and the value it yields, or the
/// regions that raise
enum Arm {
    Yields(Vec<Stmt>, CoreVal),
    Fails(Failing),
}

impl Arm {
    pub(super) fn sort(&self) -> Sort {
        match self {
            Arm::Yields(_, v) => sorts::of(v),
            Arm::Fails(_) => Sort::Bottom,
        }
    }

    pub(super) fn block(self) -> Block {
        match self {
            Arm::Yields(stmts, v) => Block {
                stmts,
                end: End::Yield(v),
            },
            Arm::Fails(f) => Block {
                stmts: f.stmts,
                end: f.fails.end(),
            },
        }
    }
}

impl<'a> Spec<'a> {
    pub(super) fn if_value(
        &mut self,
        c: &'a Expr,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        self.if_by(c, [a, b], env, st, &|s, arm| s.evaluated(arm, env, st, d))
    }

    /// `IF c THEN a ELSE b`, where `f` gives the value of the arm it takes
    pub(in crate::pipeline::specialize) fn if_by(
        &mut self,
        c: &'a Expr,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        f: &dyn Fn(&mut Self, &'a Expr) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let c = self.truth(c, env, st, "an IF condition")?;
        // one value, whatever `c` is: a definition that names another in both arms, as those it
        // names do in theirs, would take code for every path
        if same_call(a, b, env) {
            return f(self, a);
        }
        self.conditional_value(c, |s| f(s, a), |s| f(s, b))
    }

    pub(super) fn implies(
        &mut self,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let a = self.truth(a, env, st, "an implication")?;
        let na = self.not(a);
        self.short(false, na, |s| s.truth(b, env, st, "an implication"))
    }

    pub(super) fn equivalent(
        &mut self,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC evaluates both operands before checking either is a Boolean
        let entries = self.entries;
        let va = self.value(a, env, st)?;
        let vb = self.value(b, env, st)?;
        self.entries = entries;
        let a = self.boolean(va, "an equivalence", Some(a.id()))?;
        let b = self.boolean(vb, "an equivalence", Some(b.id()))?;
        self.eq(a, b, id)
    }

    // Booleans and conditionals

    /// `v` as a Boolean, TLC's error for a value of another kind
    pub(in crate::pipeline::specialize) fn boolean(
        &mut self,
        v: CoreVal,
        what: &str,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let non_boolean = |s: &mut Self, shown: String| {
            s.fail(
                FaultCause::EvalError,
                format!("A non-boolean expression ({shown}) was used as {what}"),
                id,
            )
        };
        match &v {
            CoreVal::Static(c) => match static_bool(&v) {
                Some(_) => Ok(v),
                None => {
                    let shown = c.to_string();
                    non_boolean(self, shown)
                }
            },
            CoreVal::Dynamic(_, Sort::Bool) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let label = format!("A non-boolean expression was used as {what}");
                Ok(self.of_kind(v, Sort::Bool, (FaultCause::EvalError, label), id))
            }
            CoreVal::Dynamic(_, Sort::Bottom) => self.no_value(what, id),
            CoreVal::Dynamic(_, Sort::Dynamic) => unsupported(
                DeclineRule::VaryingShape,
                format!("{what} whose shape varies across states"),
            ),
            CoreVal::Dynamic(
                _,
                Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) => non_boolean(self, "a value that is no Boolean".into()),
        }
    }

    pub(in crate::pipeline::specialize) fn not(&mut self, v: CoreVal) -> CoreVal {
        match static_bool(&v) {
            Some(b) => self.bool(!b),
            None => self.bind(CoreExpr::Unary(CoreUnOp::Not, v), Sort::Bool),
        }
    }

    /// `a /\ b` (`and`) or `a \/ b` over Booleans already evaluated, folded where one is known
    pub(in crate::pipeline::specialize) fn connect(
        &mut self,
        and: bool,
        a: CoreVal,
        b: CoreVal,
    ) -> CoreVal {
        match (static_bool(&a), static_bool(&b)) {
            (Some(x), _) if x != and => a,
            (Some(_), _) => b,
            (_, Some(y)) if y == and => a,
            (_, Some(_)) => b,
            (None, None) => {
                let op = if and { CoreBinOp::And } else { CoreBinOp::Or };
                self.bind(CoreExpr::Binary(op, a, b), Sort::Bool)
            }
        }
    }

    /// Runs `f` in a scope of its own, as one arm of a conditional
    fn arm(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Arm> {
        self.conditional(|s| {
            s.open();
            let r = f(s);
            s.end_arm(r)
        })
    }

    /// Closes the scope of an arm that ended with `r`
    fn end_arm(&mut self, r: R<CoreVal>) -> R<Arm> {
        let r = match r {
            Ok(v) => Ok(v),
            Err(h) => Err(self.closed(h)),
        };
        let stmts = self.close();
        match r {
            Ok(v) => Ok(Arm::Yields(stmts, v)),
            Err(fails) => Ok(Arm::Fails(Failing {
                stmts,
                fails: fails?,
            })),
        }
    }

    /// `IF c THEN a ELSE b` over values, each arm evaluated only where TLC evaluates it
    pub(in crate::pipeline::specialize) fn cond(
        &mut self,
        c: CoreVal,
        a: impl FnOnce(&mut Self) -> R<CoreVal>,
        b: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match static_bool(&c) {
            Some(true) => return a(self),
            Some(false) => return b(self),
            None => {}
        }
        let x = self.arm(a)?;
        let y = self.arm(b)?;
        self.join_arms(c, x, y)
    }

    /// The value `IF c` leaves with from arms already walked
    fn join_arms(&mut self, c: CoreVal, x: Arm, y: Arm) -> R<CoreVal> {
        match (x, y) {
            (Arm::Fails(fx), Arm::Fails(fy)) => Err(Halt::Fails(Fails::If {
                cond: c,
                then: Box::new(fx),
                els: Box::new(fy),
            })),
            (Arm::Yields(sx, vx), Arm::Yields(sy, vy)) if sx.is_empty() && sy.is_empty() => {
                self.select(c, vx, vy)
            }
            (x, y) => {
                // the one value the arms leave the conditional with, where it is known: it
                // needs no temporary, only the arms' checks and effects
                let known = match (&x, &y) {
                    (Arm::Yields(_, v @ CoreVal::Static(_)), Arm::Fails(_))
                    | (Arm::Fails(_), Arm::Yields(_, v @ CoreVal::Static(_))) => Some(v.clone()),
                    (Arm::Yields(_, v @ CoreVal::Static(_)), Arm::Yields(_, w)) if v == w => {
                        Some(v.clone())
                    }
                    (Arm::Yields(..) | Arm::Fails(_), Arm::Yields(..) | Arm::Fails(_)) => None,
                };
                if let Some(v) = known {
                    let join = self.b.fresh_temp(Sort::Bool);
                    let done = |arm: Arm| match arm {
                        Arm::Yields(stmts, _) => Arm::Yields(stmts, self.bool(true)),
                        failing @ Arm::Fails(_) => failing,
                    };
                    let (then, els) = (done(x).block(), done(y).block());
                    self.b.push(Stmt::If {
                        cond: c,
                        join,
                        sort: Sort::Bool,
                        then,
                        els,
                    });
                    return Ok(v);
                }
                let sort = sorts::join(&x.sort(), &y.sort());
                if sorts::has_dynamic(&sort) && !self.has_arena() {
                    return unsupported(
                        DeclineRule::VaryingShape,
                        "a conditional whose arms have values of different shapes",
                    );
                }
                let shapes: Vec<ShapeId> = [&x, &y]
                    .into_iter()
                    .filter_map(|arm| match arm {
                        Arm::Yields(_, v) => Some(self.shape(v)),
                        Arm::Fails(_) => None,
                    })
                    .collect();
                let shape = self.shapes.join_all(shapes);
                let mut joined = |arm: Arm| match arm {
                    Arm::Yields(stmts, v) => {
                        let (stmts, v) = self.arm_as(stmts, v, &sort);
                        Arm::Yields(stmts, v).block()
                    }
                    failing @ Arm::Fails(_) => failing.block(),
                };
                let (then, els) = (joined(x), joined(y));
                let join = self.temp(sort.clone(), shape);
                self.b.push(Stmt::If {
                    cond: c,
                    join,
                    sort: sort.clone(),
                    then,
                    els,
                });
                Ok(CoreVal::Dynamic(join, sort))
            }
        }
    }

    /// `a /\ rest` (`and`) or `a \/ rest`, evaluating `rest` only where `a` does not decide
    /// it, as TLC short-circuits
    pub(in crate::pipeline::specialize) fn short(
        &mut self,
        and: bool,
        a: CoreVal,
        rest: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let decided = self.bool(!and);
        if and {
            self.cond(a, rest, |_| Ok(decided))
        } else {
            self.cond(a, |_| Ok(decided), rest)
        }
    }

    pub(super) fn junction(
        &mut self,
        and: bool,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let what = if and { "a conjunct" } else { "a disjunct" };
        let mut acc = self.bool(and);
        for x in xs {
            acc = self.short(and, acc, |s| s.truth(x, env, st, what))?;
            if static_bool(&acc) == Some(!and) {
                break;
            }
        }
        Ok(acc)
    }

    /// A total choice between two values joined to one sort
    pub(in crate::pipeline::specialize) fn select(
        &mut self,
        c: CoreVal,
        x: CoreVal,
        y: CoreVal,
    ) -> R<CoreVal> {
        match static_bool(&c) {
            Some(true) => return Ok(x),
            Some(false) => return Ok(y),
            None => {}
        }
        if x == y {
            return Ok(x);
        }
        match (static_bool(&x), static_bool(&y)) {
            (Some(true), _) if sorts::of(&y) == Sort::Bool => return Ok(self.connect(false, c, y)),
            (_, Some(false)) if sorts::of(&x) == Sort::Bool => return Ok(self.connect(true, c, x)),
            (Some(false), _) if sorts::of(&y) == Sort::Bool => {
                let not = self.not(c);
                return Ok(self.connect(true, not, y));
            }
            (_, Some(true)) if sorts::of(&x) == Sort::Bool => {
                let not = self.not(c);
                return Ok(self.connect(false, not, x));
            }
            _ => {}
        }
        let sort = sorts::join(&sorts::of(&x), &sorts::of(&y));
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                "a conditional whose arms have values of different shapes",
            );
        }
        // a choice joins both to a wider sort, whose conversions no value fails
        let (x, y) = (self.convert(x, &sort, None), self.convert(y, &sort, None));
        Ok(self.bind(
            CoreExpr::Select {
                cond: c,
                then_val: x,
                else_val: y,
            },
            sort,
        ))
    }

    /// The error of the CASE `e` none of whose guards holds
    pub(in crate::pipeline::specialize) fn no_case<T>(&mut self, e: &Expr) -> R<T> {
        self.fail(
            FaultCause::EvalError,
            "Attempted to evaluate a CASE with no conditions true".into(),
            Some(e.id()),
        )
    }

    pub(super) fn case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
        d: Demand,
    ) -> R<Evaluated> {
        self.case_by(arms, other, env, st, e, &|s, arm| {
            s.evaluated(arm, env, st, d)
        })
    }

    /// The `CASE` `e`, where `f` gives the value of the arm it takes
    pub(in crate::pipeline::specialize) fn case_by(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
        f: &dyn Fn(&mut Self, &'a Expr) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => f(self, o),
                None => self.no_case(e),
            };
        };
        let c = self.truth(p, env, st, "a CASE guard")?;
        self.conditional_value(c, |s| f(s, x), |s| s.case_by(rest, other, env, st, e, f))
    }
}

/// The items of the tuple or record written out that `e` selects one of, and its index
pub(super) fn selected_item(e: &Expr) -> Option<(Vec<&Expr>, usize)> {
    if let ExprKind::App(container, args) = &e.kind {
        return selection(container, args);
    }
    if let ExprKind::Field(record, name) = &e.kind {
        return field_selection(record, *name);
    }
    None
}

/// The elements of the literal record `record`, and the index of the field `name` in them
pub(super) fn field_selection(record: &Expr, name: Name) -> Option<(Vec<&Expr>, usize)> {
    let ExprKind::Record(fields) = &record.kind else {
        return None;
    };
    let at = fields.iter().position(|(field, _)| *field == name)?;
    Some((fields.iter().map(|(_, value)| value).collect(), at))
}

/// The elements and selected index of a literal tuple or record projection
pub(super) fn selection<'a>(f: &'a Expr, args: &[Expr]) -> Option<(Vec<&'a Expr>, usize)> {
    let [arg] = args else { return None };
    match (&f.kind, &arg.kind) {
        (ExprKind::Tuple(items), ExprKind::Lit(Literal::Int(i))) => {
            let at = usize::try_from(*i).ok()?.checked_sub(1)?;
            (at < items.len()).then(|| (items.iter().collect(), at))
        }
        (ExprKind::Record(fields), ExprKind::Lit(Literal::Str(name))) => {
            let at = fields.iter().position(|(field, _)| field == name)?;
            Some((fields.iter().map(|(_, value)| value).collect(), at))
        }
        _ => None,
    }
}
