//! The members an assignment takes from a set whose evaluation has effects
//!
//! TLC evaluates the set, its conditions in written order, before it lists a member. Each
//! condition splits the walk, so every path lists a set whose form is known

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};

use super::super::env::Env;
use super::super::{Halt, Mode, R, Spec, St, sorts, unsupported};
use super::stream::{Members, Stream};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{UnionForm, UnionOrder};
use crate::pipeline::core_ir::{Action, CoreVal};
use crate::pipeline::types::DeclineReason;

/// A set TLC has evaluated on the path its conditions took, before it lists a member
#[derive(Clone)]
struct Chosen<'a> {
    stream: Stream<'a>,
    /// Whether TLC computed the set at once
    reduces: Option<bool>,
}

/// The rest of the walk, run on each path
type Then<'f, 'a, T> = &'f dyn Fn(&mut Spec<'a>, T) -> R<Action>;

impl<'a> Spec<'a> {
    /// Gives `then` the members `x' \in e` assigns, in TLC's order
    pub(in crate::pipeline::specialize) fn streamed(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: Then<'_, 'a, Stream<'a>>,
    ) -> R<Action> {
        if st.mode == Mode::Witness || !self.effects_of(e, env).any() {
            let members = self.stream(e, env, st)?;
            return then(self, members);
        }
        self.chosen(e, env, st, &|s, set| then(s, set.stream))
    }

    fn chosen(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: Then<'_, 'a, Chosen<'a>>,
    ) -> R<Action> {
        self.charge(1)?;
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return unsupported(
                DeclineRule::LoweringCapacityLimit,
                "an assignment through deeply nested set definitions",
            );
        };
        let env = &env;
        if let Some(body) = self.evaluated_at_each_use(e) {
            return self.unfold(|s| s.chosen(body, &None, st, then));
        }
        let class = self.form(st, e, env);
        match &e.kind {
            ExprKind::If(c, yes, no) => {
                let c = self.truth(c, env, st, "an IF condition")?;
                self.split(
                    c,
                    |s| s.chosen(yes, env, st, then),
                    |s| s.chosen(no, env, st, then),
                )
            }
            ExprKind::Case(arms, other) => {
                self.chosen_case(arms, other.as_deref(), e, env, st, then)
            }
            ExprKind::Builtin(BuiltinId::Union, args)
                if let [a, b] = args.as_slice()
                    && class.reduces().is_none() =>
            {
                self.chosen(a, env, st, &|s, a| {
                    s.chosen(b, env, st, &|s, b| {
                        let set = s.chosen_union(a.clone(), b, e.id())?;
                        then(s, set)
                    })
                })
            }
            _ => {
                let set = Chosen {
                    stream: self.stream(e, env, st)?,
                    reduces: class.reduces(),
                };
                then(self, set)
            }
        }
    }

    fn chosen_case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: Then<'_, 'a, Chosen<'a>>,
    ) -> R<Action> {
        let Some(((guard, set), rest)) = arms.split_first() else {
            return match other {
                Some(set) => self.chosen(set, env, st, then),
                None => self.no_case(e),
            };
        };
        let c = self.truth(guard, env, st, "a CASE guard")?;
        self.split(
            c,
            |s| s.chosen(set, env, st, then),
            |s| s.chosen_case(rest, other, e, env, st, then),
        )
    }

    /// `a \cup b` of two sets TLC has evaluated: one set where it computed both at once, else
    /// a lazy union, which lists a computed operand first
    fn chosen_union(&mut self, a: Chosen<'a>, b: Chosen<'a>, id: ExprId) -> R<Chosen<'a>> {
        let id = Some(id);
        if (a.reduces, b.reduces) == (Some(true), Some(true)) {
            let (Stream::Walked(Members::Static(xs)), Stream::Walked(Members::Static(ys))) =
                (a.stream, b.stream)
            else {
                return unsupported(
                    DeclineRule::RuntimeOperand,
                    "a union TLC lists at once of sets known only at run time",
                );
            };
            let sides = [&xs, &ys].map(|ms| self.tree.set(ms.clone()));
            let [xs_set, ys_set] = sides;
            let sorts = [self.op(xs_set, id)?, self.op(ys_set, id)?]
                .map(|set| sorts::of(&CoreVal::Static(set)));
            self.compared(&sorts[0], &sorts[1], id, |_| true)?;
            let both = self.op(self.tree.set([xs, ys].concat()), id)?;
            return Ok(Chosen {
                stream: Stream::listed(self.set_members(&both, id)?.to_vec()),
                reduces: Some(true),
            });
        }
        let UnionForm::Lazy(Some(order)) = UnionForm::of(a.reduces, b.reduces) else {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "an assignment from a union whose side TLC may or may not hold reduced, \
                      which decides the order it enumerates"
                    .into(),
            }));
        };
        let (first, second) = match order {
            UnionOrder::Written => (a.stream, b.stream),
            UnionOrder::Swapped => (b.stream, a.stream),
        };
        Ok(Chosen {
            stream: first.then(second, id)?,
            reduces: Some(false),
        })
    }

    /// The body of the constant definition `e` names, where it has effects and startup kept no
    /// value of it: TLC evaluates such a definition again at each use
    pub(super) fn evaluated_at_each_use(&self, e: &'a Expr) -> Option<&'a Expr> {
        let ExprKind::Call(op, args) = &e.kind else {
            return None;
        };
        let def = &self.input.program.ops[*op];
        let kept = matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
        (args.is_empty()
            && !kept
            && def.params.is_empty()
            && !def.rec_fn
            && !def.recursive
            && def.rec_dom_owner.is_none())
        .then_some(&def.body)
    }

    /// TLC's error for the CASE `e`, whose guards all fail
    pub(in crate::pipeline::specialize) fn no_case<T>(&mut self, e: &Expr) -> R<T> {
        self.fail(
            FaultCause::EvalError,
            "Attempted to evaluate a CASE with no conditions true".into(),
            Some(e.id()),
        )
    }
}
