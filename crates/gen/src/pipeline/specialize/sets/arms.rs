//! Membership in a set whose form a condition picks, alone or as an operand of a `\cup`
//!
//! Each condition splits the walk, so every arm tests the member against sets whose forms are
//! known. An operand runs once, all of the left one before any of the right one, as
//! `Tool.evalAppl` evaluates both before it hands them to `\cup`

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};

use super::super::entries::{Evaluated, empty_set};
use super::super::env::{Env, track_env};
use super::super::{R, Spec, St, sorts};
use super::SetVal;
use super::filter::union;
use crate::pipeline::analysis::{ShapeFrames, UnionOrder};
use crate::pipeline::core_ir::{CoreVal, SetOp};

/// How many names and unions the search for a condition visits
const VISITS: u32 = 1 << 10;

/// A member evaluated before the set it is tested against
pub(super) struct Tested<'e, 'a> {
    pub expr: &'a Expr,
    pub env: &'e Env<'a>,
    pub value: CoreVal,
}

/// What a name or label stands for, where evaluating it evaluates `body` in `env`
struct Named<'a> {
    body: &'a Expr,
    env: Env<'a>,
    /// Whether TLC notes no place the set was written in, as it may have kept the value
    kept: bool,
}

/// An operand of a `\cup`, evaluated in the arms its conditions took
#[derive(Clone)]
enum Operand<'a> {
    /// A set TLC computed at once. It is listed canonically, and so is every set in it, where
    /// that is `known`
    Listed { set: Evaluated, known: bool },
    /// A set TLC certainly keeps lazily where it is `lazy`, or may keep
    Kept {
        set: SetVal<'a>,
        lazy: bool,
        tests_subsets: bool,
    },
}

impl<'a> Operand<'a> {
    fn reduces(&self) -> Option<bool> {
        match self {
            Self::Listed { .. } => Some(true),
            Self::Kept { lazy, .. } => lazy.then_some(false),
        }
    }

    fn tests_subsets(&self) -> bool {
        match self {
            Self::Listed { .. } => false,
            Self::Kept { tests_subsets, .. } => *tests_subsets,
        }
    }

    fn into_set(self) -> SetVal<'a> {
        match self {
            Self::Listed { set, known: true } => SetVal::Value(set.value),
            Self::Listed { set, known: false } => {
                SetVal::Doubtful(Box::new(SetVal::Value(set.value)))
            }
            Self::Kept { set, .. } => set,
        }
    }

    /// This set where TLC notes the place of the expression that gave it, if `fresh`
    fn noted(self, fresh: bool) -> Self {
        if !fresh {
            return self;
        }
        Self::Kept {
            lazy: self.reduces() == Some(false),
            tests_subsets: self.tests_subsets(),
            set: SetVal::Sourced(Box::new(self.into_set())),
        }
    }
}

impl<'a> Spec<'a> {
    /// Whether `member` is in the set `s` denotes, tested in the arm each condition takes. TLC
    /// wraps what a test of a set it evaluates `fresh` raises
    pub(super) fn member_by_arms(
        &mut self,
        member: &Tested<'_, 'a>,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        fresh: bool,
    ) -> R<CoreVal> {
        if !self.picks_form(s, env, st) {
            return self.settled_member_of(member, s, env, st, fresh);
        }
        if let Some(Named { body, env, kept }) = self.entered_name(s, env) {
            return self.member_by_arms(member, body, &env, st, fresh && !kept);
        }
        if let ExprKind::If(c, yes, no) = &s.kind {
            let c = self.truth(c, env, st, "an IF condition")?;
            return self.cond(
                c,
                |s| s.member_by_arms(member, yes, env, st, fresh),
                |s| s.member_by_arms(member, no, env, st, fresh),
            );
        }
        self.by_operand(s, env, st, fresh, &|sp, set| {
            let tests_subsets = set.tests_subsets();
            sp.tested_in(member, &set.into_set(), tests_subsets, st, Some(s.id()))
        })
    }

    /// The answer `then` gives for the operand `e` in each arm its conditions may take
    fn by_operand(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        fresh: bool,
        then: &dyn Fn(&mut Self, Operand<'a>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        if !self.picks_form(e, env, st) {
            let operand = self.evaluated_operand(e, env, st)?;
            return then(self, operand);
        }
        if let Some(Named { body, env, .. }) = self.entered_name(e, env) {
            return self.by_operand(body, &env, st, fresh, then);
        }
        if let ExprKind::If(c, yes, no) = &e.kind {
            let c = self.truth(c, env, st, "an IF condition")?;
            return self.cond(
                c,
                |s| s.by_operand(yes, env, st, fresh, then),
                |s| s.by_operand(no, env, st, fresh, then),
            );
        }
        let ExprKind::Builtin(BuiltinId::Union, args) = &e.kind else {
            unreachable!("only names, conditions and unions pick a form")
        };
        let id = Some(e.id());
        self.by_operand(&args[0], env, st, false, &|s, left| {
            s.by_operand(&args[1], env, st, false, &|s, right| {
                let both = s.united(left.clone(), right, fresh, id)?;
                then(s, both)
            })
        })
    }

    fn evaluated_operand(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Operand<'a>> {
        let reduces = self.form(st, e, env).reduces();
        if reduces == Some(true) {
            let set = self.operand(e, env, st)?;
            let known = self.computed_val(st, e, env, &set.value);
            return Ok(Operand::Listed { set, known });
        }
        let form = self.inspected(e, env, st, false);
        let tests_subsets = form.tests_subsets();
        Ok(Operand::Kept {
            set: self.form_val(form, st)?,
            lazy: reduces == Some(false),
            tests_subsets,
        })
    }

    /// `left \cup right` as TLC holds it: the right one where the left is the empty
    /// enumeration, one enumeration of two sets computed at once, and a lazy union of others
    fn united(
        &mut self,
        left: Operand<'a>,
        right: Operand<'a>,
        fresh: bool,
        id: Option<ExprId>,
    ) -> R<Operand<'a>> {
        match (left, right) {
            (Operand::Listed { set, .. }, right) if empty_set(&set.value) => Ok(right.noted(fresh)),
            (Operand::Listed { set: a, known: l }, Operand::Listed { set: b, known: r }) => {
                let known = l && r;
                let sorts = [&a.value, &b.value].map(sorts::of);
                self.compared(&sorts[0], &sorts[1], id, |_| !known)?;
                let both = [Some(true); 2];
                let set =
                    self.combine_evaluated(SetOp::Union, [a, b], both, known, id, |_| false)?;
                Ok(Operand::Listed { set, known })
            }
            (left, right) => {
                let forms = [left.reduces(), right.reduces()];
                let lazy = forms.contains(&Some(false));
                let order = UnionOrder::of(forms[0], forms[1]).filter(|_| lazy);
                let tests_subsets = left.tests_subsets() || right.tests_subsets();
                let set = union(order, vec![left.into_set(), right.into_set()]);
                Ok(Operand::Kept {
                    set,
                    lazy,
                    tests_subsets,
                }
                .noted(fresh))
            }
        }
    }

    /// Whether a condition picks the form TLC holds the set `e` in, or that of an operand
    fn picks_form(&self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> bool {
        self.picks_within(e, env, st, &mut VISITS.clone())
    }

    fn picks_within(&self, e: &'a Expr, env: &Env<'a>, st: &St<'a>, visits: &mut u32) -> bool {
        let Some(left) = visits.checked_sub(1) else {
            return false;
        };
        *visits = left;
        if let Some(Named { body, env, .. }) = self.named(e, env) {
            return self.picks_within(body, &env, st, visits);
        }
        match &e.kind {
            ExprKind::If(..) => self.form(st, e, env).reduces().is_none(),
            ExprKind::Builtin(BuiltinId::Union, args) => {
                args.iter().any(|x| self.picks_within(x, env, st, visits))
            }
            _ => false,
        }
    }

    /// [`Self::named`] for a body about to be evaluated, in frames that tell its loop
    fn entered_name(&mut self, e: &'a Expr, env: &Env<'a>) -> Option<Named<'a>> {
        let mut name = self.named(e, env)?;
        match &e.kind {
            ExprKind::Let(g, _) => name.env = self.let_env(g, env),
            _ => track_env(&mut self.frames, &name.env),
        }
        Some(name)
    }

    /// The expression `e` names, where TLC evaluates it at each use. The value of a name with
    /// effects TLC shares between uses is left to its one evaluation
    fn named(&self, e: &'a Expr, env: &Env<'a>) -> Option<Named<'a>> {
        match &e.kind {
            ExprKind::Label(x) => Some(Named {
                body: x,
                env: env.clone(),
                kept: false,
            }),
            ExprKind::Let(g, body) => Some(Named {
                body,
                env: env.let_group(g),
                kept: false,
            }),
            ExprKind::Local(slot) => {
                let (body, at) = env.alias(*slot)?;
                (!self.effects_of(body, &at).any()).then_some(Named {
                    body,
                    env: at,
                    kept: false,
                })
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                let evaluated = matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
                let plain = def.params.is_empty()
                    && !def.recursive
                    && !def.rec_fn
                    && def.rec_dom_owner.is_none();
                (plain && !evaluated).then_some(Named {
                    body: &def.body,
                    env: None,
                    kept: true,
                })
            }
            _ => None,
        }
    }
}
