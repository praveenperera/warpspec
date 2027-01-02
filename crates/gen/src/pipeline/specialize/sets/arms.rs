//! Membership in a set whose form a condition picks, alone or as an operand of a `\cup`
//!
//! Each condition splits the walk, so every arm tests the member against sets whose forms are
//! known. An operand runs once, all of the left one before any of the right one, as
//! `Tool.evalAppl` evaluates both before it hands them to `\cup`

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};

use super::super::entries::{Evaluated, empty_set};
use super::super::env::{Bound, Callable, Env, lookup, track_env};
use super::super::value::{comparable, mixed};
use super::super::{Mode, R, Spec, St, sorts};
use super::SetVal;
use crate::pipeline::analysis::{ShapeFrames, UnionForm};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, SetOp, Sort};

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

/// The arms of a conditional, in the order TLC tries them
enum Arms<'a> {
    If(&'a Expr, &'a Expr, &'a Expr),
    Case(&'a [(Expr, Expr)], Option<&'a Expr>),
}

impl<'a> Arms<'a> {
    fn of(e: &'a Expr) -> Option<Self> {
        match &e.kind {
            ExprKind::If(c, yes, no) => Some(Self::If(c, yes, no)),
            ExprKind::Case(arms, other) => Some(Self::Case(arms, other.as_deref())),
            _ => None,
        }
    }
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
        if let Some(Named { body, env, kept }) = self.entered_name(s, env, st)? {
            return self.member_by_arms(member, body, &env, st, fresh && !kept);
        }
        if let Some(arms) = Arms::of(s) {
            return self.by_arm(arms, s, env, st, &|sp, arm| {
                sp.member_by_arms(member, arm, env, st, fresh)
            });
        }
        self.by_operand(s, env, st, fresh, &|sp, set| {
            let tests_subsets = set.tests_subsets();
            sp.tested_in(member, &set.into_set(), tests_subsets, st, Some(s.id()))
        })
    }

    /// The answer `then` gives for the arm the conditional `e` takes
    fn by_arm(
        &mut self,
        arms: Arms<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: &dyn Fn(&mut Self, &'a Expr) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match arms {
            Arms::If(c, yes, no) => {
                let c = self.truth(c, env, st, "an IF condition")?;
                self.cond(c, |s| then(s, yes), |s| then(s, no))
            }
            Arms::Case([(guard, arm), rest @ ..], other) => {
                let c = self.truth(guard, env, st, "a CASE guard")?;
                let rest = Arms::Case(rest, other);
                self.cond(c, |s| then(s, arm), |s| s.by_arm(rest, e, env, st, then))
            }
            Arms::Case([], Some(other)) => then(self, other),
            Arms::Case([], None) => self.no_case(e),
        }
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
        if let Some(Named { body, env, .. }) = self.entered_name(e, env, st)? {
            return self.by_operand(body, &env, st, fresh, then);
        }
        if let Some(arms) = Arms::of(e) {
            return self.by_arm(arms, e, env, st, &|sp, arm| {
                sp.by_operand(arm, env, st, fresh, then)
            });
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
            // a `\cup` keeps an operand that is no set, and raises once a test reaches it
            if !may_be_set(&sorts::of(&set.value)) {
                return Ok(Operand::Kept {
                    set: SetVal::Value(set.value),
                    lazy: true,
                    tests_subsets: false,
                });
            }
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
                let held = UnionForm::of(left.reduces(), right.reduces());
                let tests_subsets = left.tests_subsets() || right.tests_subsets();
                let set = self.union_val(held, vec![left.into_set(), right.into_set()], id)?;
                Ok(Operand::Kept {
                    set,
                    lazy: matches!(held, UnionForm::Lazy(_)),
                    tests_subsets,
                }
                .noted(fresh))
            }
        }
    }

    /// A union of `parts` TLC holds as `held`. Where it may build one enumeration, the members
    /// of the parts must compare and fit, as a test that stops in one part shows neither
    pub(super) fn union_val(
        &mut self,
        held: UnionForm,
        parts: Vec<SetVal<'a>>,
        id: Option<ExprId>,
    ) -> R<SetVal<'a>> {
        match held {
            UnionForm::Lazy(Some(order)) => return Ok(SetVal::Union(order.arrange(parts))),
            UnionForm::Lazy(None) => {}
            UnionForm::MayBuild => self.may_build(&parts, id)?,
        }
        Ok(SetVal::Doubtful(Box::new(SetVal::Union(parts))))
    }

    fn may_build(&mut self, parts: &[SetVal<'a>], id: Option<ExprId>) -> R<()> {
        let mut built = Vec::new();
        for part in parts {
            part.built(&mut built);
        }
        // a part that is no set is never built into one
        let set = |part: &Built| !matches!(part, Built::Set(v) if !may_be_set(&sorts::of(v)));
        if !built.iter().all(set) {
            return Ok(());
        }
        let mut members: Vec<Sort> = Vec::new();
        for part in &built {
            match part {
                Built::Set(v) if sorts::of(v) == Sort::Bottom => {}
                Built::Set(v) => members.push(sorts::elem(&sorts::of(v))),
                Built::Interval(..) => members.push(Sort::Int),
                Built::Entries(vs) => members.extend(vs.iter().map(sorts::of)),
                Built::Unknown => {
                    return mixed(
                        id,
                        "a union TLC may build of a set whose members the syntax does not tell"
                            .into(),
                    );
                }
            }
        }
        let clash = (members.iter().enumerate())
            .flat_map(|(i, a)| members[..i].iter().map(move |b| (b, a)))
            .any(|(a, b)| !comparable(a, b, self.types));
        if clash {
            return mixed(
                id,
                "a union TLC may build of sets whose members may not compare".into(),
            );
        }
        let most = built.iter().try_fold(0u64, |n, part| {
            (self.most_entries(part)).and_then(|m| n.checked_add(m))
        });
        if most.is_some_and(|n| n <= self.vector_limit()) {
            return Ok(());
        }
        let mut count = self.int(0)?;
        for part in &built {
            let n = match part {
                Built::Set(v) => self.set_count(v, id)?,
                Built::Interval(..) | Built::Entries(_) | Built::Unknown => {
                    match self.most_entries(part).map(usize::try_from) {
                        Some(Ok(n)) if n <= i32::MAX as usize => self.int(n)?,
                        _ => return self.lists(None, id),
                    }
                }
            };
            count = self.arith(CoreBinOp::Add, count, n, id)?;
        }
        self.check_count(count, id)
    }

    /// The most entries `part` lists, none where nothing bounds them
    fn most_entries(&mut self, part: &Built) -> Option<u64> {
        match part {
            Built::Set(v) => self.most(v).map(u64::from),
            Built::Interval(lo, hi) => {
                let (lo, hi) = (self.range_of(lo).lo?, self.range_of(hi).hi?);
                u64::try_from((i128::from(hi) - i128::from(lo) + 1).max(0)).ok()
            }
            Built::Entries(vs) => Some(vs.len() as u64),
            Built::Unknown => None,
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
        if let Some(Named { body, env, .. }) = self.named(e, env, st) {
            return self.picks_within(body, &env, st, visits);
        }
        match &e.kind {
            ExprKind::If(..) | ExprKind::Case(..) => self.form(st, e, env).reduces().is_none(),
            ExprKind::Builtin(BuiltinId::Union, args) => {
                args.iter().any(|x| self.picks_within(x, env, st, visits))
            }
            _ => false,
        }
    }

    /// [`Self::named`] for a body about to be evaluated, in frames that tell its loop
    fn entered_name(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Option<Named<'a>>> {
        let Some(mut name) = self.named(e, env, st) else {
            return Ok(None);
        };
        match &e.kind {
            ExprKind::Let(g, _) => name.env = self.let_env(g, env),
            ExprKind::Call(op, args) if !args.is_empty() => {
                name.env = self.call_frame(&Callable::Global(*op), args, env)?.1;
            }
            ExprKind::CallLocal(slot, args) if !args.is_empty() => {
                if let Some((Bound::Let(def), at)) = lookup(env, *slot) {
                    name.env = self.call_frame(&Callable::Let(def, at), args, env)?.1;
                }
            }
            ExprKind::Local(slot) => {
                if let Some((bound, Some(frame))) = lookup(env, *slot) {
                    if let Bound::Lazy(arg) = &bound
                        && matches!(st.mode, Mode::Init | Mode::Next)
                    {
                        arg.read(self, st)?;
                    }
                    if self.effects_bound(&bound, &Some(frame.clone())).any() {
                        self.enter_evaluation((&frame, slot.idx), st);
                    }
                }
                track_env(&mut self.frames, &name.env);
            }
            _ => track_env(&mut self.frames, &name.env),
        }
        Ok(Some(name))
    }

    /// The expression `e` names, where TLC evaluates it at each use, or here for the first time
    /// where its evaluation has an effect
    fn named(&self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> Option<Named<'a>> {
        let name = |body, env| {
            let kept = false;
            Named { body, env, kept }
        };
        match &e.kind {
            ExprKind::Label(x) => Some(name(x, env.clone())),
            ExprKind::Let(g, body) => Some(name(body, env.let_group(g))),
            ExprKind::Local(slot) => {
                let (body, at) = env.alias(*slot)?;
                let (bound, frame) = lookup(env, *slot)?;
                let first = !self.effects_bound(&bound, &frame).any()
                    || frame.is_some_and(|f| self.evaluates_here((&f, slot.idx), st));
                first.then(|| name(body, at))
            }
            ExprKind::Call(op, args) => {
                let def = &self.input.program.ops[*op];
                let evaluated = matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
                let plain = def.params.len() == args.len()
                    && def.params.iter().all(|&arity| arity == 0)
                    && !def.recursive
                    && !def.rec_fn
                    && def.rec_dom_owner.is_none();
                (plain && !evaluated).then(|| match args.is_empty() {
                    true => Named {
                        body: &def.body,
                        env: None,
                        kept: true,
                    },
                    false => name(&def.body, Env::global().arguments(args, env)),
                })
            }
            ExprKind::CallLocal(slot, args) if !args.is_empty() => {
                let (Bound::Let(def), at) = lookup(env, *slot)? else {
                    return None;
                };
                let plain = def.params.len() == args.len()
                    && def.params.iter().all(|&arity| arity == 0)
                    && !def.recursive;
                plain.then(|| name(&def.body, at.arguments(args, env)))
            }
            _ => None,
        }
    }
}

/// Whether a value of `sort` may be a set
fn may_be_set(sort: &Sort) -> bool {
    matches!(sort, Sort::Set(_) | Sort::Dynamic | Sort::Bottom)
}

/// What a union TLC may build takes from one of its parts
enum Built {
    /// At most the members of this value
    Set(CoreVal),
    Interval(CoreVal, CoreVal),
    Entries(Vec<CoreVal>),
    Unknown,
}

impl SetVal<'_> {
    /// Adds to `out` what a union TLC builds may take from each part of this set
    fn built(&self, out: &mut Vec<Built>) {
        match self {
            SetVal::Value(v) | SetVal::Opaque(v) => out.push(Built::Set(v.clone())),
            SetVal::Doubtful(s) | SetVal::Sourced(s) => s.built(out),
            SetVal::Union(parts) => parts.iter().for_each(|s| s.built(out)),
            SetVal::Intersect(s, _) | SetVal::Difference(s, _) => s.built(out),
            SetVal::Filter { base, .. } => base.built(out),
            SetVal::Interval(lo, hi) => out.push(Built::Interval(lo.clone(), hi.clone())),
            SetVal::Listed(vs) => out.push(Built::Entries(vs.clone())),
            SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Product(_) => out.push(Built::Unknown),
        }
    }
}
