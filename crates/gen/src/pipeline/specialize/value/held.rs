//! An application or DOMAIN of a function TLC holds unbuilt inside another value
//!
//! TLC evaluates the target of an application without building the functions in it: a tuple, a
//! record, an IF, a CASE and an EXCEPT all keep `[x \in S |-> e]` with its domain evaluated and
//! no entry. [`Spec::held_target`] walks such a target as TLC does and hands what it holds to the
//! selection, which evaluates the one entry it reaches

use std::rc::Rc;

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetGroup, LocalSlot, Name, OpId, PathEl};

use super::super::apply::Constructor;
use super::super::env::{Bound, Callable, Env, Source, lookup};
use super::super::sets::SetVal;
use super::super::{Halt, R, Spec, St, static_bool, static_int, static_str, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{ExceptUpdate, FuncKind};
use crate::pipeline::core_ir::CoreVal;

/// Why a held function gives no value
pub(super) const UNBUILT: &str = "a function held unbuilt where TLC needs its value";

/// What TLC holds of an evaluated target
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum Held<'a> {
    Value(CoreVal),
    Function(Rc<Constructor<'a>>, Vec<Option<SetVal<'a>>>),
    Tuple(Vec<Held<'a>>),
    Record(Vec<(Name, Held<'a>)>),
    /// A function with one entry replaced, its key in the domain
    Updated {
        base: Rc<Held<'a>>,
        key: CoreVal,
        entry: Rc<Held<'a>>,
    },
}

/// What a walk does with the target it holds, once for each way a condition picks it
type Use<'u, 'a> = &'u mut dyn FnMut(&mut Spec<'a>, Held<'a>) -> R<CoreVal>;

/// The forms a target passes what it holds through
enum Layer<'a> {
    Label(&'a Expr),
    Function,
    Tuple(&'a [Expr]),
    Record(&'a [(Name, Expr)]),
    If(&'a Expr, [&'a Expr; 2]),
    Case(&'a [(Expr, Expr)], Option<&'a Expr>),
    Apply(&'a Expr, &'a [Expr]),
    Field(&'a Expr, Name),
    Except(&'a Expr, &'a [(Vec<PathEl>, Expr)]),
    Name(LocalSlot),
    Let(&'a LetGroup, &'a Expr),
    Call(OpId, &'a [Expr]),
}

impl<'a> Layer<'a> {
    fn of(e: &'a Expr) -> Option<Self> {
        Some(match &e.kind {
            ExprKind::Label(x) => Self::Label(x),
            ExprKind::FuncCons(..) => Self::Function,
            ExprKind::Tuple(xs) => Self::Tuple(xs),
            ExprKind::Record(fs) => Self::Record(fs),
            ExprKind::If(c, a, b) => Self::If(c, [a, b]),
            ExprKind::Case(arms, other) => Self::Case(arms, other.as_deref()),
            ExprKind::App(f, args) => Self::Apply(f, args),
            ExprKind::Field(f, name) => Self::Field(f, *name),
            ExprKind::Except(f, ups) => Self::Except(f, ups),
            ExprKind::Local(slot) => Self::Name(*slot),
            ExprKind::Let(group, body) => Self::Let(group, body),
            ExprKind::Call(op, args) => Self::Call(*op, args),
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => return None,
        })
    }
}

/// How many definitions [`Spec::hides_function`] looks through
const NESTED_CALLS: u32 = 8;

impl<'a> Spec<'a> {
    /// Whether a target `f` can hold a function constructor TLC leaves unbuilt, read through at
    /// most `calls` definitions
    fn hides_function(&self, f: &Expr, calls: u32) -> bool {
        let Some(layer) = Layer::of(f) else {
            return false;
        };
        let hides = |x: &Expr| self.hides_function(x, calls);
        match layer {
            Layer::Function => true,
            Layer::Name(_) => false,
            Layer::Label(x) | Layer::Apply(x, _) | Layer::Field(x, _) | Layer::Let(_, x) => {
                hides(x)
            }
            Layer::Tuple(xs) => xs.iter().any(hides),
            Layer::Record(fs) => fs.iter().any(|(_, x)| hides(x)),
            Layer::If(_, arms) => arms.into_iter().any(hides),
            Layer::Case(arms, other) => {
                arms.iter().any(|(_, x)| hides(x)) || other.is_some_and(hides)
            }
            Layer::Except(g, ups) => hides(g) || ups.iter().any(|(_, x)| hides(x)),
            Layer::Call(op, _) => calls.checked_sub(1).is_some_and(|calls| {
                self.unfolds(op) && self.hides_function(&self.input.program.ops[op].body, calls)
            }),
        }
    }

    /// Whether TLC evaluates the body of `op` where it is applied, and it never calls itself
    fn unfolds(&self, op: OpId) -> bool {
        let def = &self.input.program.ops[op];
        !def.rec_fn
            && self.facts.recursion.op(op).is_none()
            && !(def.params.is_empty() && self.startup_computes(op))
    }

    /// `built`, which evaluates `target` whole, or `held` of what TLC holds of it where building
    /// it declines
    pub(in crate::pipeline::specialize) fn unless_held<T>(
        &mut self,
        target: &'a Expr,
        built: impl FnOnce(&mut Self) -> R<T>,
        held: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        if !self.hides_function(target, NESTED_CALLS) {
            return built(self);
        }
        let why = match self.attempt(built) {
            Err(Halt::Decline(why)) => why,
            r => return r,
        };
        match self.attempt(held) {
            Err(Halt::Decline(_)) => Err(Halt::Decline(why)),
            r => r,
        }
    }

    /// `f[args]`, its target held
    pub(super) fn applied_held(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // an arm that declines stops the run there, where building the target may answer
        let mut unbuilt = false;
        let entry = self.held_target(f, env, st, &mut |s, target| {
            let key = s.key(args, env, st, id)?.value;
            s.select_held(target, key, st, id, &mut |_, entry| {
                let entry = whole_value(entry);
                unbuilt |= entry.is_err();
                entry
            })
        });
        match unbuilt {
            true => unsupported(DeclineRule::LazyValue, UNBUILT),
            false => entry,
        }
    }

    /// `DOMAIN f`, its target held
    pub(in crate::pipeline::specialize) fn domain_held(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.held_target(f, env, st, &mut |s, target| s.held_domain(target, id))
    }

    /// Evaluates `e` as the target of an application and gives `then` what TLC holds
    fn held_target(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: Use<'_, 'a>,
    ) -> R<CoreVal> {
        self.charge(1)?;
        let id = Some(e.id());
        let Some(layer) = Layer::of(e) else {
            return self.built_target(e, env, st, then);
        };
        match layer {
            Layer::Label(x) => self.held_target(x, env, st, then),
            Layer::Function => {
                let Some(c) = self.constructor(e, env).filter(|c| !c.recursive) else {
                    return unsupported(
                        DeclineRule::LazyValue,
                        "a recursive function held unbuilt",
                    );
                };
                let domains = self.domains(&c, FunctionTarget::KeepLazy, st)?;
                then(self, Held::Function(Rc::new(c), domains))
            }
            Layer::Tuple(xs) => {
                let xs: Vec<_> = xs.iter().collect();
                self.parts_held(&xs, Vec::new(), env, st, &mut |s, parts| {
                    then(s, Held::Tuple(parts))
                })
            }
            Layer::Record(fs) => {
                let xs: Vec<_> = fs.iter().map(|(_, x)| x).collect();
                self.parts_held(&xs, Vec::new(), env, st, &mut |s, parts| {
                    let fields = fs.iter().map(|(name, _)| *name).zip(parts).collect();
                    then(s, Held::Record(fields))
                })
            }
            Layer::If(c, [a, b]) => {
                let c = self.truth(c, env, st, "an IF condition")?;
                self.either_held(
                    c,
                    then,
                    |s, then| s.held_target(a, env, st, then),
                    |s, then| s.held_target(b, env, st, then),
                )
            }
            Layer::Case(arms, other) => self.held_case(arms, other, env, st, e, then),
            Layer::Apply(f, args) => self.held_target(f, env, st, &mut |s, target| {
                let key = s.key(args, env, st, id)?.value;
                s.select_held(target, key, st, id, then)
            }),
            Layer::Field(f, name) if self.input.setting(e).is_none() => {
                self.held_target(f, env, st, &mut |s, target| {
                    let key = CoreVal::Static(s.string(name)?);
                    s.select_held(target, key, st, id, then)
                })
            }
            Layer::Except(f, ups) => {
                let clauses: Vec<_> = ExceptUpdate::walk(f, ups).collect();
                self.held_target(f, env, st, &mut |s, base| {
                    s.held_updates(base, &clauses, env, st, id, then)
                })
            }
            Layer::Let(group, body) => {
                let inner = self.let_env(group, env);
                self.held_target(body, &inner, st, then)
            }
            Layer::Call(op, args) if self.unfolds(op) => {
                let op = Callable::Global(op);
                self.called(&op, args, env, st, |s, body, env| {
                    s.held_target(body, env, st, then)
                })
            }
            Layer::Name(slot) if let Some((Bound::Held(held), _)) = lookup(env, slot) => {
                then(self, held.as_ref().clone())
            }
            Layer::Field(..) | Layer::Name(_) | Layer::Call(..) => {
                self.built_target(e, env, st, then)
            }
        }
    }

    fn built_target(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        then: Use<'_, 'a>,
    ) -> R<CoreVal> {
        let v = self.with_target(FunctionTarget::KeepLazy, |s| s.value(e, env, st))?;
        then(self, Held::Value(v))
    }

    /// What TLC holds of each of `xs`, evaluated in order after those `done`
    fn parts_held(
        &mut self,
        xs: &[&'a Expr],
        done: Vec<Held<'a>>,
        env: &Env<'a>,
        st: &St<'a>,
        then: &mut dyn FnMut(&mut Self, Vec<Held<'a>>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let Some((x, rest)) = xs.split_first() else {
            return then(self, done);
        };
        self.held_target(x, env, st, &mut |s, part| {
            let mut done = done.clone();
            done.push(part);
            s.parts_held(rest, done, env, st, then)
        })
    }

    fn held_case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        st: &St<'a>,
        e: &'a Expr,
        then: Use<'_, 'a>,
    ) -> R<CoreVal> {
        let Some(((test, x), rest)) = arms.split_first() else {
            return match other {
                Some(x) => self.held_target(x, env, st, then),
                None => self.no_case(e),
            };
        };
        let c = self.truth(test, env, st, "a CASE guard")?;
        self.either_held(
            c,
            then,
            |s, then| s.held_target(x, env, st, then),
            |s, then| s.held_case(rest, other, env, st, e, then),
        )
    }

    /// The arm `c` picks, each followed by what is done with the target it holds
    fn either_held(
        &mut self,
        c: CoreVal,
        then: Use<'_, 'a>,
        yes: impl FnOnce(&mut Self, Use<'_, 'a>) -> R<CoreVal>,
        no: impl FnOnce(&mut Self, Use<'_, 'a>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let then = std::cell::RefCell::new(then);
        self.cond(
            c,
            |s| yes(s, &mut **then.borrow_mut()),
            |s| no(s, &mut **then.borrow_mut()),
        )
    }

    /// Gives `then` the entry of `target` at `key`
    fn select_held(
        &mut self,
        target: Held<'a>,
        key: CoreVal,
        st: &St<'a>,
        id: Option<ExprId>,
        then: Use<'_, 'a>,
    ) -> R<CoreVal> {
        match target {
            Held::Value(v) => {
                let entry = self.apply(v, key, id)?;
                then(self, Held::Value(entry))
            }
            Held::Function(c, domains) => {
                let entry = self.entry_at(&c, domains, key.into(), st, id)?;
                self.entered(&entry, st, |s, body, env| {
                    s.held_target(body, env, st, then)
                })
            }
            Held::Tuple(parts) => {
                let part = static_int(&key)
                    .and_then(|i| usize::try_from(i).ok()?.checked_sub(1))
                    .and_then(|i| parts.get(i).cloned());
                match part {
                    Some(part) => then(self, part),
                    None => {
                        let parts = parts.into_iter().map(whole_value).collect::<R<_>>()?;
                        let tuple = self.make_seq(parts, id)?;
                        self.select_held(Held::Value(tuple), key, st, id, then)
                    }
                }
            }
            Held::Record(fields) => {
                let name = match &key {
                    CoreVal::Static(k) => static_str(k),
                    CoreVal::Dynamic(..) => None,
                };
                let part = name.and_then(|name| {
                    let names = &self.input.program.names;
                    (fields.iter().find(|(n, _)| names.text(*n) == name))
                        .map(|(_, part)| part.clone())
                });
                match part {
                    Some(part) => then(self, part),
                    None => {
                        let fields = (fields.into_iter())
                            .map(|(name, part)| Ok((name, whole_value(part)?)))
                            .collect::<R<_>>()?;
                        let record = self.make_record(fields, id)?;
                        self.select_held(Held::Value(record), key, st, id, then)
                    }
                }
            }
            Held::Updated {
                base,
                key: updated,
                entry,
            } => {
                let same = self.eq(key.clone(), updated, id)?;
                self.either_held(
                    same,
                    then,
                    |s, then| then(s, entry.as_ref().clone()),
                    |s, then| s.select_held(base.as_ref().clone(), key, st, id, then),
                )
            }
        }
    }

    /// Each clause of an EXCEPT in order, on the target the ones before it left
    fn held_updates(
        &mut self,
        base: Held<'a>,
        clauses: &[ExceptUpdate<'a>],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
        then: Use<'_, 'a>,
    ) -> R<CoreVal> {
        let Some((clause, rest)) = clauses.split_first() else {
            return then(self, base);
        };
        let [at] = clause.path else {
            return unsupported(
                DeclineRule::LazyValue,
                "a path into a function held unbuilt",
            );
        };
        let Some(domain) = base.domain().cloned() else {
            return unsupported(
                DeclineRule::LazyValue,
                "EXCEPT on a held function without one domain",
            );
        };
        let key = match at {
            PathEl::Field(name) => CoreVal::Static(self.string(*name)?),
            PathEl::Idx(index) => self.key(index, env, st, id)?.value,
        };
        let inside = self.key_inside(key.clone(), &domain, st, id)?;
        // TLC leaves the function as it is where the key is outside its domain
        let updated = |s: &mut Self, then: Use<'_, 'a>| {
            s.select_held(base.clone(), key.clone(), st, id, &mut |s, selected| {
                let at = match selected {
                    Held::Value(v) => Bound::value(v),
                    held @ (Held::Function(..)
                    | Held::Tuple(_)
                    | Held::Record(_)
                    | Held::Updated { .. }) => Bound::Held(Rc::new(held)),
                };
                let inner = s.push_env_from(env, vec![at], Source::PartOf(*clause, env.clone()));
                s.held_target(clause.value, &inner, st, &mut |s, entry| {
                    let base = Held::Updated {
                        base: Rc::new(base.clone()),
                        key: key.clone(),
                        entry: Rc::new(entry),
                    };
                    s.held_updates(base, rest, env, st, id, then)
                })
            })
        };
        match static_bool(&inside) {
            Some(true) => updated(self, then),
            Some(false) => self.held_updates(base.clone(), rest, env, st, id, then),
            None => self.either_held(inside, then, updated, |s, then| {
                s.held_updates(base.clone(), rest, env, st, id, then)
            }),
        }
    }

    /// Whether `domain` holds `key`, where testing it can have no effect
    fn key_inside(
        &mut self,
        key: CoreVal,
        domain: &SetVal<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match written(domain) {
            SetVal::Value(set) => self.contains(key, set.clone(), id),
            SetVal::Interval(..) | SetVal::Subset(_) | SetVal::Product(_) => {
                self.member(key, domain, FuncKind::Unknown, st, id)
            }
            SetVal::Doubtful(_)
            | SetVal::Opaque(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::FuncSet(..)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::RecordSet(_)
            | SetVal::Filter { .. }
            | SetVal::Sourced(_) => unlisted(),
        }
    }

    /// The members of a domain whose tests, if it has any, can have no effect
    fn listed_domain(&mut self, domain: &SetVal<'a>, id: Option<ExprId>) -> R<CoreVal> {
        if let Some(set) = computed(domain) {
            return Ok(set.clone());
        }
        let domain = written(domain);
        if let SetVal::Interval(lo, hi) = domain {
            return self.interval(lo, hi, id);
        }
        if let SetVal::Subset(base) = domain
            && let Some(base) = computed(base)
        {
            return self.powerset(base.clone(), id);
        }
        unlisted()
    }

    fn held_domain(&mut self, target: Held<'a>, id: Option<ExprId>) -> R<CoreVal> {
        match target {
            Held::Value(v) => self.domain(v, id),
            Held::Updated { base, .. } => self.held_domain(base.as_ref().clone(), id),
            Held::Function(_, domains) => {
                let Some(domains) = domains.into_iter().collect::<Option<Vec<_>>>() else {
                    return unsupported(DeclineRule::LazyValue, "DOMAIN of names sharing a bound");
                };
                match domains.as_slice() {
                    [domain] => self.listed_domain(domain, id),
                    parts => self.listed_product(parts, id),
                }
            }
            Held::Tuple(_) | Held::Record(_) => {
                unsupported(DeclineRule::LazyValue, "DOMAIN of a held tuple")
            }
        }
    }
}

impl<'a> Held<'a> {
    /// The one domain of a function held unbuilt
    fn domain(&self) -> Option<&SetVal<'a>> {
        match self {
            Held::Function(c, domains) => match (c.binds, domains.as_slice()) {
                ([bind], [domain]) if !bind.tuple => domain.as_ref(),
                _ => None,
            },
            Held::Updated { base, .. } => base.domain(),
            Held::Value(_) | Held::Tuple(_) | Held::Record(_) => None,
        }
    }
}

/// A target no function is held in, as a value
fn whole_value(held: Held<'_>) -> R<CoreVal> {
    match held {
        Held::Value(v) => Ok(v),
        Held::Function(..) | Held::Tuple(_) | Held::Record(_) | Held::Updated { .. } => {
            unsupported(DeclineRule::LazyValue, UNBUILT)
        }
    }
}

/// The set `set` is, whoever wrote it
fn written<'s, 'a>(mut set: &'s SetVal<'a>) -> &'s SetVal<'a> {
    while let SetVal::Sourced(inner) = set {
        set = inner;
    }
    set
}

/// The members of a set that are known together, whatever order TLC tests them in
fn computed<'s>(set: &'s SetVal<'_>) -> Option<&'s CoreVal> {
    match set {
        SetVal::Value(set) => Some(set),
        SetVal::Doubtful(set) | SetVal::Sourced(set) => computed(set),
        SetVal::Interval(..)
        | SetVal::Subset(_)
        | SetVal::Product(_)
        | SetVal::Opaque(_)
        | SetVal::Listed(_)
        | SetVal::Nat
        | SetVal::Int
        | SetVal::Strings
        | SetVal::Sequences(_)
        | SetVal::FuncSet(..)
        | SetVal::Union(_)
        | SetVal::Intersect(..)
        | SetVal::Difference(..)
        | SetVal::RecordSet(_)
        | SetVal::Filter { .. } => None,
    }
}

fn unlisted<T>() -> R<T> {
    unsupported(
        DeclineRule::LazyValue,
        "the domain of a function held unlisted",
    )
}
