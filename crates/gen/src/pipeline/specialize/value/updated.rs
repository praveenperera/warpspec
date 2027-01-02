//! The entry a key reaches through the updates an EXCEPT leaves on a function TLC holds unbuilt
//!
//! TLC keeps such updates beside the constructor (`FcnLambdaValue.excepts`). Each evaluates the
//! one entry it replaces, and an application tests the key against the last update first, so no
//! other entry is ever evaluated

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, PathEl};

use super::super::apply::Constructor;
use super::super::entries::Evaluated;
use super::super::env::{Bound, Env, LazyArgument, Source, lookup};
use super::super::{R, Spec, St, unsupported};
use crate::pipeline::analysis::{ExceptUpdate, FuncKind};
use crate::pipeline::core_ir::CoreVal;

/// Most updates followed one by one, as each can double the ways a key may go
const UPDATES: usize = 4;

/// Most names and operators followed to find the EXCEPT they stand for
const NAMES: u32 = 32;

/// What an application reaches
#[derive(Clone)]
pub(super) enum Reached<'a> {
    /// The value this expression has in its frame, not evaluated yet
    Written(&'a Expr, Env<'a>),
    Value(CoreVal),
}

/// What to do with a value of `T`, on each way that leads to one
pub(super) type Then<'f, 'a, T> = &'f dyn Fn(&mut Spec<'a>, T) -> R<Evaluated>;

/// A constructor TLC holds unbuilt and the updates on it, in the order written
pub(super) struct Updated<'a> {
    base: Constructor<'a>,
    updates: Vec<(ExceptUpdate<'a>, Env<'a>)>,
}

/// An update whose key is in the domain
#[derive(Clone)]
struct Made<'a> {
    key: CoreVal,
    new: Reached<'a>,
}

impl<'a> Spec<'a> {
    /// The updates `f` leaves on a constructor it makes anew, where each names one key
    pub(super) fn unbuilt_updates(&mut self, f: &'a Expr, at: &Env<'a>) -> Option<Updated<'a>> {
        self.updates_within(f, at, NAMES)
    }

    /// [`Self::unbuilt_updates`] through at most `names` names and operators. A name's value is
    /// made once, and an application of it answers alike whether an earlier use built it
    fn updates_within(&mut self, f: &'a Expr, at: &Env<'a>, names: u32) -> Option<Updated<'a>> {
        let next = names.checked_sub(1)?;
        if let ExprKind::Label(x) = &f.kind {
            return self.updates_within(x, at, next);
        }
        if let ExprKind::Local(slot) = &f.kind {
            return match lookup(at, *slot)? {
                (Bound::Lazy(held), _) => self.updates_within(held.expr, &held.env, next),
                (Bound::Let(def), frame) if def.params.is_empty() && !def.recursive => {
                    self.updates_within(&def.body, &frame, next)
                }
                (Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _) => None,
            };
        }
        if let Some((c, args)) = self.plain_call(f, at) {
            let (body, inner) = self.call_frame(&c, args, at).ok()?;
            return self.updates_within(body, &inner, next);
        }
        let ExprKind::Except(of, ups) = &f.kind else {
            return None;
        };
        if self.facts.effects.at(f.id()).any() || ups.iter().any(|(path, _)| path.len() != 1) {
            return None;
        }
        let mut updated = match self.updates_within(of, at, next) {
            Some(updated) => updated,
            None => {
                let base = self.constructor(of, at)?;
                if base.binds.len() != 1 || base.plan.is_some() || !base.fresh_at(of, at) {
                    return None;
                }
                Updated {
                    base,
                    updates: Vec::new(),
                }
            }
        };
        let own = ExceptUpdate::walk(of, ups).map(|u| (u, at.clone()));
        updated.updates.extend(own);
        (updated.updates.len() <= UPDATES).then_some(updated)
    }

    /// Runs `then` on what the key `args` reaches in `f`: every update is made, then the key
    /// evaluated, then tested
    pub(super) fn updated_entry(
        &mut self,
        f: &Updated<'a>,
        (args, env): (&'a [Expr], &Env<'a>),
        st: &St,
        id: Option<ExprId>,
        then: Then<'_, 'a, Reached<'a>>,
    ) -> R<Evaluated> {
        // TLC evaluates the bound as it makes the function, before any key
        self.kept_lazy(|s| s.set_val(&f.base.binds[0].set, &f.base.env, st))?;
        self.updates_made(f, 0, &[], st, id, &|s, made| {
            let key = s.key(args, env, st, id)?.value;
            s.selected(f, &made, key, st, id, &|s, entry| match entry {
                Some(entry) => then(s, entry),
                None => {
                    let outside = s.bool(false);
                    s.check_inside(outside, id)?;
                    unsupported("a key outside the domain of a function")
                }
            })
        })
    }

    /// Runs `then` on the updates of `f` from the `next`th on, after those already `made`
    fn updates_made(
        &mut self,
        f: &Updated<'a>,
        next: usize,
        made: &[Made<'a>],
        st: &St,
        id: Option<ExprId>,
        then: Then<'_, 'a, Vec<Made<'a>>>,
    ) -> R<Evaluated> {
        let Some((update, env)) = f.updates.get(next) else {
            return then(self, made.to_vec());
        };
        let key = match update.path {
            [PathEl::Field(n)] => CoreVal::Static(self.string(*n)?),
            [PathEl::Idx(ix)] => self.key(ix, env, st, id)?.value,
            _ => return unsupported("an EXCEPT with a path into an unbuilt function"),
        };
        self.selected(f, made, key.clone(), st, id, &|s, old| {
            let mut made = made.to_vec();
            // TLC warns of a key outside the domain and makes no update
            if let Some(old) = old {
                let old = s.bind_old(old, st)?;
                let from = Source::PartOf(*update, env.clone());
                let inner = s.push_env_from(env, vec![old], from);
                let new = s.held(update.value, &inner, st)?;
                let key = key.clone();
                made.push(Made { key, new });
            }
            s.updates_made(f, next + 1, &made, st, id, then)
        })
    }

    /// Runs `then` on what `key` reaches through the updates `made`, none outside the domain
    fn selected(
        &mut self,
        f: &Updated<'a>,
        made: &[Made<'a>],
        key: CoreVal,
        st: &St,
        id: Option<ExprId>,
        then: Then<'_, 'a, Option<Reached<'a>>>,
    ) -> R<Evaluated> {
        if let Some((last, earlier)) = made.split_last() {
            let hit = self.eq(last.key.clone(), key.clone(), id)?;
            return self.conditional_value(
                hit,
                |s| then(s, Some(last.new.clone())),
                |s| s.selected(f, earlier, key, st, id, then),
            );
        }
        let (base, bind) = (&f.base, &f.base.binds[0]);
        let domain = self.kept_lazy(|s| s.set_val(&bind.set, &base.env, st))?;
        let inside = self.member(key.clone(), &domain, FuncKind::Unknown, st, id)?;
        self.conditional_value(
            inside,
            |s| {
                let names = s.formals(bind, &key.into(), id)?;
                let env = s.push_env(&base.env, names);
                then(s, Some(Reached::Written(base.body, env)))
            },
            |s| then(s, None),
        )
    }

    /// The name `@` bound to what TLC selected
    fn bind_old(&mut self, old: Reached<'a>, st: &St) -> R<Bound<'a>> {
        let old = match old {
            Reached::Written(e, env) => self.held(e, &env, st)?,
            Reached::Value(_) => old,
        };
        Ok(match old {
            Reached::Written(e, env) => Bound::Lazy(LazyArgument::new(e, &env, self.loops)),
            Reached::Value(v) => Bound::value(v),
        })
    }

    /// `e` as TLC holds it here: evaluated, or a constructor whose bounds alone are
    fn held(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Reached<'a>> {
        self.kept_lazy(|s| {
            let Some(c) = s.constructor(e, env) else {
                return s.value(e, env, st).map(Reached::Value);
            };
            for b in c.binds.iter().filter(|b| !b.shares_set) {
                s.set_val(&b.set, &c.env, st)?;
            }
            Ok(Reached::Written(e, env.clone()))
        })
    }

    /// Runs `f` as TLC evaluates the function of an application, which asks it to stay unbuilt
    pub(super) fn kept_lazy<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.with_target(Entry::Value.function_target(), f)
    }
}
