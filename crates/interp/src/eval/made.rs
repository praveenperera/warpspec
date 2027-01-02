//! Values TLC makes with no source, as far as the expressions they come from tell
//!
//! TLC's call-stack tool gives a source to the tuples, records and sets an expression builds. It
//! gives none to what a set of functions, records, tuples or subsets makes as it is listed, to a
//! function or a key of several bounds, or to what a module's Java method returns new. Such a
//! value holds no source however the spec is written, as naming a set in a definition changes only
//! what an expression builds

use std::rc::Rc;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal};

use crate::diagnostic::{Held, ValueSource};
use crate::eval::Machine;
use crate::eval::context::Ctx;
use crate::eval::env::{Binding, Env, lookup};
use crate::eval::lazy::MemberSources;
use crate::value::Value;

/// What is known of a value's source, and of those of its parts
#[derive(Clone, Debug, Default)]
pub(crate) enum Made {
    /// The value may hold a source, or only once the spec is written in another way
    #[default]
    Unknown,
    /// TLC makes the value with no source, and this tells of its keys and its other parts
    Unsourced(Option<Rc<Inside>>),
}

/// The parts of a value TLC makes with no source
#[derive(Debug)]
pub(crate) struct Inside {
    /// Each key of a function
    keys: Made,
    parts: Parts,
}

#[derive(Debug)]
enum Parts {
    /// Each value of a function, or each member of a set
    Every(Made),
    /// The fields of a record or the components of a tuple, each with the key it is applied to
    Each(Vec<(Value, Made)>),
}

impl Made {
    /// A value with no source, of whose parts nothing is known
    const ALONE: Self = Self::Unsourced(None);

    fn of(keys: Self, parts: Parts) -> Self {
        Self::Unsourced(Some(Rc::new(Inside { keys, parts })))
    }

    fn set_of(member: Self) -> Self {
        Self::of(Self::Unknown, Parts::Every(member))
    }

    /// Whether TLC makes the value itself with no source, whatever its parts hold
    pub(crate) fn unsourced(&self) -> bool {
        matches!(self, Self::Unsourced(_))
    }

    /// What is known of each key of the value, where it is a function
    pub(crate) fn key(&self) -> Self {
        match self {
            Self::Unsourced(Some(inside)) => inside.keys.clone(),
            Self::Unsourced(None) | Self::Unknown => Self::Unknown,
        }
    }

    /// What is known of the part of the value at `key`, or of every part where that is not known
    pub(crate) fn part(&self, key: Option<&Value>) -> Self {
        let Self::Unsourced(Some(inside)) = self else {
            return Self::Unknown;
        };
        match &inside.parts {
            Parts::Every(part) => part.clone(),
            Parts::Each(parts) => match key {
                Some(key) => parts
                    .iter()
                    .find(|(at, _)| at == key)
                    .map_or(Self::Unknown, |(_, part)| part.clone()),
                None => Self::all(parts.iter().map(|(_, part)| part.clone())),
            },
        }
    }

    /// What is known of a value that is one of `each`
    fn all(each: impl IntoIterator<Item = Self>) -> Self {
        each.into_iter().reduce(Self::both).unwrap_or_default()
    }

    /// What holds of `self` and of `other`
    fn both(self, other: Self) -> Self {
        match (&self, &other) {
            (Self::Unsourced(Some(a)), Self::Unsourced(Some(b))) if Rc::ptr_eq(a, b) => self,
            (Self::Unsourced(Some(_)), Self::Unsourced(Some(_))) => Self::of(
                self.key().both(other.key()),
                Parts::Every(self.part(None).both(other.part(None))),
            ),
            (Self::Unsourced(_), Self::Unsourced(_)) => Self::ALONE,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
        }
    }
}

/// A set an assignment draws its members from, as far as its expression tells of them
pub(crate) struct Drawn {
    sources: MemberSources,
    made: Made,
}

impl Drawn {
    pub(crate) const UNKNOWN: Self = Self {
        sources: MemberSources::All(ValueSource::Unknown),
        made: Made::Unknown,
    };
}

/// The names and the state an expression is read in, none where only its text is known, as under
/// a binder whose names have no value here
type Scope<'a, 'e, 'p> = Option<(&'a Env<'p>, &'a Ctx<'e>)>;

impl<'p> Machine<'p> {
    /// What is known of the value `e` evaluates to in `env` and `cx`. A value that a `\cup` or a
    /// `DOMAIN` returned may hold that source all the same ([`Self::adopted`])
    pub(crate) fn made(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Made {
        match self.in_diagnostic() && !self.untraced() {
            true => self.made_in(e, Some((env, cx))),
            false => Made::Unknown,
        }
    }

    /// What is known of each member of the set `set` evaluates to in `env` and `cx`
    pub(crate) fn member_made(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Made {
        match self.in_diagnostic() && !self.untraced() {
            true => self.member_made_in(set, Some((env, cx))),
            false => Made::Unknown,
        }
    }

    /// What is known of each name `bind` binds to a member of its set
    pub(crate) fn bound_made(&self, bind: &'p Bind, env: &Env<'p>, cx: &Ctx) -> Vec<Made> {
        if !self.in_diagnostic() {
            return Vec::new();
        }
        let member = self.member_made(&bind.set, env, cx);
        match bind.tuple {
            false => vec![member],
            true => (1..=i64::from(bind.n))
                .map(|i| member.part(Some(&Value::Int(i))))
                .collect(),
        }
    }

    /// [`Self::bound_made`] of each of `binds`, whose sets TLC evaluates before it binds a name
    pub(super) fn bounds_made(&self, binds: &'p [Bind], env: &Env<'p>, cx: &Ctx) -> Vec<Vec<Made>> {
        match self.in_diagnostic() {
            true => binds.iter().map(|b| self.bound_made(b, env, cx)).collect(),
            false => Vec::new(),
        }
    }

    /// What is known of the members an assignment draws from `set`
    pub(crate) fn drawn_from(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Drawn {
        Drawn {
            sources: self.member_sources(set, env, cx),
            made: self.member_made(set, env, cx),
        }
    }

    /// [`Self::drawn_from`] for the subsets of `set`, each of which `SubsetValue` makes as it
    /// lists it
    pub(crate) fn drawn_subsets(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Drawn {
        Drawn {
            sources: MemberSources::All(ValueSource::Parts),
            made: Made::set_of(self.member_made(set, env, cx)),
        }
    }

    /// What is known of `member`, drawn from `drawn`
    pub(crate) fn held_member(&self, drawn: &Drawn, member: &Value) -> Held {
        Held {
            source: self.member_source(&drawn.sources, member),
            made: drawn.made.clone(),
        }
    }

    fn made_in(&self, e: &'p Expr, scope: Scope<'_, '_, 'p>) -> Made {
        if let Some((env, cx)) = scope {
            return match self.origin(e, env, cx) {
                Ok(at) => self.made_by(at.e, Some((&at.env, &at.cx))),
                Err(_) => Made::Unknown,
            };
        }
        self.made_by(unlabelled(e), None)
    }

    fn made_by(&self, e: &'p Expr, scope: Scope<'_, '_, 'p>) -> Made {
        match (&e.kind, scope) {
            (ExprKind::Lit(_), _) => Made::ALONE,
            (ExprKind::FuncCons(binds, body), _) => {
                let sets = binds.iter().map(|b| self.member_made_in(&b.set, scope));
                let keys = match binds.len() {
                    1 => Made::all(sets),
                    // TLC makes the tuple of several bounds itself
                    _ => Made::of(Made::Unknown, components(sets)),
                };
                Made::of(keys, Parts::Every(self.made_in(body, None)))
            }
            (ExprKind::Builtin(BuiltinId::ColonGt, args), _) => match &args[..] {
                [key, value] => Made::of(
                    self.made_in(key, scope),
                    Parts::Every(self.made_in(value, scope)),
                ),
                _ => Made::Unknown,
            },
            (
                ExprKind::Builtin(
                    BuiltinId::Append | BuiltinId::Tail | BuiltinId::SubSeq | BuiltinId::SelectSeq,
                    _,
                ),
                _,
            ) => Made::ALONE,
            // these give an operand back where they have nothing to change
            (ExprKind::Builtin(BuiltinId::Concat, _) | ExprKind::Except(..), _) => {
                match self.always_made_anew(e.id()) {
                    true => Made::ALONE,
                    false => Made::Unknown,
                }
            }
            (ExprKind::Var(i), Some((_, cx))) => self.var_made(i.index(), false, cx),
            (ExprKind::Primed(i), Some((_, cx))) => self.var_made(i.index(), true, cx),
            (ExprKind::Local(s), Some((env, _))) => match lookup(env, *s) {
                (Binding::Val(_), frame) => frame.made(s.idx as usize),
                _ => Made::Unknown,
            },
            (ExprKind::Choose(bind, _), _) if !bind.tuple => self.member_made_in(&bind.set, scope),
            (ExprKind::App(f, keys), _) => {
                let key = match &keys[..] {
                    [key] => self.written_key(key),
                    _ => None,
                };
                self.made_in(f, scope).part(key.as_ref())
            }
            (ExprKind::Field(r, name), _) => {
                let name = Value::Str(self.prog.atom(*name).clone());
                self.made_in(r, scope).part(Some(&name))
            }
            _ => Made::Unknown,
        }
    }

    fn member_made_in(&self, set: &'p Expr, scope: Scope<'_, '_, 'p>) -> Made {
        if let Some((env, cx)) = scope {
            return match self.origin(set, env, cx) {
                Ok(at) => self.member_made_by(at.e, Some((&at.env, &at.cx))),
                Err(_) => Made::Unknown,
            };
        }
        self.member_made_by(unlabelled(set), None)
    }

    fn member_made_by(&self, set: &'p Expr, scope: Scope<'_, '_, 'p>) -> Made {
        match &set.kind {
            ExprKind::FuncSet(domain, range) => Made::of(
                self.member_made_in(domain, scope),
                Parts::Every(self.member_made_in(range, scope)),
            ),
            ExprKind::RecordSet(fields) => {
                let parts = fields.iter().map(|(name, set)| {
                    let name = Value::Str(self.prog.atom(*name).clone());
                    (name, self.member_made_in(set, scope))
                });
                Made::of(Made::Unknown, Parts::Each(parts.collect()))
            }
            ExprKind::Product(sets) => {
                let sets = sets.iter().map(|set| self.member_made_in(set, scope));
                Made::of(Made::Unknown, components(sets))
            }
            ExprKind::Builtin(BuiltinId::Subset, args) => match &args[..] {
                [base] => Made::set_of(self.member_made_in(base, scope)),
                _ => Made::Unknown,
            },
            ExprKind::Builtin(
                BuiltinId::Range
                | BuiltinId::Nat
                | BuiltinId::IntSet
                | BuiltinId::Boolean
                | BuiltinId::Strings,
                _,
            ) => Made::ALONE,
            // a filter passes on the members of its base
            ExprKind::SetFilter(bind, _) => self.member_made_in(&bind.set, scope),
            ExprKind::SetMap(body, _) => self.made_in(body, None),
            ExprKind::SetEnum(items) => Made::all(items.iter().map(|e| self.made_in(e, scope))),
            // startup may have computed the definition, whose members its text still tells
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                match op.params.is_empty() && !op.rec_fn {
                    true => self.member_made_in(&op.body, None),
                    false => Made::Unknown,
                }
            }
            _ => self.made_by(set, scope).part(None),
        }
    }

    /// The value of a key written as a literal
    fn written_key(&self, key: &Expr) -> Option<Value> {
        match &key.kind {
            ExprKind::Lit(Literal::Int(i)) => Some(Value::Int(*i)),
            ExprKind::Lit(Literal::Str(name)) => Some(Value::Str(self.prog.atom(*name).clone())),
            _ => None,
        }
    }
}

/// The components of a tuple, each of which `sets` tells of
fn components(sets: impl Iterator<Item = Made>) -> Parts {
    Parts::Each((1..).map(Value::Int).zip(sets).collect())
}

fn unlabelled(mut e: &Expr) -> &Expr {
    while let ExprKind::Label(inner) = &e.kind {
        e = inner;
    }
    e
}
