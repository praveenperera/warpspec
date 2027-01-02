//! Where TLC's call-stack tool recorded that a value, and each part of it, was built

use std::cmp::Ordering;
use std::rc::Rc;

use warpspec_sema::evaluation::{Defer, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, JavaNative, LocalSlot, OpId, PathEl};
use warpspec_tlc_value::{tlc_enumerable, val::ValueSources};

use crate::check::{Permutations, failing_images};
use crate::diagnostic::{Arrangement, BuildSite, ValueSource, Viewed, is_scalar};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::closures::Handle;
use crate::eval::context::Ctx;
use crate::eval::env::{Binding, Closure, Env, lookup, push};
use crate::eval::function::{Applying, Constructor, LazyExcept, LazyFunEntry, Update};
use crate::eval::lazy::Callable;
use crate::eval::members::Members;
use crate::eval::memo::{Memo, SetUse};
use crate::eval::node::Branch;
use crate::fingerprint;
use crate::java::Reach;
use crate::value::{self, Dom, Items, Lazy, RecordForm, Value};

/// The source of a value and of its parts, which decides how a diagnostic pass raises an error
/// on either. TLC keeps a source on the value itself, so a part taken from a tuple, a record, a
/// function or a set has the one it was built with, whichever value holds it
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Provenance {
    pub(crate) source: ValueSource,
    parts: Parts,
    /// Whether the expression made the value as it was asked, so that nothing else holds it
    anew: bool,
}

/// The sources of a value's parts
#[derive(Clone, Debug, PartialEq)]
enum Parts {
    /// Every part has this source, and so has each part of it
    Every(ValueSource),
    /// Every member of a set was built alike
    Alike(Rc<Provenance>),
    /// Each part by what takes it: a tuple's position, a record's field or a set's member. Of
    /// equal members the first is the one a set keeps (`ValueVec.sort`)
    Listed(Rc<[(Value, Provenance)]>),
    /// A function's domain, whose members are its keys, and what each of its entries gives
    Function {
        domain: Rc<Provenance>,
        entry: Rc<Provenance>,
    },
    /// Each entry of a function
    Entries(Rc<[Entry]>),
    /// The members of `[domain -> range]`, which take their keys and values from the two
    Functions {
        domain: Rc<Provenance>,
        range: Rc<Provenance>,
    },
    /// The members of a set of tuples or records, which take the part at each position or field
    /// from that one's set
    Products(Rc<[(Value, Provenance)]>),
    /// The members of `SUBSET S`, which take theirs from `S`
    Subsets(Rc<Provenance>),
}

impl Parts {
    /// Whether no part, at any depth, may hold a source
    fn sourceless(&self) -> bool {
        match self {
            Self::Every(source) => holds_nothing(*source),
            Self::Alike(part) | Self::Subsets(part) => part.sourceless(),
            Self::Listed(parts) | Self::Products(parts) => {
                parts.iter().all(|(_, p)| p.sourceless())
            }
            Self::Function {
                domain: a,
                entry: b,
            }
            | Self::Functions {
                domain: a,
                range: b,
            } => a.sourceless() && b.sourceless(),
            Self::Entries(entries) => {
                (entries.iter()).all(|e| e.of_key.sourceless() && e.of_value.sourceless())
            }
        }
    }
}

/// Whether a value from `source` holds none, nor may a part of one a VIEW built
fn holds_nothing(source: ValueSource) -> bool {
    match source {
        ValueSource::Unsourced | ValueSource::Decoded => true,
        ValueSource::Viewed(v) => !v.holds,
        ValueSource::Built(_)
        | ValueSource::Closure(_)
        | ValueSource::Unknown
        | ValueSource::Undecided => false,
    }
}

/// The entry of a function at `key`
#[derive(Clone, Debug, PartialEq)]
struct Entry {
    key: Value,
    of_key: Provenance,
    of_value: Provenance,
}

impl Provenance {
    /// The interpreter cannot tell where the value or any part of it was built
    pub(crate) const UNKNOWN: Self = Self::throughout(ValueSource::Unknown);

    /// Neither the value nor any part of it holds a source, as TLC built it with no call-stack
    /// tool: a constant computed at startup, or a value of the state a step leaves
    pub(crate) const UNSOURCED: Self = Self::throughout(ValueSource::Unsourced);

    const fn throughout(source: ValueSource) -> Self {
        Self {
            source,
            parts: Parts::Every(source),
            anew: false,
        }
    }

    /// A value from `source` whose parts came from elsewhere
    pub(crate) fn of(source: ValueSource) -> Self {
        Self {
            source,
            parts: Parts::Every(ValueSource::Unknown),
            anew: false,
        }
    }

    /// The same value, which an expression made as it was asked
    fn made_anew(self) -> Self {
        Self { anew: true, ..self }
    }

    /// A value TLC gives no source, with these parts
    fn unsourced(parts: Parts) -> Self {
        Self {
            source: ValueSource::Unsourced,
            parts,
            anew: false,
        }
    }

    /// A function TLC builds, which holds no source, on the set `domain` with entries from `entry`
    fn function(domain: Self, entry: Self) -> Self {
        Self::unsourced(Parts::Function {
            domain: Rc::new(domain),
            entry: Rc::new(entry),
        })
    }

    /// A sequence a module's Java method makes of parts from `parts`
    fn sequence(parts: impl Iterator<Item = Self>) -> Self {
        Self::unsourced(Parts::Listed((1..).map(Value::Int).zip(parts).collect()))
    }

    /// A set TLC gives no source, whose members all came from `member`
    fn alike(member: Self) -> Self {
        Self::unsourced(Parts::Alike(Rc::new(member)))
    }

    /// Whether neither the value nor any part of it, at any depth, may hold a source
    fn sourceless(&self) -> bool {
        holds_nothing(self.source) && self.parts.sourceless()
    }

    /// How TLC holds the members of this set enumeration. It sorted every one the state or a
    /// constant holds
    fn order(&self) -> Arrangement {
        match self.source {
            ValueSource::Viewed(v) => v.order,
            ValueSource::Built(_)
            | ValueSource::Unsourced
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown
            | ValueSource::Undecided => Arrangement::Sorted,
        }
    }

    /// The same value reached through names whose earlier uses did `uses` to it
    fn after(self, uses: SetUse) -> Self {
        match uses {
            SetUse::Fresh | SetUse::Tested => Self {
                anew: false,
                ..self
            },
            SetUse::Taken => self.kept(),
            SetUse::Sorted => Self {
                source: self.source.sorted(),
                anew: false,
                ..self
            },
        }
    }

    /// The same value reached through a name or a value that holds it
    fn kept(self) -> Self {
        Self {
            source: self.source.kept(),
            anew: false,
            ..self
        }
    }

    /// Whether the interpreter can tell the source of the value and of every part of it
    fn is_known(&self) -> bool {
        self.source != ValueSource::Unknown
            && match &self.parts {
                Parts::Every(source) => *source != ValueSource::Unknown,
                Parts::Alike(part) | Parts::Subsets(part) => part.is_known(),
                Parts::Listed(parts) | Parts::Products(parts) => {
                    parts.iter().all(|(_, p)| p.is_known())
                }
                Parts::Function {
                    domain: a,
                    entry: b,
                }
                | Parts::Functions {
                    domain: a,
                    range: b,
                } => a.is_known() && b.is_known(),
                Parts::Entries(entries) => {
                    (entries.iter()).all(|e| e.of_key.is_known() && e.of_value.is_known())
                }
            }
    }

    /// Whether neither the value nor any part of it, at any depth, holds a source
    fn holds_none(&self) -> bool {
        let none = ValueSource::Unsourced;
        self.source == none && matches!(self.parts, Parts::Every(source) if source == none)
    }

    /// Whether no member holds a source, nor does any part of one
    fn members_hold_none(&self) -> bool {
        match &self.parts {
            Parts::Every(source) => *source == ValueSource::Unsourced,
            Parts::Alike(part) => part.holds_none(),
            Parts::Listed(parts) => parts.iter().all(|(_, p)| p.holds_none()),
            Parts::Subsets(set) => set.members_hold_none(),
            Parts::Function { .. }
            | Parts::Entries(_)
            | Parts::Functions { .. }
            | Parts::Products(_) => false,
        }
    }

    /// Whether no part holds a source of its own
    fn parts_unsourced(&self) -> bool {
        let unsourced = |p: &Self| p.source.own() == ValueSource::Unsourced;
        match &self.parts {
            Parts::Every(source) => *source == ValueSource::Unsourced,
            Parts::Alike(part) | Parts::Function { entry: part, .. } => unsourced(part),
            Parts::Listed(parts) => parts.iter().all(|(_, p)| unsourced(p)),
            Parts::Entries(entries) => entries.iter().all(|e| unsourced(&e.of_value)),
            Parts::Functions { .. } | Parts::Products(_) | Parts::Subsets(_) => true,
        }
    }

    /// The key `k` of this function
    fn key(&self, k: &Value, budget: value::Budget<'_>) -> Self {
        match &self.parts {
            _ if is_scalar(k) => Self::UNSOURCED,
            Parts::Function { domain, .. } => domain.member(k, budget),
            Parts::Entries(entries) => (entries.iter())
                .find(|e| value::same(&e.key, k, budget))
                .map_or(Self::UNKNOWN, |e| e.of_key.clone()),
            Parts::Every(source) => Self::throughout(*source),
            Parts::Listed(_)
            | Parts::Alike(_)
            | Parts::Functions { .. }
            | Parts::Products(_)
            | Parts::Subsets(_) => Self::UNKNOWN,
        }
    }

    /// The part `k` takes: a function's value there, or the member of a set equal to `k`
    pub(crate) fn part(&self, k: &Value, budget: value::Budget<'_>) -> Self {
        let taken = match &self.parts {
            Parts::Every(_) | Parts::Alike(_) | Parts::Function { .. } | Parts::Subsets(_) => {
                self.any_part()
            }
            Parts::Listed(parts) => (parts.iter())
                .find(|(at, _)| value::same(at, k, budget))
                .map(|(_, part)| part.clone()),
            Parts::Entries(entries) => (entries.iter())
                .find(|e| value::same(&e.key, k, budget))
                .map(|e| e.of_value.clone()),
            Parts::Functions { domain, range } => entries(k).map(|held| {
                let entry = |(key, x): (Value, Value)| Entry {
                    of_key: domain.member(&key, budget),
                    of_value: range.member(&x, budget),
                    key,
                };
                Self::unsourced(Parts::Entries(held.into_iter().map(entry).collect()))
            }),
            Parts::Products(sets) => entries(k).map(|held| {
                let part = |(at, x): (Value, Value)| {
                    let set = sets.iter().find(|(name, _)| *name == at);
                    let part = set.map_or(Self::UNKNOWN, |(_, set)| set.member(&x, budget));
                    (at, part)
                };
                Self::unsourced(Parts::Listed(held.into_iter().map(part).collect()))
            }),
        };
        let taken = taken.unwrap_or(Self::UNKNOWN);
        match self.order() {
            // nothing has used the value since the expression built it, nor any part of it
            Arrangement::AsBuilt => taken,
            Arrangement::Sorted | Arrangement::Either => taken.kept(),
        }
    }

    /// The operand at `at` of the operation that makes this set of functions, records, tuples
    /// or sets
    fn operand_at(&self, at: &Operand) -> Self {
        match (&self.parts, at) {
            (Parts::Every(source), _) => Self::throughout(*source),
            (Parts::Functions { domain, .. }, Operand::Domain) => (**domain).clone(),
            (Parts::Functions { range, .. }, Operand::Range) => (**range).clone(),
            (Parts::Subsets(set), Operand::Base) => (**set).clone(),
            (Parts::Products(sets), Operand::Part(at)) => (sets.iter())
                .find(|(name, _)| name == at)
                .map_or(Self::UNKNOWN, |(_, set)| set.clone()),
            _ => Self::UNKNOWN,
        }
    }

    /// The member `x` a reader takes from this set
    pub(crate) fn member(&self, x: &Value, budget: value::Budget<'_>) -> Self {
        match is_scalar(x) {
            true => Self::UNSOURCED,
            false => self.part(x, budget),
        }
    }

    /// The member `x` a name is bound to as this set is walked. TLC sorts the set first, which
    /// sorts each of the sets in it where there are two to compare
    pub(super) fn walked(&self, x: &Value, budget: value::Budget<'_>) -> Self {
        let member = self.member(x, budget);
        match &self.parts {
            Parts::Listed(parts) if parts.len() > 1 => member.after(SetUse::Sorted),
            Parts::Listed(_)
            | Parts::Every(_)
            | Parts::Alike(_)
            | Parts::Function { .. }
            | Parts::Entries(_)
            | Parts::Functions { .. }
            | Parts::Products(_)
            | Parts::Subsets(_) => member.kept(),
        }
    }

    /// The part at the end of the path `keys`
    fn at_path(&self, keys: &[Value], budget: value::Budget<'_>) -> Self {
        (keys.iter()).fold(self.clone(), |at, k| at.part(k, budget))
    }

    /// What every part gives, where that does not depend on which one a reader takes
    fn any_part(&self) -> Option<Self> {
        match &self.parts {
            Parts::Every(source) => Some(Self::throughout(*source)),
            Parts::Alike(part) | Parts::Function { entry: part, .. } => Some((**part).clone()),
            Parts::Subsets(set) => Some(Self::unsourced(set.parts.clone())),
            Parts::Listed(_) | Parts::Entries(_) => None,
            Parts::Functions { domain, range } => Some(Self::unsourced(Parts::Function {
                domain: domain.clone(),
                entry: Rc::new(range.any_part()?),
            })),
            Parts::Products(sets) => {
                let part = |(at, set): &(Value, Self)| Some((at.clone(), set.any_part()?));
                let parts = sets.iter().map(part).collect::<Option<_>>()?;
                Some(Self::unsourced(Parts::Listed(parts)))
            }
        }
    }

    /// The entries `held` of this function, each with what it gives
    fn opened(&self, held: Vec<(Value, Value)>, budget: value::Budget<'_>) -> Vec<Entry> {
        let entry = |(key, x): (Value, Value)| Entry {
            of_key: self.key(&key, budget),
            of_value: match is_scalar(&x) {
                true => Self::UNSOURCED,
                false => self.part(&key, budget),
            },
            key,
        };
        held.into_iter().map(entry).collect()
    }

    /// What `DOMAIN` of this function lists
    fn keys(&self) -> Parts {
        match &self.parts {
            Parts::Function { domain, .. } => domain.parts.clone(),
            Parts::Entries(entries) => {
                let key = |e: &Entry| (e.key.clone(), e.of_key.clone());
                Parts::Listed(entries.iter().map(key).collect())
            }
            // positions and names
            Parts::Listed(_) => Parts::Every(ValueSource::Unsourced),
            Parts::Every(source) => Parts::Every(*source),
            Parts::Alike(_) | Parts::Functions { .. } | Parts::Products(_) | Parts::Subsets(_) => {
                Parts::Every(ValueSource::Unknown)
            }
        }
    }
}

/// What names an operand of the set TLC makes of it without listing
pub(super) enum Operand {
    Domain,
    Range,
    /// The set a tuple takes its item at this position from, or a record this field
    Part(Value),
    /// The set `SUBSET` is of
    Base,
}

/// The argument a function is applied at, which its parameters bind, with where a diagnostic pass
/// says it was built. A function TLC builds binds the key its domain lists instead
#[derive(Clone)]
pub(super) struct Key {
    pub(super) value: Value,
    pub(super) built: Option<Rc<Provenance>>,
}

impl Key {
    /// The binding of the whole key
    pub(super) fn binding<'p>(self) -> Binding<'p> {
        Binding::Val(self.value, self.built)
    }
}

/// An expression whose value others pass on unchanged, with where it is evaluated
pub(super) struct Origin<'p, 'e> {
    pub(super) e: &'p Expr,
    pub(super) env: Env<'p>,
    pub(super) cx: Ctx<'e>,
    /// What the earlier uses of the names that give it did to it, where a name does
    named: Option<SetUse>,
}

/// A chain of definitions longer than [`Machine::origin`] follows
pub(super) struct ChainTooLong;

/// A value an error message prints, with what the interpreter knows of where it was built
pub(crate) struct Shown<'a> {
    value: &'a Value,
    from: Provenance,
}

impl<'a> Shown<'a> {
    pub(crate) fn new(value: &'a Value, from: Provenance) -> Self {
        Self { value, from }
    }

    /// A value the interpreter cannot place
    pub(crate) fn unplaced(value: &'a Value) -> Self {
        Self::new(value, Provenance::UNKNOWN)
    }
}

/// Whether TLC prints a value, which sorts each set enumeration in it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Printing {
    Prints,
    /// It raises an error that leaves through the value built here, none where no value around
    /// the failure holds a source
    Raises(Option<BuildSite>),
    Unknown,
}

/// What TLC was doing to a state's value when a part of it raised an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Settling {
    /// Sorting it (`deepNormalize`)
    Sorted,
    /// Permuting it for SYMMETRY, or comparing the image
    Permuted,
    /// Fingerprinting it as it is
    Fingerprinted,
}

/// The part of a value TLC could not settle
struct Refused {
    /// Where the error leaves the value looked through so far
    source: ValueSource,
    /// Whether a function TLC had built holds the part
    built: bool,
}

/// What an `EXCEPT` failed on
#[derive(Clone, Copy)]
pub(super) struct Refusal<'a> {
    /// The value updated
    pub(super) whole: &'a Value,
    /// How many keys of the path had found a part
    pub(super) depth: usize,
    /// The part that refused the next key
    pub(super) held: &'a Value,
}

/// Whether `Tool.evalAppl` sets the source of what `e` builds, as it does of the tuples, records
/// and sets it builds, and of the operand a set operator returns. Fingerprinting a state evaluates
/// with no call-stack tool, which sets none
fn builds_with_source(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::SetEnum(_)
            | ExprKind::SetMap(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_)
            | ExprKind::Builtin(
                BuiltinId::Union
                    | BuiltinId::Intersect
                    | BuiltinId::SetMinus
                    | BuiltinId::BigUnion
                    | BuiltinId::Domain
                    | BuiltinId::Subset,
                _,
            )
    )
}

/// Whether `e` gives a Boolean, a number or a string, which hold no source
fn gives_scalar(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Not(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            | ExprKind::Builtin(
                BuiltinId::Plus
                    | BuiltinId::Minus
                    | BuiltinId::Times
                    | BuiltinId::Div
                    | BuiltinId::Mod
                    | BuiltinId::Pow
                    | BuiltinId::Neg
                    | BuiltinId::Lt
                    | BuiltinId::Gt
                    | BuiltinId::Le
                    | BuiltinId::Ge
                    | BuiltinId::Subseteq
                    | BuiltinId::Len
                    | BuiltinId::Cardinality
                    | BuiltinId::IsFiniteSet
                    | BuiltinId::ToString,
                _,
            )
    )
}

impl<'p> Machine<'p> {
    /// Which expression built the value `e` evaluates to in `env` and `cx`, as TLC's call-stack
    /// tool records it as the value's source, and what built each part of it: the one owner of
    /// where a value came from, for an assignment, a bound name, an application and an `EXCEPT`.
    /// It follows the operations that pass a value or a part of one on unchanged, evaluating the
    /// guards, keys and bounds they read again, and is unknown where one has an effect
    pub(crate) fn provenance(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Provenance {
        match self.in_diagnostic() {
            true => self.traced(e, env, cx),
            false => Provenance::UNKNOWN,
        }
    }

    /// The source of the value `e` evaluates to ([`Self::provenance`])
    pub(crate) fn built_by(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        self.provenance(e, env, cx).source
    }

    /// The source of `v`, the value `e` evaluated to in `env` and `cx`: what the value itself
    /// tells of it, else what the expression does
    pub(crate) fn receiver(&self, e: &'p Expr, v: &Value, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        match self.source_of(v) {
            closure @ ValueSource::Closure(_) => closure,
            known if !self.in_diagnostic() && known != ValueSource::Unknown => known,
            _ => self.operand(e, v, env, cx).source,
        }
    }

    /// What `v`, the value `e` evaluated to in `env` and `cx`, came from, by [`Self::receiver`]
    /// and [`Self::provenance`]
    pub(crate) fn operand(&self, e: &'p Expr, v: &Value, env: &Env<'p>, cx: &Ctx) -> Provenance {
        let read = || match &self.origin(e, env, cx).ok()?.e.kind {
            ExprKind::Builtin(
                BuiltinId::TlcGet | BuiltinId::Java(JavaNative::TlcGetOrDefault),
                args,
            ) => self.read_source(args.first()?, Some(v)),
            _ => None,
        };
        let read = self.in_diagnostic().then(read).flatten();
        let mut from = read.unwrap_or_else(|| self.provenance(e, env, cx));
        from.source = self.settled_source(v, &from);
        from
    }

    /// Where the set of `bind` came from, one of the bounds of the function `f` gives in `env` and
    /// `cx`, whose constructor ran in `scope` and `state`. A function no part of which holds a
    /// source, as one TLC computed at startup, was built on sets that hold none
    pub(super) fn bound_from(
        &self,
        (f, env, cx): (&'p Expr, &Env<'p>, &Ctx),
        (bind, scope, state): (&'p Bind, &Env<'p>, &Ctx),
    ) -> Provenance {
        match self.provenance(f, env, cx).holds_none() {
            true => Provenance::UNSOURCED,
            false => self.provenance(&bind.set, scope, state),
        }
    }

    /// [`Self::provenance`] in any pass. The search's own evaluation holds no sources, so there
    /// it answers what the call-stack tool will record when it evaluates `e` again
    pub(super) fn traced(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Provenance {
        self.unobserved(|| self.followed(e, env, cx))
    }

    fn followed(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Provenance {
        let Ok(_depth) = self.enter() else {
            return Provenance::UNKNOWN;
        };
        let Ok(Origin { e, env, cx, named }) = self.origin(e, env, cx) else {
            return Provenance::UNKNOWN;
        };
        let (env, cx) = (&env, &cx);
        let budget = self.budget();
        let of = |x: &'p Expr| self.traced(x, env, cx);
        let taken = match &e.kind {
            _ if gives_scalar(e) => Some(Provenance::UNSOURCED),
            ExprKind::Var(i) => Some(self.var_provenance(i.index(), false, cx)),
            ExprKind::Primed(i) => Some(self.var_provenance(i.index(), true, cx)),
            ExprKind::Local(s) => self.named(*s, env),
            ExprKind::If(..) | ExprKind::Case(..) => self.taken_branch(e, env, cx).map(of),
            ExprKind::SetEnum(items) => Some(self.enumerated(e, items, env, cx)),
            ExprKind::SetMap(body, binds) => Some(self.imaged(e, (binds, body), env, cx)),
            ExprKind::FuncCons(binds, body) => {
                Some((self.functional(e, (binds, body), env, cx)).made_anew())
            }
            ExprKind::App(f, args) => self.applied((f, args), env, cx),
            ExprKind::Field(r, a) => {
                Some(of(r).part(&Value::Str(self.prog.atom(*a).clone()), budget))
            }
            ExprKind::Choose(b, _) => {
                let from = of(&b.set);
                (from.any_part())
                    .or_else(|| self.repeats(e, env, cx).map(|v| from.member(&v, budget)))
            }
            ExprKind::SetFilter(b, _) => Some(self.filtered(&of(&b.set))),
            ExprKind::Except(f, ups) => self.after_updates(f, ups, env, cx),
            ExprKind::Builtin(b, args) => self.operated(e, (*b, args), env, cx),
            _ => None,
        };
        let from = (taken.or_else(|| self.constructed(e, &of))).unwrap_or(Provenance::UNKNOWN);
        match named {
            Some(uses) => from.after(uses),
            None => from,
        }
    }

    /// What a filter TLC listed gives over a set from `base`, which enumerating sorted
    pub(super) fn filtered(&self, base: &Provenance) -> Provenance {
        let source = match self.value_sources() {
            ValueSources::Inherited => ValueSource::Viewed(Viewed {
                holds: !base.parts.sourceless(),
                order: Arrangement::Sorted,
            }),
            ValueSources::Tracked | ValueSources::None => ValueSource::Unknown,
        };
        Provenance {
            source,
            parts: base.parts.clone(),
            anew: false,
        }
    }

    /// What `e` gives where it builds its value of `parts`, listing them in `order`
    fn built_with(&self, e: &Expr, parts: Parts, order: Arrangement) -> Provenance {
        Provenance {
            source: self.built_of(e, !parts.sourceless(), order),
            parts,
            anew: false,
        }
    }

    /// What the builtin operator `b` gives where its value or the parts of it come from its
    /// operands', none where [`Self::constructed`] tells
    fn operated(
        &self,
        e: &'p Expr,
        (b, args): (BuiltinId, &'p [Expr]),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Provenance> {
        let budget = self.budget();
        let of = |x: &'p Expr| self.traced(x, env, cx);
        let set = |parts, order| self.built_with(e, parts, order);
        // `SetEnumValue.cup` gives the right operand itself where the left is empty
        let united = |s: &'p Expr, t: &'p Expr| match self.repeats(s, env, cx) {
            Some(left) if value::is_empty_reducible(&left) => of(t).order(),
            Some(_) => Arrangement::AsBuilt,
            None => Arrangement::Either,
        };
        Some(match (b, args) {
            (BuiltinId::Print, [_, shown]) => of(shown),
            (BuiltinId::Head, [s]) => of(s).part(&Value::Int(1), budget),
            (BuiltinId::Append, [s, x]) => {
                let positions = self.positions(s, env, cx)?;
                Provenance::sequence(positions.into_iter().map(|(_, p)| p).chain([of(x)]))
            }
            (BuiltinId::Tail, [s]) => {
                let positions = self.positions(s, env, cx)?;
                Provenance::sequence(positions.into_iter().skip(1).map(|(_, p)| p))
            }
            (BuiltinId::SubSeq, [s, from, to]) => {
                let end = |x| match self.repeats(x, env, cx)? {
                    Value::Int(at) => usize::try_from(at).ok(),
                    _ => None,
                };
                let (from, to) = (end(from)?.checked_sub(1)?, end(to)?);
                let positions = self.positions(s, env, cx)?;
                let kept = positions.into_iter().take(to).skip(from);
                Provenance::sequence(kept.map(|(_, p)| p))
            }
            (BuiltinId::SelectSeq, [s, _]) => {
                let Value::Seq(kept, _) = self.repeats(e, env, cx)? else {
                    return None;
                };
                // the test passes each of two equal elements or neither
                let passes = |x: &Value| kept.iter().any(|k| value::same(k, x, budget));
                let positions = self.positions(s, env, cx)?;
                let kept = positions.into_iter().filter(|(x, _)| passes(x));
                Provenance::sequence(kept.map(|(_, p)| p))
            }
            (BuiltinId::SortSeq, [s, _]) => {
                let Value::Seq(sorted, _) = self.repeats(e, env, cx)? else {
                    return None;
                };
                let positions = self.positions(s, env, cx)?;
                // which of two equal elements went where is told only by their sources
                let from = |x: &Value| {
                    let mut equal = (positions.iter())
                        .filter_map(|(at, p)| value::same(at, x, budget).then_some(p));
                    let first = equal.next()?;
                    Some(match equal.all(|p| p == first) {
                        true => first.clone(),
                        false => Provenance::UNKNOWN,
                    })
                };
                Provenance::sequence(
                    sorted
                        .iter()
                        .map(from)
                        .collect::<Option<Vec<_>>>()?
                        .into_iter(),
                )
            }
            // `Sequences.Concat` returns one operand where the other is empty
            (BuiltinId::Concat, [s, t]) => {
                let (first, rest) = (self.positions(s, env, cx)?, self.positions(t, env, cx)?);
                match (first.is_empty(), rest.is_empty()) {
                    (true, _) => of(t),
                    (false, true) => of(s),
                    (false, false) => {
                        Provenance::sequence(first.into_iter().chain(rest).map(|(_, p)| p))
                    }
                }
            }
            (BuiltinId::AtAt, [f, g]) => {
                let first = self.opened(f, env, cx)?;
                let rest = self.opened(g, env, cx)?;
                // the first of two entries with one key is the one a reader finds
                Provenance::unsourced(Parts::Entries(first.into_iter().chain(rest).collect()))
            }
            // a function TLC built gives a sorted set, one it has not the set it was written on
            (BuiltinId::Domain, [f]) => {
                let order = match self.repeats(f, env, cx) {
                    Some(Value::LazyFun(_)) | None => Arrangement::Either,
                    Some(_) => Arrangement::Sorted,
                };
                set(of(f).keys(), order)
            }
            (BuiltinId::Union, [s, t]) => {
                if [s, t].into_iter().all(|x| of(x).members_hold_none()) {
                    let parts = Parts::Every(ValueSource::Unsourced);
                    return Some(set(parts, united(s, t)));
                }
                let first = self.members_of(s, env, cx)?;
                let rest = self.members_of(t, env, cx)?;
                let members = first.into_iter().chain(rest).collect();
                set(Parts::Listed(members), united(s, t))
            }
            (BuiltinId::BigUnion, [sets]) => {
                let listed = |(held, from): (Value, Provenance)| {
                    let members = warpspec_tlc_value::set_enum_items(&held)?;
                    let placed = |x: &Value| (x.clone(), from.member(x, budget));
                    Some(members.iter().map(placed).collect::<Vec<_>>())
                };
                let sets = self.members_of(sets, env, cx)?;
                let members = sets.into_iter().map(listed).collect::<Option<Vec<_>>>()?;
                set(Parts::Listed(members.concat().into()), Arrangement::AsBuilt)
            }
            // TLC keeps the value of a constant, converts a function it holds otherwise to one
            // it built, and returns a set enumeration itself
            (BuiltinId::TlcEval, [x]) => match self.evaluates_detached(x, env) {
                true => Provenance::UNSOURCED,
                false => {
                    let from = of(x);
                    let v = self.repeats(x, env, cx)?;
                    let source = match &self.origin(x, env, cx).ok()?.e.kind {
                        _ if v.is_fcn() => ValueSource::Unsourced,
                        ExprKind::SetEnum(_) | ExprKind::SetMap(..) => from.source,
                        _ => ValueSource::Unknown,
                    };
                    Provenance {
                        source,
                        parts: from.parts,
                        anew: false,
                    }
                }
            },
            _ => return None,
        })
    }

    /// What `e` gives where it builds its value itself, `item` giving what each expression it
    /// evaluates in its own environment does. None where its value may be one it was given
    fn constructed(
        &self,
        e: &'p Expr,
        item: &dyn Fn(&'p Expr) -> Provenance,
    ) -> Option<Provenance> {
        let parts = match &e.kind {
            // a cfg constant, or a scalar, which never holds a source
            ExprKind::Lit(_) | ExprKind::Const(_) => return Some(Provenance::UNSOURCED),
            // a definition SpecProcessor computed at startup
            ExprKind::Call(id, args)
                if args.is_empty()
                    && self.may_keep(*id)
                    && self.prog.cache(*id).memo.borrow().value().is_some() =>
            {
                return Some(Provenance::UNSOURCED);
            }
            ExprKind::Builtin(BuiltinId::Java(JavaNative::FromCbor), _) => {
                return Some(Provenance::throughout(ValueSource::Decoded));
            }
            // `TLCGet` and `TLCGetOrDefault` give the object the register or the default holds
            ExprKind::Builtin(
                BuiltinId::TlcGet | BuiltinId::Java(JavaNative::TlcGetOrDefault),
                args,
            ) => return self.read_source(args.first()?, None),
            // a Java method that runs no expression makes its value, or gives an argument or a
            // part of one
            ExprKind::Builtin(BuiltinId::Java(op), args)
                if matches!(op.reach(), Reach::Pure | Reach::Names | Reach::Read)
                    && !op.id().has_fallback()
                    && args.iter().all(|arg| item(arg).holds_none()) =>
            {
                return Some(Provenance::UNSOURCED);
            }
            // each function `Permutations` lists is on the whole set and takes its members
            ExprKind::Builtin(BuiltinId::Permutations, args) if args.len() == 1 => {
                let from = item(&args[0]);
                let entry = from.any_part().unwrap_or(Provenance::UNKNOWN);
                return Some(Provenance::alike(Provenance::function(from, entry)));
            }
            // sets of scalars that TLC gives no source
            ExprKind::Builtin(BuiltinId::Range, _) => {
                return Some(Provenance::UNSOURCED.made_anew());
            }
            ExprKind::Builtin(
                BuiltinId::Boolean | BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings,
                _,
            ) => return Some(Provenance::UNSOURCED),
            // a module's Java method gives what it makes no source, and neither does a set
            // TLC holds as one value for the run
            ExprKind::Builtin(
                BuiltinId::AtAt
                | BuiltinId::Tail
                | BuiltinId::SubSeq
                | BuiltinId::SelectSeq
                | BuiltinId::SortSeq
                | BuiltinId::Append
                | BuiltinId::Any,
                _,
            ) => return Some(Provenance::of(ValueSource::Unsourced)),
            ExprKind::Tuple(xs) => {
                let positions = (1..).map(Value::Int);
                Parts::Listed(positions.zip(xs.iter().map(item)).collect())
            }
            ExprKind::Record(fields) => {
                let field = |(a, x): &'p (_, Expr)| {
                    let name = Value::Str(self.prog.atom(*a).clone());
                    (name, item(x))
                };
                Parts::Listed(fields.iter().map(field).collect())
            }
            ExprKind::Builtin(BuiltinId::ColonGt, args) if args.len() == 2 => {
                let from = Provenance::function(Provenance::alike(item(&args[0])), item(&args[1]));
                return Some(from.made_anew());
            }
            // these make each member as they list it, outside the evaluator, from their operands'
            ExprKind::FuncSet(domain, range) => Parts::Functions {
                domain: Rc::new(item(domain)),
                range: Rc::new(item(range)),
            },
            ExprKind::RecordSet(fields) => {
                let field = |(a, set): &'p (_, Expr)| {
                    let name = Value::Str(self.prog.atom(*a).clone());
                    (name, item(set))
                };
                Parts::Products(fields.iter().map(field).collect())
            }
            ExprKind::Product(sets) => {
                let positions = (1..).map(Value::Int);
                Parts::Products(positions.zip(sets.iter().map(item)).collect())
            }
            ExprKind::Builtin(BuiltinId::Subset, args) if args.len() == 1 => {
                Parts::Subsets(Rc::new(item(&args[0])))
            }
            // these list the members of the first operand that the second keeps
            ExprKind::Builtin(op @ (BuiltinId::SetMinus | BuiltinId::Intersect), args)
                if args.len() == 2 =>
            {
                let [walked, other] = [&args[0], &args[1]].map(item);
                // `\cap` walks the right one where TLC holds only that one listed
                let order = match op {
                    BuiltinId::Intersect if walked.order() != other.order() => Arrangement::Either,
                    _ => walked.order(),
                };
                return Some(self.built_with(e, walked.parts, order));
            }
            ExprKind::Builtin(BuiltinId::Union, args)
                if args.iter().all(|set| item(set).members_hold_none()) =>
            {
                Parts::Every(ValueSource::Unsourced)
            }
            _ if builds_with_source(e) => Parts::Every(ValueSource::Unknown),
            _ => return None,
        };
        let order = match &e.kind {
            ExprKind::Tuple(_) | ExprKind::Record(_) => Arrangement::AsBuilt,
            _ => Arrangement::Either,
        };
        Some(self.built_with(e, parts, order))
    }

    /// What `e` gives for every binding of the names around it, `name` telling what those hold.
    /// Unknown where that depends on the binding
    fn written(
        &self,
        e: &'p Expr,
        cx: &Ctx,
        name: &dyn Fn(LocalSlot) -> Option<Provenance>,
    ) -> Provenance {
        let item = |x: &'p Expr| self.written(x, cx, name);
        let taken = match &e.kind {
            ExprKind::Label(x) => Some(item(x)),
            _ if gives_scalar(e) => Some(Provenance::UNSOURCED),
            ExprKind::Var(i) => Some(self.var_provenance(i.index(), false, cx)),
            ExprKind::Primed(i) => Some(self.var_provenance(i.index(), true, cx)),
            ExprKind::Local(slot) => name(*slot),
            ExprKind::SetMap(body, binds) => {
                let member = self.entry_alike(binds, body, cx, &item, name);
                Some(self.built_with(e, Parts::Alike(Rc::new(member)), Arrangement::AsBuilt))
            }
            ExprKind::FuncCons(binds, body) => Some(Provenance::function(
                one_domain(binds, &item),
                self.entry_alike(binds, body, cx, &item, name),
            )),
            _ => None,
        };
        (taken.or_else(|| self.constructed(e, &item))).unwrap_or(Provenance::UNKNOWN)
    }

    /// What `body` gives for every binding of `binds`, whose sets `item` tells of, in the scope
    /// `outer` tells of
    fn entry_alike(
        &self,
        binds: &'p [Bind],
        body: &'p Expr,
        cx: &Ctx,
        item: &dyn Fn(&'p Expr) -> Provenance,
        outer: &dyn Fn(LocalSlot) -> Option<Provenance>,
    ) -> Provenance {
        self.written(body, cx, &|slot| {
            let depth = slot.depth as usize;
            let Some(at) = binds.len().checked_sub(depth + 1) else {
                let depth = slot.depth - binds.len() as u32;
                return outer(LocalSlot { depth, ..slot });
            };
            let member = item(&binds[at].set).any_part()?;
            match binds[at].tuple {
                true => Some(member.part(&Value::Int(i64::from(slot.idx) + 1), self.budget())),
                false => Some(member),
            }
        })
    }

    /// What the frames of `env` tell of a name in them
    fn named(&self, slot: LocalSlot, env: &Env<'p>) -> Option<Provenance> {
        match lookup(env, slot).0 {
            Binding::Val(v, _) if is_scalar(v) => Some(Provenance::UNSOURCED),
            Binding::Val(_, built) => built.as_deref().cloned().map(Provenance::kept),
            Binding::Thunk(..) | Binding::Arg(..) | Binding::Op(_) | Binding::Let(..) => None,
        }
    }

    /// What `{body : binds}`, the expression `e`, gives
    fn imaged(
        &self,
        e: &'p Expr,
        (binds, body): (&'p [Bind], &'p Expr),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Provenance {
        let of = |x: &'p Expr| self.traced(x, env, cx);
        let alike = self.entry_alike(binds, body, cx, &of, &|slot| self.named(slot, env));
        let each = || {
            if !self.repeatable(e, env) {
                return None;
            }
            let (sets, from) = self.repeated_bounds(binds, env, cx)?;
            let mut images = Vec::new();
            self.each_binding(binds, (&sets, &from), env, &mut |env| {
                let image = self.off_stack(|| self.eval(body, env, cx))?;
                let built = match is_scalar(&image) {
                    true => Provenance::UNSOURCED,
                    false => self.traced(body, env, cx),
                };
                images.push((image, built));
                Ok(true)
            })
            .ok()?;
            Some(Parts::Listed(images.into()))
        };
        let parts = match alike.is_known() {
            true => None,
            false => each(),
        };
        let parts = parts.unwrap_or_else(|| Parts::Alike(Rc::new(alike)));
        self.built_with(e, parts, Arrangement::AsBuilt)
    }

    /// What `[binds |-> body]`, the expression `e`, gives. TLC converts the function it gave a
    /// source to one without
    fn functional(
        &self,
        e: &'p Expr,
        (binds, body): (&'p [Bind], &'p Expr),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Provenance {
        let of = |x: &'p Expr| self.traced(x, env, cx);
        let alike = self.entry_alike(binds, body, cx, &of, &|slot| self.named(slot, env));
        let domain = one_domain(binds, &of);
        if domain.is_known() && alike.is_known() || !self.repeatable(e, env) {
            return Provenance::function(domain, alike);
        }
        let each = || {
            let (sets, from) = self.repeated_bounds(binds, env, cx)?;
            let mut entries = Vec::new();
            let bounds = (&sets[..], &from[..]);
            self.each_entry_key(binds, bounds, env, &mut |inner, keys| {
                let key = self.listed_key(keys, &from);
                let (entry, inner) = self.bound_entry(body, inner, &key, &sets)?;
                entries.push(Entry {
                    key: key.value,
                    of_key: key.built.as_deref().cloned().unwrap_or(Provenance::UNKNOWN),
                    of_value: self.traced(entry, &inner, cx),
                });
                Ok(true)
            })
            .ok()?;
            Some(Provenance::unsourced(Parts::Entries(entries.into())))
        };
        each().unwrap_or_else(|| Provenance::function(domain, alike))
    }

    /// What the enumeration `e` of `items` gives
    fn enumerated(&self, e: &'p Expr, items: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> Provenance {
        let built: Vec<_> = items.iter().map(|x| self.traced(x, env, cx)).collect();
        let parts = match &built[..] {
            [] => Parts::Every(ValueSource::Unsourced),
            [one] => Parts::Alike(Rc::new(one.clone())),
            _ if built.iter().all(Provenance::holds_none) => Parts::Every(ValueSource::Unsourced),
            [first, rest @ ..] => {
                let listed = (items.iter().zip(&built))
                    .map(|(x, p)| Some((self.repeats(x, env, cx)?, p.clone())))
                    .collect::<Option<Vec<_>>>();
                match listed {
                    Some(listed) => Parts::Listed(listed.into()),
                    None if rest.iter().all(|p| p.source == first.source) => {
                        Parts::Alike(Rc::new(Provenance::of(first.source)))
                    }
                    None => Parts::Every(ValueSource::Unknown),
                }
            }
        };
        self.built_with(e, parts, Arrangement::AsBuilt)
    }

    /// The branch the conditional `e` takes, none where its guards cannot run again
    fn taken_branch(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<&'p Expr> {
        if !self.repeatable(e, env) {
            return None;
        }
        match self.off_stack(|| self.branch(e, env, cx)).ok()? {
            Branch::Into { expr, env: None } => Some(expr),
            Branch::Into { env: Some(_), .. } | Branch::Leaf => None,
        }
    }

    /// The value `e` evaluates to, with where a diagnostic pass says it came from
    pub(crate) fn eval_placed(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<(Value, Provenance)> {
        if !self.in_diagnostic() {
            return Ok((self.eval(e, env, cx)?, Provenance::UNKNOWN));
        }
        let (taken, v) = self.comparison_operand(e, env, cx)?;
        let from = self.traced(taken, env, cx);
        Ok((v, from))
    }

    /// Whether evaluating `e` in `env` again gives the same value with no effect
    fn repeatable(&self, e: &'p Expr, env: &Env<'p>) -> bool {
        self.prog.uses.scoped(e, env).is_pure()
    }

    /// The value `e` gives in `env` and `cx`, none where evaluating it again could have an effect
    fn repeats(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<Value> {
        let at = self.origin(e, env, cx).ok()?;
        self.repeatable(at.e, &at.env)
            .then(|| self.off_stack(|| self.eval(at.e, &at.env, &at.cx)).ok())
            .flatten()
    }

    fn repeated_tuple(&self, xs: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> Option<Value> {
        let xs = xs.iter().map(|x| self.repeats(x, env, cx));
        Value::seq(xs.collect::<Option<Vec<_>>>()?, self.budget()).ok()
    }

    /// The sets of `binds` and what they give
    fn repeated_bounds(
        &self,
        binds: &'p [Bind],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<(Vec<Value>, Vec<Provenance>)> {
        let bound = |b: &'p Bind| {
            let set = self.repeats(&b.set, env, cx)?;
            Some((set, self.traced(&b.set, env, cx)))
        };
        binds.iter().map(bound).collect()
    }

    /// The elements of the sequence `s`, each with what it gives
    fn positions(&self, s: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<Vec<(Value, Provenance)>> {
        let Value::Seq(xs, _) = self.repeats(s, env, cx)? else {
            return None;
        };
        let from = self.traced(s, env, cx);
        let part = |(at, x): (i64, &Value)| match is_scalar(x) {
            true => (x.clone(), Provenance::UNSOURCED),
            false => (x.clone(), from.part(&Value::Int(at), self.budget())),
        };
        Some((1..).zip(xs.iter()).map(part).collect())
    }

    /// The entries of the function `f`
    fn opened(&self, f: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<Vec<Entry>> {
        let held = entries(&self.repeats(f, env, cx)?)?;
        let from = self.traced(f, env, cx);
        Some(from.opened(held, self.budget()))
    }

    /// The members of the set `s` in the order TLC lists them, each with what it gives
    fn members_of(&self, s: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<Vec<(Value, Provenance)>> {
        let held = self.repeats(s, env, cx)?;
        let from = self.traced(s, env, cx);
        let members = warpspec_tlc_value::set_enum_items(&held)?;
        let placed = |x: &Value| (x.clone(), from.member(x, self.budget()));
        Some(members.iter().map(placed).collect())
    }

    /// What `[f EXCEPT ups]` gives, none where the interpreter cannot tell which updates find
    /// their paths. TLC leaves the function it was given where none does, and makes a new one,
    /// with no source, where one does
    pub(super) fn after_updates(
        &self,
        f: &'p Expr,
        ups: &'p [(Vec<PathEl>, Expr)],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Provenance> {
        let mut from = self.traced(f, env, cx);
        if ups.is_empty() {
            return Some(from);
        }
        // a function with no source gives one with none, updated or not
        let unfollowed = match from.source {
            ValueSource::Viewed(_) | ValueSource::Unsourced => {
                Some(Provenance::of(ValueSource::Unsourced))
            }
            ValueSource::Built(_)
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown
            | ValueSource::Undecided => None,
        };
        let Some(mut v) = self.repeats(f, env, cx) else {
            return unfollowed;
        };
        for (path, x) in ups {
            let keys =
                (path.iter().map(|el| self.repeated_key(el, env, cx))).collect::<Option<Vec<_>>>();
            let update = Update {
                x,
                env,
                cx,
                built: None,
            };
            let followed = keys.filter(|_| self.repeatable(x, env)).and_then(|keys| {
                let after = self.after_update(&from, &v, &keys, update)?;
                let new = || self.except(&v, &keys, update, &|_, _, _| {});
                Some((after, self.off_stack(new).ok()?))
            });
            let Some((after, new)) = followed else {
                return unfollowed;
            };
            (from, v) = (after, new);
        }
        Some(from)
    }

    /// What one update of `v`, from `from`, at the path `keys` gives
    fn after_update(
        &self,
        from: &Provenance,
        v: &Value,
        keys: &[Value],
        update: Update<'_, 'p>,
    ) -> Option<Provenance> {
        let budget = self.budget();
        let Some((k, rest)) = keys.split_first() else {
            return Some(from.clone());
        };
        if !holds_path(v, keys, budget)? {
            return Some(from.clone());
        }
        let old = v.apply(k, budget).ok()??;
        let of_old = match is_scalar(&old) {
            true => Provenance::UNSOURCED,
            false => from.part(k, budget),
        };
        let new = match rest {
            [] => {
                let old = Binding::Val(old, Some(Rc::new(of_old)));
                self.traced(update.x, &push(update.env, vec![old]), update.cx)
            }
            _ => self.after_update(&of_old, &old, rest, update)?,
        };
        let mut opened = from.opened(entries(v)?, budget);
        for entry in &mut opened {
            if value::same(&entry.key, k, budget) {
                entry.of_value = new.clone();
            }
        }
        Some(Provenance::unsourced(Parts::Entries(opened.into())))
    }

    fn repeated_key(&self, el: &'p PathEl, env: &Env<'p>, cx: &Ctx) -> Option<Value> {
        match el {
            PathEl::Field(a) => Some(Value::Str(self.prog.atom(*a).clone())),
            PathEl::Idx(ix) => match &ix[..] {
                [k] => self.repeats(k, env, cx),
                ks => self.repeated_tuple(ks, env, cx),
            },
        }
    }

    /// The expression whose value `e` passes on unchanged in `env` and `cx`, through labels, LETs,
    /// arguments, definitions and calls of operators, `Err` where a chain of them is too long to
    /// follow
    pub(super) fn origin<'e>(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx<'e>,
    ) -> Result<Origin<'p, 'e>, ChainTooLong> {
        self.through_names(e, env, cx, &mut |_| {})
    }

    /// Notes that an operation of TLC's listed each of `sets`, which sorts a set enumeration, or
    /// compared it with the others. One of another kind may leave the rest unsorted
    pub(crate) fn sets_sorted(&self, sets: &[(&'p Expr, &Value)], env: &Env<'p>, cx: &Ctx) {
        let listed = |v: &Value| {
            warpspec_tlc_value::set_enum_items(v).is_some()
                || matches!(v, Value::Lazy(l) if matches!(**l, Lazy::Interval(..)))
        };
        if sets.iter().all(|(_, v)| listed(v)) {
            for (e, _) in sets {
                self.set_used(e, SetUse::Sorted, env, cx);
            }
        }
    }

    /// Notes that a use of the set `e` gives tested a member of it
    pub(super) fn set_tested(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) {
        self.set_used(e, SetUse::Tested, env, cx);
    }

    /// Notes that the use of the set `e` gives which just ended did `uses` to it
    fn set_used(&self, e: &'p Expr, uses: SetUse, env: &Env<'p>, cx: &Ctx) {
        if !self.in_diagnostic()
            || self.value_sources() != ValueSources::Inherited
            || self.lazy.unobserved.get()
        {
            return;
        }
        // no order is told of a value whose chain of names is too long to follow
        let _ = self.through_names(e, env, cx, &mut |kept| kept.used(uses));
    }

    /// [`Self::origin`], telling `name` what keeps the value of each name on the way
    fn through_names<'e>(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx<'e>,
        name: &mut dyn FnMut(&Memo<'p>),
    ) -> Result<Origin<'p, 'e>, ChainTooLong> {
        let mut at = Origin {
            e,
            env: env.clone(),
            cx: *cx,
            named: None,
        };
        for _ in 0..32 {
            if let Branch::Into { expr, env: inner } = Branch::unguarded(at.e, &at.env) {
                at.e = expr;
                at.env = inner.unwrap_or(at.env);
                continue;
            }
            let (e, env) = match &at.e.kind {
                ExprKind::Prime(x) if !at.cx.primed => {
                    at.cx = at.cx.primed();
                    (&**x, at.env)
                }
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&at.env, *s);
                    let uses = match b {
                        Binding::Op(_) => None,
                        Binding::Val(..) | Binding::Thunk(..) => Some(SetUse::Taken),
                        Binding::Arg(_, _, memo) | Binding::Let(_, _, memo) => {
                            name(memo);
                            Some(memo.set_use())
                        }
                    };
                    at.named = at.named.max(uses);
                    match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => (*x, tenv.clone()),
                        Binding::Let(d, from, _) if d.params.is_empty() => {
                            (&d.body, self.let_env(d, *from, frame))
                        }
                        Binding::Val(..) | Binding::Op(_) | Binding::Let(..) => return Ok(at),
                    }
                }
                ExprKind::Call(..) | ExprKind::CallLocal(..) => {
                    match self.entered(at.e, &at.env, &at.cx) {
                        Some(body) => body,
                        None => return Ok(at),
                    }
                }
                _ => return Ok(at),
            };
            at.e = e;
            at.env = env;
        }
        Err(ChainTooLong)
    }

    /// The body the call `e` evaluates and its environment, none where the value it gives may be
    /// one kept from before or made by a module's Java method
    fn entered(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<(&'p Expr, Env<'p>)> {
        let bound = |scope: &Env<'p>, args: &'p [Expr], arities: &mut dyn Iterator<Item = u32>| {
            let slots = (args.iter().zip(arities))
                .map(|(a, k)| self.arg_binding(a, k, env, cx, Defer::EachUse));
            Some(push(scope, slots.collect::<R<Vec<_>>>().ok()?))
        };
        let global = |id: OpId, args: &'p [Expr]| {
            let op = &self.prog.hir.ops[id];
            if op.rec_fn
                || op.params.len() != args.len()
                || self.may_keep(id)
                || self.prog.java_operators.contains(&id)
                || self.prog.hir.ops.saved_domain_owner(id).is_some()
            {
                return None;
            }
            let env = match args {
                [] => self.definition_env(id, env),
                _ => bound(&None, args, &mut op.params.iter().copied())?,
            };
            Some((&op.body, env))
        };
        match &e.kind {
            ExprKind::Call(id, args) => global(*id, args),
            ExprKind::CallLocal(s, args) => match lookup(env, *s) {
                (Binding::Op(Closure::Global(id)), _) => global(*id, args),
                (Binding::Op(Closure::Lambda(l, scope)), _) if l.params as usize == args.len() => {
                    Some((&l.body, bound(scope, args, &mut std::iter::repeat(0))?))
                }
                (Binding::Op(Closure::Let(d, frame)), _) | (Binding::Let(d, ..), frame)
                    if d.params.len() == args.len() =>
                {
                    let scope = Some(frame.clone());
                    match &args[..] {
                        [] => Some((&d.body, scope)),
                        _ => Some((&d.body, bound(&scope, args, &mut d.params.iter().copied())?)),
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// What the bounds `binds` give in `env` and `cx`, for the names they bind. Empty outside a
    /// diagnostic pass, where nothing asks
    pub(crate) fn bound_provenance(
        &self,
        binds: &'p [Bind],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Vec<Provenance> {
        match self.in_diagnostic() {
            true => binds.iter().map(|b| self.traced(&b.set, env, cx)).collect(),
            false => Vec::new(),
        }
    }

    /// The slots of `slots`, which `b` binds for member `x` of a set from `set`, holding where
    /// each value was built
    pub(super) fn placed(
        &self,
        slots: Vec<Binding<'p>>,
        (b, x): (&Bind, &Value),
        set: Option<&Provenance>,
    ) -> Vec<Binding<'p>> {
        let member = set.map(|set| self.unobserved(|| set.walked(x, self.budget())));
        self.placed_at(slots, b, member.as_ref())
    }

    /// The slots of `slots`, which `b` binds for a value from `bound`, holding where each was
    /// built
    pub(super) fn placed_at(
        &self,
        mut slots: Vec<Binding<'p>>,
        b: &Bind,
        bound: Option<&Provenance>,
    ) -> Vec<Binding<'p>> {
        let Some(bound) = bound else {
            return slots;
        };
        for (at, slot) in (1..).zip(&mut slots) {
            if let Binding::Val(_, built) = slot {
                *built = Some(Rc::new(match b.tuple {
                    true => bound.part(&Value::Int(at), self.budget()),
                    false => bound.clone(),
                }));
            }
        }
        slots
    }

    /// The slots of `slots`, which the bound `b` at position `at` of `of` binds for its part of
    /// a key from `built`, holding where each value was built
    pub(super) fn placed_key(
        &self,
        slots: Vec<Binding<'p>>,
        (binds, at): (&[Bind], usize),
        built: Option<&Rc<Provenance>>,
    ) -> Vec<Binding<'p>> {
        let part = built.map(|built| match binds.len() {
            1 => (**built).clone(),
            _ => built.part(&Value::Int(at as i64 + 1), self.budget()),
        });
        self.placed_at(slots, &binds[at], part.as_ref())
    }

    /// The key TLC builds of the members `keys`, one of each set `from` tells of
    pub(super) fn listed_key(&self, keys: &[Value], from: &[Provenance]) -> Key {
        let member = |(k, set): (&Value, &Provenance)| set.walked(k, self.budget());
        let built = (!from.is_empty()).then(|| {
            self.unobserved(|| match (keys, from) {
                ([k], [set]) => member((k, set)),
                _ => Provenance::sequence(keys.iter().zip(from).map(member)),
            })
        });
        Key {
            value: match keys {
                [k] => k.clone(),
                // one key a bound name
                _ => Value::tuple(Items::small(keys.to_vec())),
            },
            built: built.map(Rc::new),
        }
    }

    /// The source an error sorting `keys`, those of a function built on sets from `from`, leaves
    /// them through. Unknown where that depends on which two TLC compares first
    pub(super) fn sorting_keys(&self, keys: &[&Value], from: &[Provenance]) -> ValueSource {
        /// The most keys whose every pair is compared
        const LIMIT: usize = 64;
        if !self.in_diagnostic() || from.is_empty() || keys.len() > LIMIT {
            return ValueSource::Unknown;
        }
        let budget = self.budget();
        let placed = |k: &&Value| {
            let listed = match (from, *k) {
                ([_], k) => self.listed_key(std::slice::from_ref(k), from),
                (_, Value::Seq(parts, _)) => self.listed_key(parts, from),
                _ => return None,
            };
            Some((listed.value, listed.built?))
        };
        let Some(placed) = keys.iter().map(placed).collect::<Option<Vec<_>>>() else {
            return ValueSource::Unknown;
        };
        let mut sources = (placed.iter().enumerate())
            .flat_map(|(i, a)| placed.iter().skip(i + 1).map(move |b| (a, b)))
            .filter(|((a, _), (b, _))| {
                value::cmp(a, b, budget).is_err() || value::cmp(b, a, budget).is_err()
            })
            .flat_map(|(a, b)| [(a, b), (b, a)])
            .map(|((a, of_a), (b, of_b))| match value::eq(a, b, budget) {
                Ok(_) => ValueSource::Unknown,
                Err(_) => self.equality_source((a, of_a), (b, of_b)),
            });
        match sources.next() {
            Some(first) if sources.all(|source| source == first) => first,
            _ => ValueSource::Unknown,
        }
    }

    /// Where the key `args` make was built. None outside a diagnostic pass, where nothing asks
    pub(super) fn key_provenance(
        &self,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Rc<Provenance>> {
        (self.in_diagnostic()).then(|| Rc::new(self.traced_key(args, env, cx)))
    }

    fn traced_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> Provenance {
        match args {
            [k] => self.traced(k, env, cx),
            ks => Provenance::sequence(ks.iter().map(|k| self.traced(k, env, cx))),
        }
    }

    /// What `f[args]` gives
    fn applied(
        &self,
        (f, args): (&'p Expr, &'p [Expr]),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Provenance> {
        let key = || match args {
            [k] => self.repeats(k, env, cx),
            ks => self.repeated_tuple(ks, env, cx),
        };
        if self.repeatable(f, env)
            && let Ok(Callable::Lambda {
                binds,
                sets,
                body,
                env: scope,
                state,
                object: _,
            }) = self.off_stack(|| self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy))
        {
            let key = Key {
                value: key()?,
                built: Some(Rc::new(self.traced_key(args, env, cx))),
            };
            let of = Constructor {
                binds,
                sets: &sets,
                body,
                env: &scope,
            };
            let refused = || Err(Fault::Internal("a key a function refused before".into()));
            let (body, inner) = self
                .off_stack(|| {
                    let (key, inner) = self.bind_lambda_key(
                        of,
                        &key,
                        Applying::Value,
                        &|_| Provenance::UNKNOWN,
                        refused,
                    )?;
                    self.bound_entry(body, &inner, &key, &sets)
                })
                .ok()?;
            return Some(self.traced(body, &inner, &state.context(cx)));
        }
        let from = self.traced(f, env, cx);
        (from.any_part()).or_else(|| key().map(|k| from.part(&k, self.budget())))
    }

    /// The source an error listing `UNION v` leaves through, where `v` is the value of `set` in
    /// `env` and `cx`. TLC adds each member to a new enumeration, which holds no source, by asking
    /// every member before it whether it equals the new one, so only the two compared can hold one
    pub(crate) fn union_source(
        &self,
        set: &'p Expr,
        v: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        self.unobserved(|| {
            if !self.in_diagnostic() {
                return ValueSource::Unknown;
            }
            if self.value_sources() == ValueSources::Inherited && !tlc_enumerable(v) {
                return ValueSource::Unsourced;
            }
            let Ok(at) = self.origin(set, env, cx) else {
                return ValueSource::Unknown;
            };
            // TLC lists `set` sorted unless it holds set enumerations alone (`UnionValue.unionCup`)
            let combines = warpspec_tlc_value::set_enum_items(v)
                .is_some_and(|sets| sets.iter().all(warpspec_tlc_value::is_set_enum));
            if self.value_sources() == ValueSources::Inherited && !combines {
                let from = self.traced(set, env, cx);
                if let Some(inner) = self.part_unlisted(v, &from) {
                    return leaves_part(Some(inner), from.source);
                }
            }
            let sets = match &at.e.kind {
                ExprKind::SetEnum(sets) => &sets[..],
                _ => &[],
            };
            let written = (!sets.is_empty())
                .then(|| {
                    sets.iter()
                        .map(|set| self.written_members(set, &at.env, &at.cx))
                        .collect::<Option<Vec<_>>>()
                })
                .flatten();
            if let Some(written) = written {
                return self.refused_equality(&written.concat());
            }
            let unsourced = |x: &Value| self.source_of(x) == ValueSource::Unsourced;
            let scalars = (warpspec_tlc_value::set_enum_items(v).into_iter())
                .flat_map(|sets| sets.iter())
                .all(|set| {
                    warpspec_tlc_value::set_enum_items(set)
                        .is_some_and(|xs| xs.iter().all(unsourced))
                });
            let built_unsourced = !sets.is_empty()
                && (sets.iter()).all(|set| self.traced(set, &at.env, &at.cx).parts_unsourced());
            match scalars || built_unsourced {
                true => ValueSource::Unsourced,
                false => self.listed_union_source(set, env, cx),
            }
        })
    }

    /// [`Self::union_source`] by the members each set lists, in its order
    fn listed_union_source(&self, sets: &'p Expr, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        let listed = |(held, from): (Value, Provenance)| {
            let members = warpspec_tlc_value::set_enum_items(&held)?;
            let placed = |x: &Value| (x.clone(), from.member(x, self.budget()));
            Some(members.iter().map(placed).collect::<Vec<_>>())
        };
        let members = (self.members_of(sets, env, cx))
            .and_then(|sets| sets.into_iter().map(listed).collect::<Option<Vec<_>>>());
        members.map_or(ValueSource::Unknown, |members| {
            self.refused_equality(&members.concat())
        })
    }

    /// Notes that `fault` is what uniting `operands` raised, which `from` says the source of. The
    /// left one TLC holds listed, or else the right, copies its own members and asks whether it
    /// holds each of the other's (`SetEnumValue.cup`)
    pub(crate) fn cup_refused(
        &self,
        operands: [&Value; 2],
        from: impl FnOnce() -> [Provenance; 2],
        fault: &Fault,
    ) {
        if !self.in_diagnostic() {
            return;
        }
        if self.value_sources() == ValueSources::Inherited
            && !operands.into_iter().all(tlc_enumerable)
        {
            return self.raised_on(ValueSource::Unsourced, &[], fault);
        }
        let ([a, b], [of_a, of_b]) = (operands, from());
        let (kept, added) = match value::is_reducible(a) {
            true => ((a, of_a), (b, of_b)),
            false => ((b, of_b), (a, of_a)),
        };
        let own = kept.1.source;
        let refused = || {
            (warpspec_tlc_value::set_enum_items(added.0)?.iter())
                .find(|x| value::member(x, kept.0, self.budget()).is_err())
        };
        // it lists the other operand before it asks
        let unlisted = self.unobserved(|| self.part_unlisted(added.0, &added.1));
        match (unlisted, refused()) {
            (None, Some(x)) => {
                let of_x = added.1.member(x, self.budget());
                self.member_refused((x, of_x), kept, fault);
            }
            (inner @ Some(_), _) => {
                self.raised_on(leaves_part(inner, added.1.source), &[], fault);
            }
            (None, None) => self.raised_on(added.1.source, &[], fault),
        }
        self.raised_on(own, &[], fault);
    }

    /// The members of the enumeration `set` in the order it writes them, each with its source,
    /// none where evaluating them again could have an effect
    fn written_members(
        &self,
        set: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Vec<(Value, Provenance)>> {
        let at = self.origin(set, env, cx).ok()?;
        let ExprKind::SetEnum(items) = &at.e.kind else {
            return None;
        };
        let listed = items.iter().map(|e| {
            let v = self.repeats(e, &at.env, &at.cx)?;
            let from = self.operand(e, &v, &at.env, &at.cx);
            Some((v, from))
        });
        listed.collect()
    }

    /// The source an error uniting `members` leaves through, unknown where no two fail to
    /// compare. TLC compares each with every one kept before it, which it asks, so only that one
    /// can hold a source around the error
    fn refused_equality(&self, members: &[(Value, Provenance)]) -> ValueSource {
        let mut kept: Vec<&(Value, Provenance)> = Vec::new();
        for new in members {
            let mut held = false;
            for (asked, from) in &kept {
                match value::eq(asked, &new.0, self.budget()) {
                    Ok(equal) => held = equal,
                    Err(_) => return self.equality_source((asked, from), (&new.0, &new.1)),
                }
                if held {
                    break;
                }
            }
            if !held {
                kept.push(new);
            }
        }
        ValueSource::Unknown
    }

    /// The source an error looking `k` up in `v`, a value from `built`, leaves through. A tuple or
    /// a record tests the key's kind itself. A function TLC builds holds no source: one on an
    /// interval refuses a key of another kind itself, and any other looks `k` up by asking keys of
    /// its domain whether each equals it, `key.equals(k)`, in the order its lookup visits them
    pub(super) fn lookup_source(&self, built: &Provenance, v: &Value, k: &Value) -> ValueSource {
        self.unobserved(|| {
            if let Some(gained) = self.gained(v, built) {
                return gained;
            }
            let of_value = self.source_of(v);
            let kv = match v {
                _ if !holds_graph(v) && of_value == ValueSource::Unknown => {
                    return built.source.own();
                }
                _ if !holds_graph(v) || self.lazy.built_early.get() => return of_value,
                Value::Fun(kv, Dom::Listed | Dom::Unbuilt) => kv,
                // its keys are integers or strings, which hold no source
                _ => return ValueSource::Unsourced,
            };
            // no key refuses one outside the domain
            (kv.refusing_key(k, self.budget())).map_or(ValueSource::Unsourced, |key| {
                let of_key = built.key(key, self.budget());
                self.equality_source((key, &of_key), (k, &Provenance::UNKNOWN))
            })
        })
    }

    /// The source an error testing whether a set built at `own`, which lists `members` in `order`,
    /// holds `x` leaves through, with where `x` and the set came from. TLC compares `x` with the
    /// members of a sorted set by halves, `x.compareTo(member)`, and otherwise asks each member in
    /// turn, `member.equals(x)` (`ValueVec.search`)
    pub(super) fn search_source(
        &self,
        own: ValueSource,
        (x, members, order): (&Value, &[Value], Arrangement),
        [of_x, of_set]: [Provenance; 2],
    ) -> ValueSource {
        self.unobserved(|| {
            let budget = self.budget();
            if matches!(own, ValueSource::Built(_)) {
                return own;
            }
            let refuses = |a: &Value, b: &Value| value::eq(a, b, budget).is_err();
            let halved = || {
                let mut left = members;
                loop {
                    let mid = left.len() / 2;
                    let Some(m) = left.get(mid) else {
                        break ValueSource::Unknown;
                    };
                    match value::cmp(x, m, budget) {
                        Ok(Ordering::Less) => left = &left[..mid],
                        Ok(Ordering::Greater) => left = &left[mid + 1..],
                        Ok(Ordering::Equal) => break ValueSource::Unknown,
                        Err(_) if refuses(x, m) => {
                            let of_m = of_set.member(m, budget);
                            break self.equality_source((x, &of_x), (m, &of_m));
                        }
                        Err(_) => break ValueSource::Unknown,
                    }
                }
            };
            let asked =
                |(m, from): (&Value, Provenance)| self.equality_source((m, &from), (x, &of_x));
            let in_turn = || {
                let first = match &of_set.parts {
                    Parts::Listed(written) => (written.iter())
                        .find(|(m, _)| refuses(m, x))
                        .map(|(m, from)| (m, from.clone())),
                    _ => (members.iter())
                        .find(|m| refuses(m, x))
                        .map(|m| (m, of_set.member(m, budget))),
                };
                first.map_or(ValueSource::Unknown, asked)
            };
            let inner = match order {
                Arrangement::Sorted => halved(),
                Arrangement::AsBuilt => in_turn(),
                // the two raise different errors, as in `1 \in S` for `S == {<<1>>, <<5>>}`
                Arrangement::Either => match halved() {
                    source if source == in_turn() && source != ValueSource::Unknown => source,
                    _ => ValueSource::Undecided,
                },
            };
            leaves_part(Some(inner), own)
        })
    }

    /// The source an error testing whether `set`, built at `source`, holds `x` leaves through
    pub(super) fn tested_source(
        &self,
        source: ValueSource,
        (x, set): (&Value, &Value),
        sides: impl FnOnce() -> [Provenance; 2],
    ) -> ValueSource {
        if matches!(source, ValueSource::Built(_)) {
            return source;
        }
        let members = match set {
            Value::Lazy(l) => match **l {
                // these look only at the kind of `x`
                Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => return source.own(),
                _ => warpspec_tlc_value::set_enum_items(set),
            },
            Value::Set(members) => Some(members),
            // no set, which refuses any element itself
            _ => return source.own(),
        };
        let [of_x, of_set] = sides();
        let own = match source {
            ValueSource::Unknown => of_set.source,
            known => known,
        };
        match members {
            Some(members) => {
                let order = match (value::unsorted_enum(set), own) {
                    (Some(_), _) => Arrangement::AsBuilt,
                    (None, ValueSource::Viewed(v)) => v.order,
                    (None, _) => Arrangement::Sorted,
                };
                self.search_source(own, (x, members, order), [of_x, of_set])
            }
            None => match self.unobserved(|| self.operand_tested((x, &of_x), (set, &of_set))) {
                Some(inner) => leaves_part(Some(inner), own),
                None => own.with_operand(self.source_of(x)),
            },
        }
    }

    /// The source an error leaves through that testing whether `set` holds `x` raised in one of
    /// the operands TLC makes the set of, which it tests the parts of `x` against. None where the
    /// interpreter cannot tell
    fn operand_tested(
        &self,
        (x, of_x): (&Value, &Provenance),
        (set, of_set): (&Value, &Provenance),
    ) -> Option<ValueSource> {
        let budget = self.budget();
        let Value::Lazy(l) = set else {
            return None;
        };
        let tests = |part: &Value, of_part: Provenance, at: &Operand, operand: &Value| {
            value::member(part, operand, budget).err()?;
            let of_operand = of_set.operand_at(at);
            let source = self.settled_source(operand, &of_operand);
            Some(self.tested_source(source, (part, operand), || [of_part, of_operand]))
        };
        if let Lazy::Subset(base) = &**l {
            if !x.is_set() {
                return Some(ValueSource::Unsourced);
            }
            if let Some(unlisted) = self.part_unlisted(x, of_x) {
                return Some(leaves_part(Some(unlisted), self.settled_source(x, of_x)));
            }
            let held = x.members(budget).ok()?;
            return (held.iter())
                .find_map(|m| tests(m, of_x.member(m, budget), &Operand::Base, base));
        }
        if !matches!(**l, Lazy::FunSet(..) | Lazy::Product(_) | Lazy::RecSet(_)) {
            return None;
        }
        // one that is no function is refused by the set itself
        if !x.is_fcn() {
            return Some(ValueSource::Unsourced);
        }
        let held = entries(x)?;
        if let Lazy::FunSet(domain, range) = &**l {
            let keys = x.domain(budget).ok()?;
            if value::eq(domain, &keys, budget).is_err() {
                // the interval a function is on asks its own numbers
                return Some(match on_interval(x) {
                    true => ValueSource::Unsourced,
                    false => {
                        let of_domain = of_set.operand_at(&Operand::Domain);
                        let of_keys = Provenance::unsourced(of_x.keys());
                        self.equality_source((domain, &of_domain), (&keys, &of_keys))
                    }
                });
            }
            return (held.iter())
                .find_map(|(k, v)| tests(v, of_x.part(k, budget), &Operand::Range, range));
        }
        let refused: Vec<_> = (operands(l).iter())
            .filter_map(|(at, operand)| {
                let Operand::Part(name) = at else {
                    return None;
                };
                let (_, part) = held.iter().find(|(k, _)| k == name)?;
                tests(part, of_x.part(name, budget), at, operand)
            })
            .collect();
        first_refused(l, &refused)
    }

    /// The source an error sorting the members of `set` leaves them through, none where they
    /// sort. TLC places each in turn among the ones before it, which it asks to compare itself
    /// with them (`ValueVec.sort`)
    fn sort_source(&self, set: &Value, from: &Provenance) -> Option<ValueSource> {
        let budget = self.budget();
        let mut sorted: Vec<&Value> = Vec::new();
        for x in value::unsorted_enum(set)?.iter() {
            let (mut low, mut high) = (0, sorted.len());
            let mut held = false;
            while low < high && !held {
                let mid = low + (high - low) / 2;
                match value::cmp(x, sorted[mid], budget) {
                    Ok(Ordering::Less) => high = mid,
                    Ok(Ordering::Greater) => low = mid + 1,
                    Ok(Ordering::Equal) => held = true,
                    Err(_) => {
                        let [of_x, of_y] = [x, sorted[mid]].map(|x| from.member(x, budget));
                        return Some(self.equality_source((x, &of_x), (sorted[mid], &of_y)));
                    }
                }
            }
            if !held {
                sorted.insert(low, x);
            }
        }
        None
    }

    /// Notes that `fault` is what testing whether `b` holds every member of `a` raised, each from
    /// where the diagnostic pass says. TLC lists `a` sorted and asks `b` for each
    pub(crate) fn subset_refused(
        &self,
        (a, of_a): (&Value, Provenance),
        (b, of_b): (&Value, Provenance),
        fault: &Fault,
    ) {
        if !self.in_diagnostic() {
            return;
        }
        let own = self.settled_source(a, &of_a);
        if self.cannot_list(a) {
            return self.raised_on(own.own(), &[], fault);
        }
        if let Some(inner) = self.unobserved(|| self.part_unlisted(a, &of_a)) {
            return self.raised_on(leaves_part(Some(inner), own), &[], fault);
        }
        let listed = match a {
            Value::Set(xs) => !xs.is_empty(),
            Value::Lazy(l) => {
                matches!(**l, Lazy::Interval(..)) || warpspec_tlc_value::set_enum_items(a).is_some()
            }
            _ => false,
        };
        let budget = self.budget();
        let refused = self.unobserved(|| {
            let members = Members::of(a, budget).ok().filter(|_| listed)?;
            (0..members.len()).find_map(|i| {
                let x = members.get(i, budget).ok()?;
                value::member(&x, b, budget).is_err().then_some(x)
            })
        });
        match refused {
            Some(x) => {
                let of_x = of_a.member(&x, budget);
                self.member_refused((&x, of_x), (b, of_b), fault);
                self.raised_on(own, &[], fault);
            }
            None => {
                let source = self.between(own, self.settled_source(b, &of_b));
                self.raised_on(source, &[], fault);
            }
        }
    }

    /// The source an error listing `set`, which came from `from`, leaves a part of it through: a
    /// member TLC sorts, or an operand of the set it lists. None where every part lists
    fn part_unlisted(&self, set: &Value, from: &Provenance) -> Option<ValueSource> {
        if let Some(source) = self.sort_source(set, from) {
            return Some(source);
        }
        let Value::Lazy(l) = set else {
            return None;
        };
        operands(l).into_iter().find_map(|(at, operand)| {
            let of_operand = from.operand_at(&at);
            let inner = self.part_unlisted(operand, &of_operand)?;
            Some(leaves_part(
                Some(inner),
                self.settled_source(operand, &of_operand),
            ))
        })
    }

    /// The source of `v`, which came from `from`: the one an operator gave it as it returned it,
    /// else what the value itself tells of it, else what `from` does
    pub(super) fn settled_source(&self, v: &Value, from: &Provenance) -> ValueSource {
        match (self.source_of(v), self.gained(v, from)) {
            (closure @ ValueSource::Closure(_), _) => closure,
            (_, Some(gained)) => gained,
            (ValueSource::Unknown, None) => from.source,
            (known, None) => known,
        }
    }

    /// The source an operator gave `v`, which came from `from`, as it returned it, where no value
    /// of its kind holds one otherwise or the pass noted the object ([`Self::adopt`])
    fn gained(&self, v: &Value, from: &Provenance) -> Option<ValueSource> {
        match from.source {
            built @ ValueSource::Built(_) if is_scalar(v) || holds_graph(v) => Some(built),
            ValueSource::Built(_) => None,
            _ if from.anew && !value::always_one_object(v) => None,
            _ => self.adopted(v),
        }
    }

    /// The source an error listing the set `v`, which came from `from`, leaves through
    pub(super) fn listing_source(&self, v: &Value, from: &Provenance) -> ValueSource {
        let own = match (self.source_of(v), self.gained(v, from)) {
            (closure @ ValueSource::Closure(_), _) => closure,
            (_, Some(gained)) => gained,
            (ValueSource::Unknown | ValueSource::Unsourced, None) => from.source,
            (known, None) => known,
        };
        match self.unobserved(|| self.part_unlisted(v, from)) {
            Some(inner) => leaves_part(Some(inner), own),
            None => own,
        }
    }

    /// The source an error comparing `x.equals(y)` leaves through, with where each came from and
    /// both held as values. TLC asks each part of `x` in turn whether it equals the same part of
    /// `y`, so the error leaves every part of `x` around the two that cannot be compared, and then
    /// `x`. One listing `y` leaves through `y` first
    pub(super) fn equality_source(
        &self,
        (x, built): (&Value, &Provenance),
        (y, of_y): (&Value, &Provenance),
    ) -> ValueSource {
        self.unobserved(|| {
            let own = match self.graph_of(x) {
                Some(_) => ValueSource::Unsourced,
                None => self.settled_source(x, built),
            };
            let budget = self.budget();
            let refuses = |(a, b): &(&Value, &Value)| value::eq(a, b, budget).is_err();
            let of_members = |(a, b): (&Value, &Value)| {
                let (of_a, of_b) = (built.member(a, budget), of_y.member(b, budget));
                self.equality_source((a, &of_a), (b, &of_b))
            };
            let inner = match (x, y) {
                (Value::Set(_) | Value::Lazy(_), _) => match (sorted_members(x), sorted_members(y))
                {
                    (Some(xs), Some(ys)) => {
                        (xs.iter().zip(ys.iter()).find(refuses)).map(of_members)
                    }
                    // `x` refuses a value that is no set itself, printing itself first
                    _ if !y.is_set() => self.part_unlisted(x, built),
                    _ => match made_alike(x, y) {
                        Some((made, pairs)) => {
                            let refused: Vec<_> = (pairs.iter())
                                .filter(|(_, a, b)| refuses(&(*a, *b)))
                                .map(|(at, a, b)| {
                                    let [of_a, of_b] = [built, of_y].map(|p| p.operand_at(at));
                                    self.equality_source((a, &of_a), (b, &of_b))
                                })
                                .collect();
                            first_refused(made, &refused)
                        }
                        None => self.part_unlisted(x, built).or_else(|| {
                            let unlisted = self.part_unlisted(y, of_y).map(|inner| {
                                leaves_part(Some(inner), self.settled_source(y, of_y))
                            });
                            unlisted.or_else(|| self.listed_source((x, built), (y, of_y)))
                        }),
                    },
                },
                _ => match (self.built_entries(x), self.built_entries(y)) {
                    (Some(xs), Some(ys)) => {
                        let keys = || xs.iter().map(|(k, _)| k).zip(ys.iter().map(|(k, _)| k));
                        let values = || xs.iter().map(|(_, v)| v).zip(ys.iter().map(|(_, v)| v));
                        let of_key = |(a, b): (&Value, &Value)| {
                            let (of_a, of_b) = (built.key(a, budget), of_y.key(b, budget));
                            self.equality_source((a, &of_a), (b, &of_b))
                        };
                        let of_value = |(at, (a, b)): (&Value, (&Value, &Value))| {
                            let of_a = self.entry_source(x, built, at);
                            let of_b = self.entry_source(y, of_y, at);
                            self.equality_source((a, &of_a), (b, &of_b))
                        };
                        match keys().find(refuses) {
                            // a function on an interval refuses a key that is no integer itself
                            Some(_) if self.built_on_interval(x) || self.built_on_interval(y) => {
                                None
                            }
                            Some(pair) => Some(of_key(pair)),
                            None => (xs.iter().map(|(k, _)| k).zip(values()))
                                .find(|(_, pair)| refuses(pair))
                                .map(of_value),
                        }
                    }
                    // building `y` is what failed
                    (Some(_), None) if matches!(y, Value::LazyFun(_)) => {
                        Some(self.settled_source(y, of_y))
                    }
                    _ => None,
                },
            };
            leaves_part(inner, own)
        })
    }

    /// The function TLC built of the lazy function `v`, which it compares in its place and gives
    /// no source. None for any other value and where building it is what failed
    fn graph_of(&self, v: &Value) -> Option<Value> {
        match v {
            Value::LazyFun(id) if !self.left_closure(Handle::Function(*id)) => {
                let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
                pending.graph().cloned()
            }
            _ => None,
        }
    }

    /// Whether `v` is a function TLC compares entry by entry
    pub(super) fn compares_entries(&self, v: &Value) -> bool {
        match v {
            Value::LazyFun(_) => self.graph_of(v).is_some(),
            _ => v.is_fcn(),
        }
    }

    fn built_entries(&self, v: &Value) -> Option<Vec<(Value, Value)>> {
        match self.graph_of(v) {
            Some(graph) => entries(&graph),
            None => entries(v),
        }
    }

    fn built_on_interval(&self, v: &Value) -> bool {
        on_interval(self.graph_of(v).as_ref().unwrap_or(v))
    }

    /// Where the value the function `v`, from `from`, gives at `k` came from
    fn entry_source(&self, v: &Value, from: &Provenance, k: &Value) -> Provenance {
        match v {
            Value::LazyFun(id) if self.built_before_pass(*id) => Provenance::UNSOURCED,
            Value::LazyFun(id) => {
                let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
                self.entry_provenance(pending.entry(), from, k)
            }
            _ => from.part(k, self.budget()),
        }
    }

    /// The source an error comparing the members two sets list leaves the left one's through, none
    /// where listing them is what fails
    fn listed_source(
        &self,
        (x, built): (&Value, &Provenance),
        (y, of_y): (&Value, &Provenance),
    ) -> Option<ValueSource> {
        /// The most members of a set listed to find the two TLC could not compare
        const LIMIT: u64 = 1 << 12;
        let budget = self.budget();
        let unsure = (!built.parts.sourceless()).then_some(ValueSource::Unknown);
        let small = |v: &Value| value::tlc_size(v, budget).is_ok_and(|n| n <= LIMIT);
        if !small(x) || !small(y) {
            return unsure;
        }
        let (Ok(xs), Ok(ys)) = (x.members(budget), y.members(budget)) else {
            return unsure;
        };
        let refused = (xs.iter().zip(ys.iter())).find(|(a, b)| value::eq(a, b, budget).is_err());
        match refused {
            Some((a, b)) => {
                let (of_a, of_b) = (built.member(a, budget), of_y.member(b, budget));
                Some(self.equality_source((a, &of_a), (b, &of_b)))
            }
            None => unsure,
        }
    }

    /// What the first `done` updates of `f` give, unknown where [`Self::after_updates`] is
    fn updated(
        &self,
        f: &'p Expr,
        done: &'p [(Vec<PathEl>, Expr)],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Provenance {
        self.unobserved(|| self.after_updates(f, done, env, cx))
            .unwrap_or(Provenance::UNKNOWN)
    }

    /// How TLC prints `shown` in an error message
    pub(crate) fn printing(&self, shown: &Shown<'_>) -> Printing {
        self.unobserved(|| self.part_printing(shown.value, &shown.from))
    }

    fn part_printing(&self, v: &Value, from: &Provenance) -> Printing {
        let budget = self.budget();
        if value::tlc_prints(v, budget) {
            return Printing::Prints;
        }
        match from.source {
            ValueSource::Built(site) => return Printing::Raises(Some(site)),
            ValueSource::Unknown | ValueSource::Undecided => return Printing::Unknown,
            ValueSource::Viewed(_)
            | ValueSource::Unsourced
            | ValueSource::Decoded
            | ValueSource::Closure(_) => {}
        }
        match self.sort_source(v, from) {
            Some(ValueSource::Built(site)) => return Printing::Raises(Some(site)),
            Some(ValueSource::Unsourced | ValueSource::Decoded) => return Printing::Raises(None),
            Some(
                ValueSource::Viewed(_)
                | ValueSource::Closure(_)
                | ValueSource::Unknown
                | ValueSource::Undecided,
            )
            | None => {}
        }
        match v {
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => {
                for (k, x) in entries(v).unwrap_or_default() {
                    for (from, part) in [(from.key(&k, budget), &k), (from.part(&k, budget), &x)] {
                        let printing = self.part_printing(part, &from);
                        if printing != Printing::Prints {
                            return printing;
                        }
                    }
                }
                Printing::Unknown
            }
            // sorting it compares the members, or printing one fails
            _ if from.members_hold_none() => Printing::Raises(None),
            _ => Printing::Unknown,
        }
    }

    /// Notes that `fault` left TLC's fingerprint of `v`, which came from `from`, through the
    /// values around the part that raised it, as [`Sorted`](Settling::Sorted) and
    /// [`Permuted`](Settling::Permuted) raise one too. Returns the error as it left them
    pub(crate) fn unfingerprinted(
        &self,
        v: &Value,
        from: &Provenance,
        by: Settling,
        fault: Fault,
    ) -> Fault {
        if !self.in_diagnostic() {
            return fault;
        }
        let refused = self.unobserved(|| self.refusing_part(v, from, by));
        let Some(Refused { source, .. }) = refused else {
            return fault;
        };
        // the set that failed to sort cannot tell that the first pass built it
        let fault = match (source, fault) {
            (ValueSource::Unsourced | ValueSource::Decoded, Fault::Sourced(why)) => {
                Fault::Eval(why)
            }
            (_, fault) => fault,
        };
        self.raised_on(source, &[], &fault);
        fault
    }

    /// Notes that `fault` left TLC's settling `by` variable `var` of the state the pass built,
    /// where the variable holds `v`
    pub(crate) fn variable_refused(
        &self,
        var: usize,
        v: &Value,
        by: Settling,
        fault: Fault,
    ) -> Fault {
        if !self.in_diagnostic() {
            return fault;
        }
        let from = self.var_provenance(var, true, &Ctx::CONSTANT);
        self.unfingerprinted(v, &from, by, fault)
    }

    /// The sources an error comparing two images of state `built` under `perms` may leave through,
    /// each once. TLC raises it through each receiver around the parts that do not compare
    pub(crate) fn images_refused(&self, built: &[Value], perms: &Permutations) -> Vec<ValueSource> {
        self.unobserved(|| {
            let mut sources = Vec::new();
            let listed = failing_images(built, perms, self.budget(), |var, image, least| {
                let from = self.var_provenance(var, true, &Ctx::CONSTANT);
                let source = self.image_refused((image, least), (&built[var], &from));
                if !sources.contains(&source) {
                    sources.push(source);
                }
            });
            match listed {
                true => sources,
                false => vec![ValueSource::Unknown],
            }
        })
    }

    /// The source the error `x.compareTo(y)` raises leaves through, where `x` is a part of an
    /// image of the value `whole`, or the image itself
    fn image_refused(&self, (x, y): (&Value, &Value), whole: (&Value, &Provenance)) -> ValueSource {
        if is_scalar(x) {
            return ValueSource::Unsourced;
        }
        let from = self.image_provenance(x, whole);
        if matches!(from.source, ValueSource::Built(_)) || from.holds_none() {
            return from.source;
        }
        let pairs: Vec<(&Value, &Value)> = match (x, y) {
            (Value::Fun(xs, _), Value::Fun(ys, _)) if xs.len() == ys.len() => {
                let pairs = || xs.iter().zip(ys.iter());
                let keys = pairs().map(|(a, b)| (&a.0, &b.0));
                keys.chain(pairs().map(|(a, b)| (&a.1, &b.1))).collect()
            }
            (Value::Seq(xs, _), Value::Seq(ys, _)) if xs.len() == ys.len() => {
                xs.iter().zip(ys.iter()).collect()
            }
            (Value::Rec(xs, _), Value::Rec(ys, _))
                if xs.iter().map(|a| &a.0).eq(ys.iter().map(|b| &b.0)) =>
            {
                (xs.iter().zip(ys.iter()))
                    .map(|(a, b)| (&a.1, &b.1))
                    .collect()
            }
            _ => return ValueSource::Unknown,
        };
        // the first two that differ decide the order, or fail
        let refused = pairs
            .into_iter()
            .find_map(|(a, b)| match value::cmp(a, b, self.budget()) {
                Ok(Ordering::Equal) => None,
                Ok(Ordering::Less | Ordering::Greater) => Some(ValueSource::Unknown),
                Err(_) => Some(self.image_refused((a, b), whole)),
            });
        leaves_part(Some(refused.unwrap_or(ValueSource::Unknown)), from.source)
    }

    /// Where `x`, a part of an image of the value `v`, came from. TLC's `permute` gives a part it
    /// does not change itself, and makes any other with no source
    fn image_provenance(&self, x: &Value, (v, from): (&Value, &Provenance)) -> Provenance {
        let mut found = Vec::new();
        self.shared_parts(x, (v, from), &mut found);
        match &found[..] {
            [] => Provenance::of(ValueSource::Unsourced),
            [one, rest @ ..] if rest.iter().all(|other| other == one) => one.clone(),
            [one, rest @ ..] if rest.iter().all(|other| other.source == one.source) => {
                Provenance::of(one.source)
            }
            _ => Provenance::UNKNOWN,
        }
    }

    /// Adds to `found` where each part of `v` that is the object `x` came from
    fn shared_parts(
        &self,
        x: &Value,
        (v, from): (&Value, &Provenance),
        found: &mut Vec<Provenance>,
    ) {
        if value::shares(x, v) {
            found.push(Provenance {
                source: self.settled_source(v, from),
                ..from.clone()
            });
            return;
        }
        let budget = self.budget();
        for member in warpspec_tlc_value::set_enum_items(v)
            .into_iter()
            .flat_map(|xs| xs.iter())
        {
            self.shared_parts(x, (member, &from.member(member, budget)), found);
        }
        for (k, entry) in entries(v).unwrap_or_default() {
            self.shared_parts(x, (&k, &from.key(&k, budget)), found);
            self.shared_parts(x, (&entry, &from.part(&k, budget)), found);
        }
    }

    /// The first part of `v` that TLC cannot build, list or sort, none where the interpreter
    /// finds no such part
    fn refusing_part(&self, v: &Value, from: &Provenance, by: Settling) -> Option<Refused> {
        let budget = self.budget();
        let in_members = |xs: &[Value]| {
            (xs.iter()).find_map(|x| self.refusing_part(x, &from.member(x, budget), by))
        };
        let own = self.settled_source(v, from);
        let of = |source| Refused {
            source,
            built: false,
        };
        let inner = match v {
            Value::LazyFun(id) => {
                let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
                if self.left_closure(Handle::Function(*id)) {
                    return Some(of(own));
                }
                let Some(graph) = pending.graph() else {
                    return (pending.entry().excepts.iter()).find_map(|ex| {
                        let updated = from.at_path(&ex.path, budget);
                        self.refusing_part(&ex.value, &updated, by)
                    });
                };
                let before = self.built_before_pass(*id);
                let inner = (entries(graph)?.iter()).find_map(|(k, x)| {
                    let of_entry = match before {
                        true => Provenance::UNSOURCED,
                        false => self.entry_provenance(pending.entry(), from, k),
                    };
                    self.refusing_part(x, &of_entry, by)
                });
                return inner.map(|part| Refused {
                    built: true,
                    ..part
                });
            }
            Value::Lazy(l) => match (&**l, own) {
                (Lazy::Unreduced(xs, _, value::Origin::Enum), _) => {
                    let sorting = || self.sort_source(v, from).map(of);
                    // `deepNormalize` sorts what the members hold first
                    match by {
                        Settling::Fingerprinted => sorting().or_else(|| in_members(xs)),
                        Settling::Sorted | Settling::Permuted => in_members(xs).or_else(sorting),
                    }
                }
                (_, ValueSource::Closure(id)) => return self.left_closure(id).then(|| of(own)),
                _ => {
                    fingerprint::settling_fault(v, budget)?;
                    let refused = operands(l).into_iter().find_map(|(at, operand)| {
                        self.refusing_part(operand, &from.operand_at(&at), by)
                    });
                    match refused {
                        Some(part) => Some(part),
                        None if unites_no_set(l) => return Some(of(own.own())),
                        None => return Some(of(own)),
                    }
                }
            },
            Value::Misread(m) => return self.refusing_part(m.look(), from, by),
            Value::Set(xs) => in_members(xs),
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => {
                (entries(v)?.iter()).find_map(|(k, x)| {
                    self.refusing_part(k, &from.key(k, budget), by)
                        .or_else(|| self.refusing_part(x, &from.part(k, budget), by))
                })
            }
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => return None,
        };
        match inner {
            // a permuted copy of the value holds the graph in place of the function, and no source
            Some(part) if part.built && by == Settling::Permuted => Some(part),
            Some(part) => Some(Refused {
                source: leaves_part(Some(part.source), own),
                ..part
            }),
            None => value::unsorted_error(v, budget).map(|_| of(own)),
        }
    }

    /// What the function `entry`, which came from `from`, gives at `k`
    fn entry_provenance(
        &self,
        entry: &LazyFunEntry<'p>,
        from: &Provenance,
        k: &Value,
    ) -> Provenance {
        let updates = |ex: &&LazyExcept| ex.path.first() == Some(k);
        match entry.excepts.iter().rfind(updates) {
            Some(ex) if ex.path.len() == 1 => return from.at_path(&ex.path, self.budget()),
            Some(_) => return Provenance::UNKNOWN,
            None => {}
        }
        let key = Key {
            value: k.clone(),
            built: None,
        };
        let refused = || Err(Fault::Internal("a key a function refused before".into()));
        let bound = self.off_stack(|| {
            let (key, inner) = self.bind_lambda_key(
                entry.constructor(),
                &key,
                Applying::Value,
                &|_| Provenance::UNKNOWN,
                refused,
            )?;
            self.bound_entry(entry.body, &inner, &key, &entry.sets)
        });
        let Ok((body, inner)) = bound else {
            return Provenance::UNKNOWN;
        };
        self.as_made(entry.maker, || {
            self.provenance(body, &inner, &entry.ctx.as_ctx())
        })
    }

    /// What the part at the path `keys` gives of the value the first `done` updates made of `f`,
    /// for the name `@` binds. None outside a diagnostic pass, where nothing asks
    pub(super) fn replaced(
        &self,
        (f, done): (&'p Expr, &'p [(Vec<PathEl>, Expr)]),
        keys: &[Value],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> Option<Rc<Provenance>> {
        self.unobserved(|| {
            (self.in_diagnostic())
                .then(|| Rc::new((self.updated(f, done, env, cx)).at_path(keys, self.budget())))
        })
    }

    /// Notes that `fault` is an `EXCEPT`'s, updating at the path `keys` the value the first `done`
    /// of `ups` made of `f`. TLC walks the whole path through the value it updates
    /// (`Value.select`), so an error leaves the part that refused its key, then that value
    pub(super) fn update_refused(
        &self,
        (f, done): (&'p Expr, &'p [(Vec<PathEl>, Expr)]),
        keys: &[Value],
        refusal: Refusal<'_>,
        (env, cx): (&Env<'p>, &Ctx),
        fault: &Fault,
    ) {
        if !self.in_diagnostic() {
            return;
        }
        let Refusal { whole, depth, held } = refusal;
        let built = self.updated(f, done, env, cx);
        let k = &keys[depth];
        if held.is_fcn() {
            let part = self.unobserved(|| built.at_path(&keys[..depth], self.budget()));
            let source = self.lookup_source(&part, held, k);
            self.raised_on(source, &[Shown::unplaced(k)], fault);
        }
        if depth > 0 || !held.is_fcn() {
            let formatted: &[Shown<'_>] = match held.is_fcn() {
                true => &[],
                false => &[Shown::new(
                    held,
                    built.at_path(&keys[..depth], self.budget()),
                )],
            };
            let source = self.settled_source(whole, &built);
            let source = match held.is_fcn() {
                true => source,
                false => source.own(),
            };
            self.raised_on(source, formatted, fault);
        }
    }
}

/// What the domain of a function bound by `binds` gives, `item` telling of their sets
fn one_domain<'p>(binds: &'p [Bind], item: &dyn Fn(&'p Expr) -> Provenance) -> Provenance {
    match binds {
        [b] => item(&b.set),
        binds => {
            let positions = (1..).map(Value::Int);
            Provenance::unsourced(Parts::Products(
                positions.zip(binds.iter().map(|b| item(&b.set))).collect(),
            ))
        }
    }
}

/// The operands TLC makes the set `set` of without listing it, none for any other set
fn operands(set: &Lazy) -> Vec<(Operand, &Value)> {
    match set {
        Lazy::FunSet(domain, range) => vec![(Operand::Domain, domain), (Operand::Range, range)],
        Lazy::Product(sets) => {
            let positions = (1..).map(|at| Operand::Part(Value::Int(at)));
            positions.zip(sets).collect()
        }
        Lazy::RecSet(fields) => (fields.iter())
            .map(|(name, set)| (Operand::Part(Value::Str(name.clone())), set))
            .collect(),
        Lazy::Subset(base) => vec![(Operand::Base, base)],
        Lazy::Any
        | Lazy::Perms(_)
        | Lazy::Interval(..)
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Cup(..)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Union(_)
        | Lazy::Filter(_)
        | Lazy::Unreduced(..)
        | Lazy::Held(..)
        | Lazy::FailedFilter(..) => Vec::new(),
    }
}

/// Whether `set` is the union TLC makes without listing its operands, one of which it cannot
/// list. Listing the union then fails in the union itself
fn unites_no_set(set: &Lazy) -> bool {
    match set {
        Lazy::Cup(a, b, _) => !tlc_enumerable(a) || !tlc_enumerable(b),
        Lazy::Union(sets) => !tlc_enumerable(sets),
        _ => false,
    }
}

/// A set two others were built alike from, and the parts each was built from in its place
type MadeAlike<'a> = (&'a Lazy, Vec<(Operand, &'a Value, &'a Value)>);

/// The operands of `x` and `y`, each with its like, where TLC compares those in place of what
/// the two sets list
pub(super) fn made_alike<'a>(x: &'a Value, y: &'a Value) -> Option<MadeAlike<'a>> {
    let (Value::Lazy(a), Value::Lazy(b)) = (x, y) else {
        return None;
    };
    let alike = match (&**a, &**b) {
        (Lazy::FunSet(..), Lazy::FunSet(..)) => true,
        (Lazy::Product(xs), Lazy::Product(ys)) => xs.len() == ys.len(),
        (Lazy::RecSet(xs), Lazy::RecSet(ys)) => xs
            .iter()
            .map(|(name, _)| name)
            .eq(ys.iter().map(|(name, _)| name)),
        _ => false,
    };
    alike.then(|| {
        let pairs = operands(a).into_iter().zip(operands(b));
        (&**a, pairs.map(|((at, x), (_, y))| (at, x, y)).collect())
    })
}

/// The source of the first error among `refused`, one for each operand of `set` that raises one.
/// TLC takes the fields of a set of records in the order of its string table
fn first_refused(set: &Lazy, refused: &[ValueSource]) -> Option<ValueSource> {
    let (first, rest) = refused.split_first()?;
    match set {
        Lazy::RecSet(_) if rest.iter().any(|source| source != first) => {
            Some(ValueSource::Undecided)
        }
        _ => Some(*first),
    }
}

/// Whether `v` is a function TLC holds by its keys and values (`FcnRcdValue`), or may
pub(super) fn holds_graph(v: &Value) -> bool {
    matches!(
        v,
        Value::Fun(..)
            | Value::Seq(_, Dom::Interval | Dom::Listed | Dom::Unbuilt)
            | Value::Rec(_, RecordForm::Function)
    )
}

/// Whether TLC holds the domain of the function `v` as an interval
fn on_interval(v: &Value) -> bool {
    matches!(
        v,
        Value::Seq(_, Dom::Tuple | Dom::Interval) | Value::Fun(_, Dom::Interval)
    )
}

/// Whether the path `keys` leads to a part of `v`, as `Value.select` finds one, none where TLC
/// holds a function on it unbuilt or the lookup fails
fn holds_path(v: &Value, keys: &[Value], budget: value::Budget<'_>) -> Option<bool> {
    let mut at = v.clone();
    for k in keys {
        if matches!(at, Value::LazyFun(_)) {
            return None;
        }
        match at.apply(k, budget).ok()? {
            Some(next) => at = next,
            None => return Some(false),
        }
    }
    Some(true)
}

/// The entries of the concrete function `v`, none for any other value
fn entries(v: &Value) -> Option<Vec<(Value, Value)>> {
    Some(match v {
        Value::Seq(xs, _) => (1..).map(Value::Int).zip(xs.iter().cloned()).collect(),
        Value::Rec(fields, _) => (fields.iter())
            .map(|(name, x)| (Value::Str(name.clone()), x.clone()))
            .collect(),
        Value::Fun(kv, _) => kv.iter().cloned().collect(),
        _ => return None,
    })
}

/// The members of the enumeration `v` where they are sorted, as TLC compares them
pub(super) fn sorted_members(v: &Value) -> Option<&[Value]> {
    warpspec_tlc_value::set_enum_items(v)
        .map(|xs| &xs[..])
        .filter(|xs| xs.len() <= 1 || value::unsorted_enum(v).is_none())
}

/// The source an error leaves through that left a part through `inner`, where one did, then the
/// value holding it, built at `own`
fn leaves_part(inner: Option<ValueSource>, own: ValueSource) -> ValueSource {
    match (inner, own) {
        // what a VIEW built raises only what it or a part of it does
        (Some(inner), ValueSource::Viewed(_)) => inner,
        (None, ValueSource::Viewed(_)) => ValueSource::Unsourced,
        (Some(ValueSource::Built(at)), _) | (_, ValueSource::Built(at)) => ValueSource::Built(at),
        (Some(ValueSource::Undecided), _) | (_, ValueSource::Undecided) => ValueSource::Undecided,
        (Some(inner), own) if inner == own => own,
        (Some(ValueSource::Unsourced | ValueSource::Decoded) | None, own) => own,
        (Some(inner), ValueSource::Unsourced | ValueSource::Decoded) => inner,
        (Some(_), _) => ValueSource::Unknown,
    }
}
