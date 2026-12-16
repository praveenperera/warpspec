//! Proof obligations a value carries until its consumer discharges them.
//!
//! An engine that stages or lowers a value often knows only part of what TLC would do with it:
//! that a domain it will materialize is finite, that a set it picks from is nonempty, that
//! two values it compares are of kinds TLC compares without an error, or that a lazy set holds
//! an error TLC raises only when it forces the set. [`Carried`] keeps those facts with the
//! value as an [`ObligationSet`], and every combinator that rebinds, projects or composes a
//! carried value keeps them too. The only ways to shed an obligation are explicit:
//!
//! - [`ObligationSet::discharge`] with [`Evidence`], which only the checks in this module
//!   build, by checking a value;
//! - [`ObligationSet::force`], which raises the error a forced lazy set held;
//! - [`Carried::finish`], which gives the value back only when nothing is owed, and otherwise
//!   the [`Unmet`] obligations, which turn into a refusal rather than an answer.
//!
//! An engine that cannot prove a fact records [`Obligation::Unproven`], which no evidence
//! discharges, so forgetting a proof is a refusal and never a silent pass.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::val::{Budget, Value, finite_val, model_type, tlc_enumerable, tlc_is_empty};
use warpspec_value::error::{Fault, R, TlcError};
use warpspec_value::kind::{Clash, Top, clash};

/// The next [`Site`] identity.
static NEXT_SITE: AtomicU64 = AtomicU64::new(0);

/// What an obligation is about: one subject, such as the domain of one function value, with a
/// short description (`DOMAIN f`) for messages. Each [`Site::new`] is a distinct subject and
/// its clones are the same one, so two values whose subjects read alike, such as `DOMAIN f`
/// under two bindings of `f`, never share or discharge each other's obligations.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Site {
    /// Unique to the subject; the description never decides identity
    id: u64,
    what: Arc<str>,
}

impl Site {
    /// A new subject described by `what`, distinct from every other site.
    pub fn new(what: impl Into<Arc<str>>) -> Self {
        let id = NEXT_SITE.fetch_add(1, Ordering::Relaxed);
        // a wrapped counter would hand out an identity already in use
        assert!(id < u64::MAX, "site identities exhausted");
        Site {
            id,
            what: what.into(),
        }
    }

    /// The site's description.
    pub fn as_str(&self) -> &str {
        &self.what
    }
}

impl fmt::Display for Site {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.what)
    }
}

/// A fact a value's consumer must establish, or an error it must raise, before it uses the
/// value the way TLC would.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Obligation {
    /// The set at the site must be finite before anything materializes it.
    Finite(Site),
    /// The set at the site must be one TLC enumerates (`Enumerable`): no `Nat`, `Int`,
    /// `STRING` or `Seq(S)`, which TLC holds as `UserValue`s and refuses to list.
    Enumerable(Site),
    /// The set at the site must be nonempty, as TLC's `isEmpty()` tells it.
    NonEmpty(Site),
    /// The values compared at the site must be of kinds TLC compares without an error.
    Comparable(Site),
    /// The lazy set at the site must be listed before it is read as a listed set.
    Forced(Site),
    /// The lazy set at the site holds a TLC error, which forcing the set must raise.
    Deferred {
        /// Where the lazy set is.
        site: Site,
        /// The error forcing it raises.
        fault: TlcError,
    },
    /// A fact the producer could not prove, which no evidence discharges: a consumer that
    /// meets it refuses rather than answers.
    Unproven {
        /// What the missing proof is about.
        site: Site,
        /// Why it could not be proven.
        reason: Arc<str>,
    },
}

impl Obligation {
    /// A fact about `site` that could not be proven, for `reason`.
    pub fn unproven(site: Site, reason: impl Into<Arc<str>>) -> Self {
        Obligation::Unproven {
            site,
            reason: reason.into(),
        }
    }

    /// The site the obligation is about.
    pub fn site(&self) -> &Site {
        match self {
            Obligation::Finite(s)
            | Obligation::Enumerable(s)
            | Obligation::NonEmpty(s)
            | Obligation::Comparable(s)
            | Obligation::Forced(s)
            | Obligation::Deferred { site: s, .. }
            | Obligation::Unproven { site: s, .. } => s,
        }
    }
}

impl fmt::Display for Obligation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Obligation::Finite(s) => write!(f, "{s} must be finite"),
            Obligation::Enumerable(s) => write!(f, "{s} must be enumerable"),
            Obligation::NonEmpty(s) => write!(f, "{s} must be nonempty"),
            Obligation::Comparable(s) => write!(f, "{s} must compare without an error"),
            Obligation::Forced(s) => write!(f, "{s} must be listed"),
            Obligation::Deferred { site, fault } => {
                write!(
                    f,
                    "{site} holds an error forcing it raises: {}",
                    fault.message()
                )
            }
            Obligation::Unproven { site, reason } => write!(f, "{site} is unproven: {reason}"),
        }
    }
}

/// The facts about a value that [`Evidence`] is drawn from, each as TLC tells it. Only an
/// engine's canonical value representation implements it, answering as TLC does: an
/// implementation that answers otherwise discharges obligations it does not prove.
/// [`Value`]'s implementation is the reference one.
pub trait Facts {
    /// Whether the value is a finite set, raising TLC's error where it is not a set.
    fn tlc_finite(&self, budget: Budget<'_>) -> R<bool>;

    /// Whether TLC's class for the value implements `Enumerable`.
    fn tlc_enumerable(&self) -> bool;

    /// Whether the value is an empty set, raising TLC's error where it is not a set.
    fn tlc_is_empty(&self, budget: Budget<'_>) -> R<bool>;

    /// The value's kind when it is a scalar (an integer, Boolean, string or model value),
    /// whose comparison with another scalar raises an error only by kind; `None` for a
    /// function or set, whose comparison may raise an error between members.
    fn scalar_top(&self) -> Option<Top>;

    /// Whether the value is held listed rather than lazily.
    fn is_listed(&self) -> bool;
}

impl Facts for Value {
    fn tlc_finite(&self, budget: Budget<'_>) -> R<bool> {
        finite_val(self, budget)
    }

    fn tlc_enumerable(&self) -> bool {
        tlc_enumerable(self)
    }

    fn tlc_is_empty(&self, budget: Budget<'_>) -> R<bool> {
        tlc_is_empty(self, budget)
    }

    fn scalar_top(&self) -> Option<Top> {
        match self {
            Value::Bool(_) => Some(Top::Bool),
            Value::Int(_) => Some(Top::Int),
            Value::Str(_) => Some(Top::Str),
            Value::Model(m) => Some(Top::Model(model_type(m))),
            Value::Set(_)
            | Value::Seq(..)
            | Value::Rec(..)
            | Value::Fun(..)
            | Value::LazyFun(_)
            | Value::Lazy(_) => None,
        }
    }

    fn is_listed(&self) -> bool {
        // an interval is held lazily here, so it is never evidence of a listed set
        !matches!(self, Value::Lazy(_) | Value::LazyFun(_))
    }
}

/// Which obligation a piece of evidence proves.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Proof {
    Finite(Site),
    Enumerable(Site),
    NonEmpty(Site),
    Comparable(Site),
    Forced(Site),
}

/// Proof that one obligation holds, built only by running its check on a value, never from a
/// bare claim. The caller passes the value its [`Site`] names: evidence checked on another
/// value proves nothing about the site's subject.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[must_use = "evidence discharges nothing until it is passed to `discharge`"]
pub struct Evidence(Proof);

impl Evidence {
    /// Proof of [`Obligation::Finite`] at `site` when `v` is a finite set, raising TLC's
    /// error where `v` is not a set.
    pub fn finite<V: Facts + ?Sized>(site: Site, v: &V, budget: Budget<'_>) -> R<Option<Self>> {
        Ok(v.tlc_finite(budget)?
            .then_some(Evidence(Proof::Finite(site))))
    }

    /// Proof of [`Obligation::Enumerable`] at `site` when TLC enumerates `v`.
    pub fn enumerable<V: Facts + ?Sized>(site: Site, v: &V) -> Option<Self> {
        v.tlc_enumerable()
            .then_some(Evidence(Proof::Enumerable(site)))
    }

    /// Proof of [`Obligation::NonEmpty`] at `site` when `v` is a nonempty set, raising TLC's
    /// error where `v` is not a set.
    pub fn non_empty<V: Facts + ?Sized>(site: Site, v: &V, budget: Budget<'_>) -> R<Option<Self>> {
        Ok((!v.tlc_is_empty(budget)?).then_some(Evidence(Proof::NonEmpty(site))))
    }

    /// Proof of [`Obligation::Comparable`] at `site` when `a` and `b` are scalars TLC compares
    /// without an error. No proof for a function or set, whose members may clash.
    pub fn comparable<V: Facts + ?Sized>(site: Site, a: &V, b: &V) -> Option<Self> {
        let (a, b) = (a.scalar_top()?, b.scalar_top()?);
        (clash(a, b) != Some(Clash::Error)).then_some(Evidence(Proof::Comparable(site)))
    }

    /// Proof of [`Obligation::Forced`] at `site` when `v` is held listed.
    pub fn forced<V: Facts + ?Sized>(site: Site, v: &V) -> Option<Self> {
        v.is_listed().then_some(Evidence(Proof::Forced(site)))
    }

    /// Whether this evidence proves `o`.
    fn proves(&self, o: &Obligation) -> bool {
        match (&self.0, o) {
            (Proof::Finite(a), Obligation::Finite(b))
            | (Proof::Enumerable(a), Obligation::Enumerable(b))
            | (Proof::NonEmpty(a), Obligation::NonEmpty(b))
            | (Proof::Comparable(a), Obligation::Comparable(b))
            | (Proof::Forced(a), Obligation::Forced(b)) => a == b,
            _ => false,
        }
    }
}

/// The obligations a value carries, in the order they were first incurred and each once: an
/// immutable set whose operations return a new set.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
#[must_use = "an obligation set must be carried with its value or discharged"]
pub struct ObligationSet(Vec<Obligation>);

impl ObligationSet {
    /// No obligations.
    pub fn new() -> Self {
        ObligationSet(Vec::new())
    }

    /// The set holding `o` alone.
    pub fn one(o: Obligation) -> Self {
        ObligationSet(vec![o])
    }

    /// Whether nothing is owed.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// How many obligations are owed.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether `o` is owed.
    pub fn contains(&self, o: &Obligation) -> bool {
        self.0.contains(o)
    }

    /// The obligations owed, in the order they were first incurred.
    pub fn iter(&self) -> std::slice::Iter<'_, Obligation> {
        self.0.iter()
    }

    /// The set with `o` added, unless it is already owed.
    pub fn with(mut self, o: Obligation) -> Self {
        if !self.0.contains(&o) {
            self.0.push(o);
        }
        self
    }

    /// Every obligation of `self` and of `other`, `self`'s first, so an error a lazy set on
    /// the left holds stays ahead of one on the right as TLC evaluates left to right.
    pub fn union(self, other: ObligationSet) -> Self {
        other.0.into_iter().fold(self, ObligationSet::with)
    }

    /// The set without the obligation `evidence` proves; every other obligation stays,
    /// including every [`Obligation::Deferred`] and [`Obligation::Unproven`].
    pub fn discharge(mut self, evidence: &Evidence) -> Self {
        self.0.retain(|o| !evidence.proves(o));
        self
    }

    /// Forces the lazy set at `site`: raises the first error it holds, or gives the set
    /// without its [`Obligation::Forced`] obligation when it holds none. Obligations about
    /// other sites stay.
    pub fn force(mut self, site: &Site) -> R<Self> {
        let held = self.0.iter().find_map(|o| match o {
            Obligation::Deferred { site: s, fault } if s == site => Some(fault),
            _ => None,
        });
        if let Some(fault) = held {
            return Err(fault.to_fault());
        }
        self.0
            .retain(|o| !matches!(o, Obligation::Forced(s) if s == site));
        Ok(self)
    }
}

impl<'a> IntoIterator for &'a ObligationSet {
    type Item = &'a Obligation;
    type IntoIter = std::slice::Iter<'a, Obligation>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl FromIterator<Obligation> for ObligationSet {
    fn from_iter<I: IntoIterator<Item = Obligation>>(iter: I) -> Self {
        iter.into_iter()
            .fold(ObligationSet::new(), ObligationSet::with)
    }
}

/// Obligations still owed when a carried value was finished, so the value gives no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unmet(ObligationSet);

impl Unmet {
    /// The obligations still owed, never empty.
    pub fn obligations(&self) -> &ObligationSet {
        &self.0
    }

    /// The refusal the engine reports instead of an answer: [`Fault::MaybeEval`] when a
    /// lazy set holds an error TLC might raise, since TLC may force it where the engine did
    /// not, and [`Fault::Unsupported`] otherwise. Never a TLC error, since nothing raised it.
    pub fn into_fault(self) -> Fault {
        let held = self.0.iter().find_map(|o| match o {
            Obligation::Deferred { fault, .. } => Some(fault),
            _ => None,
        });
        match held {
            Some(fault) => Fault::maybe_eval(format!(
                "a lazy set held an error that was never forced: {}",
                fault.message()
            )),
            None => Fault::unsupported(self.to_string()),
        }
    }
}

impl fmt::Display for Unmet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("unmet obligations: ")?;
        for (i, o) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{o}")?;
        }
        Ok(())
    }
}

/// A value with the obligations owed on it. Every way to rebind, project or combine it keeps
/// them; only [`Carried::discharge`] with evidence and [`Carried::force`] shed one, and only
/// [`Carried::finish`] (nothing owed) or [`Carried::into_parts`] (both kept) give the value
/// up.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[must_use = "a carried value's obligations are lost if it is dropped unfinished"]
pub struct Carried<T> {
    value: T,
    obligations: ObligationSet,
}

impl<T> Carried<T> {
    /// `value`, owing nothing.
    pub fn pure(value: T) -> Self {
        Carried {
            value,
            obligations: ObligationSet::new(),
        }
    }

    /// `value`, owing `obligations`.
    pub fn new(value: T, obligations: ObligationSet) -> Self {
        Carried { value, obligations }
    }

    /// The same value, also owing `o`.
    pub fn with_obligation(self, o: Obligation) -> Self {
        Carried {
            value: self.value,
            obligations: self.obligations.with(o),
        }
    }

    /// The same value, also owing every obligation of `more`.
    pub fn with_obligations(self, more: ObligationSet) -> Self {
        Carried {
            value: self.value,
            obligations: self.obligations.union(more),
        }
    }

    /// The value, to read without giving it up.
    pub fn value(&self) -> &T {
        &self.value
    }

    /// The obligations owed.
    pub fn obligations(&self) -> &ObligationSet {
        &self.obligations
    }

    /// A view of the value, owing what this one owes.
    pub fn as_ref(&self) -> Carried<&T> {
        Carried {
            value: &self.value,
            obligations: self.obligations.clone(),
        }
    }

    /// `f` of the value, owing what this one owes.
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Carried<U> {
        Carried {
            value: f(self.value),
            obligations: self.obligations,
        }
    }

    /// `f` of this value and `other`'s, owing what both owe, this one's first.
    pub fn zip_with<U, V>(self, other: Carried<U>, f: impl FnOnce(T, U) -> V) -> Carried<V> {
        Carried {
            value: f(self.value, other.value),
            obligations: self.obligations.union(other.obligations),
        }
    }

    /// The carried value `f` builds from this value, owing what this one owes and then what
    /// `f`'s result owes.
    pub fn bind<U>(self, f: impl FnOnce(T) -> Carried<U>) -> Carried<U> {
        let next = f(self.value);
        Carried {
            value: next.value,
            obligations: self.obligations.union(next.obligations),
        }
    }

    /// The same value without the obligation `evidence` proves.
    pub fn discharge(self, evidence: &Evidence) -> Self {
        Carried {
            value: self.value,
            obligations: self.obligations.discharge(evidence),
        }
    }

    /// Forces the lazy set at `site`, raising the first error it holds (see
    /// [`ObligationSet::force`]).
    pub fn force(self, site: &Site) -> R<Self> {
        Ok(Carried {
            value: self.value,
            obligations: self.obligations.force(site)?,
        })
    }

    /// The value, when nothing is owed on it; the obligations still owed otherwise.
    pub fn finish(self) -> Result<T, Unmet> {
        if self.obligations.is_empty() {
            Ok(self.value)
        } else {
            Err(Unmet(self.obligations))
        }
    }

    /// The value and its obligations, for a caller that carries them on in another form.
    pub fn into_parts(self) -> (T, ObligationSet) {
        (self.value, self.obligations)
    }
}

impl<T> FromIterator<Carried<T>> for Carried<Vec<T>> {
    /// Every value, in order, owing what each owes, earlier ones' first.
    fn from_iter<I: IntoIterator<Item = Carried<T>>>(iter: I) -> Self {
        let mut values = Vec::new();
        let mut obligations = ObligationSet::new();
        for c in iter {
            values.push(c.value);
            obligations = obligations.union(c.obligations);
        }
        Carried {
            value: values,
            obligations,
        }
    }
}
