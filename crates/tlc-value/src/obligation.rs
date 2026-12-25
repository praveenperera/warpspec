//! Deferred obligations a value carries until its consumer forces it.
//!
//! A lazy value can postpone listing work or a TLC error until it is forced. [`Carried`]
//! keeps those obligations with the value as an [`ObligationSet`], and every combinator that
//! rebinds, projects or composes a carried value keeps them too. The only ways to shed an
//! obligation are explicit:
//!
//! - [`ObligationSet::force`], which raises the error a forced lazy value held or sheds its
//!   [`Obligation::Forced`] obligation;
//! - [`Carried::finish`], which gives the value back only when nothing is owed, and otherwise
//!   the [`Unmet`] obligations, which turn into a refusal rather than an answer.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use warpspec_value::error::{Fault, R, TlcError};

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

/// Deferred work or a held error a value's consumer must force before using the value as TLC
/// would.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Obligation {
    /// The lazy value at the site must be listed before it is read as a listed value.
    Forced(Site),
    /// The lazy set at the site holds a TLC error, which forcing the set must raise.
    Deferred {
        /// Where the lazy set is.
        site: Site,
        /// The error forcing it raises.
        fault: TlcError,
    },
}

impl Obligation {
    /// The site the obligation is about.
    pub fn site(&self) -> &Site {
        match self {
            Obligation::Forced(s) | Obligation::Deferred { site: s, .. } => s,
        }
    }
}

impl fmt::Display for Obligation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Obligation::Forced(s) => write!(f, "{s} must be listed"),
            Obligation::Deferred { site, fault } => {
                write!(
                    f,
                    "{site} holds an error forcing it raises: {}",
                    fault.message()
                )
            }
        }
    }
}

/// The obligations a value carries, in the order they were first incurred and each once: an
/// immutable set whose operations return a new set.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
#[must_use = "an obligation set must be carried with its value or forced"]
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
/// them; only [`Carried::force`] sheds one, and only [`Carried::finish`] (nothing owed) or
/// [`Carried::into_parts`] (both kept) give the value up.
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
