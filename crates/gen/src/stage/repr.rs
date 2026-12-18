//! The forms of one TLC value that only its empty case tells apart, and what the state
//! encoding keeps of them.
//!
//! TLC holds the empty function as a `TupleValue` (`<<>>`), as a `FcnRcdValue` over a listed
//! domain (`[x \in {} |-> e]`) or as one over an `IntervalValue` (`[x \in 2..1 |-> e]`), and the
//! empty set as a listed set or an `IntervalValue`. Each is one value with one fingerprint, but
//! `toRcd()` is null for the interval-domain function, `DOMAIN` of the listed one is no
//! `IntervalValue`, and a function built over an empty `IntervalValue` has an interval domain.
//! The state encoding and the constant universes keep only the value, so a value read back from
//! them takes its form from what was stored ([`Seen`]), and never from a guess

use std::collections::BTreeMap;
use std::rc::Rc;

use super::{R, V, Value};

/// Whether a value is held over an `IntervalValue`, or is the listed form: never, always,
/// where a Boolean code holds at run time, or for values the generator cannot tell apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Intv {
    No,
    Yes,
    Cond(super::Root),
    Unknown,
}

impl Intv {
    pub fn from_v(v: V) -> R<Self> {
        match v {
            V::C(Value::Bool(false)) => Ok(Self::No),
            V::C(Value::Bool(true)) => Ok(Self::Yes),
            V::B(c) => Ok(Self::Cond(c)),
            other => Err(format!("expected a boolean for interval flag, got {other:?}").into()),
        }
    }

    /// The Boolean the flag stands for, or None where the generator cannot tell
    pub fn known(&self) -> Option<V> {
        match self {
            Self::No => Some(V::C(Value::Bool(false))),
            Self::Yes => Some(V::C(Value::Bool(true))),
            Self::Cond(c) => Some(V::B(c.clone())),
            Self::Unknown => None,
        }
    }

    /// The Boolean code the flag reads at run time, if it is one
    pub fn cond(&self) -> Option<&str> {
        match self {
            Self::Cond(c) => Some(c),
            _ => None,
        }
    }

    /// Whether some value it describes may have the property
    fn may(&self) -> bool {
        !matches!(self, Self::No)
    }

    /// Of a flag tested on two values that need not agree, without a condition choosing one
    pub fn join(&self, o: &Intv) -> Intv {
        if self == o {
            self.clone()
        } else {
            Self::Unknown
        }
    }
}

/// How TLC holds a function, which matters only where it is empty (see the module docs)
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Repr {
    /// a `TupleValue`, which every sequence operator builds
    Tuple,
    /// a `FcnRcdValue` over a listed domain, such as `[x \in {} |-> e]`, `:>` or `@@`
    Listed,
    /// a `FcnRcdValue` over an `IntervalValue`, such as `[x \in 2..1 |-> e]`
    Interval,
    /// told apart per value: whether it is the interval form, and whether the listed one
    Mixed(Box<(Intv, Intv)>),
}

impl Repr {
    /// The empty function only when its receiver is fixed
    pub(crate) fn empty_value(&self) -> Option<warpspec_tlc_value::Value> {
        use warpspec_tlc_value::{Dom, Items, Value};
        let dom = match self {
            Self::Tuple => Dom::Tuple,
            Self::Listed => Dom::Listed,
            Self::Interval => Dom::Interval,
            Self::Mixed(_) => return None,
        };
        Some(Value::Seq(Items::small(vec![]), dom))
    }

    /// The form a constant member of a function set can keep
    pub(super) fn member_domain(&self) -> R<warpspec_tlc_value::Dom> {
        use warpspec_tlc_value::Dom;
        match self.interval() {
            Intv::No => Ok(Dom::Listed),
            Intv::Yes => Ok(Dom::Interval),
            Intv::Unknown | Intv::Cond(_) => Err(warpspec_value::Fault::unsupported(
                "enumerating a function set with a runtime domain form",
            )),
        }
    }

    /// A function whose form the generator cannot tell
    pub fn unknown() -> Repr {
        Repr::Mixed(Box::new((Intv::Unknown, Intv::Unknown)))
    }

    /// The form with these two flags; a value is never both the interval and the listed form
    pub fn of(interval: Intv, listed: Intv) -> Repr {
        match (interval, listed) {
            (Intv::No, Intv::No) => Repr::Tuple,
            (Intv::No, Intv::Yes) => Repr::Listed,
            (Intv::Yes, Intv::No) => Repr::Interval,
            (Intv::Yes, Intv::Yes) => Repr::unknown(),
            (i, l) => Repr::Mixed(Box::new((i, l))),
        }
    }

    /// Whether it is held over an `IntervalValue`, whose `toRcd()` is null
    pub fn interval(&self) -> Intv {
        match self {
            Repr::Tuple | Repr::Listed => Intv::No,
            Repr::Interval => Intv::Yes,
            Repr::Mixed(m) => m.0.clone(),
        }
    }

    /// Whether it is held over a listed domain, whose `DOMAIN` is no `IntervalValue`
    pub fn listed(&self) -> Intv {
        match self {
            Repr::Tuple | Repr::Interval => Intv::No,
            Repr::Listed => Intv::Yes,
            Repr::Mixed(m) => m.1.clone(),
        }
    }

    /// Of two values that need not agree, without a condition choosing one
    pub fn join(&self, o: &Repr) -> Repr {
        if self == o {
            return self.clone();
        }
        Forms::of(self).union(Forms::of(o)).repr()
    }

    /// The Boolean code its flags read at run time
    pub fn conds(&self) -> impl Iterator<Item = &str> {
        let flags = match self {
            Repr::Mixed(m) => [Some(&m.0), Some(&m.1)],
            _ => [None, None],
        };
        flags.into_iter().flatten().filter_map(Intv::cond)
    }
}

/// The forms of the empty function a value or place may have, as a set
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Forms(u8);

impl Forms {
    pub const TUPLE: Forms = Forms(1);
    pub const LISTED: Forms = Forms(2);
    pub const INTERVAL: Forms = Forms(4);

    pub fn union(self, o: Forms) -> Forms {
        Forms(self.0 | o.0)
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether every form in it is a tuple, which is what an untracked value is taken to be
    pub fn only_tuples(self) -> bool {
        self.0 & !Self::TUPLE.0 == 0
    }

    /// Every form a value of `r` may have
    pub fn of(r: &Repr) -> Forms {
        let (i, l) = (r.interval(), r.listed());
        let mut s = 0;
        if i.may() {
            s |= Self::INTERVAL.0;
        }
        if l.may() {
            s |= Self::LISTED.0;
        }
        if i != Intv::Yes && l != Intv::Yes {
            s |= Self::TUPLE.0;
        }
        Forms(s)
    }

    /// The form of a value known only to be one of these, with no condition telling which;
    /// the empty set of forms, which no value has, is the tuple's
    pub fn repr(self) -> Repr {
        let axis = |bit: Forms| {
            if self.0 & bit.0 == 0 {
                Intv::No
            } else if self.0 & !bit.0 == 0 {
                Intv::Yes
            } else {
                Intv::Unknown
            }
        };
        Repr::of(axis(Self::INTERVAL), axis(Self::LISTED))
    }
}

/// A place in a state variable's value: the variable, then record fields and members of
/// functions, tuples, sequences and sets, outermost first. A record is a function on strings,
/// stored as either, so a value under a string key is recorded both as the field and as a
/// member
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place {
    pub var: Rc<str>,
    pub steps: Vec<Step>,
}

/// One step into a value from its place
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Step {
    Field(Rc<str>),
    /// any member of a function, tuple, sequence or set
    Member,
}

impl Place {
    pub fn root(var: &str) -> Place {
        Place {
            var: var.into(),
            steps: vec![],
        }
    }

    pub fn field(&self, f: &str) -> Place {
        let mut p = self.clone();
        p.steps.push(Step::Field(f.into()));
        p
    }

    /// The place of the value at key `k` where the function is read as a record, a step
    /// only a string key has; any other key's value is read as a member
    pub fn key(&self, k: &Value) -> Place {
        match k {
            Value::Str(f) => self.field(f),
            _ => self.member(),
        }
    }

    pub fn member(&self) -> Place {
        let mut p = self.clone();
        p.steps.push(Step::Member);
        p
    }
}

/// The forms of the empty function the state encoding dropped: per place in a state variable,
/// the forms stored there, and the forms of every empty function packed into any other code or
/// constant universe (`lost`), which a value read back from one may have. Staging only adds
/// to it, so generating again until it stops changing reaches the forms every read can see
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seen {
    pub places: BTreeMap<Place, Forms>,
    pub lost: Forms,
}

impl Seen {
    pub fn record(&mut self, p: Place, f: Forms) {
        if f.is_empty() {
            return;
        }
        let e = self.places.entry(p).or_default();
        *e = e.union(f);
    }

    pub fn lose(&mut self, f: Forms) {
        self.lost = self.lost.union(f);
    }

    /// Adds `o`, returning whether that told staging anything it did not assume before
    pub fn merge(&mut self, o: &Seen) -> bool {
        let before = self.clone();
        for (p, f) in &o.places {
            self.record(p.clone(), *f);
        }
        self.lose(o.lost);
        *self != before && self.informative()
    }

    /// Whether it holds a form other than the tuple, which every place is taken to hold
    /// before staging records one
    pub fn informative(&self) -> bool {
        !self.lost.only_tuples() || self.places.values().any(|f| !f.only_tuples())
    }

    /// The forms a value that carries none may have, such as one read back from a code or a
    /// universe, or derived from a tagged read by an operation that drops the tag: a tuple
    /// (as a literal `<<>>` is), anything packed away, and anything stored at any place
    pub fn untracked(&self) -> Forms {
        self.places
            .values()
            .fold(Forms::TUPLE.union(self.lost), |acc, f| acc.union(*f))
    }
}

#[cfg(test)]
mod tests {
    use super::{Forms, Intv, Place, Repr, Seen};

    #[test]
    fn forms_round_trip_through_reprs() {
        for r in [Repr::Tuple, Repr::Listed, Repr::Interval] {
            assert_eq!(Forms::of(&r).repr(), r);
        }
        let mixed = Forms::TUPLE.union(Forms::INTERVAL).repr();
        assert_eq!(mixed.interval(), Intv::Unknown);
        assert!(matches!(
            mixed.member_domain(),
            Err(warpspec_value::Fault::Unsupported(_))
        ));
        assert_eq!(
            Repr::Interval.member_domain().unwrap(),
            warpspec_tlc_value::Dom::Interval
        );
        assert_eq!(
            Repr::Listed.member_domain().unwrap(),
            warpspec_tlc_value::Dom::Listed
        );
        assert_eq!(mixed.listed(), Intv::No);
        let cond = Repr::of(Intv::Cond(crate::stage::temp::Temp(7).into()), Intv::No);
        assert_eq!(Forms::of(&cond), Forms::TUPLE.union(Forms::INTERVAL));
        assert_eq!(Repr::Tuple.join(&Repr::Listed).listed(), Intv::Unknown);
    }

    #[test]
    fn seen_reads_places_and_what_was_packed() {
        let mut s = Seen::default();
        let x = Place::root("x");
        s.record(x.member().field("f"), Forms::INTERVAL);
        s.record(Place::root("y"), Forms::LISTED);
        assert_eq!(s.places[&x.member().field("f")], Forms::INTERVAL);
        assert_eq!(
            s.untracked(),
            Forms::TUPLE.union(Forms::INTERVAL).union(Forms::LISTED)
        );
        let mut t = Seen::default();
        assert!(t.merge(&s));
        assert!(!t.merge(&s));
    }
}
