//! How TLC holds a set and what building it charges, the one record every pass reads
//!
//! TLC's answer about a set can depend on more than its members: the Java class decides
//! whether `\cup` builds the union or keeps both operands, whether an enumeration repeats a
//! member, and whether a filter runs its predicate now or one member at a time; and each
//! vector TLC grows while building a set (`ValueVec.addElement`) raises its set-size error past
//! `max(10, -maxSetSize)`. A [`SetFacts`] records these for one evaluation, built by one
//! transfer per operation with TLC's charge for it:
//!
//! - a set literal and `SUBSET` preallocate their vectors, so they charge nothing; an interval
//!   holds no vector
//! - a map adds one entry for every context it evaluates, repeats included
//! - an eager `\cup` (both operands an enumeration or an interval) copies the left operand's
//!   stored entries and adds each member of the right one it does not hold; one with an empty
//!   left operand is the right operand itself. Any other `\cup` is kept lazily, its reducible
//!   operand first, and listing it adds every entry of both enumerations
//! - `\cap` keeps each entry of a reducible operand it selects (either one); `\` of its left
//!   operand; a lazy one lists its left operand's enumeration
//! - a filter over a reducible set keeps each accepted member; over a lazy one it is kept
//!   lazily and listing it adds each accepted entry of the enumeration, repeats included
//! - `UNION` of an enumeration of enumerations adds each distinct member; any other is kept
//!   lazily and listing it adds every entry of every member's enumeration
//!
//! The class and the listing are separate facts, and both describe a value as the operation
//! that built it left it. TLC later normalizes enumerations, caches lazy listings and builds
//! functions in place (fingerprinting a state, `Cardinality`, an equality), and what a walk
//! meets then depends on that history of its objects, which the facts never follow: no fact
//! is lowered because TLC may have normalized a value, and a state variable reads with its
//! facts only where every assignment gave a value that reads the same whatever TLC did to it
//! ([`StateFacts`]). What is unknown fails closed: [`SetFacts::UNKNOWN`] lists in no known
//! order and may walk fields anywhere inside it. Counts are upper bounds, joined over every
//! evaluation; [`Count::Unknown`] is no bound at all
//!
//! A powerset tests a candidate by walking its members in the order TLC lists them
//! (`SubsetValue.member`), however deep the powerset sits in the tested set. So the facts
//! also record whether a set inside a value lists in an order of its own, and whether a test
//! of membership in the value may enter a powerset
//!
//! Every other set TLC keeps lazily delegates a test too: a filter, `\cap`, `\`, product or
//! function set compares the candidate with members of the sets it was built from, which its
//! listing may hide, and a comparison with a hidden member may be TLC's error. So the facts
//! record whether anything is hidden and, where it is known, one sort all of it has

#![deny(clippy::wildcard_enum_match_arm)]

use std::fmt;

use warpspec_value::canon::{CanonValue, Node, SortId, Sorts};

use super::domain::{Keys as Keyset, Lazy, Val};

/// An upper bound on a count, or none proven
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Count {
    AtMost(u64),
    Unknown,
}

impl Count {
    pub const ZERO: Count = Count::AtMost(0);

    /// Exactly `n`
    pub fn of(n: usize) -> Count {
        Count::AtMost(u64::try_from(n).unwrap_or(u64::MAX))
    }

    /// The bound on a sum
    pub fn plus(self, o: Count) -> Count {
        match (self, o) {
            (Count::AtMost(a), Count::AtMost(b)) => Count::AtMost(a.saturating_add(b)),
            (Count::Unknown, _) | (_, Count::Unknown) => Count::Unknown,
        }
    }

    /// The bound on a product
    pub fn times(self, o: Count) -> Count {
        match (self, o) {
            (Count::AtMost(a), Count::AtMost(b)) => Count::AtMost(a.saturating_mul(b)),
            (Count::Unknown, _) | (_, Count::Unknown) => Count::Unknown,
        }
    }

    /// A bound holding both
    pub fn join(self, o: Count) -> Count {
        match (self, o) {
            (Count::AtMost(a), Count::AtMost(b)) => Count::AtMost(a.max(b)),
            (Count::Unknown, _) | (_, Count::Unknown) => Count::Unknown,
        }
    }

    /// The tighter of two bounds on one count
    pub fn meet(self, o: Count) -> Count {
        match (self, o) {
            (Count::AtMost(a), Count::AtMost(b)) => Count::AtMost(a.min(b)),
            (Count::AtMost(a), Count::Unknown) | (Count::Unknown, Count::AtMost(a)) => {
                Count::AtMost(a)
            }
            (Count::Unknown, Count::Unknown) => Count::Unknown,
        }
    }

    /// Whether the count is proven to be zero
    pub fn is_zero(self) -> bool {
        self == Count::ZERO
    }
}

impl fmt::Display for Count {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Count::AtMost(n) => write!(f, "at most {n}"),
            Count::Unknown => f.write_str("an unproven number of"),
        }
    }
}

/// The class an operation builds a set in, which decides whether a later `\cup` builds,
/// whether a filter runs its predicate now and how the set lists. Only the building
/// operation is followed: a state variable reads a lazy class as [`SetClass::Unknown`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SetClass {
    /// A `SetEnumValue`: a literal, a map, an eager combination, filter or `UNION`
    Enumerated,
    /// An `IntervalValue`
    Interval,
    /// Either of the two, TLC's `Reducible`: the domain of a function TLC built, which is an
    /// interval where its keys are one
    Reducible,
    /// A set TLC keeps lazily
    Lazy(LazyForm),
    /// Two classes on different evaluations, or a value nothing is known of
    Unknown,
}

/// The lazy class TLC keeps a set in
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LazyForm {
    /// `SubsetValue`
    Subset,
    /// `SetCupValue`
    Union,
    /// `SetCapValue`
    Intersect,
    /// `SetDiffValue`
    Difference,
    /// `SetPredValue`
    Filter,
    /// `UnionValue`
    Flatten,
    /// `SetOfRcdsValue`
    RecordProduct,
    /// `SetOfFcnsValue`
    FunctionSet,
    /// `SetOfTuplesValue`
    Product,
    /// `Nat`, `Int`, `STRING`, `Seq(S)`
    Infinite,
}

impl SetClass {
    /// Whether TLC computes with the set at once (an enumeration or an interval, TLC's
    /// `Reducible`), keeps it lazily, or may do either
    pub fn reduces(self) -> Option<bool> {
        match self {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reducible => Some(true),
            SetClass::Lazy(_) => Some(false),
            SetClass::Unknown => None,
        }
    }

    fn join(self, o: SetClass) -> SetClass {
        if self == o {
            self
        } else if self.reduces() == Some(true) && o.reduces() == Some(true) {
            SetClass::Reducible
        } else {
            SetClass::Unknown
        }
    }
}

/// What enumerating a set (`elements()`) yields, apart from the class that holds it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Listing {
    /// Each distinct member once, in TLC's canonical order: an enumeration (which normalizes
    /// before it lists, whatever repeats it stores), an interval or `SUBSET`
    Canonical,
    /// Repeats, or an order of the class's own: a lazy union, `\cap`, `\`, filter, `UNION`
    /// or product as its operation built it, or a set whose listing depends on what TLC did
    /// to it since, or nothing is known of
    Unordered,
}

impl Listing {
    fn join(self, o: Listing) -> Listing {
        match (self, o) {
            (Listing::Canonical, Listing::Canonical) => Listing::Canonical,
            (Listing::Unordered, _) | (_, Listing::Unordered) => Listing::Unordered,
        }
    }
}

/// Whether TLC still tests membership in some set by a powerset's own rule
/// (`SubsetValue.member`), and how deep. Ordered by what it leaves unproven
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Powersets {
    /// No powerset
    None,
    /// Powersets whose bases hold none
    Flat,
    /// A powerset whose base may hold another, so a member of a candidate may meet one too
    Nested,
}

/// How much of the sets a membership test delegates to is visible in the members the tested
/// set lists. Ordered by what it leaves unproven
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Shown {
    /// Every member of every such set
    All,
    /// Only the members one lazy filter, `\cap` or `\` kept, at least one of them: the set
    /// behind it holds members of their sort, and may hold more
    Survivors,
    /// Nothing proven: a set behind the listing may leave no trace in it, as the factors of an
    /// empty product or a filter that kept nothing do
    Hidden,
}

/// What is proven of the members of the sets behind a listing that does not show them all
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Behind {
    /// Every one is listed
    Listed,
    /// Every one is a member of a set of this sort, so a candidate whose sort joins its
    /// element sort is comparable with each
    Sorted(SortId),
    /// Nothing
    Unproven,
}

impl Behind {
    fn of(set: Option<SortId>) -> Behind {
        set.map_or(Behind::Unproven, Behind::Sorted)
    }

    /// Either: a listed set constrains nothing, and two sorts prove their join where they have
    /// one. A sort's join is the least one covering both, so a candidate whose sort joins it
    /// joins each of them too, and is comparable with every member behind either set. Two
    /// sorts with none prove nothing, whatever joins them later, so this only ever moves up
    /// from `Listed` through wider sorts to `Unproven`. Sorts nest without end, so the solve
    /// bounds that climb ([`Behind::widened`])
    fn join(self, o: Behind, sorts: &Sorts) -> Behind {
        match (self, o) {
            (Behind::Listed, x) | (x, Behind::Listed) => x,
            (Behind::Sorted(a), Behind::Sorted(b)) => Behind::of(sorts.join(a, b)),
            (Behind::Unproven, Behind::Sorted(_) | Behind::Unproven)
            | (Behind::Sorted(_), Behind::Unproven) => Behind::Unproven,
        }
    }

    /// This join of `old` with newer facts, giving up on a sort still growing: `y' = {p \in
    /// y \X y : FALSE}` hides pairs of whatever `y` hid, a wider sort on every walk
    fn widened(self, old: Behind) -> Behind {
        match (old, self) {
            (Behind::Sorted(a), Behind::Sorted(b)) if a != b => Behind::Unproven,
            (Behind::Listed | Behind::Sorted(_) | Behind::Unproven, _) => self,
        }
    }
}

/// What a membership test hands its candidate on to. TLC tests a set it keeps lazily through
/// the sets it was built from, so its answer can turn on a set the listed members do not show
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Delegates {
    pub powersets: Powersets,
    pub shown: Shown,
    /// Holds of every set these cover, however deep in the value it sits
    pub behind: Behind,
    /// Whether a test of the value itself may delegate, not only one of a set inside it. An
    /// enumeration compares its candidate with the members it lists, whatever they hold
    own: bool,
}

impl Delegates {
    /// Nothing but the listed members
    const NONE: Delegates = Delegates {
        powersets: Powersets::None,
        shown: Shown::All,
        behind: Behind::Listed,
        own: false,
    };

    /// Sets nothing is known of
    const UNKNOWN: Delegates = Delegates {
        powersets: Powersets::Nested,
        shown: Shown::Hidden,
        behind: Behind::Unproven,
        own: true,
    };

    /// Either, on different evaluations or in different parts of one value
    fn join(self, o: Delegates, sorts: &Sorts) -> Delegates {
        Delegates {
            powersets: self.powersets.max(o.powersets),
            shown: self.shown.max(o.shown),
            behind: self.behind.join(o.behind, sorts),
            own: self.own || o.own,
        }
    }

    /// [`Behind::widened`] of these, joined with `old`
    fn widened(self, old: Delegates) -> Delegates {
        Delegates {
            behind: self.behind.widened(old.behind),
            ..self
        }
    }

    fn all(sorts: &Sorts, parts: impl IntoIterator<Item = Delegates>) -> Delegates {
        parts
            .into_iter()
            .fold(Delegates::NONE, |a, b| a.join(b, sorts))
    }

    /// Of an enumeration of members holding sets that test membership by these
    fn inside(self) -> Delegates {
        Delegates { own: false, ..self }
    }

    /// Of a set these cover, with nothing known of whether a test of it delegates
    fn deeper(self) -> Delegates {
        Delegates { own: true, ..self }
    }

    /// Of a lazy set that shows its parts as `shown` says, every member a test of it compares
    /// with belonging to a set of sort `tested`, where that is known
    fn lazy(self, shown: Shown, tested: Option<SortId>) -> Delegates {
        Delegates {
            shown,
            behind: match shown {
                Shown::All => Behind::Listed,
                Shown::Survivors | Shown::Hidden => Behind::of(tested),
            },
            own: true,
            ..self
        }
    }

    /// How a set listing the members of several sets together shows them. Once one of them
    /// hides members, the listing no longer tells which of them its members came from
    fn merged(self) -> Shown {
        match self.shown {
            Shown::All => Shown::All,
            Shown::Survivors | Shown::Hidden => Shown::Hidden,
        }
    }

    /// How a lazy set `v` keeping some of the members of these sets shows them
    fn surviving(self, v: &Val) -> Shown {
        match floor(v) {
            0 => Shown::Hidden,
            _ => self.shown.max(Shown::Survivors),
        }
    }

    /// How a product `v` shows its parts, which an empty product does not. One too large to
    /// list is held as its parts themselves, and tested in each
    fn multiplied(self, v: &Val) -> Shown {
        let parts = matches!(
            v,
            Val::Lazy(Lazy::Functions { .. } | Lazy::Tuples(_) | Lazy::Records(_))
        );
        match floor(v) {
            0 if !parts => Shown::Hidden,
            _ => self.shown,
        }
    }

    /// Of `SUBSET` of a set testing membership by these
    fn subset(self, tested: Option<SortId>) -> Delegates {
        Delegates {
            powersets: match self.powersets {
                Powersets::None => Powersets::Flat,
                Powersets::Flat | Powersets::Nested => Powersets::Nested,
            },
            ..self.lazy(self.shown, tested)
        }
    }
}

/// What the analysis knows of the sets among a value's members: a set's members, or the
/// fields, elements or values of a record, tuple, function or sequence
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Members {
    /// The class every member set is held in
    pub class: SetClass,
    /// What enumerating every member set yields
    pub listing: Listing,
    /// The entries enumerating every member yields: summed over the members a set
    /// enumerates, the largest of the parts a record, tuple, function or sequence selects one
    /// of
    pub enumerated: Count,
    /// The entries every member's own vector holds, bounded the same way
    pub stored: Count,
    /// The entries past what enumerating it meets that a member's own vector holds, bounded
    /// the same way. It is kept per member rather than read off the joined counts, whose
    /// bounds may come from different members
    pub repeats: Count,
    /// Membership in some member may walk a record product's fields
    pub record_fields: bool,
    /// What testing membership in a member, or in a set anywhere inside one, delegates to
    pub delegates: Delegates,
    /// What `DOMAIN` gives of every member that is a function, record or sequence
    pub keys: Keys,
}

impl Members {
    /// Members nothing is known of
    pub const UNKNOWN: Members = Members {
        class: SetClass::Unknown,
        listing: Listing::Unordered,
        enumerated: Count::Unknown,
        stored: Count::Unknown,
        repeats: Count::Unknown,
        record_fields: true,
        delegates: Delegates::UNKNOWN,
        keys: Keys::Unknown,
    };

    /// Members that are no sets, or sets of no members
    const NONE: Members = Members {
        class: SetClass::Enumerated,
        listing: Listing::Canonical,
        enumerated: Count::ZERO,
        stored: Count::ZERO,
        repeats: Count::ZERO,
        record_fields: false,
        delegates: Delegates::NONE,
        keys: Keys::Unknown,
    };

    /// Members that are records, tuples, functions or sequences of no known set
    const OPAQUE: Members = Members {
        record_fields: false,
        ..Members::UNKNOWN
    };

    /// Members that are records, tuples or functions TLC builds as it lists them (a record
    /// product's, a product's or a function set's), of no known set
    const BUILT: Members = Members {
        keys: Keys::BUILT,
        ..Members::OPAQUE
    };

    fn join(self, o: Members, sorts: &Sorts) -> Members {
        Members {
            class: self.class.join(o.class),
            listing: self.listing.join(o.listing),
            enumerated: self.enumerated.join(o.enumerated),
            stored: self.stored.join(o.stored),
            repeats: self.repeats.join(o.repeats),
            record_fields: self.record_fields || o.record_fields,
            delegates: self.delegates.join(o.delegates, sorts),
            keys: self.keys.join(o.keys),
        }
    }

    /// Members of both, an enumeration of each, counted together
    fn sum(self, o: Members, sorts: &Sorts) -> Members {
        Members {
            enumerated: self.enumerated.plus(o.enumerated),
            stored: self.stored.plus(o.stored),
            repeats: self.repeats.plus(o.repeats),
            ..self.join(o, sorts)
        }
    }
}

/// Whether TLC's domain of a function, record or sequence lists each key once
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Keys {
    /// A record, a tuple or a function TLC built (`RecordValue`, `TupleValue`, `FcnRcdValue`),
    /// whose domain is its names, an interval or its sorted keys, or a function TLC keeps
    /// unbuilt over a bound set that holds each member once. `FcnLambdaValue.getDomain` hands
    /// back that bound set itself, so membership in the domain walks a record product's
    /// fields wherever the bound set's does
    Listed { record_fields: bool },
    /// A function TLC may keep unbuilt (`FcnLambdaValue`), whose domain is its bound set as
    /// TLC holds it, repeats included, or a value nothing is known of
    Unknown,
}

impl Keys {
    /// The domain of a record, tuple or function TLC built, which is never a record product
    const BUILT: Keys = Keys::Listed {
        record_fields: false,
    };

    fn join(self, o: Keys) -> Keys {
        match (self, o) {
            (Keys::Listed { record_fields: a }, Keys::Listed { record_fields: b }) => {
                Keys::Listed {
                    record_fields: a || b,
                }
            }
            (Keys::Unknown, _) | (_, Keys::Unknown) => Keys::Unknown,
        }
    }
}

/// The functions a value may be or hold, at any depth, that TLC may keep unbuilt
/// (`FcnLambdaValue`), told apart by the kinds of their keys. TLC keeps one over a set it holds
/// lazily, such as a powerset, whose keys are sets. An action that applies one walks the body
/// as an action, a step for each way it holds, where a record, tuple or function TLC built
/// gives one value
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Unbuilt(u8);

impl Unbuilt {
    /// Every function is built
    const NONE: Unbuilt = Unbuilt(0);
    /// Any function may be unbuilt
    const ANY: Unbuilt = Unbuilt(u8::MAX);
    const BOOL: Unbuilt = Unbuilt(1);
    const INT: Unbuilt = Unbuilt(1 << 1);
    const STR: Unbuilt = Unbuilt(1 << 2);
    const MODEL: Unbuilt = Unbuilt(1 << 3);
    const SET: Unbuilt = Unbuilt(1 << 4);
    /// A record, tuple, sequence or function, which may equal one another
    const FUNCTION: Unbuilt = Unbuilt(1 << 5);

    fn or(self, o: Unbuilt) -> Unbuilt {
        Unbuilt(self.0 | o.0)
    }

    fn all(parts: impl IntoIterator<Item = Unbuilt>) -> Unbuilt {
        parts.into_iter().fold(Unbuilt::NONE, Unbuilt::or)
    }

    /// The kind of the key `k`
    fn key(k: &CanonValue) -> Unbuilt {
        match k.node() {
            Node::Bool(_) => Unbuilt::BOOL,
            Node::Int(_) => Unbuilt::INT,
            Node::Str(_) => Unbuilt::STR,
            Node::Model(_) => Unbuilt::MODEL,
            Node::Set(_) => Unbuilt::SET,
            Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Unbuilt::FUNCTION,
        }
    }

    /// The kinds of the keys of `v` itself, none where it is no function
    fn own(v: &Val) -> Unbuilt {
        match v {
            Val::Canon(c) => Unbuilt::keys(c),
            Val::Seq { .. } => Unbuilt::INT,
            Val::Keyed(k) => match k.keys() {
                Keyset::Positions(_) => Unbuilt::INT,
                Keyset::Fields(_) => Unbuilt::STR,
                Keyset::Points(keys) => Unbuilt::all(keys.iter().map(Unbuilt::key)),
            },
            Val::Int(_) | Val::Set { .. } | Val::Atoms(_) | Val::Lazy(_) => Unbuilt::NONE,
        }
    }

    /// The kinds of the keys of `c` itself, none where it is no function
    fn keys(c: &CanonValue) -> Unbuilt {
        match c.node() {
            Node::Fun(graph) => Unbuilt::all(graph.iter().map(|(k, _)| Unbuilt::key(k))),
            Node::Seq(_) => Unbuilt::INT,
            Node::Rec(_) => Unbuilt::STR,
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                Unbuilt::NONE
            }
        }
    }

    /// `c` as a function TLC keeps unbuilt. It evaluates an entry on each use, under the
    /// control of that use, so any function inside an entry may be unbuilt too
    fn kept(c: &CanonValue) -> Unbuilt {
        let inside = |c: &CanonValue| match c.node() {
            Node::Fun(graph) => Unbuilt::all(graph.iter().map(|(_, x)| Unbuilt::kept(x))),
            Node::Seq(xs) => Unbuilt::all(xs.iter().map(Unbuilt::kept)),
            Node::Set(xs) => Unbuilt::all(xs.iter().map(Unbuilt::kept)),
            Node::Rec(fields) => Unbuilt::all(fields.iter().map(|(_, x)| Unbuilt::kept(x))),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => Unbuilt::NONE,
        };
        Unbuilt::keys(c).or(inside(c))
    }
}

/// What TLC fingerprints of a state it explores
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fingerprinted {
    /// The state's values, or a permutation of them all, either of which builds every function
    /// they hold
    State,
    /// The VIEW alone. Under a SYMMETRY TLC normalizes the state's values as well, but builds
    /// only the functions its comparison of the permutations reaches
    View,
}

/// How TLC holds one value and what building it charges: for a set, its class, listing and
/// counts; for any value, the sets inside it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct SetFacts {
    pub class: SetClass,
    /// What enumerating the set yields
    pub listing: Listing,
    /// The distinct members
    pub distinct: Count,
    /// The distinct members the value surely has: what an eager `\cup` it receives need not
    /// add again
    pub least: u64,
    /// The entries the value's own vector may hold, repeats a normalization would drop
    /// included, whether or not TLC has normalized it since: what it copies as the receiver
    /// of an eager `\cup`
    pub stored: Count,
    /// The entries of that vector past its distinct members: the repeats the operations that
    /// built the value left in it, however many members it has
    pub repeats: Count,
    /// The entries enumerating the value yields, repeats included
    pub enumerated: Count,
    /// The entries a growing vector holds while TLC builds the value: when the operation
    /// runs for an eager set, when something lists it for a lazy one
    pub construction: Count,
    /// Membership may walk a record product's fields in TLC's name order
    pub record_fields: bool,
    /// Membership in some set anywhere inside the value (a member, a field, an element, a
    /// member's member) may walk a record product's fields
    pub deep_record_fields: bool,
    /// Some set anywhere inside the value (a member, a field, an element, a function's value, a
    /// member's member) lists in an order of its own ([`Listing::Unordered`]), so walking it
    /// canonically may meet its members in another order than TLC
    pub deep_unordered: bool,
    /// The functions in the value that TLC may keep unbuilt
    pub unbuilt: Unbuilt,
    /// Membership in the value, or a comparison with it, may enter a powerset
    /// (`SubsetValue.member`), which walks the candidate's members in the order TLC lists
    /// them: the value is `SUBSET`, or holds or combines one anywhere. With it, whether the
    /// listed members show every set a test delegates to, and what is known of the others
    pub delegates: Delegates,
    pub members: Members,
    /// What `DOMAIN` gives of the value, where it is a function, record or sequence
    pub keys: Keys,
}

impl SetFacts {
    /// A value nothing is known of
    pub const UNKNOWN: SetFacts = SetFacts {
        class: SetClass::Unknown,
        listing: Listing::Unordered,
        distinct: Count::Unknown,
        least: 0,
        stored: Count::Unknown,
        repeats: Count::Unknown,
        enumerated: Count::Unknown,
        construction: Count::Unknown,
        record_fields: true,
        deep_record_fields: true,
        deep_unordered: true,
        unbuilt: Unbuilt::ANY,
        delegates: Delegates::UNKNOWN,
        members: Members::UNKNOWN,
        keys: Keys::Unknown,
    };

    /// A Boolean, integer, string or model value, which holds no set
    pub const SCALAR: SetFacts = SetFacts {
        class: SetClass::Unknown,
        listing: Listing::Unordered,
        distinct: Count::ZERO,
        least: 0,
        stored: Count::ZERO,
        repeats: Count::ZERO,
        enumerated: Count::ZERO,
        construction: Count::ZERO,
        record_fields: false,
        deep_record_fields: false,
        deep_unordered: false,
        unbuilt: Unbuilt::NONE,
        delegates: Delegates::NONE,
        members: Members::NONE,
        keys: Keys::Unknown,
    };

    /// The facts of a value an operation hands back with no more known of it: none of a
    /// value that may hold a set
    pub fn plain(v: &Val) -> SetFacts {
        SetFacts::UNKNOWN.of_value(v)
    }

    /// These facts as one member of a set or one part of a record, tuple, function or
    /// sequence
    fn as_member(&self) -> Members {
        Members {
            class: self.class,
            listing: self.listing,
            enumerated: self.enumerated,
            stored: self.stored,
            repeats: self.excess(),
            record_fields: self.record_fields,
            delegates: self.delegates,
            keys: self.keys,
        }
    }

    /// A record, tuple, function or sequence TLC built, holding the values `parts` (each as
    /// [`SetFacts::element`] gives it) and the parts of the sequences or functions `kept`.
    /// Selecting a field or element takes one part, so their counts join
    fn holding(sorts: &Sorts, parts: &[SetFacts], kept: &[SetFacts], keys: Keys) -> SetFacts {
        let members = parts
            .iter()
            .map(SetFacts::as_member)
            .chain(kept.iter().map(|k| k.members))
            .reduce(|a, b| a.join(b, sorts))
            .unwrap_or(Members::NONE);
        let deep = parts.iter().any(|p| p.compares_record_fields())
            || kept.iter().any(|k| k.deep_record_fields);
        SetFacts {
            class: SetClass::Unknown,
            listing: Listing::Unordered,
            distinct: Count::ZERO,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: Count::ZERO,
            construction: Count::ZERO,
            record_fields: false,
            deep_record_fields: deep,
            deep_unordered: parts.iter().any(SetFacts::has_unordered)
                || kept.iter().any(|k| k.deep_unordered),
            unbuilt: Unbuilt::all(parts.iter().chain(kept).map(|p| p.unbuilt)),
            delegates: Delegates::all(sorts, parts.iter().chain(kept).map(|p| p.delegates)),
            members,
            keys,
        }
    }

    /// A record or tuple of the values `parts`, each as [`SetFacts::element`] gives it
    pub fn built(sorts: &Sorts, parts: &[SetFacts]) -> SetFacts {
        Self::holding(sorts, parts, &[], Keys::BUILT)
    }

    /// A sequence or function built from the parts of `kept` and the values `parts`: an
    /// append, a concatenation, `Tail`, `SubSeq`, `SelectSeq`, `:>` or `@@`
    pub fn rebuilt(sorts: &Sorts, kept: &[SetFacts], parts: &[SetFacts]) -> SetFacts {
        Self::holding(sorts, parts, kept, Keys::BUILT)
    }

    /// `k :> v`, a function of the one key `k` (as [`SetFacts::element`] gives it, none for
    /// a key that holds no set) to `v`
    pub fn single(sorts: &Sorts, key: Option<&SetFacts>, value: &[SetFacts]) -> SetFacts {
        let f = Self::holding(sorts, value, &[], Keys::BUILT);
        SetFacts {
            deep_record_fields: f.deep_record_fields
                || key.is_some_and(SetFacts::compares_record_fields),
            deep_unordered: f.deep_unordered || key.is_some_and(SetFacts::has_unordered),
            unbuilt: f.unbuilt.or(key.map_or(Unbuilt::NONE, |k| k.unbuilt)),
            delegates: Delegates::all(sorts, key.map(|k| k.delegates)).join(f.delegates, sorts),
            ..f
        }
    }

    /// `[x \in S |-> e]` of the body values `body`, which TLC keeps unbuilt
    /// (`FcnLambdaValue`) with its one bound set `bound` as its domain, or a product of its
    /// bound sets `bounds` where it binds several names. That domain lists each key once where
    /// `S` is an interval or an enumeration holding no repeat. Where TLC may keep the function
    /// unbuilt, [`Self::unbuilt_itself`] and [`Self::kept_unbuilt`] say so
    pub fn lambda(
        sorts: &Sorts,
        bound: Option<&SetFacts>,
        bounds: &[SetFacts],
        body: &[SetFacts],
    ) -> SetFacts {
        let keys = match bound {
            Some(s) => match (s.class, s.stored) {
                (SetClass::Interval, _) => Keys::BUILT,
                (SetClass::Enumerated | SetClass::Reducible, Count::AtMost(n)) if n == s.least => {
                    Keys::BUILT
                }
                (SetClass::Enumerated | SetClass::Reducible, Count::AtMost(_) | Count::Unknown)
                | (SetClass::Lazy(_) | SetClass::Unknown, _) => Keys::Unknown,
            },
            None => Keys::Unknown,
        };
        let f = Self::holding(sorts, body, &[], keys);
        // the keys are the bound sets' members, compared on every application, and DOMAIN
        // hands back the bound sets themselves
        let keyed = bounds.iter().any(SetFacts::compares_record_fields);
        SetFacts {
            deep_record_fields: f.deep_record_fields || keyed,
            // the bound sets are its domain, listed as TLC holds them
            deep_unordered: f.deep_unordered || bounds.iter().any(SetFacts::has_unordered),
            unbuilt: f.unbuilt.or(Unbuilt::all(bounds.iter().map(|b| b.unbuilt))),
            delegates: Delegates::all(sorts, bounds.iter().map(|b| b.delegates))
                .join(f.delegates, sorts),
            ..f
        }
    }

    /// These facts of the function `v`, which TLC keeps unbuilt although it builds any other
    /// it may as it evaluates an entry
    pub fn unbuilt_itself(self, v: &Val) -> SetFacts {
        SetFacts {
            unbuilt: self.unbuilt.or(Unbuilt::own(v)),
            ..self
        }
    }

    /// These facts of `v`, made where TLC may keep every function it constructs unbuilt
    pub fn kept_unbuilt(self, v: &Val) -> SetFacts {
        let kept = match v {
            Val::Canon(c) => Unbuilt::kept(c),
            Val::Int(_) | Val::Atoms(_) => Unbuilt::NONE,
            // its covers no longer say which functions its values hold
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => Unbuilt::ANY,
        };
        SetFacts {
            unbuilt: self.unbuilt.or(kept),
            ..self
        }
    }

    /// Whether TLC may keep the value `v` itself unbuilt, a function an action applies
    pub fn may_be_unbuilt(&self, v: &Val) -> bool {
        self.unbuilt.0 & Unbuilt::own(v).0 != 0
    }

    /// A value EXCEPT builds from this one, `new` (as [`SetFacts::element`] gives it, none
    /// for a value that holds no set) put at a key: TLC keeps the receiver's class, and so
    /// its domain
    pub fn excepted(&self, sorts: &Sorts, new: Option<&SetFacts>) -> SetFacts {
        let new: &[SetFacts] = match new {
            Some(n) => std::slice::from_ref(n),
            None => &[],
        };
        Self::holding(sorts, new, std::slice::from_ref(self), self.keys)
    }

    /// The facts of a value taken out of this one: a member it binds or chooses, or a field,
    /// an element or a function's value at a key, held as these facts' members say. Nothing
    /// is known of the sets inside the part beyond what a test of any set inside a member may
    /// delegate to, so they fail closed
    pub fn taken(&self) -> SetFacts {
        let record_fields = self.members.record_fields || self.deep_record_fields;
        // a member TLC holds lazily grows a vector to the entries it enumerates whenever
        // something lists it, which taking it out does not do once for all
        let construction = match self.members.class {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reducible => Count::ZERO,
            SetClass::Lazy(_) | SetClass::Unknown => self.members.enumerated,
        };
        SetFacts {
            class: self.members.class,
            listing: self.members.listing,
            distinct: Count::Unknown,
            least: 0,
            stored: self.members.stored,
            repeats: self.members.repeats,
            enumerated: self.members.enumerated,
            construction,
            record_fields,
            deep_record_fields: self.deep_record_fields,
            deep_unordered: self.deep_unordered,
            unbuilt: self.unbuilt,
            // a member of `SUBSET S` is a fresh enumeration, whatever a test of the powerset
            // delegates to
            delegates: self.members.delegates,
            members: Members {
                record_fields: self.deep_record_fields,
                delegates: self.members.delegates.deeper(),
                ..Members::UNKNOWN
            },
            keys: self.members.keys,
        }
    }

    /// These facts as one operand of a set enumeration or one part of a record, tuple or
    /// function: a set's own; for a record, tuple, function or sequence what it holds, no
    /// entries of its own and no listing; none for a value that holds no set
    pub fn element(self, v: &Val) -> Option<SetFacts> {
        // a record, tuple, function or sequence is never listed itself: only the sets inside
        // it are, as its deep facts say
        let container = SetFacts {
            listing: Listing::Canonical,
            enumerated: Count::ZERO,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            ..self.settle(v)
        };
        match v {
            Val::Canon(c) => match c.node() {
                Node::Set(_) => Some(self.settle(v)),
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => None,
                Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Some(container),
            },
            Val::Set { .. } | Val::Lazy(_) => Some(self.settle(v)),
            Val::Int(_) | Val::Atoms(_) => None,
            Val::Seq { .. } | Val::Keyed(_) => Some(container),
        }
    }

    /// The facts of the domain `v` of a function, record or sequence held as these facts
    /// say: one listing each key once is an enumeration or an interval TLC normalized, whose
    /// keys' own sets list as the keys were built, and a function TLC may keep unbuilt walks
    /// its bound set as TLC holds it, which the analysis does not follow
    pub fn domain(&self, v: &Val) -> SetFacts {
        match self.keys {
            Keys::Listed { record_fields } => {
                let distinct = size(v);
                SetFacts {
                    class: SetClass::Reducible,
                    listing: Listing::Canonical,
                    distinct,
                    least: floor(v),
                    stored: distinct,
                    repeats: Count::ZERO,
                    enumerated: distinct,
                    construction: Count::ZERO,
                    record_fields,
                    deep_record_fields: self.deep_record_fields,
                    deep_unordered: self.deep_unordered,
                    unbuilt: self.unbuilt,
                    delegates: self.delegates.inside(),
                    members: Members {
                        class: SetClass::Unknown,
                        listing: Listing::Unordered,
                        enumerated: Count::Unknown,
                        stored: Count::Unknown,
                        repeats: Count::Unknown,
                        record_fields: self.deep_record_fields,
                        delegates: self.delegates.deeper(),
                        keys: Keys::Unknown,
                    },
                    keys: Keys::Unknown,
                }
            }
            // the bound set is one of the sets inside the function
            Keys::Unknown => SetFacts {
                delegates: self.delegates.deeper(),
                members: Members {
                    delegates: self.delegates.deeper(),
                    ..Members::UNKNOWN
                },
                unbuilt: self.unbuilt,
                ..SetFacts::UNKNOWN
            }
            .settle(v),
        }
    }

    /// These facts of the value `v`: no set has more distinct members than `v` holds, nor
    /// fewer than it surely holds, and its vector holds no entry past them but its repeats
    pub fn settle(self, v: &Val) -> SetFacts {
        let distinct = self.distinct.meet(size(v));
        SetFacts {
            distinct,
            least: self.least.max(floor(v)),
            stored: self.stored.meet(distinct.plus(self.repeats)),
            ..self
        }
    }

    /// The entries the value's own vector may hold past its distinct members
    fn excess(&self) -> Count {
        self.repeats.meet(excess(self.stored, self.least))
    }

    /// `{a, b, ...}` of `entries` operands, whose own facts are `elems`: a preallocated
    /// enumeration holding every operand until it normalizes
    pub fn listed(sorts: &Sorts, entries: usize, elems: &[SetFacts], v: &Val) -> SetFacts {
        let distinct = size(v);
        // summing every operand bounds the members an enumeration lists once each
        let members = elems
            .iter()
            .map(SetFacts::as_member)
            .reduce(|a, b| a.sum(b, sorts))
            .unwrap_or(Members::NONE);
        SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: floor(v),
            stored: Count::of(entries),
            repeats: excess(Count::of(entries), floor(v)),
            enumerated: distinct,
            construction: Count::ZERO,
            record_fields: false,
            deep_record_fields: elems.iter().any(SetFacts::compares_record_fields),
            deep_unordered: elems.iter().any(SetFacts::has_unordered),
            unbuilt: Unbuilt::all(elems.iter().map(|e| e.unbuilt)),
            delegates: members.delegates.inside(),
            members,
            keys: Keys::Unknown,
        }
    }

    /// A value startup admitted as canonical, as TLC holds it: admission refuses a lazy set,
    /// an unbuilt function or an order TLC has yet to normalize anywhere inside the value, so
    /// every set inside is a normalized `SetEnumValue` or an `IntervalValue` and every
    /// function, record and tuple is built, whatever its definition's form. The canonical set
    /// `{1, 2}` is both `{1, 2}` and `1..2` as TLC holds them, so a set that is some interval
    /// has the class [`SetClass::Reducible`], which claims neither
    pub fn admitted(sorts: &Sorts, c: &CanonValue) -> SetFacts {
        let parts = |xs: &mut dyn Iterator<Item = &CanonValue>| -> Vec<SetFacts> {
            xs.filter_map(|x| SetFacts::admitted(sorts, x).element(&Val::Canon(x.clone())))
                .collect()
        };
        match c.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => SetFacts::SCALAR,
            Node::Set(xs) => SetFacts {
                class: match is_interval(xs) {
                    true => SetClass::Reducible,
                    false => SetClass::Enumerated,
                },
                ..SetFacts::listed(
                    sorts,
                    xs.len(),
                    &parts(&mut xs.iter()),
                    &Val::Canon(c.clone()),
                )
            },
            Node::Seq(xs) => SetFacts::built(sorts, &parts(&mut xs.iter())),
            Node::Rec(fs) => SetFacts::built(sorts, &parts(&mut fs.iter().map(|(_, x)| x))),
            // a key that is or holds a set is compared like a value, so it counts as a part
            Node::Fun(kv) => {
                SetFacts::built(sorts, &parts(&mut kv.iter().flat_map(|(k, x)| [k, x])))
            }
        }
    }

    /// `lo..hi`, or `BOOLEAN` as TLC lists it
    pub fn interval(v: &Val) -> SetFacts {
        let n = size(v);
        SetFacts {
            class: SetClass::Interval,
            listing: Listing::Canonical,
            distinct: n,
            least: floor(v),
            stored: n,
            repeats: Count::ZERO,
            enumerated: n,
            construction: Count::ZERO,
            record_fields: false,
            deep_record_fields: false,
            deep_unordered: false,
            unbuilt: Unbuilt::NONE,
            delegates: Delegates::NONE,
            members: Members {
                class: SetClass::Unknown,
                listing: Listing::Unordered,
                ..Members::NONE
            },
            keys: Keys::Unknown,
        }
    }

    /// A preallocated enumeration of distinct members holding no record product, such as
    /// `BOOLEAN`, a configured constant or a listed powerset
    pub fn normalized(v: &Val) -> SetFacts {
        let n = size(v);
        SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct: n,
            least: 0,
            stored: n,
            repeats: Count::ZERO,
            enumerated: n,
            construction: Count::ZERO,
            record_fields: false,
            deep_record_fields: false,
            deep_unordered: false,
            unbuilt: Unbuilt::NONE,
            delegates: Delegates::NONE,
            members: Members {
                enumerated: member_sizes(v),
                stored: member_sizes(v),
                ..Members::NONE
            },
            keys: Keys::Unknown,
        }
    }

    /// `SUBSET base`: kept lazily, its members fresh enumerations of `base`'s members,
    /// listed into a preallocated vector. Here and below, `tested` is the sort of a set
    /// holding every member a test of the lazy set compares its candidate with, where that is
    /// known
    pub fn subset(base: &SetFacts, tested: Option<SortId>, v: &Val) -> SetFacts {
        let n = size(v);
        SetFacts {
            class: SetClass::Lazy(LazyForm::Subset),
            listing: Listing::Canonical,
            distinct: n,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: n,
            construction: Count::ZERO,
            record_fields: base.record_fields,
            deep_record_fields: base.deep_record_fields,
            // its members are fresh enumerations, listed canonically, of the base's members as
            // the base holds them
            deep_unordered: base.deep_unordered,
            unbuilt: base.unbuilt,
            delegates: base.delegates.subset(tested),
            members: Members {
                enumerated: member_sizes(v),
                stored: member_sizes(v),
                delegates: base.members.delegates.inside(),
                ..Members::NONE
            },
            keys: Keys::Unknown,
        }
    }

    /// `{e : x \in S, ...}` over `domains`, whose values are `elems` (each as
    /// [`SetFacts::element`] gives it): one entry for every context, repeats included
    pub fn map(sorts: &Sorts, domains: &[SetFacts], elems: &[SetFacts], v: &Val) -> SetFacts {
        let contexts = domains
            .iter()
            .fold(Count::AtMost(1), |n, d| n.times(d.enumerated));
        let distinct = size(v);
        let members = elems
            .iter()
            .map(SetFacts::as_member)
            .reduce(|a, b| a.sum(b, sorts))
            .unwrap_or(Members::NONE);
        SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: contexts,
            repeats: contexts,
            enumerated: distinct,
            construction: contexts,
            record_fields: false,
            deep_record_fields: elems.iter().any(SetFacts::compares_record_fields),
            deep_unordered: elems.iter().any(SetFacts::has_unordered),
            unbuilt: Unbuilt::all(elems.iter().map(|e| e.unbuilt)),
            delegates: members.delegates.inside(),
            members,
            keys: Keys::Unknown,
        }
    }

    /// `a \cup b`, as `Tool.OPCODE_cup` takes it
    pub fn union(
        sorts: &Sorts,
        a: &SetFacts,
        b: &SetFacts,
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        let distinct = size(v);
        // either way the union holds both operands' members, each enumeration counted
        let members = a.members.sum(b.members, sorts);
        let deep = a.deep_record_fields || b.deep_record_fields;
        let delegates = a.delegates.join(b.delegates, sorts);
        let lazy = SetFacts {
            class: SetClass::Lazy(LazyForm::Union),
            listing: Listing::Unordered,
            distinct,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: a.enumerated.plus(b.enumerated),
            construction: a.enumerated.plus(b.enumerated),
            record_fields: a.record_fields || b.record_fields,
            deep_record_fields: deep,
            deep_unordered: a.deep_unordered || b.deep_unordered,
            unbuilt: a.unbuilt.or(b.unbuilt),
            delegates: delegates.lazy(delegates.merged(), tested),
            members,
            keys: Keys::Unknown,
        };
        // the receiver's entries are copied, repeats included, and only the right operand's
        // members it lacks are added, which no more than the union holds beyond the receiver's
        // members
        let added = match size(v) {
            Count::AtMost(n) => Count::AtMost(n.saturating_sub(a.least)),
            Count::Unknown => Count::Unknown,
        };
        let built = a.stored.plus(b.distinct.meet(added));
        let eager = SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: built,
            repeats: a.excess(),
            enumerated: distinct,
            construction: built,
            record_fields: false,
            deep_record_fields: deep,
            deep_unordered: a.deep_unordered || b.deep_unordered,
            unbuilt: a.unbuilt.or(b.unbuilt),
            delegates: members.delegates.inside(),
            members,
            keys: Keys::Unknown,
        };
        // an empty reducible receiver hands back the other operand itself, its stored
        // entries and all
        let eager = match (a.distinct.is_zero(), a.least) {
            (true, _) => *b,
            (false, 0) => eager.join(b, sorts),
            (false, _) => eager,
        };
        match (a.class.reduces(), b.class.reduces()) {
            (Some(true), Some(true)) => eager,
            (Some(false), _) | (_, Some(false)) => lazy,
            (None, Some(true) | None) | (Some(true), None) => eager.either(&lazy, sorts),
        }
    }

    /// `a \cap b`, as `Tool.OPCODE_cap` takes it
    pub fn intersect(
        sorts: &Sorts,
        a: &SetFacts,
        b: &SetFacts,
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        let distinct = size(v);
        let deep = a.deep_record_fields || b.deep_record_fields;
        let eager = |receiver: &SetFacts| SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: receiver.kept(distinct),
            repeats: receiver.excess(),
            enumerated: distinct,
            construction: receiver.kept(distinct),
            record_fields: false,
            deep_record_fields: deep,
            deep_unordered: a.deep_unordered || b.deep_unordered,
            unbuilt: a.unbuilt.or(b.unbuilt),
            delegates: receiver.members.delegates.inside(),
            members: receiver.members,
            keys: Keys::Unknown,
        };
        let delegates = a.delegates.join(b.delegates, sorts);
        let lazy = SetFacts {
            class: SetClass::Lazy(LazyForm::Intersect),
            listing: Listing::Unordered,
            distinct,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: a.enumerated,
            construction: a.enumerated,
            record_fields: a.record_fields || b.record_fields,
            deep_record_fields: deep,
            deep_unordered: a.deep_unordered || b.deep_unordered,
            unbuilt: a.unbuilt.or(b.unbuilt),
            delegates: delegates.lazy(delegates.surviving(v), tested),
            members: a.members,
            keys: Keys::Unknown,
        };
        match (a.class.reduces(), b.class.reduces()) {
            (Some(true), _) => eager(a),
            (Some(false), Some(true)) => eager(b),
            (Some(false), Some(false)) => lazy,
            (None, Some(true)) => eager(a).either(&eager(b), sorts),
            (None, Some(false) | None) | (Some(false), None) => {
                eager(a).either(&eager(b), sorts).either(&lazy, sorts)
            }
        }
    }

    /// `a \ b`, which TLC computes only where `a` reduces
    pub fn difference(
        sorts: &Sorts,
        a: &SetFacts,
        b: &SetFacts,
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        let distinct = size(v);
        let eager = SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: a.kept(distinct),
            repeats: a.excess(),
            enumerated: distinct,
            construction: a.kept(distinct),
            record_fields: false,
            deep_record_fields: a.deep_record_fields,
            deep_unordered: a.deep_unordered,
            unbuilt: a.unbuilt,
            delegates: a.members.delegates.inside(),
            members: a.members,
            keys: Keys::Unknown,
        };
        let delegates = a.delegates.join(b.delegates, sorts);
        let lazy = SetFacts {
            class: SetClass::Lazy(LazyForm::Difference),
            listing: Listing::Unordered,
            distinct,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: a.enumerated,
            construction: a.enumerated,
            record_fields: a.record_fields || b.record_fields,
            deep_record_fields: a.deep_record_fields,
            deep_unordered: a.deep_unordered,
            unbuilt: a.unbuilt,
            delegates: delegates.lazy(delegates.surviving(v), tested),
            members: a.members,
            keys: Keys::Unknown,
        };
        match a.class.reduces() {
            Some(true) => eager,
            Some(false) => lazy,
            None => eager.either(&lazy, sorts),
        }
    }

    /// `{x \in base : p}`, computed where `base` reduces and kept lazily elsewhere
    pub fn filter(sorts: &Sorts, base: &SetFacts, tested: Option<SortId>, v: &Val) -> SetFacts {
        let distinct = size(v);
        let eager = SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: distinct,
            repeats: distinct,
            enumerated: distinct,
            construction: distinct,
            record_fields: false,
            deep_record_fields: base.deep_record_fields,
            deep_unordered: base.deep_unordered,
            unbuilt: base.unbuilt,
            delegates: base.members.delegates.inside(),
            members: base.members,
            keys: Keys::Unknown,
        };
        let lazy = SetFacts {
            class: SetClass::Lazy(LazyForm::Filter),
            listing: Listing::Unordered,
            distinct,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: base.enumerated,
            construction: base.enumerated,
            record_fields: base.record_fields,
            deep_record_fields: base.deep_record_fields,
            deep_unordered: base.deep_unordered,
            unbuilt: base.unbuilt,
            delegates: base.delegates.lazy(base.delegates.surviving(v), tested),
            members: base.members,
            keys: Keys::Unknown,
        };
        match base.class.reduces() {
            Some(true) => eager,
            Some(false) => lazy,
            None => eager.either(&lazy, sorts),
        }
    }

    /// `UNION outer`, flattened at once only for an enumeration of enumerations
    pub fn flatten(sorts: &Sorts, outer: &SetFacts, v: &Val) -> SetFacts {
        let distinct = size(v);
        // the members are the members' members, which only the deep facts cover
        let members = Members {
            record_fields: outer.deep_record_fields,
            delegates: outer.members.delegates.deeper(),
            ..Members::UNKNOWN
        };
        let eager = SetFacts {
            class: SetClass::Enumerated,
            listing: Listing::Canonical,
            distinct,
            least: 0,
            stored: distinct,
            repeats: distinct,
            enumerated: distinct,
            construction: distinct,
            record_fields: false,
            deep_record_fields: outer.deep_record_fields,
            deep_unordered: outer.deep_unordered,
            unbuilt: outer.unbuilt,
            delegates: members.delegates.inside(),
            members,
            keys: Keys::Unknown,
        };
        let tests = outer.members.delegates;
        let lazy = SetFacts {
            class: SetClass::Lazy(LazyForm::Flatten),
            listing: Listing::Unordered,
            distinct,
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: outer.members.enumerated,
            construction: outer.members.enumerated,
            // UnionValue.member tests the candidate in each member, a record product's fields
            // walked
            record_fields: outer.members.record_fields,
            deep_record_fields: outer.deep_record_fields,
            deep_unordered: outer.deep_unordered,
            unbuilt: outer.unbuilt,
            // each member set lists its members here or is covered by what is known of it
            delegates: Delegates {
                shown: tests.merged(),
                ..tests.deeper()
            },
            members,
            keys: Keys::Unknown,
        };
        match (outer.class, outer.members.class) {
            (SetClass::Enumerated, SetClass::Enumerated) => eager,
            (SetClass::Lazy(_) | SetClass::Interval, _)
            | (SetClass::Enumerated, SetClass::Interval | SetClass::Lazy(_)) => lazy,
            (SetClass::Enumerated, SetClass::Reducible | SetClass::Unknown)
            | (SetClass::Reducible | SetClass::Unknown, _) => eager.either(&lazy, sorts),
        }
    }

    /// `[a : S, b : T, ...]` of the field sets `fields`
    pub fn record_product(sorts: &Sorts, fields: &[SetFacts], v: &Val) -> SetFacts {
        // a test of one walks its fields, which every compiled comparison declines
        Self::lazy_product(sorts, LazyForm::RecordProduct, fields, true, None, v)
    }

    /// `S \X T \X ...` of `factors`
    pub fn product(
        sorts: &Sorts,
        factors: &[SetFacts],
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        Self::lazy_product(sorts, LazyForm::Product, factors, false, tested, v)
    }

    fn lazy_product(
        sorts: &Sorts,
        form: LazyForm,
        parts: &[SetFacts],
        fields: bool,
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        let delegates = Delegates::all(sorts, parts.iter().map(|p| p.delegates));
        let entries = parts
            .iter()
            .fold(Count::AtMost(1), |n, p| n.times(p.enumerated));
        SetFacts {
            class: SetClass::Lazy(form),
            listing: Listing::Unordered,
            distinct: size(v),
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: entries,
            construction: entries,
            record_fields: fields || parts.iter().any(|p| p.record_fields),
            deep_record_fields: parts.iter().any(|p| p.compares_record_fields()),
            // its members hold the parts' members, as the parts hold them
            deep_unordered: parts.iter().any(|p| p.deep_unordered),
            unbuilt: Unbuilt::all(parts.iter().map(|p| p.unbuilt)),
            delegates: delegates.lazy(delegates.multiplied(v), tested),
            members: Members {
                delegates: Delegates::all(sorts, parts.iter().map(|p| p.members.delegates)),
                ..Members::BUILT
            },
            keys: Keys::Unknown,
        }
    }

    /// `[S -> T]`
    pub fn function_set(
        sorts: &Sorts,
        domain: &SetFacts,
        range: &SetFacts,
        tested: Option<SortId>,
        v: &Val,
    ) -> SetFacts {
        let delegates = domain.delegates.join(range.delegates, sorts);
        let entries = match (domain.distinct, range.enumerated) {
            (Count::AtMost(k), Count::AtMost(n)) => u32::try_from(k)
                .ok()
                .and_then(|k| n.checked_pow(k))
                .map_or(Count::Unknown, Count::AtMost),
            (Count::Unknown, _) | (_, Count::Unknown) => Count::Unknown,
        };
        SetFacts {
            class: SetClass::Lazy(LazyForm::FunctionSet),
            listing: Listing::Unordered,
            distinct: size(v),
            least: 0,
            stored: Count::ZERO,
            repeats: Count::ZERO,
            enumerated: entries,
            construction: entries,
            record_fields: range.record_fields,
            deep_record_fields: [domain, range].iter().any(|p| p.compares_record_fields()),
            // each member's domain is the domain set itself, as TLC holds it
            deep_unordered: domain.has_unordered() || range.deep_unordered,
            unbuilt: domain.unbuilt.or(range.unbuilt),
            delegates: delegates.lazy(delegates.multiplied(v), tested),
            members: Members {
                delegates: domain.delegates.join(range.members.delegates, sorts),
                ..Members::BUILT
            },
            keys: Keys::Unknown,
        }
    }

    /// `Nat`, `Int` or `STRING`, or `Seq(S)` of `S` held as `of` says, never listed
    pub fn infinite(of: Option<&SetFacts>) -> SetFacts {
        SetFacts {
            class: SetClass::Lazy(LazyForm::Infinite),
            record_fields: of.is_some_and(|s| s.record_fields),
            deep_record_fields: of.is_some_and(SetFacts::compares_record_fields),
            deep_unordered: of.is_some_and(SetFacts::has_unordered),
            unbuilt: of.map_or(Unbuilt::NONE, |s| s.unbuilt),
            delegates: of.map_or(Delegates::NONE, |s| s.delegates),
            members: Members {
                delegates: of.map_or(Delegates::NONE, |s| s.members.delegates),
                ..Members::OPAQUE
            },
            ..SetFacts::UNKNOWN
        }
    }

    /// The entries an eager `\cap` or `\` keeps walking this receiver's entries, for a result
    /// of `distinct` members: each entry it admits, which is the result's members where the
    /// receiver repeats none
    fn kept(&self, distinct: Count) -> Count {
        match self.stored {
            Count::AtMost(n) if n == self.least => distinct.meet(self.stored),
            Count::AtMost(_) | Count::Unknown => self.stored,
        }
    }

    /// Comparing the value with another may walk a record product's fields in TLC's name
    /// order (`SetOfRcdsValue.equals`, `compareTo` and `member`), which canonical comparison
    /// does not follow: it is a set whose membership walks them, or one is anywhere inside it
    pub fn compares_record_fields(&self) -> bool {
        self.record_fields || self.deep_record_fields
    }

    /// The set lists in an order of its own, or some set inside it does
    pub fn has_unordered(&self) -> bool {
        self.listing == Listing::Unordered || self.deep_unordered
    }

    /// Whether the value `v`, held as these facts say, is or holds a set TLC lists in an order
    /// of its own: a Boolean, integer, string or model value holds none, and a record, tuple,
    /// function or sequence only the sets inside it
    pub fn holds_unordered(self, v: &Val) -> bool {
        self.element(v).is_some_and(|f| f.has_unordered())
    }

    /// Whether testing the members of a set held as these facts say in a set held as `target`
    /// says may enter a powerset with a member that holds a set TLC lists in an order of its
    /// own, whose members `SubsetValue.member` walks in that order where canonical evaluation
    /// walks them sorted
    pub fn tests_unordered_in(&self, target: &SetFacts) -> bool {
        target.has_subset() && self.deep_unordered
    }

    /// Whether testing membership in the value may enter a powerset
    pub fn has_subset(&self) -> bool {
        self.delegates.powersets != Powersets::None
    }

    /// What a membership test delegates to where its answer may differ from a comparison with
    /// the listed members, even for a filter in the state key: a powerset, whose test has a
    /// rule of its own, or a set with members the listing hides
    pub fn delegated_test(&self) -> Option<Delegates> {
        (self.may_be_lazy() && (self.has_subset() || self.hides())).then_some(self.delegates)
    }

    /// Whether TLC may hold the set lazily, and so test membership through other sets
    fn may_be_lazy(&self) -> bool {
        match self.class {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reducible => false,
            SetClass::Lazy(_) | SetClass::Unknown => true,
        }
    }

    /// Whether a test of the set may compare its candidate with members the listing hides
    fn hides(&self) -> bool {
        self.may_be_lazy() && self.delegates.own && self.delegates.shown != Shown::All
    }

    /// What is proven of the members a test of the set meets beside those it lists
    pub fn behind(&self) -> Behind {
        match self.hides() {
            true => self.delegates.behind,
            false => Behind::Listed,
        }
    }

    /// These facts of the value `v`: a Boolean, integer, string or model value holds no set,
    /// whatever value it was taken out of
    pub fn of_value(self, v: &Val) -> SetFacts {
        match v {
            Val::Canon(c) => match c.node() {
                Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => SetFacts::SCALAR,
                Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => self,
            },
            Val::Int(_) | Val::Atoms(_) => SetFacts::SCALAR,
            Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Lazy(_) => self,
        }
    }

    /// Facts covering a value built either way: TLC's class depends on an operand's
    pub fn either(&self, o: &SetFacts, sorts: &Sorts) -> SetFacts {
        SetFacts {
            class: SetClass::Unknown,
            ..self.join(o, sorts)
        }
    }

    /// Facts covering both evaluations
    pub fn join(&self, o: &SetFacts, sorts: &Sorts) -> SetFacts {
        SetFacts {
            class: self.class.join(o.class),
            listing: self.listing.join(o.listing),
            distinct: self.distinct.join(o.distinct),
            least: self.least.min(o.least),
            stored: self.stored.join(o.stored),
            repeats: self.repeats.join(o.repeats),
            enumerated: self.enumerated.join(o.enumerated),
            construction: self.construction.join(o.construction),
            record_fields: self.record_fields || o.record_fields,
            deep_record_fields: self.deep_record_fields || o.deep_record_fields,
            deep_unordered: self.deep_unordered || o.deep_unordered,
            unbuilt: self.unbuilt.or(o.unbuilt),
            delegates: self.delegates.join(o.delegates, sorts),
            members: self.members.join(o.members, sorts),
            keys: self.keys.join(o.keys),
        }
    }

    /// [`Self::join`] with the sorts hidden sets have settled ([`StateFacts::widen`])
    pub fn widen(&self, newer: &SetFacts, sorts: &Sorts) -> SetFacts {
        let joined = self.join(newer, sorts);
        SetFacts {
            delegates: joined.delegates.widened(self.delegates),
            members: Members {
                delegates: joined.members.delegates.widened(self.members.delegates),
                ..joined.members
            },
            ..joined
        }
    }
}

/// How a state variable's values read once the search explores a state, as every assignment
/// the search makes to it gave them, joined. TLC fingerprints a state before exploring it,
/// which may normalize enumerations, cache lazy listings and build functions in place, and
/// which object stands for a state depends on the path that reached it first: history the
/// analysis does not follow. So a value keeps its facts only where every assignment gave one
/// that reads the same whatever TLC did to it ([`Plain`]); any other reads as a value nothing
/// is known of, keeping only where membership may walk a record product's fields or enter a
/// powerset, and an operation whose answer depends on how TLC holds it declines. A lattice
/// of small height per variable but for the sorts of hidden members, which the solve widens
/// ([`StateFacts::widen`]), so its fixed point over it settles in a few walks
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct StateFacts {
    plain: Option<Plain>,
    /// As the assignments gave it, before TLC fingerprinted the state
    unbuilt: Unbuilt,
    record_fields: bool,
    deep_record_fields: bool,
    delegates: Delegates,
    members_record_fields: bool,
    members_delegates: Delegates,
}

/// A value that reads the same whether or not TLC normalized it: a set built as an
/// enumeration or an interval, or a record, tuple, function or sequence TLC built, listing
/// every set inside it canonically and holding no member lazily
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Plain {
    class: SetClass,
    keys: Keys,
    members_class: SetClass,
    members_keys: Keys,
    /// The entries past its members the value's own vector may hold: repeats a
    /// normalization would drop, which TLC may or may not have dropped since
    repeats: Count,
    /// The same, summed over the member sets
    members_repeats: Count,
}

impl Plain {
    /// The plain value `f` describes, none where what it reads depends on TLC's history
    fn of(f: &SetFacts) -> Option<Plain> {
        let set = f.class.reduces() == Some(true) && f.listing == Listing::Canonical;
        let built = f.class == SetClass::Unknown && matches!(f.keys, Keys::Listed { .. });
        let members = match f.members.class {
            SetClass::Enumerated | SetClass::Interval | SetClass::Reducible | SetClass::Unknown => {
                true
            }
            SetClass::Lazy(_) => false,
        };
        ((set || built) && members && !f.deep_unordered).then(|| Plain {
            class: f.class,
            keys: f.keys,
            members_class: f.members.class,
            members_keys: f.members.keys,
            repeats: f.excess(),
            members_repeats: f.members.repeats,
        })
    }

    fn join(self, o: Plain) -> Plain {
        Plain {
            class: self.class.join(o.class),
            keys: self.keys.join(o.keys),
            members_class: self.members_class.join(o.members_class),
            members_keys: self.members_keys.join(o.members_keys),
            repeats: self.repeats.join(o.repeats),
            members_repeats: self.members_repeats.join(o.members_repeats),
        }
    }
}

/// The entries past `least` members a vector of at most `stored` entries holds
fn excess(stored: Count, least: u64) -> Count {
    match stored {
        Count::AtMost(n) => Count::AtMost(n.saturating_sub(least)),
        Count::Unknown => Count::Unknown,
    }
}

impl StateFacts {
    /// What one assignment of a value held as `f` (settled to the value) says
    pub fn assigned(f: &SetFacts) -> StateFacts {
        StateFacts {
            plain: Plain::of(f),
            unbuilt: f.unbuilt,
            record_fields: f.record_fields,
            deep_record_fields: f.deep_record_fields,
            delegates: f.delegates,
            members_record_fields: f.members.record_fields,
            members_delegates: f.members.delegates,
        }
    }

    /// Facts covering both
    pub fn join(self, o: StateFacts, sorts: &Sorts) -> StateFacts {
        StateFacts {
            plain: self.plain.zip(o.plain).map(|(a, b)| a.join(b)),
            unbuilt: self.unbuilt.or(o.unbuilt),
            record_fields: self.record_fields || o.record_fields,
            deep_record_fields: self.deep_record_fields || o.deep_record_fields,
            delegates: self.delegates.join(o.delegates, sorts),
            members_record_fields: self.members_record_fields || o.members_record_fields,
            members_delegates: self.members_delegates.join(o.members_delegates, sorts),
        }
    }

    /// [`Self::join`] with the sorts hidden sets have settled: one `newer` still widens proves
    /// nothing, so the solve's fixed point is reached
    pub fn widen(self, newer: StateFacts, sorts: &Sorts) -> StateFacts {
        let joined = self.join(newer, sorts);
        StateFacts {
            delegates: joined.delegates.widened(self.delegates),
            members_delegates: joined.members_delegates.widened(self.members_delegates),
            ..joined
        }
    }

    /// The value `v` the variable holds in a state the search explores, once TLC has
    /// fingerprinted `of`
    pub fn explored(&self, v: &Val, of: Fingerprinted) -> SetFacts {
        let distinct = size(v);
        let unbuilt = match of {
            Fingerprinted::State => Unbuilt::NONE,
            Fingerprinted::View => self.unbuilt,
        };
        let Some(p) = self.plain else {
            return SetFacts {
                distinct,
                least: floor(v),
                record_fields: self.record_fields,
                deep_record_fields: self.deep_record_fields,
                delegates: self.delegates,
                members: Members {
                    record_fields: self.members_record_fields,
                    delegates: self.members_delegates,
                    ..Members::UNKNOWN
                },
                unbuilt,
                ..SetFacts::UNKNOWN
            }
            .of_value(v);
        };
        SetFacts {
            class: p.class,
            listing: Listing::Canonical,
            distinct,
            least: floor(v),
            stored: distinct.plus(p.repeats),
            repeats: p.repeats,
            // an enumeration or an interval lists each member once
            enumerated: distinct,
            construction: Count::ZERO,
            record_fields: self.record_fields,
            deep_record_fields: self.deep_record_fields,
            deep_unordered: false,
            unbuilt,
            delegates: self.delegates,
            members: Members {
                class: p.members_class,
                listing: Listing::Canonical,
                enumerated: member_sizes(v),
                stored: member_sizes(v).plus(p.members_repeats),
                repeats: p.members_repeats,
                record_fields: self.members_record_fields,
                delegates: self.members_delegates,
                keys: p.members_keys,
            },
            keys: p.keys,
        }
    }
}

/// The members `v` has, an upper bound for a set known by its size. It holds each member once,
/// so never more than there are values its members may be
fn size(v: &Val) -> Count {
    match v {
        Val::Canon(c) => match c.node() {
            Node::Set(xs) => Count::of(xs.len()),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Count::ZERO,
        },
        Val::Set { card, elem } => {
            let sized = (!card.open_hi).then(|| u64::try_from(card.hi.max(0)).unwrap_or(0));
            let values = elem.as_deref().map_or(Some(0), |values| values.count());
            match sized.into_iter().chain(values).min() {
                Some(n) => Count::AtMost(n),
                None => Count::Unknown,
            }
        }
        Val::Lazy(_) => Count::Unknown,
        Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => Count::ZERO,
    }
}

/// The members `v` surely has
fn floor(v: &Val) -> u64 {
    match v {
        Val::Canon(c) => match c.node() {
            Node::Set(xs) => u64::try_from(xs.len()).unwrap_or(u64::MAX),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => 0,
        },
        Val::Set { card, .. } => u64::try_from(card.min().max(0)).unwrap_or(0),
        Val::Lazy(_) | Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => 0,
    }
}

/// The members of the sets inside `v`: summed over a set's members, the largest of a record's
/// fields, a tuple's elements or a function's values, each of which a selection takes one of
fn member_sizes(v: &Val) -> Count {
    fn own(x: &CanonValue) -> Count {
        match x.node() {
            Node::Set(ys) => Count::of(ys.len()),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Count::ZERO,
        }
    }
    match v {
        Val::Canon(c) => match c.node() {
            Node::Set(xs) => xs.iter().fold(Count::ZERO, |n, x| n.plus(own(x))),
            Node::Seq(xs) => xs.iter().fold(Count::ZERO, |n, x| n.join(own(x))),
            Node::Rec(kv) => kv.iter().fold(Count::ZERO, |n, (_, x)| n.join(own(x))),
            Node::Fun(kv) => kv.iter().fold(Count::ZERO, |n, (_, x)| n.join(own(x))),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => Count::ZERO,
        },
        Val::Set { .. } | Val::Lazy(_) | Val::Seq { .. } | Val::Keyed(_) => Count::Unknown,
        Val::Int(_) | Val::Atoms(_) => Count::ZERO,
    }
}

/// Whether the members `xs` of a canonical set are those of some interval, the empty one
/// included
fn is_interval(xs: &[CanonValue]) -> bool {
    xs.iter().all(|x| matches!(x.node(), Node::Int(_)))
        && xs.windows(2).all(|w| match (w[0].node(), w[1].node()) {
            (Node::Int(a), Node::Int(b)) => i64::from(a) + 1 == i64::from(b),
            _ => false,
        })
}

/// Whether `v` is a set, of any form
pub(crate) fn is_set(v: &Val) -> bool {
    match v {
        Val::Canon(c) => matches!(c.node(), Node::Set(_)),
        Val::Set { .. } | Val::Lazy(_) => true,
        Val::Int(_) | Val::Seq { .. } | Val::Keyed(_) | Val::Atoms(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::super::domain::{Cover, Iv};
    use super::*;
    use std::rc::Rc;
    use warpspec_value::canon::{NameTable, OpError, Store, Tree, ops};

    /// Whether every vector TLC grows building a set held as `f` says stays within 10
    fn builds_within_ten(f: &SetFacts) -> bool {
        super::super::proof::constructed(Some(f), 10).is_ok()
    }

    fn ints(tree: &Tree, xs: &[i32]) -> Val {
        Val::Canon(ops::set::<_, OpError>(tree, xs.iter().map(|&i| tree.int(i)).collect()).unwrap())
    }

    /// A state variable assigned once from a value held as `f`, read back where the search
    /// explores the state
    fn state(f: &SetFacts, v: &Val) -> SetFacts {
        StateFacts::assigned(&f.settle(v)).explored(v, Fingerprinted::State)
    }

    #[test]
    fn transfers_charge_what_tlc_grows_its_vectors_to() {
        let tree = Tree::new(NameTable::new([]));
        let s8 = ints(&tree, &(0..8).collect::<Vec<_>>());
        // s \cup s of an 8-member interval copies 8 entries and adds none past the limit, but
        // a set of unknown class TLC may keep lazily, whose union walks entries nothing bounds
        let interval = SetFacts::interval(&s8);
        assert!(builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &interval,
            &interval,
            None,
            &s8
        )));
        let unknown = state(&SetFacts::UNKNOWN, &s8);
        let either = SetFacts::union(tree.sorts(), &unknown, &unknown, None, &s8);
        assert_eq!(either.class, SetClass::Unknown);
        assert_eq!(either.construction, Count::Unknown);
        assert!(!builds_within_ten(&either));
        // a map over 10 contexts stores 10 entries of one member: the union with {2} on the
        // left of it charges 11, past max(10, 10), while {2} on the left charges 2
        let ten = SetFacts::normalized(&ints(&tree, &(1..=10).collect::<Vec<_>>()));
        let one = ints(&tree, &[1]);
        let map = SetFacts::map(tree.sorts(), &[ten], &[], &one);
        let two = SetFacts::listed(tree.sorts(), 1, &[], &ints(&tree, &[2]));
        let both = ints(&tree, &[1, 2]);
        assert!(!builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &map,
            &two,
            None,
            &both
        )));
        assert!(builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &two,
            &map,
            None,
            &both
        )));
        // two lazy powersets of 8 members list 16 entries when something forces them
        let p = SetFacts::subset(&interval, None, &s8);
        let cup = SetFacts::union(tree.sorts(), &p, &p, None, &s8);
        assert_eq!(cup.class, SetClass::Lazy(LazyForm::Union));
        assert_eq!(cup.listing, Listing::Unordered);
        assert_eq!(cup.construction, Count::AtMost(16));
        assert!(!builds_within_ten(&cup));
        // keeping every entry of that union in a filter, `\cap` or `\` charges the same 16
        assert_eq!(
            SetFacts::filter(tree.sorts(), &cup, None, &s8).construction,
            Count::AtMost(16)
        );
        assert_eq!(
            SetFacts::intersect(tree.sorts(), &cup, &p, None, &s8).construction,
            Count::AtMost(16)
        );
        assert_eq!(
            SetFacts::difference(tree.sorts(), &cup, &two, None, &s8).construction,
            Count::AtMost(16)
        );
        // the literal itself is preallocated
        assert!(builds_within_ten(&SetFacts::listed(
            tree.sorts(),
            12,
            &[],
            &s8
        )));
    }

    #[test]
    fn receivers_and_members_keep_the_entries_tlc_stored() {
        let tree = Tree::new(NameTable::new([]));
        let ten = SetFacts::normalized(&ints(&tree, &(1..=10).collect::<Vec<_>>()));
        let one = ints(&tree, &[1]);
        let both = ints(&tree, &[1, 2]);
        let two = SetFacts::listed(tree.sorts(), 1, &[], &ints(&tree, &[2]));
        // {1 : i \in 1..10} stores 10 entries of one member
        let map = SetFacts::map(tree.sorts(), &[ten], &[], &one);
        // an empty receiver of any class hands back the map itself, so \cup {2} adds an 11th
        let empty = state(&SetFacts::UNKNOWN, &ints(&tree, &[]));
        let handed = SetFacts::union(tree.sorts(), &empty, &map, None, &one);
        assert_eq!(handed.stored, Count::AtMost(10));
        assert!(!builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &handed,
            &two,
            None,
            &both
        )));
        // an eager \cap keeps every entry of its receiver it admits, repeats included
        let cap = SetFacts::intersect(
            tree.sorts(),
            &map,
            &SetFacts::listed(tree.sorts(), 1, &[], &one),
            None,
            &one,
        );
        assert_eq!(cap.stored, Count::AtMost(10));
        assert!(!builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &cap,
            &two,
            None,
            &both
        )));
        // a member of an enumeration is held as its operand was built: a lazy union of two
        // powersets enumerates its 16 entries, repeats included
        let s8 = ints(&tree, &(0..8).collect::<Vec<_>>());
        let p = SetFacts::subset(&SetFacts::interval(&s8), None, &s8);
        let cup = SetFacts::union(tree.sorts(), &p, &p, None, &s8);
        let Val::Canon(member) = &s8 else {
            panic!("a canonical set")
        };
        let outer = Val::Canon(ops::set::<_, OpError>(&tree, vec![member.clone()]).unwrap());
        let taken = SetFacts::listed(tree.sorts(), 1, &[cup], &outer).taken();
        assert_eq!(taken.class, SetClass::Lazy(LazyForm::Union));
        assert_eq!(taken.listing, Listing::Unordered);
        assert_eq!(taken.enumerated, Count::AtMost(16));
        // held in a state, how that member lists depends on what TLC did to it since, so
        // nothing is known of its class, its listing or the entries walking it meets
        let held = state(&SetFacts::listed(tree.sorts(), 1, &[cup], &outer), &outer)
            .taken()
            .settle(&s8);
        assert_eq!(held.class, SetClass::Unknown);
        assert_eq!(held.listing, Listing::Unordered);
        assert_eq!(held.enumerated, Count::Unknown);
        assert!(!builds_within_ten(&SetFacts::filter(
            tree.sorts(),
            &held,
            None,
            &s8
        )));
        // of a value nothing is known of, nothing is known of its parts either
        let unknown = SetFacts::UNKNOWN.taken();
        assert_eq!(unknown.class, SetClass::Unknown);
        assert_eq!(unknown.listing, Listing::Unordered);
        assert!(unknown.record_fields);
    }

    /// `UNION {s, t}` of two state variables assigned enumerations is computed at once, whose
    /// filter runs its predicate on every member; `UNION` of sets nothing is known of may be
    /// either
    #[test]
    fn explored_enumerations_flatten_at_once() {
        let tree = Tree::new(NameTable::new([]));
        let s = ints(&tree, &[1, 2]);
        let t = ints(&tree, &[2, 3]);
        let (Val::Canon(sc), Val::Canon(tc)) = (&s, &t) else {
            panic!("canonical sets")
        };
        let outer =
            Val::Canon(ops::set::<_, OpError>(&tree, vec![sc.clone(), tc.clone()]).unwrap());
        let held = |v: &Val| state(&SetFacts::listed(tree.sorts(), 2, &[], v), v);
        let pair = SetFacts::listed(tree.sorts(), 2, &[held(&s), held(&t)], &outer);
        let flat = SetFacts::flatten(tree.sorts(), &pair, &ints(&tree, &[1, 2, 3]));
        assert_eq!(flat.class, SetClass::Enumerated);
        let unknown = state(&SetFacts::UNKNOWN, &s);
        let pair = SetFacts::listed(tree.sorts(), 2, &[unknown, held(&t)], &outer);
        assert_eq!(
            SetFacts::flatten(tree.sorts(), &pair, &ints(&tree, &[1, 2, 3])).class,
            SetClass::Unknown
        );
    }

    /// An eager `UNION` of enumerations of intervals still sums every member's entries, as
    /// the lazy one does
    #[test]
    fn a_union_counts_both_operands_members() {
        let tree = Tree::new(NameTable::new([]));
        let six = ints(&tree, &(1..=6).collect::<Vec<_>>());
        let seven = ints(&tree, &(2..=7).collect::<Vec<_>>());
        let (Val::Canon(a), Val::Canon(b)) = (&six, &seven) else {
            panic!("canonical sets")
        };
        let one =
            |c: &CanonValue| Val::Canon(ops::set::<_, OpError>(&tree, vec![c.clone()]).unwrap());
        let (oa, ob) = (one(a), one(b));
        let left = SetFacts::listed(tree.sorts(), 1, &[SetFacts::interval(&six)], &oa);
        let right = SetFacts::listed(tree.sorts(), 1, &[SetFacts::interval(&seven)], &ob);
        let both = Val::Canon(ops::set::<_, OpError>(&tree, vec![a.clone(), b.clone()]).unwrap());
        let cup = SetFacts::union(tree.sorts(), &left, &right, None, &both);
        assert_eq!(cup.class, SetClass::Enumerated);
        assert_eq!(cup.members.enumerated, Count::AtMost(12));
        let flat = SetFacts::flatten(
            tree.sorts(),
            &cup,
            &ints(&tree, &(1..=7).collect::<Vec<_>>()),
        );
        assert_eq!(flat.construction, Count::AtMost(12));
        assert!(!builds_within_ten(&flat));
    }

    /// A record product keeps walking its fields wherever it sits: as a state variable, as a
    /// field of one, or as an empty set. Held in a state, its class is not followed
    #[test]
    fn record_products_walk_their_fields_however_deep() {
        let tree = Tree::new(NameTable::new([]));
        let empty = ints(&tree, &[]);
        let product = SetFacts::record_product(
            tree.sorts(),
            &[SetFacts::listed(tree.sorts(), 1, &[], &empty)],
            &empty,
        );
        let s = state(&product, &empty);
        assert!(s.record_fields);
        assert_eq!(s.class, SetClass::Unknown);
        let r = SetFacts::built(tree.sorts(), &[product]);
        assert!(r.deep_record_fields);
        let Val::Canon(e) = &empty else {
            panic!("a canonical set")
        };
        let rec = Val::Canon(tree.seq(vec![e.clone()]).unwrap());
        let field = state(&r, &rec).taken();
        assert!(field.record_fields);
        assert_eq!(field.class, SetClass::Unknown);
        // a field of a record built in the same step keeps its operation's class
        let fresh = r.taken();
        assert!(fresh.record_fields);
        assert_eq!(fresh.listing, Listing::Unordered);
        // a scalar holds no set
        assert!(!SetFacts::plain(&Val::Canon(tree.int(0))).deep_record_fields);
        assert!(SetFacts::plain(&empty).record_fields);
    }

    /// A state set built with repeats may still hold them when the search explores it, as
    /// nothing follows whether TLC normalized it: a receiver of an eager `\cup` copies them
    #[test]
    fn an_explored_enumeration_keeps_the_repeats_it_was_built_with() {
        let tree = Tree::new(NameTable::new([]));
        let both = ints(&tree, &[1, 2]);
        // {1, 1, 2} stores three entries of two members
        let held = state(&SetFacts::listed(tree.sorts(), 3, &[], &both), &both);
        assert_eq!(held.class, SetClass::Enumerated);
        assert_eq!(held.listing, Listing::Canonical);
        assert_eq!(held.stored, Count::AtMost(3));
        let nine = ints(&tree, &(3..=11).collect::<Vec<_>>());
        let added = SetFacts::listed(tree.sorts(), 9, &[], &nine);
        let all = ints(&tree, &(1..=11).collect::<Vec<_>>());
        assert_eq!(
            SetFacts::union(tree.sorts(), &held, &added, None, &all).construction,
            Count::AtMost(12)
        );
        // the same set built with no repeat copies its two members
        let plain = state(&SetFacts::listed(tree.sorts(), 2, &[], &both), &both);
        assert_eq!(plain.stored, Count::AtMost(2));
    }

    /// A part taken out of a function whose values differ in size stores no more than its own
    /// members where none repeats, so moving members between two values of a function gives
    /// the same facts however often a step does it
    #[test]
    fn members_moved_between_parts_gain_no_repeats() {
        let tree = Tree::new(NameTable::new([]));
        let sorts = tree.sorts();
        let (none, all) = (ints(&tree, &[]), ints(&tree, &[1, 2, 3]));
        let set = |v: &Val| SetFacts::normalized(v).settle(v);
        let f = SetFacts::built(sorts, &[set(&all), set(&none)]);
        assert_eq!(f.members.stored, Count::AtMost(3));
        let west = f.taken().settle(&none);
        assert_eq!(west.stored, Count::ZERO);
        let one = ints(&tree, &[1]);
        let moved = SetFacts::union(sorts, &west, &set(&one), None, &one);
        let kept = ints(&tree, &[2, 3]);
        let east = SetFacts::difference(sorts, &f.taken().settle(&all), &set(&one), None, &kept);
        let next = SetFacts::built(
            sorts,
            &[moved.element(&one).unwrap(), east.element(&kept).unwrap()],
        );
        assert_eq!(next.members.repeats, Count::ZERO);
    }

    /// Joining members keeps each one's repeats rather than reading them off the joined
    /// bounds, which may come from different members
    #[test]
    fn joined_members_keep_the_repeats_of_each() {
        let sorts = Sorts::new();
        let repeating = Members {
            enumerated: Count::AtMost(1),
            stored: Count::AtMost(10),
            repeats: Count::AtMost(9),
            ..Members::NONE
        };
        let distinct = Members {
            enumerated: Count::AtMost(9),
            stored: Count::AtMost(9),
            repeats: Count::ZERO,
            ..Members::NONE
        };
        let joined = repeating.join(distinct, &sorts);
        assert_eq!(joined.stored, Count::AtMost(10));
        assert_eq!(joined.enumerated, Count::AtMost(9));
        assert_eq!(joined.repeats, Count::AtMost(9));
        assert_eq!(distinct.join(repeating, &sorts).repeats, Count::AtMost(9));
    }

    /// A member's repeats come from the entries it stores past the distinct members it surely
    /// holds, never from an upper bound on what walking it meets: `{x, ..., x}` of ten entries
    /// may hold one member, so a record holding it keeps nine repeats, and its field
    /// projected into another record keeps at least as many
    #[test]
    fn a_member_repeats_past_the_members_it_surely_holds() {
        let tree = Tree::new(NameTable::new([]));
        // ten entries of a set between one and ten members, which may all be one member
        let xs = Val::Set {
            card: Iv::closed(1, 10),
            elem: Some(Rc::new(Cover::Int(Iv::closed(1, 10)))),
        };
        let a = SetFacts::listed(tree.sorts(), 10, &[], &xs);
        assert_eq!(a.enumerated, Count::AtMost(10));
        assert_eq!(a.least, 1);
        let nine = ints(&tree, &(1..=9).collect::<Vec<_>>());
        let b = SetFacts::interval(&nine);
        // r == [a |-> {x, ..., x}, b |-> 1..9]
        let r = SetFacts::built(
            tree.sorts(),
            &[a.element(&xs).unwrap(), b.element(&nine).unwrap()],
        );
        assert_eq!(r.members.stored, Count::AtMost(10));
        assert_eq!(r.members.repeats, Count::AtMost(9));
        // s == [c |-> r.a], whose field may be either of r's
        let field = r.taken();
        let s = SetFacts::built(tree.sorts(), &[field.element(&xs).unwrap()]);
        assert_eq!(s.members.stored, Count::AtMost(10));
        assert!(matches!(s.members.repeats, Count::AtMost(n) if n >= 9));
        assert!(!builds_within_ten(&SetFacts::union(
            tree.sorts(),
            &s.taken(),
            &SetFacts::listed(tree.sorts(), 1, &[], &ints(&tree, &[11])),
            None,
            &ints(&tree, &[1, 11])
        )));
    }

    /// A configured constant is held as startup admitted it: a tuple or record keeps its keys,
    /// so `DOMAIN C` is its names TLC normalized, while a set stays a normalized enumeration
    #[test]
    fn a_configured_constant_keeps_its_listed_keys() {
        let tree = Tree::new(NameTable::new([]));
        let s3 = ints(&tree, &[1, 2, 3]);
        let Val::Canon(c3) = &s3 else {
            panic!("a canonical set")
        };
        let rec = tree.seq(vec![c3.clone(), tree.int(7)]).unwrap();
        let admitted = SetFacts::admitted(tree.sorts(), &rec);
        assert_eq!(admitted.keys, Keys::BUILT);
        let keys = ints(&tree, &[1, 2]);
        let domain = admitted.domain(&keys);
        assert_eq!(domain.listing, Listing::Canonical);
        assert_eq!(domain.stored, Count::AtMost(2));
        assert_eq!(domain.least, 2);
        // the facts the constant had before kept no keys, so its domain was unknown
        let before = SetFacts::normalized(&Val::Canon(rec.clone()));
        assert_eq!(before.keys, Keys::Unknown);
        assert_eq!(before.domain(&keys).listing, Listing::Unordered);
        // a configured set lists canonically, each entry once
        let set = SetFacts::admitted(tree.sorts(), c3);
        assert_eq!(set.class, SetClass::Reducible);
        assert_eq!(set.listing, Listing::Canonical);
        assert_eq!((set.stored, set.least), (Count::AtMost(3), 3));
    }

    /// A bag that gains and loses keys: each step builds a function over the domain of the one
    /// a state holds, whether or not TLC has built or fingerprinted that one, and TLC keeps
    /// listing every domain at once with each key in it once
    #[test]
    fn a_domain_built_from_a_domain_still_lists_each_key_once() {
        let tree = Tree::new(NameTable::new([]));
        let key = SetFacts::listed(tree.sorts(), 1, &[], &ints(&tree, &[7]));
        let one = ints(&tree, &[7]);
        // [k \in {7} |-> 0], and what a later state reads of it
        let built = SetFacts::lambda(tree.sorts(), Some(&key), &[key], &[]);
        assert_eq!(built.keys, Keys::BUILT);
        let g = ops::function::<_, OpError>(&tree, vec![(tree.int(7), tree.int(0))]).unwrap();
        let held = state(&built, &Val::Canon(g));
        let domain = held.domain(&one);
        assert_eq!(domain.class, SetClass::Reducible);
        assert_eq!((domain.stored, domain.least), (Count::AtMost(1), 1));

        // DOMAIN f \cup {9} and DOMAIN f \ {7}
        let nine = SetFacts::listed(tree.sorts(), 1, &[], &ints(&tree, &[9]));
        let two = ints(&tree, &[7, 9]);
        let grown = SetFacts::union(tree.sorts(), &domain, &nine, None, &two).settle(&two);
        assert_eq!(grown.class, SetClass::Enumerated);
        let none = ints(&tree, &[]);
        let shrunk = SetFacts::difference(tree.sorts(), &domain, &key, None, &none).settle(&none);
        for bound in [grown, shrunk] {
            let f = SetFacts::lambda(tree.sorts(), Some(&bound), &[bound], &[]);
            assert_eq!(f.keys, Keys::BUILT);
        }

        // facts joined over both evaluations no longer say so
        let joined = grown.join(&shrunk, tree.sorts());
        assert_eq!(
            SetFacts::lambda(tree.sorts(), Some(&joined), &[joined], &[]).keys,
            Keys::Unknown
        );
        // nor does a bound set that may list a key twice, {7, 7}
        let twice = SetFacts::listed(tree.sorts(), 2, &[], &one);
        assert_eq!(
            SetFacts::lambda(tree.sorts(), Some(&twice), &[twice], &[]).keys,
            Keys::Unknown
        );
    }

    /// Members record one level: a part of a member, or a member of a member, is a value
    /// nothing is known of, so every bound on it fails closed
    #[test]
    fn a_part_of_a_member_fails_closed() {
        let tree = Tree::new(NameTable::new([]));
        let s3 = ints(&tree, &[1, 2, 3]);
        let Val::Canon(c3) = &s3 else {
            panic!("a canonical set")
        };
        let rec = tree.seq(vec![c3.clone()]).unwrap();
        let outer = Val::Canon(ops::set::<_, OpError>(&tree, vec![rec.clone()]).unwrap());
        let r = SetFacts::built(tree.sorts(), &[SetFacts::interval(&s3)]);
        let set = SetFacts::listed(
            tree.sorts(),
            1,
            &[r.element(&Val::Canon(rec)).unwrap()],
            &outer,
        );
        let part = set.taken().taken();
        assert_eq!(part.class, SetClass::Unknown);
        assert_eq!(part.enumerated, Count::Unknown);
        assert_eq!(part.stored, Count::Unknown);
        assert!(!builds_within_ten(&SetFacts::filter(
            tree.sorts(),
            &part,
            None,
            &s3
        )));
    }
}
