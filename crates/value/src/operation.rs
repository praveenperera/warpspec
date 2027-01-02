//! What TLC's function and set objects do with an operation, told from the object's class
//! and not from the value it stands for
//!
//! Two equal values can answer one operation differently: `[i \in 1..2 |-> 0]`, `<<0, 0>>` and
//! `[i \in {1, 2} |-> 0]` are equal, and `EXCEPT` at a model value fails on the first two and
//! leaves the third as it is. Each rule here names the class it reads, so an evaluator that
//! compares canonical values must ask [`GraphDomain::agree_at`] before it lets equality answer
//! in TLC's place.
//!
//! | Question | Rule |
//! |---|---|
//! | How a lambda's bounds meet its argument | [`Binder::meet`] |
//! | Which argument a receiver rejects before any lookup | [`FcnKind::refuses`] |
//! | Which keys a lookup visits, and how it compares them | [`LookupStrategy`] |
//! | What a key outside the domain does | [`Access::outside`] |
//! | What `DOMAIN` reads, and whether it sorts the function | [`FcnKind::domain_read`] |
//! | Whether an operation sorts a set enumeration | [`SetUse::sorts`] |
//!
//! Kinds that do not compare are [`crate::kind::clash`]'s, and the most entries a growing
//! vector holds are [`crate::entries::Allocation`]'s. Every rule is TLC's bytecode's
//! (`FcnRcdValue`, `FcnLambdaValue`, `TupleValue`, `RecordValue`, `SetEnumValue`).

use std::cmp::Ordering;

use crate::kind::Top;

/// One bound of a function's definition
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bound {
    /// `x, y \in S`: this many names, each a key of its own
    Names(usize),
    /// `<<x, y>> \in S`: one key, a tuple of this many parts
    Pattern(usize),
}

impl Bound {
    /// How many keys the bound binds
    pub const fn keys(self) -> usize {
        match self {
            Self::Names(n) => n,
            Self::Pattern(_) => 1,
        }
    }
}

/// How a function's definition binds the argument it is applied to (`FcnParams`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binder {
    /// `[x \in S |-> e]`: the argument is the key
    Single,
    /// `[<<x, y>> \in S |-> e]`: the argument is the key, then taken apart
    Pattern {
        /// The names of the pattern
        names: usize,
    },
    /// `[x \in S, y \in T |-> e]`: the argument is a tuple of keys, and the domain a product
    Grouped {
        /// The keys of all bounds together
        keys: usize,
    },
}

/// What a binder makes of an argument
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Meeting {
    /// The bound's set is asked for the argument itself
    Whole,
    /// The argument's parts are bound one by one. Under [`Binder::Pattern`] the bound's set was
    /// asked for the whole argument first
    Parts,
    /// The argument is no tuple, which TLC raises an error for
    NotTuple,
    /// The argument is a tuple of another length than the pattern, so TLC finds no value
    Outside,
    /// A tuple of another length than the grouped keys. TLC reads a prefix of a longer one
    /// unless it has converted the function, and a shorter one runs off the end of an array
    Uncertain,
}

impl Binder {
    /// The binder of a definition with `bounds`, as `FcnParams.length()` counts its keys
    pub fn of(bounds: &[Bound]) -> Self {
        match bounds {
            [Bound::Names(1)] => Self::Single,
            [Bound::Pattern(names)] => Self::Pattern { names: *names },
            _ => Self::Grouped {
                keys: bounds.iter().map(|b| b.keys()).sum(),
            },
        }
    }

    /// How the argument meets the binder, `arity` being its length where it converts to a tuple
    pub const fn meet(self, arity: Option<usize>) -> Meeting {
        match (self, arity) {
            (Self::Single, _) => Meeting::Whole,
            (Self::Pattern { .. } | Self::Grouped { .. }, None) => Meeting::NotTuple,
            (Self::Pattern { names }, Some(n)) if n != names => Meeting::Outside,
            (Self::Grouped { keys }, Some(n)) if n != keys => Meeting::Uncertain,
            (Self::Pattern { .. } | Self::Grouped { .. }, Some(_)) => Meeting::Parts,
        }
    }

    /// Whether `DOMAIN` is the bound's own set, rather than a product TLC builds of the bounds
    pub const fn keeps_domain(self) -> bool {
        match self {
            Self::Single | Self::Pattern { .. } => true,
            Self::Grouped { .. } => false,
        }
    }
}

/// The Java class that receives equality, comparison and conversion calls
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FcnKind {
    /// `TupleValue`: `toTuple()` always succeeds, `toRcd()` only when empty
    Tuple,
    /// `RecordValue`: `equals` and `compareTo` convert the other operand with `toRcd()` first
    Record,
    /// `FcnRcdValue` with an interval domain: `toRcd()` fails even when empty
    IntervalFcn,
    /// `FcnRcdValue` with an explicit key array
    DomainFcn,
}

/// Why a receiver rejects an argument by its kind, before any lookup and even when empty
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeyRefusal {
    /// A tuple takes only an integer
    TupleIndex,
    /// A record takes only a string
    RecordField,
    /// A function on an interval takes only an integer
    IntervalArgument,
}

impl KeyRefusal {
    /// What TLC says it attempted, which the argument follows
    pub const fn attempted(self) -> &'static str {
        match self {
            Self::TupleIndex => "access tuple at a non integral index:",
            Self::RecordField => "access record by a non-string argument:",
            Self::IntervalArgument => {
                "apply function with integer domain to the non-integer argument"
            }
        }
    }
}

/// What `DOMAIN` reads of a built function
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DomainRead {
    /// An interval, whatever the function holds
    Interval,
    /// The keys, after the function is sorted in place for every alias of it
    Sorted,
    /// A sorted copy of the field names, the record staying as written
    Copied,
}

impl FcnKind {
    /// Why a receiver of this class rejects an argument of kind `key`, or none where it
    /// compares the argument with its keys
    #[inline]
    pub const fn refuses(self, key: Top) -> Option<KeyRefusal> {
        match (self, key) {
            (Self::Tuple | Self::IntervalFcn, Top::Int) | (Self::Record, Top::Str) => None,
            (Self::Tuple, _) => Some(KeyRefusal::TupleIndex),
            (Self::Record, _) => Some(KeyRefusal::RecordField),
            (Self::IntervalFcn, _) => Some(KeyRefusal::IntervalArgument),
            (Self::DomainFcn, _) => None,
        }
    }

    /// What `DOMAIN` reads
    #[inline]
    pub const fn domain_read(self) -> DomainRead {
        match self {
            Self::Tuple | Self::IntervalFcn => DomainRead::Interval,
            Self::Record => DomainRead::Copied,
            Self::DomainFcn => DomainRead::Sorted,
        }
    }

    /// Whether the class holds a domain `1..n` or `a..b` by its bounds, so that comparing it with
    /// a listed domain of the same size takes only integers
    #[inline]
    pub const fn on_interval(self) -> bool {
        match self {
            Self::Tuple | Self::IntervalFcn => true,
            Self::Record | Self::DomainFcn => false,
        }
    }

    /// Whether `equals` and `compareTo` of this class fail on a function of class `arg` with
    /// this domain before they compare sizes. `RecordValue` converts the argument with
    /// `toRcd()`; the others take any function, by `toTuple()` or `toFcnRcd()`
    #[inline]
    pub const fn refuses_function(self, arg: FcnKind, domain: GraphDomain) -> bool {
        match self {
            Self::Record => {
                !arg.converts_to_record()
                    || !matches!(domain, GraphDomain::Empty | GraphDomain::Fields)
            }
            Self::Tuple | Self::IntervalFcn | Self::DomainFcn => false,
        }
    }

    /// Whether `toRcd()` succeeds on a function of this class whose keys are all strings, which
    /// those of an empty function are
    #[inline]
    pub const fn converts_to_record(self) -> bool {
        match self {
            Self::Tuple | Self::Record | Self::DomainFcn => true,
            Self::IntervalFcn => false,
        }
    }
}

/// An operation that looks up one key
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Access {
    /// `f[k]`
    Apply,
    /// `[f EXCEPT ![k] = e]`
    Except,
}

/// What a lookup makes of a key outside the domain
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outside {
    /// TLC raises an error
    Fault,
    /// TLC warns and keeps the function
    Unchanged,
}

impl Access {
    /// What a key outside the domain does. A key the receiver [refuses](FcnKind::refuses)
    /// fails under either operation
    pub const fn outside(self) -> Outside {
        match self {
            Self::Apply => Outside::Fault,
            Self::Except => Outside::Unchanged,
        }
    }
}

/// The domain of a canonical graph, all a value tells of the class TLC holds it in
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GraphDomain {
    /// No keys: a tuple, or a function on an empty interval or set. An empty `RecordValue`, which
    /// only a Java module builds, has no canonical form
    Empty,
    /// `1..n`: a tuple, or a function on that interval or on its members
    Sequence,
    /// Names: a record, or a function on strings
    Fields,
    /// Consecutive integers from another start: a function on the interval or its members
    Integers,
    /// Any other keys, which only a function on a listed set has
    Listed,
}

impl GraphDomain {
    /// The classes TLC may hold a function with this domain in
    pub const fn kinds(self) -> &'static [FcnKind] {
        match self {
            Self::Empty | Self::Sequence => {
                &[FcnKind::Tuple, FcnKind::IntervalFcn, FcnKind::DomainFcn]
            }
            Self::Fields => &[FcnKind::Record, FcnKind::DomainFcn],
            Self::Integers => &[FcnKind::IntervalFcn, FcnKind::DomainFcn],
            Self::Listed => &[FcnKind::DomainFcn],
        }
    }

    /// Whether looking up a key of kind `key` has one outcome in every class TLC may hold the
    /// function in: no class refuses the key, or every other one fails comparing it too
    pub fn agree_at(self, key: Top) -> bool {
        if self.kinds().iter().all(|kind| kind.refuses(key).is_none()) {
            return true;
        }
        let keys = match self {
            Self::Empty | Self::Listed => return false,
            Self::Sequence | Self::Integers => Top::Int,
            Self::Fields => Top::Str,
        };
        crate::clash(keys, key) == Some(crate::Clash::Error)
    }
}

/// Which classes TLC may hold the functions of an operation's operands in, where a canonical
/// value leaves more than one
///
/// Each field starts at whatever TLC allows, and a caller that proves the operands hold no
/// function of a class takes it away
#[expect(
    clippy::struct_excessive_bools,
    reason = "each class is ruled out on its own, and callers name the ones they rule out"
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Held {
    /// Whether a function on `1..n`, the empty one included, may be a `TupleValue`
    pub tuples: bool,
    /// Whether a function on strings may be a `RecordValue`
    pub records: bool,
    /// Whether a function on strings may be an `FcnRcdValue`, as `[x \in S |-> e]` builds
    pub functions_on_strings: bool,
    /// Whether a function may be an `FcnRcdValue` on an interval, the empty one included
    pub functions_on_intervals: bool,
    /// Whether a nonempty sequence may be an `FcnRcdValue`, on an interval or a listed domain
    pub functions_on_indices: bool,
    /// Whether the empty function or one with an integer key may be an `FcnRcdValue` on a
    /// domain that is no interval
    pub functions_on_lists: bool,
    /// Whether a set may be one TLC has not listed, such as `S \X T`. It compares two of those
    /// by their parts, which can fail where their members differ and differ where those fail
    pub unlisted: bool,
    /// Whether a function may hold its keys out of order, as `@@` leaves them, or as TLC
    /// enumerates a union it has not listed for the domain of `[x \in S |-> e]`
    pub disordered: bool,
    /// Whether a set of integers may be an interval, whose union with other sets TLC lists only
    /// when it is asked for its members
    pub intervals: bool,
}

impl Held {
    /// Every class
    pub const ANY: Held = Held {
        tuples: true,
        records: true,
        functions_on_strings: true,
        functions_on_intervals: true,
        functions_on_indices: true,
        functions_on_lists: true,
        unlisted: true,
        disordered: true,
        intervals: true,
    };

    /// What holds of values without functions or sets
    pub const NONE: Held = Held::from_bits(0);

    /// The facts as the bits of a word, which [`Held::from_bits`] reads
    pub const fn bits(self) -> u32 {
        self.records as u32
            | (self.functions_on_strings as u32) << 1
            | (self.functions_on_intervals as u32) << 2
            | (self.functions_on_indices as u32) << 3
            | (self.tuples as u32) << 4
            | (self.functions_on_lists as u32) << 5
            | (self.unlisted as u32) << 6
            | (self.disordered as u32) << 7
            | (self.intervals as u32) << 8
    }

    /// The facts [`Held::bits`] gave as `bits`
    pub const fn from_bits(bits: u32) -> Self {
        Held {
            records: bits & 1 != 0,
            functions_on_strings: bits & 2 != 0,
            functions_on_intervals: bits & 4 != 0,
            functions_on_indices: bits & 8 != 0,
            tuples: bits & 16 != 0,
            functions_on_lists: bits & 32 != 0,
            unlisted: bits & 64 != 0,
            disordered: bits & 128 != 0,
            intervals: bits & 256 != 0,
        }
    }

    /// What holds of the operands these facts hold of and of those `o` does
    #[must_use]
    pub const fn join(self, o: Self) -> Self {
        Self::from_bits(self.bits() | o.bits())
    }

    /// Whether a function with this domain may be of class `kind`. Every class may hold it where
    /// the facts leave none, as then there is no such function
    pub const fn admits(self, kind: FcnKind, domain: GraphDomain) -> bool {
        self.leaves(kind, domain) || {
            let kinds = domain.kinds();
            let mut i = 0;
            while i < kinds.len() {
                if self.leaves(kinds[i], domain) {
                    return false;
                }
                i += 1;
            }
            true
        }
    }

    const fn leaves(self, kind: FcnKind, domain: GraphDomain) -> bool {
        let indices = self.functions_on_indices || !matches!(domain, GraphDomain::Sequence);
        match (kind, domain) {
            (FcnKind::Tuple, _) => self.tuples,
            (FcnKind::Record, _) => self.records,
            (FcnKind::IntervalFcn, _) => self.functions_on_intervals && indices,
            (FcnKind::DomainFcn, GraphDomain::Fields) => self.functions_on_strings,
            (FcnKind::DomainFcn, GraphDomain::Listed) => true,
            (
                FcnKind::DomainFcn,
                GraphDomain::Empty | GraphDomain::Sequence | GraphDomain::Integers,
            ) => self.functions_on_lists && indices,
        }
    }
}

/// What is known about the order of a function graph's domain, independent of its layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DomainOrder {
    /// TLC holds the domain normalized and the storage order was checked against TLC's
    /// comparisons
    Normalized,
    /// TLC still holds the construction order, and normalizing it succeeds
    Insertion,
    /// Normalizing the construction order raises a deferred comparison error
    Failed,
    /// The keys came from a domain TLC normalized, but no comparison checked the layout
    Unchecked,
}

/// `FcnRcdValue.selectBinarySearch` searches linearly below this many keys
pub const LINEAR_SEARCH_THRESHOLD: usize = 32;

/// How `FcnRcdValue.select` visits a domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LookupStrategy {
    /// `selectLinearSearch`: `domain[i].equals(arg)` in the order held until the first match
    Linear,
    /// `Arrays.binarySearch` with `domain[mid].compareTo(arg)`, then `domain[mid].equals(arg)`
    Binary,
}

/// The keys a lookup visits, each the receiver of its comparison with the argument
pub trait Keys {
    /// Why a comparison or visit gave no answer
    type Error;

    /// Called once before each key is compared
    fn visit(&mut self) -> Result<(), Self::Error>;

    /// `domain[i].equals(arg)`
    fn equals(&mut self, i: usize) -> Result<bool, Self::Error>;

    /// `domain[i].compareTo(arg)`
    fn compare(&mut self, i: usize) -> Result<Ordering, Self::Error>;
}

impl LookupStrategy {
    /// The strategy TLC takes for `len` keys whose order is `order`: binary search only on a
    /// normalized domain of at least [`LINEAR_SEARCH_THRESHOLD`] keys
    #[inline]
    pub const fn of(len: usize, order: DomainOrder) -> Self {
        match order {
            DomainOrder::Normalized | DomainOrder::Unchecked if len >= LINEAR_SEARCH_THRESHOLD => {
                Self::Binary
            }
            DomainOrder::Normalized
            | DomainOrder::Unchecked
            | DomainOrder::Insertion
            | DomainOrder::Failed => Self::Linear,
        }
    }

    /// The position among `len` keys, in the order TLC holds them, that `select` finds
    #[inline]
    pub fn find<K: Keys>(self, len: usize, keys: &mut K) -> Result<Option<usize>, K::Error> {
        match self {
            Self::Linear => {
                for i in 0..len {
                    keys.visit()?;
                    if keys.equals(i)? {
                        return Ok(Some(i));
                    }
                }
                Ok(None)
            }
            Self::Binary => {
                let (mut lo, mut hi) = (0, len);
                while lo < hi {
                    keys.visit()?;
                    // Arrays.binarySearch keeps an inclusive upper bound
                    let mid = lo + (hi - lo - 1) / 2;
                    match keys.compare(mid)? {
                        Ordering::Less => lo = mid + 1,
                        Ordering::Greater => hi = mid,
                        Ordering::Equal => return Ok(keys.equals(mid)?.then_some(mid)),
                    }
                }
                Ok(None)
            }
        }
    }
}

/// An operation that meets a `SetEnumValue`, which holds its members as written, repeats
/// included, until something sorts them in place for every alias
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetUse {
    /// `x \in S`
    Member,
    /// The left operand of `\cap` or `\`, whose result keeps the order and the repeats
    Operand,
    /// `elements()`, which a quantifier, a map or a filter walks
    Walk,
    /// `size()`
    Size,
    /// `equals` or `compareTo`, on either side
    Compare,
    /// `fingerPrint` or `toString`
    Publish,
}

impl SetUse {
    /// Every use
    pub const ALL: [Self; 6] = [
        Self::Member,
        Self::Operand,
        Self::Walk,
        Self::Size,
        Self::Compare,
        Self::Publish,
    ];

    /// Whether the operation sorts the set first, raising the error of two members that do not
    /// compare. The others read the members as held
    pub const fn sorts(self) -> bool {
        match self {
            Self::Member | Self::Operand => false,
            Self::Walk | Self::Size | Self::Compare | Self::Publish => true,
        }
    }
}

#[cfg(test)]
mod tests;
