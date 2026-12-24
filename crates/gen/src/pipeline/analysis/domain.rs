//! What the analysis knows about a value: one evaluation's [`Val`], and a state variable's
//! [`Cover`] of every value it may hold
//!
//! A [`Val`] is a canonical value wherever the evaluation knows it exactly, which is the
//! common case: the solver evaluates each root once per concrete pre-state it may start from.
//! Only a variable whose cover grew past [`EXACT_LIMIT`] distinct values is read as an
//! abstract value: an integer interval, a sequence or set of bounded size, a function, record
//! or tuple known key by key, or one of several atoms. Only the operations the transfer
//! functions prove on those shapes accept one. A cover never stands for "nothing known": a
//! variable with no value has no cover at all, and a cover that cannot hold what it must is a
//! [`Lost`] the analysis declines on

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use warpspec_value::canon::{CanonValue, Name, Node, OpError, Tree, ops};

use crate::pipeline::symmetry::Group;
use crate::pipeline::types::DeclineReason;

/// TLC's least integer
pub(crate) const INT_MIN: i64 = i32::MIN as i64;

/// TLC's greatest integer
pub(crate) const INT_MAX: i64 = i32::MAX as i64;

/// Distinct canonical values a cover holds one by one before it generalizes to a shape
pub(crate) const EXACT_LIMIT: usize = 256;

/// Functions the values at one key are listed as before each of their keys is covered apart,
/// since a step that reads the key follows every one of them
const PART_LIMIT: usize = 16;

/// Positions a tuple of one length is known at one by one; a longer one is a sequence whose
/// elements one cover holds
pub(crate) const POSITION_LIMIT: usize = 64;

/// A cover that would have to hold a value it has no shape for: values of several kinds past
/// [`EXACT_LIMIT`], or of a kind with no abstract shape
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Lost(pub String);

/// The integers from [`Iv::min`] to [`Iv::max`]
///
/// A side marked open was widened: it reaches TLC's limit, and `lo` or `hi` keeps the last
/// value proven before widening, the seed a layout sizes the open side's room from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Iv {
    pub lo: i64,
    pub hi: i64,
    pub open_lo: bool,
    pub open_hi: bool,
}

impl Iv {
    /// The integers `lo..hi`, which must not be empty
    pub fn closed(lo: i64, hi: i64) -> Self {
        debug_assert!(lo <= hi);
        Iv {
            lo,
            hi,
            open_lo: false,
            open_hi: false,
        }
    }

    /// The least integer the interval holds
    pub fn min(self) -> i64 {
        match self.open_lo {
            true => INT_MIN,
            false => self.lo,
        }
    }

    /// The greatest integer the interval holds
    pub fn max(self) -> i64 {
        match self.open_hi {
            true => INT_MAX,
            false => self.hi,
        }
    }

    /// The one integer a closed interval of width one holds
    pub fn single(self) -> Option<i64> {
        (self.min() == self.max()).then_some(self.min())
    }

    /// The least closed interval covering the exact integer values
    pub fn enclosing(mut values: impl Iterator<Item = i64>) -> Option<Self> {
        let first = values.next()?;
        Some(values.fold(Self::closed(first, first), |iv, n| {
            iv.join(Self::closed(n, n))
        }))
    }

    /// The least interval holding both
    pub fn join(self, o: Iv) -> Iv {
        Iv {
            lo: self.lo.min(o.lo),
            hi: self.hi.max(o.hi),
            // an open side reaches TLC's limit, so no join can close it
            open_lo: self.open_lo || o.open_lo,
            open_hi: self.open_hi || o.open_hi,
        }
    }

    /// `newer`, a later round's interval, with every side that moved past `self` taken to the
    /// next of `limits`, or opened past the last one, so a growing interval settles within a
    /// round of each limit it passes; a side already open keeps the seed it was opened at, so
    /// the seed stops moving too
    pub fn widen(self, newer: Iv, limits: &Limits) -> Iv {
        let (lo, open_lo) = match (self.open_lo, newer.open_lo) {
            (true, _) => (self.lo, true),
            (false, true) => (self.lo.min(newer.lo), true),
            (false, false) if newer.lo >= self.lo => (self.lo, false),
            (false, false) => match limits.below(newer.lo) {
                Some(n) => (n, false),
                None => (newer.lo, true),
            },
        };
        let (hi, open_hi) = match (self.open_hi, newer.open_hi) {
            (true, _) => (self.hi, true),
            (false, true) => (self.hi.max(newer.hi), true),
            (false, false) if newer.hi <= self.hi => (self.hi, false),
            (false, false) => match limits.above(newer.hi) {
                Some(n) => (n, false),
                None => (newer.hi, true),
            },
        };
        Iv {
            lo,
            hi,
            open_lo,
            open_hi,
        }
    }
}

/// Bounds a growing integer is likely to stop at, which widening tries before it gives up on
/// the side. Any bound is sound to try, as the rounds that follow check it
#[derive(Clone, Debug, Default)]
pub(crate) struct Limits(BTreeSet<i64>);

impl Limits {
    /// A comparison with `n` stops a counter at it or one step to either side
    pub fn compared(&mut self, n: i64) {
        self.0.extend([n - 1, n, n + 1]);
    }

    /// The least limit no integer up to `n` is past
    fn above(&self, n: i64) -> Option<i64> {
        self.0.range(n..).next().copied()
    }

    /// The greatest limit no integer down to `n` is past
    fn below(&self, n: i64) -> Option<i64> {
        self.0.range(..=n).next_back().copied()
    }
}

/// A set TLC holds unconverted, infinite or too large to list, which the analysis only tests
/// membership in
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Lazy {
    /// `Nat`
    Nat,
    /// `Int`
    Int,
    /// `STRING`
    Strings,
    /// `Seq(S)` over a canonical or lazy element domain
    SeqOf(Box<Val>),
    /// `[domain -> range]` over a canonical domain, whose functions are not listed one by one
    Functions { domain: CanonValue, range: Box<Val> },
    /// `S \X T \X ...`, whose tuples are not listed one by one
    Tuples(Vec<Val>),
    /// `[a : S, b : T, ...]`, whose records are not listed one by one, the fields in TLC's order
    Records(Vec<(Name, Val)>),
}

impl Lazy {
    /// What a finite product is and how many members it has, none for an infinite set and
    /// for a product of sets not all held exactly
    pub fn product_size(&self) -> Option<(&'static str, usize)> {
        let size = |s: &Val| match s {
            Val::Canon(c) => match c.node() {
                Node::Set(ms) => Some(ms.len()),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            },
            Val::Lazy(l) => l.product_size().map(|(_, n)| n),
            Val::Int(_) | Val::Seq { .. } | Val::Set { .. } | Val::Keyed(_) | Val::Atoms(_) => None,
        };
        match self {
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::SeqOf(_) => None,
            Lazy::Functions { domain, range } => {
                let Node::Set(keys) = domain.node() else {
                    return None;
                };
                let power = u32::try_from(keys.len()).unwrap_or(u32::MAX);
                let size = size(range)?.saturating_pow(power);
                Some(("a set of functions", size))
            }
            Lazy::Tuples(sets) => {
                let sizes = sets.iter().map(size);
                let all = sizes.collect::<Option<Vec<_>>>()?;
                Some(("a product of sets", product(all)))
            }
            Lazy::Records(sets) => {
                let sizes = sets.iter().map(|(_, s)| size(s));
                let all = sizes.collect::<Option<Vec<_>>>()?;
                Some(("a set of records", product(all)))
            }
        }
    }
}

/// The product of `sizes`, saturating past the last one a count holds
fn product(sizes: Vec<usize>) -> usize {
    sizes.into_iter().fold(1, usize::saturating_mul)
}

/// What a [`Keyed`] shape is defined on, told apart as canonical values are
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Keys {
    /// `1..n`, as a tuple or a sequence of one length has them; the empty function has none
    Positions(usize),
    /// The field names of a record, in TLC's order
    Fields(Rc<[Name]>),
    /// Any other keys, at least one, in TLC's order
    Points(Rc<[CanonValue]>),
}

impl Keys {
    /// How many keys there are
    pub fn len(&self) -> usize {
        match self {
            Keys::Positions(n) => *n,
            Keys::Fields(names) => names.len(),
            Keys::Points(keys) => keys.len(),
        }
    }
}

/// The functions, records or tuples on one domain, each key's values covered apart from the
/// others'
///
/// Integers at a key are held by their bounds, never one by one, so a comparison narrows
/// every later read of the key
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Keyed {
    keys: Keys,
    vals: Vec<Cover>,
}

impl Keyed {
    /// The functions on `keys` whose value at each lies in the cover of `vals` beside it
    pub fn new(keys: Keys, vals: Vec<Cover>) -> Self {
        assert_eq!(keys.len(), vals.len(), "one cover for each key");
        Keyed {
            keys,
            vals: vals.into_iter().map(Cover::part).collect(),
        }
    }

    /// Exactly the function, record or tuple `v`, none for a value of another kind
    pub fn of(v: &CanonValue) -> Option<Self> {
        let one = |x: &CanonValue| Cover::Exact(vec![x.clone()]);
        Some(match v.node() {
            Node::Seq(xs) => Keyed::new(Keys::Positions(xs.len()), xs.iter().map(one).collect()),
            Node::Rec(fields) => Keyed::new(
                Keys::Fields(fields.iter().map(|(n, _)| n.clone()).collect()),
                fields.iter().map(|(_, x)| one(x)).collect(),
            ),
            Node::Fun(graph) => Keyed::new(
                Keys::Points(graph.iter().map(|(k, _)| k.clone()).collect()),
                graph.iter().map(|(_, x)| one(x)).collect(),
            ),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                return None;
            }
        })
    }

    /// The domain
    pub fn keys(&self) -> &Keys {
        &self.keys
    }

    /// The cover of the value at each key, in the keys' order
    pub fn vals(&self) -> &[Cover] {
        &self.vals
    }

    /// These functions with every value at the key numbered `at` in `new` instead
    pub fn replaced(&self, at: usize, new: Cover) -> Self {
        let mut out = self.clone();
        out.vals[at] = new.part();
        out
    }

    /// One cover of the values at every key, none where there are no keys
    pub fn range(&self) -> Result<Option<Cover>, Lost> {
        let mut all: Option<Cover> = None;
        for v in &self.vals {
            all = Some(match all {
                Some(c) => c.join(v)?,
                None => v.clone(),
            });
        }
        Ok(all)
    }

    /// These functions of `1..n` as sequences of that one length, none on any other domain
    fn sequence(&self) -> Result<Option<Cover>, Lost> {
        let Keys::Positions(n) = self.keys else {
            return Ok(None);
        };
        let n = i64::try_from(n).unwrap_or(INT_MAX);
        Ok(Some(Cover::Seq {
            len: Iv::closed(n, n),
            elem: self.range()?.map(Box::new),
        }))
    }

    /// Whether TLC orders every two keys
    fn keys_ordered(&self, tree: &Tree) -> bool {
        match &self.keys {
            Keys::Positions(_) | Keys::Fields(_) => true,
            Keys::Points(keys) => Cover::Exact(keys.to_vec()).pairwise(tree),
        }
    }

    fn map(&self, f: impl Fn(&Cover) -> Cover) -> Self {
        Keyed::new(self.keys.clone(), self.vals.iter().map(f).collect())
    }

    /// Both on the same domain: the covers of each key joined by `f`
    fn zip(
        &self,
        o: &Keyed,
        f: impl Fn(&Cover, &Cover) -> Result<Cover, Lost>,
    ) -> Result<Self, Lost> {
        let vals = self.vals.iter().zip(&o.vals).map(|(a, b)| f(a, b));
        Ok(Keyed::new(
            self.keys.clone(),
            vals.collect::<Result<_, _>>()?,
        ))
    }

    /// The images of these functions under `group`, by their domains. A permutation takes the
    /// value at a key to that key's image, so the value at an image's key is one that some key
    /// of its orbit held, permuted as well
    fn images(&self, group: &Group, tree: &Tree) -> Result<Vec<Keyed>, DeclineReason> {
        let vals = self
            .vals
            .iter()
            .map(|c| c.closed(group, tree))
            .collect::<Result<Vec<_>, _>>()?;
        let keys = match &self.keys {
            // no permutation renames a position or a field
            Keys::Positions(_) | Keys::Fields(_) => {
                return Ok(vec![Keyed::new(self.keys.clone(), vals)]);
            }
            Keys::Points(keys) => keys,
        };
        let refused = |why: String| DeclineReason::UnsupportedFeature {
            why: format!("the values a SYMMETRY permutes: {why}"),
        };
        let orbits = keys
            .iter()
            .map(|k| orbit(k, group, tree))
            .collect::<Result<Vec<_>, _>>()?;
        let domain = tree
            .set(keys.to_vec())
            .map_err(|e| refused(format!("a domain with no order: {e}")))?;
        let mut out = Vec::new();
        for image in orbit(&domain, group, tree)? {
            let Node::Set(points) = image.node() else {
                return Err(refused("a domain that is no set".into()));
            };
            let mut at = Vec::with_capacity(points.len());
            for p in points {
                let held = orbits.iter().zip(&vals).filter(|(o, _)| o.contains(p));
                let mut all: Option<Cover> = None;
                for (_, v) in held {
                    all = Some(match all {
                        Some(c) => c.join(v).map_err(|l| refused(l.0))?,
                        None => v.clone(),
                    });
                }
                at.push(all.ok_or_else(|| refused("a key outside every orbit".into()))?);
            }
            out.push(Keyed::new(
                Keys::Points(points.iter().cloned().collect()),
                at,
            ));
        }
        Ok(out)
    }

    /// Whether some member of `group` renames a key
    fn renamed(&self, group: &Group, tree: &Tree) -> Result<bool, DeclineReason> {
        match &self.keys {
            Keys::Positions(_) | Keys::Fields(_) => Ok(false),
            Keys::Points(keys) => {
                for k in keys.iter() {
                    if group.moves(k, tree)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }
}

/// Every image of `v` under `group`, few enough to list
fn orbit(v: &CanonValue, group: &Group, tree: &Tree) -> Result<Vec<CanonValue>, DeclineReason> {
    let all = group.close(vec![v.clone()], EXACT_LIMIT, tree)?;
    match all.len() <= EXACT_LIMIT {
        true => Ok(all),
        false => Err(DeclineReason::UnsupportedFeature {
            why: format!("a key or domain with more than {EXACT_LIMIT} images under SYMMETRY"),
        }),
    }
}

/// What one evaluation yields on one path
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Val {
    /// Exactly this canonical value
    Canon(CanonValue),
    /// Some integer of this interval, which holds more than one
    Int(Iv),
    /// Some sequence of a length in `len` whose elements `elem` covers; none where every
    /// such sequence is empty
    Seq { len: Iv, elem: Option<Rc<Cover>> },
    /// Some finite set of a size in `card` whose members `elem` covers; none where every such
    /// set is empty
    Set { card: Iv, elem: Option<Rc<Cover>> },
    /// Some function, record or tuple on one domain, known key by key
    Keyed(Rc<Keyed>),
    /// One of these strings, or one of these model values
    Atoms(Rc<[CanonValue]>),
    /// A set TLC holds unconverted
    Lazy(Lazy),
}

impl Val {
    /// The length a sequence temporary needs, apart from the stored states
    pub fn sequence_room(&self) -> Option<u32> {
        match self {
            Self::Keyed(k) => match k.keys() {
                Keys::Positions(n) => u32::try_from(*n).ok(),
                Keys::Fields(_) | Keys::Points(_) => None,
            },
            Self::Canon(c) => match c.node() {
                Node::Seq(items) => u32::try_from(items.len()).ok(),
                _ => None,
            },
            Self::Seq { len, .. } if !len.open_hi => u32::try_from(len.hi).ok(),
            _ => None,
        }
    }
}

/// Every value a state variable (or the VIEW) may hold
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Cover {
    /// Exactly these canonical values: at least one, all distinct
    Exact(Vec<CanonValue>),
    /// Integers of this interval
    Int(Iv),
    /// Sequences of a length in `len`, elements in `elem` (none where all are empty)
    Seq { len: Iv, elem: Option<Box<Cover>> },
    /// Finite sets of a size in `card`, members in `elem` (none where all are empty)
    Set { card: Iv, elem: Option<Box<Cover>> },
    /// Functions, records or tuples known key by key: at least one row, no two on one domain,
    /// and not all of them tuples unless there is one row
    Keyed(Vec<Keyed>),
    /// Strings, or model values, past [`EXACT_LIMIT`]: exactly these, as startup ranked every
    /// name a run can meet, but read as one value rather than one by one
    Atoms(Vec<CanonValue>),
}

/// The coarse kind of a canonical value, which decides the shape it generalizes to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Int,
    Seq,
    Set,
    Str,
    Model,
    /// A function that is no sequence, a record included
    Function,
    Bool,
}

fn kind(v: &CanonValue) -> Kind {
    match v.node() {
        Node::Int(_) => Kind::Int,
        Node::Seq(_) => Kind::Seq,
        Node::Set(_) => Kind::Set,
        Node::Str(_) => Kind::Str,
        Node::Model(_) => Kind::Model,
        Node::Rec(_) | Node::Fun(_) => Kind::Function,
        Node::Bool(_) => Kind::Bool,
    }
}

impl Cover {
    /// The cover of exactly one value
    pub fn of_val(v: &Val) -> Result<Cover, Lost> {
        match v {
            Val::Canon(c) => Ok(Cover::Exact(vec![c.clone()])),
            Val::Int(iv) => Ok(Cover::Int(*iv)),
            Val::Seq { len, elem } => Ok(Cover::Seq {
                len: *len,
                elem: elem.as_ref().map(|e| Box::new((**e).clone())),
            }),
            Val::Set { card, elem } => Ok(Cover::Set {
                card: *card,
                elem: elem.as_ref().map(|e| Box::new((**e).clone())),
            }),
            Val::Keyed(k) => Ok(Cover::Keyed(vec![(**k).clone()])),
            Val::Atoms(vs) => Ok(Cover::Atoms(vs.to_vec())),
            Val::Lazy(_) => Err(Lost(
                "a state would hold an infinite set TLC cannot fingerprint".into(),
            )),
        }
    }

    /// Every value the cover holds, none where it holds more than `limit` or they are not known
    /// one by one
    pub fn listed(&self, tree: &Tree, limit: usize) -> Option<Vec<CanonValue>> {
        match self {
            Cover::Exact(vs) | Cover::Atoms(vs) => (vs.len() <= limit).then(|| vs.clone()),
            Cover::Int(iv) => {
                if self.count().is_none_or(|n| n > limit as u64) {
                    return None;
                }
                let ints = iv.lo..=iv.hi;
                ints.map(|i| Some(tree.int(i32::try_from(i).ok()?)))
                    .collect()
            }
            Cover::Set { card, elem } => {
                let members = match elem {
                    Some(elem) => elem.listed(tree, limit.checked_ilog2()? as usize)?,
                    None => Vec::new(),
                };
                let base = tree.set(members).ok()?;
                let all = ops::subset::<_, OpError>(tree, &base).ok()?;
                let Node::Set(all) = all.node() else {
                    return None;
                };
                let sized = |s: &&CanonValue| match s.node() {
                    Node::Set(xs) => (card.min()..=card.max()).contains(&(xs.len() as i64)),
                    _ => false,
                };
                Some(all.iter().filter(sized).cloned().collect())
            }
            Cover::Seq { .. } | Cover::Keyed(_) => None,
        }
    }

    /// The values one evaluation may read from this cover, one per exact value
    pub fn choices(&self) -> Vec<Val> {
        match self {
            Cover::Exact(vs) => vs.iter().cloned().map(Val::Canon).collect(),
            Cover::Int(iv) => vec![Val::Int(*iv)],
            Cover::Seq { len, elem } => vec![Val::Seq {
                len: *len,
                elem: elem.as_ref().map(|e| Rc::new((**e).clone())),
            }],
            Cover::Set { card, elem } => vec![Val::Set {
                card: *card,
                elem: elem.as_ref().map(|e| Rc::new((**e).clone())),
            }],
            Cover::Keyed(rows) => rows
                .iter()
                .map(|row| Val::Keyed(Rc::new(row.clone())))
                .collect(),
            Cover::Atoms(vs) => vec![Val::Atoms(vs.iter().cloned().collect())],
        }
    }

    /// This cover as the values at one key of a [`Keyed`] shape
    fn part(self) -> Cover {
        match &self {
            Cover::Exact(vs) if vs.iter().all(|v| kind(v) == Kind::Int) => {
                generalize(vs).unwrap_or(self)
            }
            Cover::Exact(vs) if vs.len() > PART_LIMIT => match generalize(vs) {
                Ok(c @ Cover::Keyed(_)) => c,
                Ok(_) | Err(_) => self,
            },
            _ => self,
        }
    }

    /// Whether the cover holds its values one by one
    pub fn is_exact(&self) -> bool {
        match self {
            Cover::Exact(_) => true,
            Cover::Int(_)
            | Cover::Seq { .. }
            | Cover::Set { .. }
            | Cover::Keyed(_)
            | Cover::Atoms(_) => false,
        }
    }

    /// How many distinct values the cover holds, where that is known
    pub fn count(&self) -> Option<u64> {
        match self {
            Cover::Exact(vs) => u64::try_from(vs.len()).ok(),
            Cover::Int(iv) if !iv.open_lo && !iv.open_hi => {
                u64::try_from(i128::from(iv.hi) - i128::from(iv.lo) + 1).ok()
            }
            Cover::Atoms(vs) => u64::try_from(vs.len()).ok(),
            Cover::Keyed(rows) => rows.iter().try_fold(0u64, |n, row| {
                let of_row = row
                    .vals
                    .iter()
                    .try_fold(1u64, |n, c| n.checked_mul(c.count()?))?;
                n.checked_add(of_row)
            }),
            Cover::Int(_) | Cover::Seq { .. } | Cover::Set { .. } => None,
        }
    }

    /// How many choices [`Cover::choices`] gives
    pub fn width(&self) -> usize {
        match self {
            Cover::Exact(vs) => vs.len(),
            Cover::Keyed(rows) => rows.len(),
            Cover::Int(_) | Cover::Seq { .. } | Cover::Set { .. } | Cover::Atoms(_) => 1,
        }
    }

    /// The least cover holding both, generalizing exact values past [`EXACT_LIMIT`]
    pub fn join(&self, o: &Cover) -> Result<Cover, Lost> {
        match (self, o) {
            (Cover::Exact(a), Cover::Exact(b)) => {
                let mut all = a.clone();
                // hashing every value costs more than looking for a few
                if b.len() <= 8 {
                    all.extend(b.iter().filter(|v| !a.contains(v)).cloned());
                } else {
                    let known: HashSet<_> = a.iter().collect();
                    all.extend(b.iter().filter(|v| !known.contains(v)).cloned());
                }
                match all.len() <= EXACT_LIMIT {
                    true => Ok(Cover::Exact(all)),
                    false => generalize(&all),
                }
            }
            (Cover::Atoms(a), Cover::Atoms(b) | Cover::Exact(b)) => atoms(a, b),
            (Cover::Exact(a), Cover::Atoms(b)) => atoms(a, b),
            (Cover::Exact(a), b) => generalize(a)?.join(b),
            (a, Cover::Exact(b)) => a.join(&generalize(b)?),
            (Cover::Int(a), Cover::Int(b)) => Ok(Cover::Int(a.join(*b))),
            (Cover::Seq { len: a, elem: x }, Cover::Seq { len: b, elem: y }) => Ok(Cover::Seq {
                len: a.join(*b),
                elem: join_elem(x, y)?,
            }),
            (Cover::Set { card: a, elem: x }, Cover::Set { card: b, elem: y }) => Ok(Cover::Set {
                card: a.join(*b),
                elem: join_elem(x, y)?,
            }),
            (Cover::Keyed(a), Cover::Keyed(b)) => {
                let mut rows = a.clone();
                for row in b {
                    merge(&mut rows, row, Cover::join)?;
                }
                settled(rows)
            }
            (seq @ Cover::Seq { .. }, Cover::Keyed(rows))
            | (Cover::Keyed(rows), seq @ Cover::Seq { .. }) => match sequences(rows)? {
                Some(other) => seq.join(&other),
                None => Err(several_kinds()),
            },
            (
                Cover::Int(_)
                | Cover::Seq { .. }
                | Cover::Set { .. }
                | Cover::Keyed(_)
                | Cover::Atoms(_),
                _,
            ) => Err(several_kinds()),
        }
    }

    /// The join of `self` and `newer`, with every abstract bound that grew past `self` taken to
    /// the next of `limits` for an integer, or opened, so the rounds of a solve settle
    pub fn widen(&self, newer: &Cover, limits: &Limits) -> Result<Cover, Lost> {
        let j = self.join(newer)?;
        // a comparison bounds an integer, never a length or a size
        let sizes = Limits::default();
        Ok(match (self, j) {
            (Cover::Int(a), Cover::Int(b)) => Cover::Int(a.widen(b, limits)),
            (Cover::Seq { len: a, elem: x }, Cover::Seq { len: b, elem: y }) => Cover::Seq {
                len: a.widen(b, &sizes),
                elem: widen_elem(x, y, limits)?,
            },
            (Cover::Set { card: a, elem: x }, Cover::Set { card: b, elem: y }) => Cover::Set {
                card: a.widen(b, &sizes),
                elem: widen_elem(x, y, limits)?,
            },
            (Cover::Keyed(old), Cover::Keyed(new)) => {
                let widened = |row: Keyed| match old.iter().find(|o| o.keys == row.keys) {
                    Some(o) => o.zip(&row, |a, b| a.widen(b, limits)),
                    None => Ok(row),
                };
                Cover::Keyed(new.into_iter().map(widened).collect::<Result<_, _>>()?)
            }
            (_, j) => j,
        })
    }

    /// This cover with the values it holds one by one held by their shape instead, strings,
    /// model values and Booleans apart, which no shape holds in fewer
    pub fn bounds(&self) -> Cover {
        let elem = |e: &Option<Box<Cover>>| e.as_ref().map(|e| Box::new(e.bounds()));
        match self {
            Cover::Exact(vs) => match generalize(vs) {
                Ok(Cover::Exact(_) | Cover::Atoms(_)) | Err(_) => self.clone(),
                Ok(
                    shape @ (Cover::Int(_)
                    | Cover::Seq { .. }
                    | Cover::Set { .. }
                    | Cover::Keyed(_)),
                ) => shape.bounds(),
            },
            Cover::Keyed(rows) => {
                Cover::Keyed(rows.iter().map(|row| row.map(Cover::bounds)).collect())
            }
            Cover::Atoms(vs) => Cover::Atoms(vs.clone()),
            Cover::Int(iv) => Cover::Int(*iv),
            Cover::Seq { len, elem: e } => Cover::Seq {
                len: *len,
                elem: elem(e),
            },
            Cover::Set { card, elem: e } => Cover::Set {
                card: *card,
                elem: elem(e),
            },
        }
    }

    /// The least cover holding every image under `group` of each value this one holds, with
    /// exact values past [`EXACT_LIMIT`] generalized
    pub fn closed(&self, group: &Group, tree: &Tree) -> Result<Cover, DeclineReason> {
        let elem = |e: &Option<Box<Cover>>| {
            e.as_ref()
                .map(|e| e.closed(group, tree).map(Box::new))
                .transpose()
        };
        Ok(match self {
            Cover::Exact(vs) => {
                let all = group.close(vs.clone(), EXACT_LIMIT, tree)?;
                if all.len() <= EXACT_LIMIT {
                    Cover::Exact(all)
                } else {
                    // the shape holds exact values only below it, so this descends
                    generalize(&all)
                        .map_err(|l| DeclineReason::UnsupportedFeature {
                            why: format!("the values a SYMMETRY permutes: {}", l.0),
                        })?
                        .closed(group, tree)?
                }
            }
            // a permutation moves no integer
            Cover::Int(iv) => Cover::Int(*iv),
            Cover::Seq { len, elem: e } => Cover::Seq {
                len: *len,
                elem: elem(e)?,
            },
            Cover::Set { card, elem: e } => Cover::Set {
                card: *card,
                elem: elem(e)?,
            },
            Cover::Keyed(rows) => {
                let lost = |l: Lost| DeclineReason::UnsupportedFeature {
                    why: format!("the values a SYMMETRY permutes: {}", l.0),
                };
                let mut all = Vec::new();
                for row in rows {
                    for image in row.images(group, tree)? {
                        merge(&mut all, &image, Cover::join).map_err(lost)?;
                    }
                }
                settled(all).map_err(lost)?
            }
            // the orbits of finitely many names are finitely many names
            Cover::Atoms(vs) => {
                let mut all = vs.clone();
                for v in vs {
                    for image in orbit(v, group, tree)? {
                        if !all.contains(&image) {
                            all.push(image);
                        }
                    }
                }
                Cover::Atoms(all)
            }
        })
    }

    /// Whether some member of `group` gives a value of the cover another value
    pub fn moved(&self, group: &Group, tree: &Tree) -> Result<bool, DeclineReason> {
        match self {
            Cover::Exact(vs) | Cover::Atoms(vs) => {
                for v in vs {
                    if group.moves(v, tree)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Cover::Int(_) => Ok(false),
            Cover::Seq { elem, .. } | Cover::Set { elem, .. } => match elem {
                Some(e) => e.moved(group, tree),
                None => Ok(false),
            },
            Cover::Keyed(rows) => {
                for row in rows {
                    if row.renamed(group, tree)? {
                        return Ok(true);
                    }
                    for v in &row.vals {
                        if v.moved(group, tree)? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
        }
    }

    /// Whether TLC orders every two images of each value of the cover against each other
    pub fn ordered(&self, group: &Group, tree: &Tree) -> Result<bool, DeclineReason> {
        match self {
            Cover::Exact(vs) | Cover::Atoms(vs) => group.orders(vs, tree),
            Cover::Int(_) => Ok(true),
            // two images of a sequence compare position by position
            Cover::Seq { elem, .. } => match elem {
                Some(e) => e.ordered(group, tree),
                None => Ok(true),
            },
            // and of a set, any member with any other
            Cover::Set { elem, .. } => match elem.as_deref() {
                Some(e) => Ok(e.pairwise(tree)),
                None => Ok(true),
            },
            Cover::Keyed(rows) => {
                for row in rows {
                    let ordered = match row.renamed(group, tree)? {
                        // the values at one key of two images come from any two of its orbit
                        true => match row.range() {
                            Ok(all) => {
                                all.is_none_or(|all| all.pairwise(tree)) && row.keys_ordered(tree)
                            }
                            Err(_) => false,
                        },
                        false => {
                            let mut each = true;
                            for v in &row.vals {
                                each &= v.ordered(group, tree)?;
                            }
                            each
                        }
                    };
                    if !ordered {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    /// Whether TLC orders every two values of the cover against each other
    fn pairwise(&self, tree: &Tree) -> bool {
        match self {
            Cover::Exact(vs) | Cover::Atoms(vs) => vs
                .iter()
                .enumerate()
                .all(|(i, x)| vs[..i].iter().all(|y| tree.cmp(x, y).is_ok())),
            Cover::Int(_) => true,
            Cover::Seq { .. } | Cover::Set { .. } => false,
            // one domain compares key by key
            Cover::Keyed(rows) => match rows.as_slice() {
                [row] => row.vals.iter().all(|v| v.pairwise(tree)),
                _ => false,
            },
        }
    }

    /// The cover with every exact part generalized to its shape, for a pre-state product too
    /// large to enumerate
    pub fn coarsen(&self) -> Result<Cover, Lost> {
        match self {
            Cover::Exact(vs) if vs.len() > 1 => generalize(vs),
            other => Ok(other.clone()),
        }
    }
}

fn join_elem(a: &Option<Box<Cover>>, b: &Option<Box<Cover>>) -> Result<Option<Box<Cover>>, Lost> {
    Ok(match (a, b) {
        (Some(x), Some(y)) => Some(Box::new(x.join(y)?)),
        (Some(x), None) | (None, Some(x)) => Some(x.clone()),
        (None, None) => None,
    })
}

fn widen_elem(
    old: &Option<Box<Cover>>,
    new: Option<Box<Cover>>,
    limits: &Limits,
) -> Result<Option<Box<Cover>>, Lost> {
    Ok(match (old, new) {
        (Some(o), Some(n)) => Some(Box::new(o.widen(&n, limits)?)),
        (_, n) => n,
    })
}

fn several_kinds() -> Lost {
    Lost("a variable holds values of several kinds past the exact limit".into())
}

/// Strings, or model values, `a` and `b` hold: none past the exact limit hold both, which TLC
/// compares only by a model value's type
fn atoms(a: &[CanonValue], b: &[CanonValue]) -> Result<Cover, Lost> {
    let one = |k: Kind| a.iter().chain(b).all(|v| kind(v) == k);
    if !one(Kind::Str) && !one(Kind::Model) {
        return Err(several_kinds());
    }
    let mut all = a.to_vec();
    for v in b {
        if !all.contains(v) {
            all.push(v.clone());
        }
    }
    Ok(Cover::Atoms(all))
}

/// Puts `row` among `rows`, joined by `f` with the one on its domain where there is one
fn merge(
    rows: &mut Vec<Keyed>,
    row: &Keyed,
    f: impl Fn(&Cover, &Cover) -> Result<Cover, Lost>,
) -> Result<(), Lost> {
    match rows.iter_mut().find(|r| r.keys == row.keys) {
        Some(r) => *r = r.zip(row, f)?,
        None => rows.push(row.clone()),
    }
    Ok(())
}

/// The cover of `rows` on distinct domains: tuples of several lengths are sequences
fn settled(rows: Vec<Keyed>) -> Result<Cover, Lost> {
    if rows.len() > 1
        && let Some(seq) = sequences(&rows)?
    {
        return Ok(seq);
    }
    match rows.len() <= EXACT_LIMIT {
        true => Ok(Cover::Keyed(rows)),
        false => Err(Lost(format!(
            "a variable holds functions on more than {EXACT_LIMIT} domains"
        ))),
    }
}

/// `rows` as sequences, none where some row is no tuple
fn sequences(rows: &[Keyed]) -> Result<Option<Cover>, Lost> {
    let mut all: Option<Cover> = None;
    for row in rows {
        let Some(seq) = row.sequence()? else {
            return Ok(None);
        };
        all = Some(match all {
            Some(c) => c.join(&seq)?,
            None => seq,
        });
    }
    Ok(all)
}

/// The shape of many exact values of one kind: integers by their range, sets by their sizes
/// and members, functions and tuples key by key and sequences of several lengths by their
/// lengths and elements
fn generalize(vs: &[CanonValue]) -> Result<Cover, Lost> {
    let Some(first) = vs.first() else {
        return Err(Lost("an empty exact cover".into()));
    };
    let is = |k: Kind| move |v: &CanonValue| kind(v) == k;
    let count = |n: usize| i64::try_from(n).unwrap_or(INT_MAX);
    if vs.iter().all(is(Kind::Int)) {
        let ints = vs.iter().filter_map(|v| match v.node() {
            Node::Int(i) => Some(i64::from(i)),
            _ => None,
        });
        return Ok(Cover::Int(
            Iv::enclosing(ints).expect("nonempty integer cover"),
        ));
    }
    if vs.iter().all(is(Kind::Str)) || vs.iter().all(is(Kind::Model)) {
        return Ok(Cover::Atoms(vs.to_vec()));
    }
    let length = |v: &CanonValue| match v.node() {
        Node::Seq(xs) => Some(xs.len()),
        _ => None,
    };
    let lists = vs.iter().all(is(Kind::Set))
        || (vs.iter().all(is(Kind::Seq))
            && (vs.iter().any(|v| length(v) != length(first))
                || length(first).is_some_and(|n| n > POSITION_LIMIT)));
    if lists {
        let (mut lo, mut hi) = (usize::MAX, 0usize);
        let mut elem: Option<Box<Cover>> = None;
        for v in vs {
            let xs = match v.node() {
                Node::Seq(xs) | Node::Set(xs) => xs,
                _ => &[][..],
            };
            lo = lo.min(xs.len());
            hi = hi.max(xs.len());
            for x in xs {
                let one = Cover::Exact(vec![x.clone()]);
                elem = Some(Box::new(match elem {
                    Some(e) => e.join(&one)?,
                    None => one,
                }));
            }
        }
        let size = Iv::closed(count(lo), count(hi));
        return Ok(match kind(first) {
            Kind::Set => Cover::Set { card: size, elem },
            _ => Cover::Seq { len: size, elem },
        });
    }
    let mut rows = Vec::new();
    for v in vs {
        let row = Keyed::of(v).ok_or_else(several_kinds)?;
        merge(&mut rows, &row, Cover::join)?;
    }
    settled(rows)
}

#[cfg(test)]
mod tests {
    use super::{Cover, EXACT_LIMIT, INT_MAX, INT_MIN, Iv, Keyed, Keys, Lazy, Limits, Val};
    use crate::pipeline::symmetry::test_support::swap;
    use warpspec_value::canon::{CanonValue, NameTable, Tree};

    fn tree() -> Tree {
        Tree::new(NameTable::new(["a", "b", "A", "B", "C"]))
    }

    fn model(tree: &Tree, name: &str) -> CanonValue {
        tree.model(tree.names().name(name)).unwrap()
    }

    /// The record `fields` holds
    fn record(tree: &Tree, fields: &[(&str, i32)]) -> CanonValue {
        let field = |&(n, i): &(&str, i32)| (tree.names().name(n), tree.int(i));
        tree.record(fields.iter().map(field).collect()).unwrap()
    }

    /// The functions on model values whose value at each key lies in the interval beside it
    fn on_models(tree: &Tree, vals: &[(&str, i64, i64)]) -> Cover {
        let keys = vals.iter().map(|&(k, _, _)| model(tree, k)).collect();
        let at = |&(_, lo, hi): &(&str, i64, i64)| Cover::Int(Iv::closed(lo, hi));
        let vals = vals.iter().map(at).collect();
        Cover::Keyed(vec![Keyed::new(Keys::Points(keys), vals)])
    }

    #[test]
    fn records_past_the_exact_limit_keep_a_range_for_each_field_and_a_row_for_each_domain() {
        let tree = tree();
        let limit = i32::try_from(EXACT_LIMIT).unwrap();
        let pairs = |n| (0..n).map(|i| record(&tree, &[("a", i), ("b", i % 3)]));
        let exact = Cover::Exact(pairs(limit).collect());
        // one record more than the limit holds, on other fields
        let one = record(&tree, &[("a", -7)]);
        let joined = exact.join(&Cover::Exact(vec![one])).unwrap();
        let Cover::Keyed(rows) = &joined else {
            panic!("records by their fields: {joined:?}")
        };
        let shapes: Vec<_> = rows.iter().map(|r| (r.keys().len(), r.vals())).collect();
        let int = |lo, hi| Cover::Int(Iv::closed(lo, hi));
        let (pair, single) = ([int(0, i64::from(limit) - 1), int(0, 2)], [int(-7, -7)]);
        assert_eq!(shapes, [(2, &pair[..]), (1, &single[..])]);
        // a record that fits a row adds nothing
        let held = Cover::Exact(vec![record(&tree, &[("a", 9), ("b", 0)])]);
        assert_eq!(joined.join(&held).unwrap(), joined);
        // a value of another kind has no row
        assert!(joined.join(&Cover::Exact(vec![tree.int(1)])).is_err());
    }

    #[test]
    fn widening_opens_only_the_keys_that_grew() {
        let tree = tree();
        let old = on_models(&tree, &[("A", 0, 5), ("B", 0, 5)]);
        let new = on_models(&tree, &[("A", 0, 6), ("B", 1, 4)]);
        let mut limits = Limits::default();
        let Cover::Keyed(rows) = old.widen(&new, &limits).unwrap() else {
            panic!("a function by its keys")
        };
        let open = |c: &Cover| match c {
            Cover::Int(iv) => (iv.open_lo, iv.open_hi),
            other => panic!("an interval: {other:?}"),
        };
        let sides: Vec<_> = rows[0].vals().iter().map(open).collect();
        assert_eq!(sides, [(false, true), (false, false)]);
        // a comparison with a key's value stops that key at its limit
        limits.compared(9);
        let widened = old.widen(&new, &limits).unwrap();
        assert_eq!(widened, on_models(&tree, &[("A", 0, 8), ("B", 0, 5)]));
    }

    #[test]
    fn a_permutation_moves_the_keys_of_a_function_with_their_values() {
        let tree = tree();
        let [a, b, c] = ["A", "B", "C"].map(|n| model(&tree, n));
        let group = swap(&a, &b);
        // A and B may hold each other's values and C only its own
        let cover = on_models(&tree, &[("A", 0, 9), ("B", 20, 30), ("C", 50, 60)]);
        assert!(cover.moved(&group, &tree).unwrap());
        let closed = cover.closed(&group, &tree).unwrap();
        let both = on_models(&tree, &[("A", 0, 30), ("B", 0, 30), ("C", 50, 60)]);
        assert_eq!(closed, both);
        assert_eq!(closed.closed(&group, &tree).unwrap(), closed);
        // a domain the permutation renames has its image beside it
        let half = on_models(&tree, &[("A", 0, 9), ("C", 50, 60)]);
        let Cover::Keyed(rows) = half.closed(&group, &tree).unwrap() else {
            panic!("a function by its keys")
        };
        let int = |lo, hi| Cover::Int(Iv::closed(lo, hi));
        let domains = [[a.clone(), c.clone()], [b.clone(), c.clone()]];
        assert_eq!(rows.len(), domains.len());
        for (row, domain) in rows.iter().zip(domains) {
            assert_eq!(row.keys(), &Keys::Points(domain.into()));
            assert_eq!(row.vals(), [int(0, 9), int(50, 60)]);
        }
        // the value at a key is permuted as well
        let points = Cover::Keyed(vec![Keyed::new(
            Keys::Points([a.clone(), b.clone()].into()),
            vec![Cover::Exact(vec![a.clone()]), Cover::Exact(vec![c.clone()])],
        )]);
        let Cover::Keyed(rows) = points.closed(&group, &tree).unwrap() else {
            panic!("a function by its keys")
        };
        for val in rows[0].vals() {
            let Cover::Exact(vs) = val else {
                panic!("model values: {val:?}")
            };
            assert_eq!(vs.len(), 3, "{vs:?}");
            assert!([&a, &b, &c].iter().all(|v| vs.contains(v)));
        }
    }

    #[test]
    fn a_product_counts_its_members_without_listing_them() {
        let tree = tree();
        let ints = |n: i32| tree.set((0..n).map(|i| tree.int(i)).collect()).unwrap();
        let power = |n, m| Lazy::Functions {
            domain: ints(n),
            range: Box::new(Val::Canon(ints(m))),
        };
        let size = |l: &Lazy| l.product_size().map(|(_, n)| n);
        assert_eq!(size(&power(3, 10)), Some(1000));
        // more functions than a count holds saturate
        assert_eq!(size(&power(200, 200)), Some(usize::MAX));
        let pairs = Lazy::Tuples(vec![Val::Lazy(power(2, 3)), Val::Canon(ints(5))]);
        assert_eq!(size(&pairs), Some(45));
        let endless = Lazy::Tuples(vec![Val::Lazy(Lazy::Nat), Val::Canon(ints(5))]);
        assert_eq!(size(&endless), None);
    }

    #[test]
    fn widening_opens_only_the_side_that_grew() {
        let a = Iv::closed(0, 5);
        let b = Iv::closed(0, 6);
        let none = Limits::default();
        let w = a.widen(b, &none);
        assert_eq!((w.lo, w.hi, w.open_lo, w.open_hi), (0, 6, false, true));
        assert_eq!((w.min(), w.max()), (0, INT_MAX));
        // a settled interval stays closed
        assert_eq!(a.widen(a, &none), a);
        // an open side keeps its seed however far a later round reaches
        let further = w.widen(Iv::closed(0, 9), &none);
        assert_eq!((further.hi, further.open_hi), (6, true));
        let c = Cover::Int(a).widen(&Cover::Int(b), &none).unwrap();
        assert_eq!(c, Cover::Int(w));
    }

    #[test]
    fn widening_stops_at_each_compared_limit_first() {
        let mut limits = Limits::default();
        limits.compared(9);
        let a = Iv::closed(0, 5);
        // each side that grew takes the next limit that holds it, and opens past them all
        assert_eq!(a.widen(Iv::closed(0, 6), &limits), Iv::closed(0, 8));
        assert_eq!(a.widen(Iv::closed(0, 10), &limits), Iv::closed(0, 10));
        let past = a.widen(Iv::closed(-1, 11), &limits);
        assert_eq!((past.lo, past.hi), (-1, 11));
        assert!(past.open_lo && past.open_hi);
        let down = Iv::closed(20, 30).widen(Iv::closed(15, 30), &limits);
        assert_eq!(down, Iv::closed(10, 30));
        // a length or a size is no integer a comparison bounds
        let seq = |hi| Cover::Seq {
            len: Iv::closed(0, hi),
            elem: None,
        };
        let Cover::Seq { len, .. } = seq(5).widen(&seq(6), &limits).unwrap() else {
            panic!("a sequence cover")
        };
        assert!(len.open_hi);
    }

    #[test]
    fn a_join_never_closes_an_open_side() {
        let open = Iv {
            lo: 0,
            hi: 6,
            open_lo: true,
            open_hi: true,
        };
        // a closed side past TLC's integers still leaves the open side open
        let past = Iv::closed(INT_MIN - 5, INT_MAX + 5);
        for j in [open.join(past), past.join(open)] {
            assert!(j.open_lo && j.open_hi, "{j:?}");
            assert_eq!((j.lo, j.hi), (INT_MIN - 5, INT_MAX + 5));
        }
        let closed = Iv::closed(1, 3).join(Iv::closed(-2, 2));
        assert_eq!(closed, Iv::closed(-2, 3));
    }
}
