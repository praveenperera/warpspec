//! TLC `UniqueString` interning order, typed model value classification, and interned string
//! atoms shared by `warpspec-value`, `warpspec-interp`, and `warpspec-gen`.
//!
//! TLC compares strings, model values, and record field names by `UniqueString.compareTo`,
//! which orders names by when TLC first interned each:
//! 1. The cfg's string and model values (in cfg order),
//! 2. The names `warpspec_syntax::tlc_interned_names` collects from the spec,
//! 3. Any strings created dynamically during TLC startup (constant definitions and `ASSUME`s).

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

static NEXT_INTERNER_ID: AtomicU64 = AtomicU64::new(1);

/// The type of a typed model value: TLC types a model value whose name is longer than two
/// characters with `_` second, such as `a_1`, by its first character, and stops when it
/// compares one with a value of another type.
#[inline]
pub fn model_type(m: &str) -> Option<char> {
    let mut cs = m.chars();
    match (cs.next(), cs.next(), cs.next()) {
        (Some(c), Some('_'), Some(_)) => Some(c),
        _ => None,
    }
}

/// When TLC makes a string that an evaluator computes once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MadeAt {
    /// As its startup computes the constant definitions and the ASSUMEs.
    Startup,
    /// After its search, evaluating a POSTCONDITION.
    AfterSearch,
    /// While printing a trace after a search that cannot have interned new strings
    Trace,
}

/// When TLC interned each string, model value and record field name, which is the order it
/// compares them in (`UniqueString.compareTo`): the names it reads before evaluating
/// anything, by when it read each, then the strings its startup makes (evaluating the
/// constant definitions and the ASSUMEs), by when each was made. A string made after the
/// startup closes, as TLC's search makes it, is ranked by neither and comes after them all.
#[derive(Debug, Default)]
pub struct NameRanks {
    read: HashMap<String, usize>,
    made: RefCell<HashMap<String, usize>>,
    /// Whether startup has closed; only an ordered trace can assign more ranks
    closed: Cell<bool>,
    /// The unranked names compared with one another, whose order a later rank could
    /// contradict.
    placed: RefCell<HashSet<String>>,
}

impl NameRanks {
    /// The ranks of `names`, the names TLC reads, each by its first occurrence.
    pub fn new(names: impl IntoIterator<Item = String>) -> Self {
        let mut read = HashMap::new();
        for n in names {
            let next = read.len();
            read.entry(n).or_insert(next);
        }
        NameRanks {
            read,
            ..NameRanks::default()
        }
    }

    /// When TLC interned `name`: among the names it read, or after them all among the
    /// strings its startup made, if either.
    pub fn rank(&self, name: &str) -> Option<usize> {
        self.read
            .get(name)
            .copied()
            .or_else(|| self.made.borrow().get(name).map(|m| self.read.len() + m))
    }

    /// Notes string `s`, which TLC made, and so interned, `at`. A string made after the
    /// startup is left unranked unless the trace has a known interning order. A
    /// string met only after the startup closed, or one some comparison already placed among
    /// the unranked names, cannot take its rank without reordering what was ordered then.
    pub fn make(&self, s: &str, at: MadeAt) -> Result<(), String> {
        if self.rank(s).is_some() || at == MadeAt::AfterSearch {
            return Ok(());
        }
        if self.closed.get() && at != MadeAt::Trace {
            return Err(format!(
                "the string {s:?}, which TLC interns as its startup makes it, was made only after the generator ordered the model's names, so its values may not follow TLC's order"
            ));
        }
        if self.placed.borrow().contains(s) {
            return Err(format!(
                "the string {s:?}, which TLC interns as its startup makes it, was ordered before the generator made it, so its values may not follow TLC's order"
            ));
        }
        let mut made = self.made.borrow_mut();
        let next = made.len();
        made.insert(s.to_string(), next);
        Ok(())
    }

    /// Ends TLC's startup: every name ranked so far keeps its rank, and no other is ranked.
    pub fn close(&self) {
        self.closed.set(true);
        self.placed.borrow_mut().clear();
    }

    /// The ranked names, first ranked first.
    pub fn names(&self) -> Vec<String> {
        let made = self.made.borrow();
        let mut ns: Vec<(&str, usize)> = self
            .read
            .iter()
            .map(|(n, &r)| (n.as_str(), r))
            .chain(made.iter().map(|(n, &m)| (n.as_str(), self.read.len() + m)))
            .collect();
        ns.sort_by_key(|&(_, r)| r);
        ns.into_iter().map(|(n, _)| n.to_string()).collect()
    }

    /// Compares two names in TLC's `UniqueString` interning order.
    pub fn cmp(&self, a: &str, b: &str) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        match (self.rank(a), self.rank(b)) {
            (Some(x), Some(y)) => x.cmp(&y),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            // a rank either takes later puts it after every name ranked now but before the
            // other, which its text may not
            (None, None) => {
                if !self.closed.get() {
                    let mut placed = self.placed.borrow_mut();
                    for n in [a, b] {
                        if !placed.contains(n) {
                            placed.insert(n.to_string());
                        }
                    }
                }
                a.cmp(b)
            }
        }
    }
}

thread_local! {
    /// The ranks each live `NameOrder` on this thread installed, in the order installed, the
    /// last of which orders names (`name_cmp`).
    static NAME_RANKS: RefCell<Vec<(u64, Rc<NameRanks>)>> = const { RefCell::new(Vec::new()) };
    static NEXT_ORDER: Cell<u64> = const { Cell::new(0) };
}

/// Orders strings, model values and record field names on this thread by its ranks
/// (`name_cmp`) while it lives. Dropped, on return or unwinding alike, it gives the order back
/// to the one installed before it that still lives, whatever order the two are dropped in.
#[must_use = "the order holds only while the guard lives"]
pub struct NameOrder {
    id: u64,
}

impl NameOrder {
    pub fn install(ranks: Rc<NameRanks>) -> Self {
        let id = NEXT_ORDER.with(|n| {
            let id = n.get();
            n.set(id + 1);
            id
        });
        NAME_RANKS.with(|r| r.borrow_mut().push((id, ranks)));
        NameOrder { id }
    }
}

impl Drop for NameOrder {
    fn drop(&mut self) {
        NAME_RANKS.with(|r| r.borrow_mut().retain(|(id, _)| *id != self.id));
    }
}

/// TLC's order on two strings, model values or record field names (`UniqueString.compareTo`),
/// which is when it interned each (`NameRanks`): a name the active order does not rank comes
/// after every ranked one, and then by its text.
pub fn name_cmp(a: &str, b: &str) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    NAME_RANKS.with(|r| match r.borrow().last() {
        Some((_, ranks)) => ranks.cmp(a, b),
        None => a.cmp(b),
    })
}

/// Sorts a record's fields in TLC's order of their names (`name_cmp`).
pub fn sort_fields<T>(fs: &mut [(String, T)]) {
    fs.sort_by(|a, b| name_cmp(&a.0, &b.0));
}

/// Shared handle to a `NameRanks` table, supporting thread-local installation, startup string
/// interning, and record-field ordering queries.
#[derive(Clone, Debug, Default)]
pub struct TlcNameOrder {
    ranks: Rc<NameRanks>,
}

impl TlcNameOrder {
    /// Return the name ranks installed for the current evaluation
    pub fn active() -> Option<Self> {
        NAME_RANKS.with_borrow(|orders| {
            orders.last().map(|(_, ranks)| Self {
                ranks: ranks.clone(),
            })
        })
    }

    /// Creates an order from `names`, each ranked by its first occurrence.
    pub fn new(names: impl IntoIterator<Item = String>) -> Self {
        TlcNameOrder {
            ranks: Rc::new(NameRanks::new(names)),
        }
    }

    /// Installs this order as the active thread-local [`NameOrder`] while the guard lives.
    pub fn install(&self) -> NameOrder {
        NameOrder::install(self.ranks.clone())
    }

    /// When TLC interned `name`, if known.
    pub fn rank(&self, name: &str) -> Option<usize> {
        self.ranks.rank(name)
    }

    /// Notes string `s`, which TLC made, and so interned, `at`.
    pub fn intern(&self, s: &str, at: MadeAt) -> Result<(), String> {
        self.ranks.make(s, at)
    }

    /// Ends TLC's startup: every name ranked so far keeps its rank, and no other is ranked.
    pub fn close(&self) {
        self.ranks.close();
    }

    /// The positions of record field `names` in TLC's order: the names TLC interned before
    /// its search by when it interned each, then at most one name computed during it; `None`
    /// for two or more unranked names, whose relative order depends on creation order.
    pub fn fields(&self, names: &[&str]) -> Option<Vec<usize>> {
        let (mut known, late): (Vec<usize>, Vec<usize>) =
            (0..names.len()).partition(|&i| self.rank(names[i]).is_some());
        if late.len() > 1 {
            return None;
        }
        known.sort_by_key(|&i| self.rank(names[i]));
        known.extend(late);
        Some(known)
    }

    /// The ranked names, first ranked first.
    pub fn names(&self) -> Vec<String> {
        self.ranks.names()
    }

    /// Compares two names directly against this order without relying on thread-local state.
    pub fn cmp_names(&self, a: &str, b: &str) -> Ordering {
        self.ranks.cmp(a, b)
    }

    /// Access the underlying `Rc<NameRanks>`.
    pub fn as_ranks(&self) -> &Rc<NameRanks> {
        &self.ranks
    }
}

impl std::ops::Deref for Atom {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Atom {
    /// A generator name whose TLC rank is supplied by the installed name order
    pub fn staged(s: &str) -> Self {
        thread_local! {
            static NAMES: Interner = Interner {id:0,map:RefCell::default()};
        }
        NAMES.with(|names| names.atom(s))
    }
}
/// A string or model value ranked by TLC intern order
#[derive(Clone)]
pub struct Atom(Rc<AtomData>);

struct AtomData {
    interner_id: u64,
    rank: u32,
    text: Box<str>,
    /// The type a model value of this name has ([`model_type`]), read as it is interned, as
    /// every comparison of two model values reads it.
    model_type: Option<char>,
}

impl Atom {
    /// Identifier of the [`Interner`] that minted this atom.
    #[inline]
    pub fn interner_id(&self) -> u64 {
        self.0.interner_id
    }

    /// How many strings were interned before it in its [`Interner`].
    #[inline]
    pub fn rank(&self) -> usize {
        self.0.rank as usize
    }

    /// The text.
    #[inline]
    pub fn as_str(&self) -> &str {
        &self.0.text
    }

    /// Precomputed [`model_type`] of this atom's name.
    #[inline]
    pub fn model_type(&self) -> Option<char> {
        self.0.model_type
    }
}

impl PartialEq for Atom {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        // Every distinct string in a given Interner has a single canonical Rc<AtomData>, so
        // pointer equality is exact within an Interner and prevents cross-Interner rank
        // collisions.
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Atom {}

impl Hash for Atom {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.interner_id.hash(state);
        self.0.rank.hash(state);
    }
}

impl PartialOrd for Atom {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Atom {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if Rc::ptr_eq(&self.0, &other.0) {
            Ordering::Equal
        } else if self.0.interner_id == 0 && other.0.interner_id == 0 {
            name_cmp(self.as_str(), other.as_str())
        } else if self.0.interner_id == other.0.interner_id {
            self.0.rank.cmp(&other.0.rank)
        } else {
            self.0.interner_id.cmp(&other.0.interner_id)
        }
    }
}

impl fmt::Debug for Atom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

/// Interns strings into [`Atom`]s, ranked in the order first seen (matching TLC's
/// `UniqueString` token table).
pub struct Interner {
    id: u64,
    map: RefCell<HashMap<Box<str>, Atom>>,
}

impl Default for Interner {
    fn default() -> Self {
        Self {
            id: NEXT_INTERNER_ID.fetch_add(1, AtomicOrdering::Relaxed),
            map: RefCell::new(HashMap::new()),
        }
    }
}

impl Interner {
    /// An interner that ranks `names` first, each by its first occurrence.
    pub fn with_order(names: impl IntoIterator<Item = String>) -> Self {
        let i = Self::default();
        for n in names {
            i.atom(&n);
        }
        i
    }

    /// How many atoms are ranked so far.
    #[inline]
    pub fn ranked(&self) -> usize {
        self.map.borrow().len()
    }

    /// The atom of `s` when it is interned already, without interning it.
    #[inline]
    pub fn get(&self, s: &str) -> Option<Atom> {
        self.map.borrow().get(s).cloned()
    }

    /// The atom of `s`, ranked after every atom before it when new.
    #[inline]
    pub fn atom(&self, s: &str) -> Atom {
        let mut map = self.map.borrow_mut();
        if let Some(a) = map.get(s) {
            return a.clone();
        }
        let rank = u32::try_from(map.len())
            .expect("UniqueString interner exceeded u32::MAX distinct atoms");
        let a = Atom(Rc::new(AtomData {
            interner_id: self.id,
            rank,
            text: s.into(),
            model_type: model_type(s),
        }));
        map.insert(s.into(), a.clone());
        a
    }

    /// Every interned name in rank order (first interned first).
    pub fn names(&self) -> Vec<String> {
        let map = self.map.borrow();
        let mut ns: Vec<(u32, &str)> = map.values().map(|a| (a.0.rank, a.as_str())).collect();
        ns.sort_unstable_by_key(|&(r, _)| r);
        ns.into_iter().map(|(_, s)| s.to_string()).collect()
    }
}

impl PartialEq<str> for Atom {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}
impl PartialEq<String> for Atom {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other
    }
}
impl PartialEq<Atom> for String {
    fn eq(&self, other: &Atom) -> bool {
        self == other.as_str()
    }
}
impl AsRef<str> for Atom {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn model_type_follows_tlc_prefix_rule() {
        assert_eq!(model_type("a_1"), Some('a'));
        assert_eq!(model_type("P_node"), Some('P'));
        assert_eq!(model_type("a_"), None);
        assert_eq!(model_type("a"), None);
        assert_eq!(model_type("_a"), None);
        assert_eq!(model_type("ab_1"), None);
        assert_eq!(model_type(""), None);
    }

    #[test]
    fn name_ranks_orders_read_then_startup_then_unranked() {
        let ranks = NameRanks::new(["z".to_string(), "a".to_string(), "z".to_string()]);
        assert_eq!(ranks.rank("z"), Some(0));
        assert_eq!(ranks.rank("a"), Some(1));
        assert_eq!(ranks.rank("m"), None);
        assert_eq!(ranks.cmp("z", "a"), Ordering::Less);
        assert_eq!(ranks.cmp("a", "m"), Ordering::Less);

        ranks.make("m", MadeAt::Startup).unwrap();
        assert_eq!(ranks.rank("m"), Some(2));
        assert_eq!(ranks.cmp("a", "m"), Ordering::Less);
        assert_eq!(ranks.cmp("m", "b"), Ordering::Less);
        assert_eq!(ranks.names(), vec!["z", "a", "m"]);

        // Comparing two unranked names records them as placed; interning one during startup
        // after that would contradict the earlier comparison.
        assert_eq!(ranks.cmp("c", "d"), Ordering::Less);
        assert!(ranks.make("d", MadeAt::Startup).is_err());

        // Closing startup freezes ranks; AfterSearch strings stay unranked without error.
        ranks.close();
        assert!(ranks.make("late", MadeAt::Startup).is_err());
        ranks.make("post", MadeAt::AfterSearch).unwrap();
        assert_eq!(ranks.rank("post"), None);
        ranks.make("zz", MadeAt::Trace).unwrap();
        ranks.make("aa", MadeAt::Trace).unwrap();
        assert_eq!(ranks.cmp("zz", "aa"), Ordering::Less);
    }

    #[test]
    fn name_order_guards_nest_and_restore_on_drop() {
        let outer = TlcNameOrder::new(["z".into(), "a".into()]);
        let inner = TlcNameOrder::new(["a".into(), "z".into()]);
        assert_eq!(name_cmp("a", "z"), Ordering::Less);
        {
            let _g1 = outer.install();
            assert_eq!(name_cmp("z", "a"), Ordering::Less);
            {
                let _g2 = inner.install();
                assert_eq!(name_cmp("a", "z"), Ordering::Less);
            }
            assert_eq!(name_cmp("z", "a"), Ordering::Less);
        }
        assert_eq!(name_cmp("a", "z"), Ordering::Less);
    }

    #[test]
    fn tlc_name_order_fields_allows_at_most_one_unranked_field() {
        let ord = TlcNameOrder::new(["b".into(), "a".into()]);
        assert_eq!(ord.fields(&["a", "b"]), Some(vec![1, 0]));
        assert_eq!(ord.fields(&["x", "a", "b"]), Some(vec![2, 1, 0]));
        assert_eq!(ord.fields(&["x", "y", "a"]), None);
    }

    #[test]
    fn interner_preserves_unique_string_rank_order() {
        let i = Interner::with_order(["z".into(), "a".into(), "z".into()]);
        let z = i.atom("z");
        let a = i.atom("a");
        let m = i.atom("a_1");
        assert!(z < a);
        assert!(a < m);
        assert_eq!(z.rank(), 0);
        assert_eq!(a.rank(), 1);
        assert_eq!(m.rank(), 2);
        assert_eq!(m.model_type(), Some('a'));
        assert_eq!(i.get("missing"), None);
        assert_eq!(i.get("a"), Some(a));
        assert_eq!(i.names(), vec!["z", "a", "a_1"]);
    }

    #[test]
    fn atoms_from_distinct_interners_never_collide() {
        let i1 = Interner::default();
        let i2 = Interner::default();
        let a1 = i1.atom("foo");
        let a2 = i2.atom("bar");
        assert_eq!(a1.rank(), 0);
        assert_eq!(a2.rank(), 0);
        assert_ne!(a1, a2);
        assert_ne!(a1.cmp(&a2), Ordering::Equal);
        assert_ne!(a1.interner_id(), a2.interner_id());
    }
}
