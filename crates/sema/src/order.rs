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
use std::ops::Range;
use std::rc::{Rc, Weak};
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

static NEXT_INTERNER_ID: AtomicU64 = AtomicU64::new(1);

/// The key and value pairs that IOUtils interns in System.getenv iteration order, for this
/// process's environment. Only the compiler reads the host here; the interpreter reads the
/// environment through its host adapter and orders it with [`io_environment_of`]
pub fn io_environment(
    overrides: &[(String, Option<String>)],
) -> Result<Vec<(String, String)>, String> {
    let vars = std::env::vars_os()
        .map(|(k, v)| {
            let utf8 =
                |s: std::ffi::OsString| s.into_string().map_err(|_| "non-UTF-8 environment entry");
            Ok((utf8(k)?, utf8(v)?))
        })
        .collect::<Result<Vec<_>, String>>()?;
    io_environment_of(vars, overrides)
}

/// The key and value pairs that IOUtils interns in System.getenv iteration order, for the
/// environment `vars` in the order the process holds them, with `overrides` applied
pub fn io_environment_of(
    mut vars: Vec<(String, String)>,
    overrides: &[(String, Option<String>)],
) -> Result<Vec<(String, String)>, String> {
    for (key, value) in overrides {
        match (vars.iter().position(|(k, _)| k == key), value) {
            (Some(i), Some(v)) => vars[i].1.clone_from(v),
            (None, Some(v)) => vars.push((key.clone(), v.clone())),
            (Some(i), None) => {
                vars.remove(i);
            }
            (None, None) => {}
        }
    }
    // OpenJDK's Unix ProcessEnvironment inserts the native array backwards into
    // a HashMap sized for n + 3. Resize preserves insertion order within each bin
    if !cfg!(unix) {
        return Err("IOEnv iteration order outside Unix".into());
    }
    environment_order(vars)
}

fn environment_order(mut vars: Vec<(String, String)>) -> Result<Vec<(String, String)>, String> {
    vars.reverse();
    let mut capacity = (vars.len() + 3).next_power_of_two();
    let hash = |key: &str| {
        // Arrays.hashCode(byte[]) uses signed bytes and starts with 1
        let h = key.bytes().fold(1u32, |h, b| {
            h.wrapping_mul(31).wrapping_add_signed(i32::from(b as i8))
        });
        (h ^ (h >> 16)) as usize
    };
    // A ninth entry in one bin triggers a resize below MIN_TREEIFY_CAPACITY.
    // At or above it, a tree bin can change the order within the bin, even if a
    // later resize splits it into lists again.
    let mut counts = vec![0u8; capacity];
    for (i, (key, _)) in vars.iter().enumerate() {
        let count = &mut counts[hash(key) & (capacity - 1)];
        *count += 1;
        let collision = *count >= 9;
        if collision && capacity >= 64 {
            return Err("IOEnv iteration order in a tree bin".into());
        }
        let inserted = i + 1;
        if collision || inserted > capacity * 3 / 4 {
            capacity *= 2;
            counts.resize(capacity, 0);
            counts.fill(0);
            for (key, _) in &vars[..inserted] {
                counts[hash(key) & (capacity - 1)] += 1;
            }
        }
    }
    vars.sort_by_key(|(k, _)| hash(k) & (capacity - 1));
    Ok(vars)
}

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
    /// Names seen only in the environment must not enter generated model text
    environment: RefCell<HashSet<String>>,
    ranking: Cell<Ranking>,
    /// The unranked names compared with one another, whose order a later rank could
    /// contradict.
    placed: RefCell<HashSet<String>>,
    // comparing the keys of a storage table is harmless. The order of the
    // members of one TLA+ value is observable in iteration and traces
    ordering_value: Cell<bool>,
    compared_unranked: Cell<bool>,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
enum Ranking {
    #[default]
    Startup,
    TraceOnly,
    UnknownEnvironment,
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
        if self.ranking.get() == Ranking::UnknownEnvironment
            || self.rank(s).is_some()
            || at == MadeAt::AfterSearch
        {
            return Ok(());
        }
        if self.ranking.get() == Ranking::TraceOnly && at != MadeAt::Trace {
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
        if self.ranking.get() == Ranking::Startup {
            self.ranking.set(Ranking::TraceOnly);
        }
        self.placed.borrow_mut().clear();
    }

    /// The names used by the generated model, first ranked first
    pub fn names(&self) -> Vec<String> {
        let made = self.made.borrow();
        let private = self.environment.borrow();
        let mut ns: Vec<(&str, usize)> = self
            .read
            .iter()
            .map(|(n, &r)| (n.as_str(), r))
            .chain(
                made.iter()
                    .filter(|(n, _)| !private.contains(*n))
                    .map(|(n, &m)| (n.as_str(), self.read.len() + m)),
            )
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
                if self.ranking.get() == Ranking::Startup {
                    let mut placed = self.placed.borrow_mut();
                    for n in [a, b] {
                        if !placed.contains(n) {
                            placed.insert(n.to_string());
                        }
                    }
                } else if self.ordering_value.get() {
                    self.compared_unranked.set(true);
                }
                a.cmp(b)
            }
        }
    }
}

/// Who answers for an unranked pair a scoped comparison met
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unranked {
    // the model's order records it, for the search-order check to refuse on
    Record,
    // the scope returns it to its caller, which refuses or tries another way
    Return,
}

/// Shared name ranks for one model, including strings interned during startup
#[derive(Clone, Debug, Default)]
pub struct TlcNameOrder {
    ranks: Rc<NameRanks>,
}

impl TlcNameOrder {
    /// Sort a TLA+ collection and record unranked comparisons in its members
    pub fn sort_value_by<T>(&self, xs: &mut [T], cmp: impl FnMut(&T, &T) -> Ordering) {
        self.scoped(Unranked::Record, || xs.sort_by(cmp));
    }

    /// Run `compare`, which orders or compares TLA+ values, and fail if it compared two names
    /// whose TLC order is not known, rather than answer with their text order. The failure is
    /// the caller's to act on, so a probe that refuses leaves `compared_unranked` as it was
    pub fn observe<T>(&self, compare: impl FnOnce() -> T) -> Result<T, String> {
        match self.scoped(Unranked::Return, compare) {
            (out, false) => Ok(out),
            (_, true) => {
                Err("a comparison of strings whose TLC interning order is not known".to_string())
            }
        }
    }

    // every comparison of a value's names goes through one scope, so no caller can forget
    // to record that an unranked pair fell back to text order
    fn scoped<T>(&self, unranked_pair: Unranked, compare: impl FnOnce() -> T) -> (T, bool) {
        let ranks = &self.ranks;
        let ordering = ranks.ordering_value.replace(true);
        let earlier = ranks.compared_unranked.replace(false);
        let out = compare();
        let unranked = ranks.compared_unranked.get();
        ranks.ordering_value.set(ordering);
        let recorded = unranked && unranked_pair == Unranked::Record;
        ranks.compared_unranked.set(earlier || recorded);
        (out, unranked)
    }
    /// Creates an order from `names`, each ranked by its first occurrence.
    pub fn new(names: impl IntoIterator<Item = String>) -> Self {
        TlcNameOrder {
            ranks: Rc::new(NameRanks::new(names)),
        }
    }

    /// When TLC interned `name`, if known.
    pub fn rank(&self, name: &str) -> Option<usize> {
        self.ranks.rank(name)
    }

    /// Notes string `s`, which TLC made, and so interned, `at`.
    pub fn intern(&self, s: &str, at: MadeAt) -> Result<(), String> {
        self.ranks.environment.borrow_mut().remove(s);
        self.ranks.make(s, at)
    }

    /// Reserve the rank of an environment string without exporting it in a model
    pub fn intern_environment(&self, s: &str, at: MadeAt) -> Result<(), String> {
        if self.rank(s).is_none() {
            self.ranks.make(s, at)?;
            self.ranks.environment.borrow_mut().insert(s.to_owned());
        }
        Ok(())
    }

    /// Keep the known prefix when IOUtils may have interned later names in any order
    pub fn unknown_environment(&self) {
        self.ranks.ranking.set(Ranking::UnknownEnvironment);
        self.ranks.placed.borrow_mut().clear();
    }

    /// Whether a model can reproduce this order without private environment entries
    pub fn exportable_order(&self) -> bool {
        self.ranks.ranking.get() != Ranking::UnknownEnvironment
            && self.ranks.environment.borrow().is_empty()
    }

    /// Whether ordering a value compared two names with no known TLC rank
    pub fn compared_unranked(&self) -> bool {
        self.ranks.compared_unranked.get()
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

    /// The names used by the generated model, first ranked first
    pub fn names(&self) -> Vec<String> {
        self.ranks.names()
    }

    /// Compares two names directly against this order without relying on thread-local state.
    pub fn cmp_names(&self, a: &str, b: &str) -> Ordering {
        self.ranks.cmp(a, b)
    }

    /// Sorts record fields by the order in which this model interned their names
    pub fn sort_fields<T>(&self, fields: &mut [(String, T)]) {
        fields.sort_by(|a, b| self.cmp_names(&a.0, &b.0));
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
    /// A name ranked by its generation, including names interned after construction
    pub fn staged(s: &str, domain: Option<Rc<()>>, ranks: TlcNameOrder) -> Self {
        Self(Rc::new(AtomData {
            interner_id: 0,
            rank: 0,
            staged: Some((domain, ranks)),
            uncertain: None,
            text: s.into(),
            model_type: model_type(s),
        }))
    }

    /// A different name in the same generation
    pub fn renamed(&self, s: String) -> Self {
        let (domain, ranks) = self.0.staged.as_ref().expect("staged atom");
        Self::staged(&s, domain.clone(), ranks.clone())
    }

    fn domain(&self) -> Option<*const ()> {
        self.0.staged.as_ref()?.0.as_ref().map(Rc::as_ptr)
    }
}
/// A string or model value ranked by TLC intern order
#[derive(Clone)]
pub struct Atom(Rc<AtomData>);

struct AtomData {
    staged: Option<(Option<Rc<()>>, TlcNameOrder)>,
    interner_id: u64,
    rank: u32,
    /// Only the interner that can still publish an answer owns the comparison flag
    uncertain: Option<Weak<Cell<bool>>>,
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
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.staged.is_some()
                && other.0.staged.is_some()
                && self.domain() == other.domain()
                && self.as_str() == other.as_str())
    }
}

impl Eq for Atom {}

impl Hash for Atom {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.interner_id.hash(state);
        if self.0.staged.is_some() {
            self.as_str().hash(state);
        } else {
            self.0.rank.hash(state);
        }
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
            self.domain().cmp(&other.domain()).then_with(|| {
                self.0
                    .staged
                    .as_ref()
                    .expect("staged ranks")
                    .1
                    .cmp_names(self.as_str(), other.as_str())
            })
        } else if self.0.interner_id == other.0.interner_id {
            // Ord must remain total for internal collections. A result that used
            // this tie-break cannot be published as TLC's answer
            if let (Some(used), Some(_)) = (&self.0.uncertain, &other.0.uncertain)
                && let Some(used) = used.upgrade()
            {
                used.set(true);
            }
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
    unknown: RefCell<Option<UnknownOrder>>,
}

struct UnknownOrder {
    prefix: usize,
    compared: Rc<Cell<bool>>,
    reason: String,
}

struct InternCheckpoint<'a> {
    names: &'a Interner,
    ranked: usize,
    compared: Option<bool>,
}

impl Drop for InternCheckpoint<'_> {
    fn drop(&mut self) {
        if self.names.ranked() != self.ranked {
            self.names
                .map
                .borrow_mut()
                .retain(|_, a| a.rank() < self.ranked);
        }
        let mut unknown = self.names.unknown.borrow_mut();
        match self.compared {
            None => *unknown = None,
            Some(was) => unknown
                .as_ref()
                .expect("existing unknown order")
                .compared
                .set(was),
        }
    }
}

impl Default for Interner {
    fn default() -> Self {
        Self {
            id: NEXT_INTERNER_ID.fetch_add(1, AtomicOrdering::Relaxed),
            map: RefCell::new(HashMap::new()),
            unknown: RefCell::default(),
        }
    }
}

impl Interner {
    /// Names created inside `f` must not escape. Their ranks are available again on return.
    pub fn rehearse<T>(&self, f: impl FnOnce() -> T) -> T {
        let _checkpoint = InternCheckpoint {
            names: self,
            ranked: self.ranked(),
            compared: self.unknown.borrow().as_ref().map(|u| u.compared.get()),
        };
        f()
    }

    /// Mark the end of the known prefix before IOUtils interns the environment
    pub fn unknown_environment(&self, reason: String) {
        self.unknown
            .borrow_mut()
            .get_or_insert_with(|| UnknownOrder {
                prefix: self.ranked(),
                compared: Rc::default(),
                reason,
            });
    }

    /// Only names in the known prefix can be replayed in insertion order
    pub fn known_prefix(&self) -> usize {
        self.unknown
            .borrow()
            .as_ref()
            .map_or_else(|| self.ranked(), |u| u.prefix)
    }

    /// Whether another interner can reproduce the order from a list of names
    pub fn can_snapshot_order(&self) -> bool {
        self.unknown.borrow().is_none()
    }

    /// Reject an evaluation that compared distinct names of unknown relative order
    #[inline]
    pub fn check_order(&self) -> Result<(), String> {
        if let Some(u) = self.unknown.borrow().as_ref()
            && u.compared.get()
        {
            return Err(u.reason.clone());
        }
        Ok(())
    }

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
            staged: None,
            interner_id: self.id,
            rank,
            uncertain: self
                .unknown
                .borrow()
                .as_ref()
                .map(|u| Rc::downgrade(&u.compared)),
            text: s.into(),
            model_type: model_type(s),
        }));
        map.insert(s.into(), a.clone());
        a
    }

    /// Every interned name in rank order (first interned first).
    pub fn names(&self) -> Vec<String> {
        self.names_in(0..self.ranked())
    }

    /// Names interned between two snapshots of the rank count, in rank order
    pub fn names_in(&self, ranks: Range<usize>) -> Vec<String> {
        let map = self.map.borrow();
        if ranks.is_empty() {
            return Vec::new();
        }
        let mut ns: Vec<(u32, &str)> = map
            .values()
            .filter(|a| ranks.contains(&a.rank()))
            .map(|a| (a.0.rank, a.as_str()))
            .collect();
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
    fn environment_checks_tree_bins_before_the_load_factor_resize() {
        // nine names share bucket 23 at capacity 64 but split at capacity 128
        let keys = [28, 819, 918, 3090, 5091, 5190, 6081, 6180, 7070];
        let mut vars = (0..41)
            .map(|i| (format!("ENV_{i}"), String::new()))
            .chain(keys.map(|k| (format!("COLLIDE_{k}"), String::new())))
            .collect::<Vec<_>>();
        assert!(environment_order(vars.clone()).is_err());
        // the ninth collision now occurs after entry 49 has resized the table
        vars.swap(0, 41);
        assert_eq!(environment_order(vars).unwrap().len(), 50);
    }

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
    fn live_models_sort_the_same_fields_independently() {
        let first = TlcNameOrder::new(["z".into(), "a".into()]);
        let second = TlcNameOrder::new(["a".into(), "z".into()]);
        let mut fields = [("a".to_owned(), 1), ("z".to_owned(), 2)];
        first.sort_fields(&mut fields);
        assert_eq!(fields[0], ("z".to_owned(), 2));
        second.sort_fields(&mut fields);
        assert_eq!(fields[0], ("a".to_owned(), 1));
        first.sort_fields(&mut fields);
        assert_eq!(fields[0], ("z".to_owned(), 2));
    }

    #[test]
    fn only_observable_order_needs_ranks_for_two_new_names() {
        let order = TlcNameOrder::new(["prefix".into()]);
        order.close();
        // separate states can share an index without forming a TLA+ collection
        assert_eq!(order.cmp_names("a1", "z1"), Ordering::Less);
        let mut fields = ["a1", "prefix"];
        order.sort_value_by(&mut fields, |a, b| order.cmp_names(a, b));
        assert_eq!(fields, ["prefix", "a1"]);
        assert!(!order.compared_unranked());
        // a probe that is told about the unranked pair answers for it
        let probe = order.observe(|| order.cmp_names("z1", "a1"));
        assert!(probe.is_err());
        assert!(!order.compared_unranked());
        order.sort_value_by(&mut ["z1", "a1"], |a, b| order.cmp_names(a, b));
        assert!(order.compared_unranked());
    }

    #[test]
    fn rehearsal_restores_name_ranks_and_uncertain_comparisons() {
        let names = Interner::with_order(["prefix".into()]);
        names.rehearse(|| {
            names.unknown_environment("temporary".into());
            assert!(names.atom("z") < names.atom("a"));
            assert_eq!(names.check_order(), Err("temporary".into()));
        });
        assert!(names.can_snapshot_order());
        assert_eq!(names.atom("a").rank(), 1);
        assert_eq!(names.atom("z").rank(), 2);

        names.unknown_environment("existing".into());
        let first = names.atom("first");
        let second = names.atom("second");
        names.rehearse(|| {
            assert!(first < second);
            assert_eq!(names.check_order(), Err("existing".into()));
        });
        assert_eq!(names.check_order(), Ok(()));
        assert_eq!(names.known_prefix(), 3);
        assert!(first < second);
        names.rehearse(|| assert_eq!(names.atom("third").rank(), 5));
        assert_eq!(names.check_order(), Err("existing".into()));
    }

    #[test]
    fn unknown_environment_keeps_the_prefix_and_refuses_only_uncertain_order() {
        let names = Interner::with_order(["prefix".into()]);
        names.unknown_environment("unknown order".into());
        let z = names.atom("z");
        let a = names.atom("a");
        assert_eq!(names.known_prefix(), 1);
        assert!(names.atom("prefix") < z);
        assert_ne!(a, z);
        assert_eq!(a.cmp(&a), Ordering::Equal);
        assert_eq!(names.check_order(), Ok(()));
        let _ = a.cmp(&z);
        assert_eq!(names.check_order(), Err("unknown order".into()));

        let order = TlcNameOrder::new(["prefix".into()]);
        order.unknown_environment();
        order.intern("z", MadeAt::Startup).unwrap();
        order.close();
        order.intern("a", MadeAt::Trace).unwrap();
        assert_eq!(order.fields(&["z", "prefix"]), Some(vec![1, 0]));
        assert_eq!(order.fields(&["z", "a"]), None);
    }

    #[test]
    fn environment_only_names_stay_out_of_generated_text() {
        let order = TlcNameOrder::new(["read".into()]);
        order.intern_environment("unused", MadeAt::Startup).unwrap();
        order
            .intern_environment("computed", MadeAt::Startup)
            .unwrap();
        order.intern("other", MadeAt::Startup).unwrap();
        order.intern("computed", MadeAt::Startup).unwrap();
        assert_eq!(order.rank("unused"), Some(1));
        assert_eq!(order.names(), ["read", "computed", "other"]);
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
