//! The intern arena: canonical construction, resolution and content hashes

use std::collections::HashMap;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

use warpspec_value::canon::{
    Build, CheckedGraph, CheckedSet, Decline, Held, MadeStrings, ResourceStop, SortId, Sorts,
    Store, model_type, ops,
};

use crate::error::{Rt, RtError, Unanswered};
use crate::snapshot::SeedIdentity;
use crate::table::{Full, Payload, Table, nameable};
use crate::value::{ArenaVal, DynVal, Handle, Key, ModelId, StrId};

/// How an arena's value table is sharded
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaConfig {
    /// `2^shard_bits` shards, at most 16 bits. More shards mean less contention between
    /// threads interning at once and fewer values a shard may hold: a shard holds at most
    /// `2^(32 - shard_bits) - 1` values
    pub shard_bits: u32,
    /// A lower limit on the values one shard holds, mainly to test running out of room
    pub shard_capacity: u32,
}

impl Default for ArenaConfig {
    /// 64 shards, each holding up to `2^26 - 1` values
    fn default() -> Self {
        ArenaConfig {
            shard_bits: 6,
            shard_capacity: u32::MAX,
        }
    }
}

impl ArenaConfig {
    /// The layout with the capacity a table of these shards really has: no more than its ids
    /// can name
    pub(crate) fn effective(self) -> Self {
        if self.shard_bits > MAX_SHARD_BITS {
            return self;
        }
        ArenaConfig {
            shard_bits: self.shard_bits,
            shard_capacity: self.shard_capacity.min(nameable(self.shard_bits)),
        }
    }
}

/// The most shard bits a layout may have
pub(crate) const MAX_SHARD_BITS: u32 = 16;

/// What an arena holds and the memory it takes, as [`InternArena::occupancy`] finds it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Occupancy {
    /// Distinct values. Interning a value again adds none
    pub values: u64,
    /// Distinct strings, record field names included
    pub strings: u64,
    /// Distinct model values
    pub models: u64,
    /// The members, entries and text the values hold, outside the tables
    pub payload_bytes: u64,
    /// The tables themselves, with room for entries still to come
    pub table_bytes: u64,
}

/// A value of one arena, which cannot outlive it
///
/// A bare [`Handle`] is an id any arena may read as a value of its own. This one was checked
/// against its arena when it was [bound](InternArena::bind), so reading it cannot fail, and the
/// borrow ends with the arena:
///
/// ```compile_fail,E0505
/// use warpspec_intern::InternArena;
/// let arena = InternArena::new();
/// let value = arena.bind(arena.empty_set()).unwrap();
/// drop(arena);
/// value.get();
/// ```
#[derive(Clone, Copy)]
pub struct Bound<'a> {
    arena: &'a InternArena,
    handle: Handle,
}

impl<'a> Bound<'a> {
    /// The value itself
    pub fn get(self) -> &'a ArenaVal {
        self.arena.get(self.handle)
    }

    /// The id, which only this value's arena gives meaning to
    pub fn handle(self) -> Handle {
        self.handle
    }

    /// The arena the value lives in
    pub fn arena(self) -> &'a InternArena {
        self.arena
    }
}

/// Equal only within one arena, where handles are equal exactly when their values are
impl PartialEq for Bound<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.arena, other.arena) && self.handle == other.handle
    }
}

impl Eq for Bound<'_> {}

/// The strings table's shards
pub(crate) const STR_SHARD_BITS: u32 = 4;

/// TLC's order on strings and model values, which also orders record fields: by when TLC
/// first interned each name (`UniqueString`). A generated model knows the names its spec
/// and cfg intern before checking starts; any other name is ranked after all of them, by
/// when the arena first interns it, as TLC ranks a string it builds while checking
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NameOrder(HashMap<Box<str>, u32>);

impl NameOrder {
    /// The order of `names`, each ranked by its first occurrence
    pub fn new<'s>(names: impl IntoIterator<Item = &'s str>) -> Self {
        let mut rank = HashMap::new();
        for n in names {
            let next = rank.len() as u32;
            rank.entry(n.into()).or_insert(next);
        }
        NameOrder(rank)
    }

    /// The rank of a name known before checking starts
    pub(crate) fn rank(&self, name: &str) -> Option<u32> {
        self.0.get(name).copied()
    }

    /// The first rank of a name the order does not know
    pub(crate) fn first_new(&self) -> u32 {
        self.0.len() as u32
    }
}

/// A string or model value name with its place in TLC's order
pub(crate) struct Named {
    pub(crate) text: Box<str>,
    pub(crate) rank: u32,
}

impl Payload for Named {
    fn payload_bytes(&self) -> usize {
        self.text.len()
    }
}

/// A stored value with what is known about it without walking it
pub(crate) struct Node {
    pub(crate) val: ArenaVal,
    /// The value's sort in the arena's [`Sorts`], which proves two values comparable
    pub(crate) sort: SortId,
    /// Whether a model value occurs anywhere inside, so a symmetry permutation can skip
    /// values without one
    pub(crate) has_model: bool,
}

impl Payload for Node {
    fn payload_bytes(&self) -> usize {
        match &self.val {
            ArenaVal::Bool(_) | ArenaVal::Int(_) | ArenaVal::Str(_) | ArenaVal::Model(_) => 0,
            ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) | ArenaVal::Seq(xs) => size_of_val(&**xs),
            ArenaVal::Record(fs) => size_of_val(&**fs),
            ArenaVal::Func(kv) => size_of_val(&**kv),
        }
    }
}

/// A value with no parts, whose sort the arena knows without a checked collection
#[derive(Clone, Copy, Debug)]
pub(crate) enum Scalar {
    Bool(bool),
    Int(i32),
    Str(StrId),
    Model(ModelId),
}

/// Handles of values every arena holds from the start
#[derive(Clone, Copy)]
pub(crate) struct Consts {
    pub(crate) fls: Handle,
    pub(crate) tru: Handle,
    pub(crate) empty_seq: Handle,
    pub(crate) empty_set: Handle,
}

/// A concurrent arena of canonical, hash-consed TLA+ values
///
/// Values are immutable and never freed while the arena lives, so a [`Handle`] stays valid
/// and canonical for the whole run: states built from handles compare and fingerprint
/// exactly. Every method takes `&self` and may be called from any number of threads
pub struct InternArena {
    pub(crate) vals: Table<Node>,
    pub(crate) strs: Table<Named>,
    pub(crate) models: Table<Named>,
    pub(crate) consts: Consts,
    pub(crate) order: NameOrder,
    pub(crate) seed: Option<Arc<SeedIdentity>>,
    /// The rank the next name the order does not know gets; strings and model values share
    /// it, as they share TLC's table of names
    pub(crate) next_rank: AtomicU32,
    /// The sorts of the values held, each kept on its node
    pub(crate) sorts: Sorts,
    /// The first operation a generated model asked for that got neither a value nor TLC's
    /// error, which leaves the run that asked with no verdict
    unanswered: OnceLock<Unanswered>,
}

const K: u64 = 0x517c_c1b7_2722_0a95;

/// MurmurHash3's 64-bit finalizer
pub(crate) fn fmix64(mut k: u64) -> u64 {
    k ^= k >> 33;
    k = k.wrapping_mul(0xff51_afd7_ed55_8ccd);
    k ^= k >> 33;
    k = k.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    k ^ (k >> 33)
}

/// A stable hasher, the same on every run and platform, so content hashes and the shard a
/// value lands in do not depend on the process
pub(crate) struct Hasher(u64);

impl Hasher {
    pub(crate) fn new(tag: u64) -> Self {
        Hasher(fmix64(tag ^ 0x7761_7270_7370_6563))
    }

    pub(crate) fn add(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(K);
    }

    pub(crate) fn finish(self) -> u64 {
        fmix64(self.0)
    }
}

pub(crate) fn hash_str(s: &str) -> u64 {
    hash_bytes(0x5354_5200, s.as_bytes())
}

/// A stable hash of `bytes`, kept apart from other uses by `tag`
pub(crate) fn hash_bytes(tag: u64, bytes: &[u8]) -> u64 {
    let mut h = Hasher::new(tag);
    h.add(bytes.len() as u64);
    for c in bytes.chunks(8) {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        h.add(u64::from_le_bytes(w));
    }
    h.finish()
}

/// Tags that keep the content hashes of different kinds apart
pub(crate) mod tag {
    pub(crate) const BOOL: u64 = 1;
    pub(crate) const INT: u64 = 2;
    pub(crate) const STR: u64 = 3;
    pub(crate) const MODEL: u64 = 4;
    pub(crate) const SET: u64 = 5;
    pub(crate) const SEQ: u64 = 6;
    pub(crate) const RECORD: u64 = 7;
    pub(crate) const FUNC: u64 = 8;
    pub(crate) const UNSORTED: u64 = 9;
}

fn full(table: &'static str) -> impl Fn(Full) -> ResourceStop {
    move |_| ResourceStop::Capacity { table }
}

impl Default for InternArena {
    fn default() -> Self {
        InternArena::new()
    }
}

impl InternArena {
    /// An arena of 64 shards
    pub fn new() -> Self {
        InternArena::with_config(ArenaConfig::default())
    }

    /// This arena ordering strings and model values as `order` does, rather than by content
    ///
    /// # Panics
    ///
    /// When the arena already holds a string or a model value, which sets sorted under the
    /// old order may hold
    pub fn with_order(mut self, order: NameOrder) -> Self {
        assert!(
            self.str_count() == 0 && self.model_count() == 0,
            "an arena's order is set before it holds strings or model values"
        );
        self.next_rank = AtomicU32::new(order.first_new());
        self.order = order;
        self
    }

    /// # Panics
    ///
    /// When `config.shard_bits` is over 16, or the capacity leaves no room for the four
    /// values every arena holds
    pub fn with_config(config: ArenaConfig) -> Self {
        Self::try_with_config(config).expect("valid arena configuration with room for built-ins")
    }

    /// Build the value table or report why its layout cannot hold the built-ins
    pub fn try_with_config(config: ArenaConfig) -> Rt<Self> {
        if config.shard_bits > MAX_SHARD_BITS {
            return Err(crate::Decline::Layout("more than 2^16 shards".into()).into());
        }
        let mut a = Self::empty(config);
        a.consts = a.store_consts()?;
        Ok(a)
    }

    /// Stores the four values every arena holds
    pub(crate) fn store_consts(&self) -> Result<Consts, ResourceStop> {
        Ok(Consts {
            fls: self.store_atom(Scalar::Bool(false))?,
            tru: self.store_atom(Scalar::Bool(true))?,
            // the empty function and the empty set have no parts to check
            empty_seq: self.store_key(Key::Seq(&[]), SortId::EMPTY_FCN)?,
            empty_set: self.store_key(Key::Set(&[]), SortId::EMPTY_SET)?,
        })
    }

    /// An arena holding nothing, whose constants are filled in by the caller
    pub(crate) fn empty(config: ArenaConfig) -> Self {
        InternArena {
            vals: Table::new(config.shard_bits, config.shard_capacity),
            strs: Table::new(STR_SHARD_BITS, u32::MAX),
            models: Table::new(0, u32::MAX),
            order: NameOrder::default(),
            seed: None,
            next_rank: AtomicU32::new(0),
            sorts: Sorts::new(),
            unanswered: OnceLock::new(),
            consts: Consts {
                fls: Handle::FAILED,
                tru: Handle::FAILED,
                empty_seq: Handle::FAILED,
                empty_set: Handle::FAILED,
            },
        }
    }

    /// The first operation asked of this arena through the generated models' boundary
    /// ([`crate::gm`]) that got neither a value nor TLC's error. That boundary reports only
    /// whether an operation succeeded, so the run reads this once it ends: a run that met one
    /// has no verdict
    pub fn unanswered(&self) -> Option<&Unanswered> {
        self.unanswered.get()
    }

    /// Keeps `e` as [`InternArena::unanswered`] when it is the first error that leaves an
    /// operation unanswered
    pub(crate) fn note(&self, e: &RtError) {
        if self.unanswered.get().is_none()
            && let Some(why) = e.unanswered()
        {
            // a later one adds nothing: one is enough to withhold the verdict
            let _ = self.unanswered.set(why);
        }
    }

    pub fn made_strings(&self) -> MadeStrings {
        if self.next_rank.load(Ordering::Relaxed) > self.order.first_new() {
            MadeStrings::Some
        } else {
            MadeStrings::None
        }
    }

    pub(crate) fn made_name(&self, s: StrId) -> bool {
        self.str_rank(s) >= self.order.first_new()
    }

    pub(crate) fn uncertain_order(&self) {
        self.note(&RtError::Decline(Decline::NameOrder(
            "compared strings first made during search".into(),
        )));
    }

    /// The configuration the arena was built with
    pub fn config(&self) -> ArenaConfig {
        ArenaConfig {
            shard_bits: self.vals.shard_bits(),
            shard_capacity: self.vals_cap(),
        }
    }

    fn vals_cap(&self) -> u32 {
        self.vals.cap()
    }

    /// How many distinct values the arena holds
    pub fn len(&self) -> usize {
        self.vals.len()
    }

    /// What the arena holds and the memory it takes, for a report at the end of a run or
    /// between its steps: counting locks each shard in turn
    pub fn occupancy(&self) -> Occupancy {
        let (vals, strs, models) = (self.vals.usage(), self.strs.usage(), self.models.usage());
        let sum = |f: fn(&crate::table::Usage) -> u64| {
            [&vals, &strs, &models]
                .into_iter()
                .map(f)
                .fold(0, u64::saturating_add)
        };
        Occupancy {
            values: vals.entries,
            strings: strs.entries,
            models: models.entries,
            payload_bytes: sum(|u| u.payload_bytes),
            table_bytes: sum(|u| u.table_bytes),
        }
    }

    /// Whether the arena holds no values, as when seeding a compiled model failed
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// How many distinct strings the arena holds
    pub fn str_count(&self) -> usize {
        self.strs.len()
    }

    /// How many model values the arena has numbered
    pub fn model_count(&self) -> usize {
        self.models.len()
    }

    /// The value a validated handle names. Use [`Self::resolve`] for external ids
    ///
    /// # Panics
    ///
    /// When the handle is not one of this arena's
    pub fn get(&self, h: Handle) -> &ArenaVal {
        &self.vals.get(h.0).value.val
    }

    /// The value a handle names, or none when the arena never handed it out
    pub fn try_get(&self, h: Handle) -> Option<&ArenaVal> {
        self.vals.try_get(h.0).map(|e| &e.value.val)
    }

    /// Resolve an id from a state, a callback or a compiled operation
    #[inline]
    pub fn resolve(&self, h: Handle) -> Rt<&ArenaVal> {
        self.try_get(h).ok_or(RtError::InvalidHandle(h))
    }

    /// The value a handle names, kept with this arena, or an error for an id it never gave
    pub fn bind(&self, h: Handle) -> Rt<Bound<'_>> {
        Ok(Bound {
            arena: self,
            handle: self.checked(h)?,
        })
    }

    #[inline]
    pub(crate) fn checked(&self, h: Handle) -> Rt<Handle> {
        self.resolve(h).map(|_| h)
    }

    pub(crate) fn node(&self, h: Handle) -> &Node {
        &self.vals.get(h.0).value
    }

    /// A 64-bit hash of the value's content, the same in every run and on every platform
    /// whatever the handle ids are: a content address for checkpoints or fingerprints
    /// that must agree across runs. Unlike handles it is not collision-free
    pub fn content_hash(&self, h: Handle) -> u64 {
        self.vals.get(h.0).hash
    }

    /// The string an id names
    pub fn str(&self, s: StrId) -> &str {
        &self.strs.get(s.0).value.text
    }

    /// The place of a name in TLC's order: its known rank, or else the next free one,
    /// taken only when the name is first interned
    fn named(&self, text: &str) -> Named {
        let rank = self
            .order
            .rank(text)
            .unwrap_or_else(|| self.next_rank.fetch_add(1, Ordering::Relaxed));
        Named {
            text: text.into(),
            rank,
        }
    }

    /// The rank of a string in TLC's order
    pub(crate) fn str_rank(&self, s: StrId) -> u32 {
        self.strs.get(s.0).value.rank
    }

    /// The rank of a model value's name in TLC's order
    pub(crate) fn model_rank(&self, m: ModelId) -> u32 {
        self.models.get(m.0).value.rank
    }
    /// The id of a string, interning it
    pub fn str_id(&self, s: &str) -> Rt<StrId> {
        Ok(self.store_str(s)?)
    }

    /// [`InternArena::str_id`], stopping when the strings table is full
    pub(crate) fn store_str(&self, s: &str) -> Result<StrId, ResourceStop> {
        let (id, _) = self
            .strs
            .intern(hash_str(s), s, |a, b| &*a.text == b, || self.named(s))
            .map_err(full("intern arena's string"))?;
        Ok(StrId(id))
    }

    /// The name of a model value
    pub fn model_name(&self, m: ModelId) -> &str {
        &self.models.get(m.0).value.text
    }

    /// The id of the model value named `name`, numbering it when it is new. Numbering a
    /// cfg's model values up front, in one order, keeps their ids the same across runs
    pub fn model_id(&self, name: &str) -> Rt<ModelId> {
        let (id, _) = self
            .models
            .intern(
                hash_str(name),
                name,
                |a, b| &*a.text == b,
                || self.named(name),
            )
            .map_err(full("intern arena's model value"))?;
        Ok(ModelId(id))
    }

    /// The model value with id `m`, or none when it was never numbered
    pub fn try_model(&self, m: ModelId) -> Option<&str> {
        self.models.try_get(m.0).map(|e| &*e.value.text)
    }

    /// The handle of a value with no parts, interning it; stops when the values table is full.
    /// A compound value is stored only from a checked collection ([`Build`])
    pub(crate) fn store_atom(&self, atom: Scalar) -> Result<Handle, ResourceStop> {
        let (key, sort) = match atom {
            Scalar::Bool(b) => (Key::Bool(b), SortId::BOOL),
            Scalar::Int(i) => (Key::Int(i), SortId::INT),
            Scalar::Str(s) => (Key::Str(s), SortId::STR),
            Scalar::Model(m) => (
                Key::Model(m),
                self.sorts.model(model_type(self.model_name(m))),
            ),
        };
        self.store_key(key, sort)
    }

    /// The handle of the value `key` describes, of `sort`, interning it; stops when the values
    /// table is full. A compound key comes only from a checked collection, which computed its
    /// sort
    pub(crate) fn store_key(&self, key: Key<'_>, sort: SortId) -> Result<Handle, ResourceStop> {
        let (hash, has_model) = self.hash_key(key);
        let (id, _) = self
            .vals
            .intern(
                hash,
                &key,
                |n, k| n.val.key() == *k,
                || Node {
                    val: key.to_val(),
                    sort,
                    has_model,
                },
            )
            .map_err(full("intern arena's value"))?;
        let h = Handle(id);
        // a sort is a function of the value, so a value met again has the sort it was stored with
        debug_assert_eq!(self.node(h).sort, sort);
        Ok(h)
    }

    /// A value's content hash, from its children's, and whether it holds a model value
    pub(crate) fn hash_key(&self, key: Key<'_>) -> (u64, bool) {
        self.hash_parts(key, &mut |h: Handle| {
            let e = self.vals.get(h.0);
            (e.hash, e.value.has_model)
        })
    }

    /// A value's content hash and whether it holds a model value, given each child's
    pub(crate) fn hash_parts(
        &self,
        key: Key<'_>,
        child: &mut dyn FnMut(Handle) -> (u64, bool),
    ) -> (u64, bool) {
        let mut model = false;
        let hash = match key {
            Key::Bool(b) => {
                let mut h = Hasher::new(tag::BOOL);
                h.add(u64::from(b));
                h.finish()
            }
            Key::Int(i) => {
                let mut h = Hasher::new(tag::INT);
                h.add(u64::from(i as u32));
                h.finish()
            }
            Key::Str(s) => {
                let mut h = Hasher::new(tag::STR);
                h.add(self.strs.get(s.0).hash);
                h.finish()
            }
            Key::Model(m) => {
                model = true;
                let mut h = Hasher::new(tag::MODEL);
                h.add(self.models.get(m.0).hash);
                h.finish()
            }
            Key::Set(xs) | Key::Unsorted(xs) | Key::Seq(xs) => {
                let mut h = Hasher::new(match key {
                    Key::Set(_) => tag::SET,
                    Key::Unsorted(_) => tag::UNSORTED,
                    _ => tag::SEQ,
                });
                h.add(xs.len() as u64);
                for &x in xs {
                    let (c, m) = child(x);
                    h.add(c);
                    model |= m;
                }
                h.finish()
            }
            Key::Record(fs) => {
                let mut h = Hasher::new(tag::RECORD);
                h.add(fs.len() as u64);
                for &(n, x) in fs {
                    h.add(self.strs.get(n.0).hash);
                    let (c, m) = child(x);
                    h.add(c);
                    model |= m;
                }
                h.finish()
            }
            Key::Func(kv) => {
                let mut h = Hasher::new(tag::FUNC);
                h.add(kv.len() as u64);
                for &(k, x) in kv {
                    let (ck, mk) = child(k);
                    let (cx, mx) = child(x);
                    h.add(ck);
                    h.add(cx);
                    model |= mk | mx;
                }
                h.finish()
            }
        };
        (hash, model)
    }

    /// `TRUE` or `FALSE`, or a resource stop if the arena failed to seed
    pub fn intern_bool(&self, b: bool) -> Rt<Handle> {
        Ok(self.make_bool(b)?)
    }

    /// An integer, refused outside TLC's 32-bit range
    pub fn intern_int(&self, i: i64) -> Rt<Handle> {
        ops::int(self, i)
    }

    /// A string value
    pub fn intern_str(&self, s: &str) -> Rt<Handle> {
        Ok(self.make_str(s)?)
    }

    /// The string value of an interned string
    pub fn intern_str_id(&self, s: StrId) -> Rt<Handle> {
        if self.strs.try_get(s.raw()).is_none() {
            return Err(crate::Decline::Layout(format!("unknown string id {}", s.raw())).into());
        }
        Ok(self.store_atom(Scalar::Str(s))?)
    }

    /// A model value
    pub fn intern_model(&self, m: ModelId) -> Rt<Handle> {
        if self.try_model(m).is_none() {
            return Err(crate::Decline::Layout(format!("unknown model id {}", m.raw())).into());
        }
        Ok(self.store_atom(Scalar::Model(m))?)
    }

    /// The model value named `name`, numbering it when it is new
    pub fn intern_model_named(&self, name: &str) -> Rt<Handle> {
        let m = self.model_id(name)?;
        self.intern_model(m)
    }

    /// `<<>>`
    pub fn empty_seq(&self) -> Handle {
        self.consts.empty_seq
    }

    /// `{}`
    pub fn empty_set(&self) -> Handle {
        self.consts.empty_set
    }

    /// The set of `xs`, sorted in TLC's order and deduplicated; declined when two members are
    /// not proven comparable
    pub fn intern_set(&self, xs: Vec<Handle>) -> Rt<Handle> {
        self.holding(Held::ANY).set(xs)
    }

    /// The sequence (or tuple) `<<xs[0], xs[1], ...>>`
    pub fn intern_seq(&self, xs: &[Handle]) -> Rt<Handle> {
        for &x in xs {
            self.checked(x)?;
        }
        ops::seq(self, xs.to_vec())
    }

    /// The record with these fields, sorted by name; `[]` with no fields is the function on
    /// the empty set, `<<>>`
    pub fn intern_record(&self, fs: Vec<(StrId, Handle)>) -> Rt<Handle> {
        for &(_, v) in &fs {
            self.checked(v)?;
        }
        ops::record(self, fs)
    }

    /// The record with these named fields
    pub fn intern_record_named(&self, fs: &[(&str, Handle)]) -> Rt<Handle> {
        let fs = fs
            .iter()
            .map(|&(n, h)| Ok((self.str_id(n)?, h)))
            .collect::<Rt<Vec<_>>>()?;
        self.intern_record(fs)
    }

    /// The function with this graph, in canonical form: on `1..n` or the empty set a
    /// sequence, on a nonempty set of strings a record, otherwise sorted by key in TLC's
    /// order. A key given twice with one value counts once; with two it is TLC's error.
    /// Declined when two keys are not proven comparable
    pub fn intern_func(&self, kv: Vec<(Handle, Handle)>) -> Rt<Handle> {
        self.holding(Held::ANY).func(kv)
    }

    /// The set a program lists as `xs`. It sorted them knowing which classes it builds and the
    /// order they were written in, which their sorts tell here only where they join
    pub(crate) fn intern_listed(&self, xs: Vec<Handle>) -> Rt<Handle> {
        match self.join(&mut xs.iter().copied())? {
            true => self.intern_set(xs),
            false => Ok(CheckedSet::sorted(self, xs)?.build()?),
        }
    }

    /// The set a program holds as `xs`, which it knows TLC fails to sort
    pub(crate) fn intern_unsorted(&self, xs: Vec<Handle>) -> Rt<Handle> {
        for &x in &xs {
            self.checked(x)?;
        }
        Ok(CheckedSet::unsorted(self, xs)?.build()?)
    }

    /// The function a program lists as `kv`, as [`Self::intern_listed`] takes a set
    pub(crate) fn intern_graph(&self, kv: Vec<(Handle, Handle)>) -> Rt<Handle> {
        match self.join(&mut kv.iter().map(|(k, _)| *k))? {
            true => self.intern_func(kv),
            false => {
                for &(_, x) in &kv {
                    self.checked(x)?;
                }
                Ok(CheckedGraph::sorted(self, kv)?.build()?)
            }
        }
    }

    /// Whether the sorts of `xs` join
    fn join(&self, xs: &mut dyn Iterator<Item = Handle>) -> Rt<bool> {
        let mut sorts = Vec::new();
        for x in xs {
            self.checked(x)?;
            sorts.push(self.sort(x));
        }
        Ok(self.sorts.join_all(sorts).is_some())
    }

    /// Interns an owned value and everything inside it
    pub fn intern(&self, v: &DynVal) -> Rt<Handle> {
        match v {
            DynVal::Bool(b) => Ok(self.make_bool(*b)?),
            DynVal::Int(i) => Ok(self.make_int(*i)?),
            DynVal::Str(s) => self.intern_str(s),
            DynVal::Model(m) => self.intern_model_named(m),
            DynVal::Set(xs) => {
                let xs = xs.iter().map(|x| self.intern(x)).collect::<Rt<Vec<_>>>()?;
                self.intern_set(xs)
            }
            DynVal::Seq(xs) => {
                let xs = xs.iter().map(|x| self.intern(x)).collect::<Rt<Vec<_>>>()?;
                self.intern_seq(&xs)
            }
            DynVal::Record(fs) => {
                let fs = fs
                    .iter()
                    .map(|(n, x)| Ok((self.str_id(n)?, self.intern(x)?)))
                    .collect::<Rt<Vec<_>>>()?;
                self.intern_record(fs)
            }
            DynVal::Func(kv) => {
                let kv = kv
                    .iter()
                    .map(|(k, x)| Ok((self.intern(k)?, self.intern(x)?)))
                    .collect::<Rt<Vec<_>>>()?;
                self.intern_func(kv)
            }
        }
    }

    /// The canonical owned form of an interned value
    pub fn decode(&self, h: Handle) -> DynVal {
        match self.get(h) {
            ArenaVal::Bool(b) => DynVal::Bool(*b),
            ArenaVal::Int(i) => DynVal::Int(*i),
            ArenaVal::Str(s) => DynVal::Str(self.str(*s).into()),
            ArenaVal::Model(m) => DynVal::Model(self.model_name(*m).into()),
            ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) => {
                DynVal::Set(xs.iter().map(|&x| self.decode(x)).collect())
            }
            ArenaVal::Seq(xs) => DynVal::Seq(xs.iter().map(|&x| self.decode(x)).collect()),
            ArenaVal::Record(fs) => DynVal::Record(
                fs.iter()
                    .map(|&(n, x)| (self.str(n).into(), self.decode(x)))
                    .collect(),
            ),
            ArenaVal::Func(kv) => DynVal::Func(
                kv.iter()
                    .map(|&(k, x)| (self.decode(k), self.decode(x)))
                    .collect(),
            ),
        }
    }
}
