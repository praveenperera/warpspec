//! Checkpoints: exporting an arena and importing it with every handle unchanged
//!
//! A snapshot lists each table shard by shard in index order. Importing replays the
//! shards in that order, so each value lands at the same shard and index, and its handle,
//! [`StrId`] and [`ModelId`] are the ones the exporting arena gave it: state vectors saved
//! with the snapshot stay valid. Every value's content hash is recomputed from its
//! children and must place it in the shard it came from, and every set, record and
//! function is checked by the value core's checked collections, as interning checks it:
//! strictly in TLC's order, of one sort across the whole collection, and in its one canonical
//! form. That also gives each value its sort. The byte form ends in a checksum of everything
//! before it, so a damaged snapshot is refused rather than misread, even when the damage
//! leaves it well formed. Values are not re-sorted, so a snapshot must come from
//! [`InternArena::export_arena`]
//!
//! Each string and model value keeps its rank in TLC's order, so names first interned
//! while checking keep the order they were interned in after a restore. A compiled snapshot
//! also carries the complete seed. Its shard prefixes must equal a fresh replay; runtime
//! insertions can never supply a missing constant or disguise a different seed

use std::collections::HashSet;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::AtomicU32;

use warpspec_value::canon::{
    CheckedFields, CheckedGraph, CheckedSeq, CheckedSet, Node, Read, SortId, Sorts, Store,
    model_type,
};

use crate::arena::{
    ArenaConfig, InternArena, MAX_SHARD_BITS, NameOrder, Named, STR_SHARD_BITS, hash_bytes,
    hash_str,
};
use crate::canon::node_of;
use crate::error::RtError;
use crate::value::{ArenaVal, Handle, ModelId, StrId};

/// The exact inputs to seed replay, including names that no constant uses yet
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SeedIdentity {
    pub order: Vec<String>,
    pub steps: Vec<u32>,
    pub strs: Vec<String>,
}

impl SeedIdentity {
    pub(crate) fn order(&self) -> NameOrder {
        NameOrder::new(self.order.iter().map(String::as_str))
    }
}

/// Why a compiled model cannot install a checkpoint
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RestoreError {
    /// The seed or table layout differs from the model, as
    /// [`SeedImage::check`](crate::SeedImage::check) tells apart, or the seeded entries do
    IdentityMismatch,
    /// The checkpoint is malformed
    Invalid(SnapshotError),
    /// The model cannot replay its own constants
    Seed(RtError),
    /// The model has already published an arena
    InUse,
}

impl fmt::Display for RestoreError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::IdentityMismatch => {
                f.write_str("checkpoint has a different arena seed or layout")
            }
            Self::Invalid(e) => e.fmt(f),
            Self::Seed(e) => write!(f, "cannot seed the model's arena: {e}"),
            Self::InUse => f.write_str("the model's arena is already in use"),
        }
    }
}

impl std::error::Error for RestoreError {}

/// A consistent copy of an arena's contents
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    seed: Option<Arc<SeedIdentity>>,
    pub config: ArenaConfig,
    /// Model value names in id order
    pub models: Vec<Name>,
    /// Each string shard's strings in index order
    pub strs: Vec<Vec<Name>>,
    /// Each value shard's values in index order
    pub vals: Vec<Vec<ArenaVal>>,
}

/// A string or model value name and its rank in TLC's order
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub rank: u32,
}

impl Name {
    fn of(n: &Named) -> Self {
        Name {
            text: n.text.to_string(),
            rank: n.rank,
        }
    }

    fn named(&self) -> Named {
        Named {
            text: self.text.as_str().into(),
            rank: self.rank,
        }
    }
}

/// A snapshot that cannot be imported
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotError(pub String);

impl fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "invalid arena snapshot: {}", self.0)
    }
}

impl std::error::Error for SnapshotError {}

fn bad(m: impl Into<String>) -> SnapshotError {
    SnapshotError(m.into())
}

/// What restoring a snapshot value finds from its children: its content hash, whether it
/// holds a model value, and its sort
#[derive(Clone, Copy)]
struct Found {
    hash: u64,
    has_model: bool,
    sort: SortId,
}

/// Where the walk over a snapshot value stands
#[derive(Clone, Copy)]
enum Visit {
    Unseen,
    /// Its children are being visited, so meeting it again is a cycle
    Open,
    Done(Found),
}

/// Each snapshot value's [`Visit`], shard by shard
type Visits = Vec<Vec<Visit>>;

const MAGIC: &[u8; 8] = b"WSARENA\0";
const VERSION: u32 = 3;

/// Keeps the checksum's hash apart from content hashes
const CHECKSUM_TAG: u64 = 0x534e_4150;

impl InternArena {
    /// A snapshot of everything interned so far. Every table is locked at once while the
    /// lengths are read, so values interned concurrently are either in the snapshot with
    /// everything they refer to, or left out
    pub fn export_arena(&self) -> Snapshot {
        let (ml, sl, vl) = {
            let m = self.models.freeze();
            let s = self.strs.freeze();
            let v = self.vals.freeze();
            (m.lens(), s.lens(), v.lens())
        };
        Snapshot {
            seed: self.seed.clone(),
            config: self.config(),
            models: self
                .models
                .shard_entries(0, ml[0])
                .map(|e| Name::of(&e.value))
                .collect(),
            strs: sl
                .iter()
                .enumerate()
                .map(|(s, &n)| {
                    self.strs
                        .shard_entries(s, n)
                        .map(|e| Name::of(&e.value))
                        .collect()
                })
                .collect(),
            vals: vl
                .iter()
                .enumerate()
                .map(|(s, &n)| {
                    self.vals
                        .shard_entries(s, n)
                        .map(|e| e.value.val.clone())
                        .collect()
                })
                .collect(),
        }
    }

    /// An arena holding exactly a snapshot's contents, under the same handles, ordering
    /// names as `order` does: the order of the arena the snapshot was taken from, which its
    /// sets and records are sorted in
    pub fn import_arena(snap: &Snapshot, order: NameOrder) -> Result<InternArena, SnapshotError> {
        if snap.config.shard_bits > MAX_SHARD_BITS {
            return Err(bad("more than 2^16 shards"));
        }
        let mut a = InternArena::empty(snap.config);
        if a.config() != snap.config || snap.vals.iter().any(|v| v.len() > a.vals.cap() as usize) {
            return Err(bad("invalid shard capacity"));
        }
        if let Some(seed) = &snap.seed
            && seed.order() != order
        {
            return Err(bad("name order differs from the compiled seed"));
        }
        a.seed = snap.seed.clone();
        a.order = order;
        if snap.vals.len() != a.vals.shard_count() || snap.strs.len() != a.strs.shard_count() {
            return Err(bad("shard counts differ from the configuration"));
        }
        let mut ranks = Ranks::new(&a.order);
        for (i, name) in snap.models.iter().enumerate() {
            ranks.check(name)?;
            let m = a
                .models
                .intern(
                    hash_str(&name.text),
                    &*name.text,
                    |n, t| &*n.text == t,
                    || name.named(),
                )
                .map_err(|_| bad("more model values than a table holds"))?;
            if m != (i as u32, true) {
                return Err(bad(format!("model value {} is listed twice", name.text)));
            }
        }
        for (s, shard) in snap.strs.iter().enumerate() {
            for (i, name) in shard.iter().enumerate() {
                ranks.check(name)?;
                let id = a
                    .strs
                    .intern(
                        hash_str(&name.text),
                        &*name.text,
                        |n, t| &*n.text == t,
                        || name.named(),
                    )
                    .map_err(|_| bad("more strings than a table holds"))?;
                if id != (((i as u32) << STR_SHARD_BITS) | s as u32, true) {
                    return Err(bad(format!("string {:?} is out of place", name.text)));
                }
            }
        }
        a.next_rank = AtomicU32::new(ranks.next);
        let walk = Walk {
            arena: &a,
            snap,
            bits: snap.config.shard_bits,
        };
        let mut seen: Visits = snap
            .vals
            .iter()
            .map(|s| vec![Visit::Unseen; s.len()])
            .collect();
        for (s, shard) in snap.vals.iter().enumerate() {
            for i in 0..shard.len() {
                walk.visit(&mut seen, walk.handle(s, i))?;
            }
        }
        for (s, shard) in snap.vals.iter().enumerate() {
            for (i, v) in shard.iter().enumerate() {
                let Visit::Done(found) = seen[s][i] else {
                    unreachable!("every value was visited above")
                };
                let key = v.key();
                let made = a.vals.intern(
                    found.hash,
                    &key,
                    |n, k| n.val.key() == *k,
                    || crate::arena::Node {
                        val: v.clone(),
                        sort: found.sort,
                        has_model: found.has_model,
                    },
                );
                let want = walk.handle(s, i).0;
                match made {
                    Ok((id, true)) if id == want => {}
                    Ok((_, false)) => return Err(bad(format!("value #{want} is listed twice"))),
                    Ok(_) => return Err(bad(format!("value #{want} is out of place"))),
                    Err(_) => return Err(bad("more values than the configuration holds")),
                }
            }
        }
        let len = a.len();
        a.consts = a.store_consts().map_err(|e| bad(e.to_string()))?;
        if a.len() != len {
            return Err(bad("missing built-in value"));
        }
        Ok(a)
    }
}

/// The ranks a snapshot's names take, checked against the order it is imported under: a
/// name the order knows has its rank there, and every other name a distinct rank after
struct Ranks<'o> {
    order: &'o NameOrder,
    seen: HashSet<u32>,
    /// One past the highest rank taken by a name the order does not know
    next: u32,
}

impl<'o> Ranks<'o> {
    fn new(order: &'o NameOrder) -> Self {
        Ranks {
            order,
            seen: HashSet::new(),
            next: order.first_new(),
        }
    }

    fn check(&mut self, name: &Name) -> Result<(), SnapshotError> {
        let ok = match self.order.rank(&name.text) {
            Some(r) => r == name.rank,
            None => name.rank >= self.order.first_new() && self.seen.insert(name.rank),
        };
        if !ok {
            return Err(bad(format!(
                "{:?} ranks {} in an order that does not place it there",
                name.text, name.rank
            )));
        }
        self.next = self.next.max(name.rank.saturating_add(1));
        Ok(())
    }
}

/// A walk over a snapshot's values, each after its children, once its names are restored
struct Walk<'a> {
    arena: &'a InternArena,
    snap: &'a Snapshot,
    bits: u32,
}

impl Walk<'_> {
    fn handle(&self, shard: usize, index: usize) -> Handle {
        Handle(((index as u32) << self.bits) | shard as u32)
    }

    /// The shard and index of `h` in the snapshot, if it lists one there
    fn at(&self, h: Handle) -> Option<(usize, usize)> {
        if h.is_failed() {
            return None;
        }
        let (s, i) = self.arena.vals.split(h.0);
        self.snap.vals.get(s)?.get(i as usize)?;
        Some((s, i as usize))
    }

    /// What value `h` holds, visiting its children first
    fn visit(&self, seen: &mut Visits, h: Handle) -> Result<Found, SnapshotError> {
        let (s, i) = self
            .at(h)
            .ok_or_else(|| bad(format!("{h} refers to no value")))?;
        match seen[s][i] {
            Visit::Done(found) => return Ok(found),
            Visit::Open => return Err(bad(format!("{h} contains itself"))),
            Visit::Unseen => {}
        }
        seen[s][i] = Visit::Open;
        let v = &self.snap.vals[s][i];
        let a = self.arena;
        let names: Vec<StrId> = match v {
            ArenaVal::Str(n) => vec![*n],
            ArenaVal::Record(fs) => fs.iter().map(|&(n, _)| n).collect(),
            _ => Vec::new(),
        };
        if names.iter().any(|n| a.strs.try_get(n.0).is_none()) {
            return Err(bad(format!("{h} refers to a missing string")));
        }
        if let ArenaVal::Model(m) = v
            && a.try_model(*m).is_none()
        {
            return Err(bad(format!("{h} refers to a missing model value")));
        }
        let children: Vec<Handle> = match v {
            ArenaVal::Set(xs) | ArenaVal::Unsorted(xs) | ArenaVal::Seq(xs) => xs.to_vec(),
            ArenaVal::Record(fs) => fs.iter().map(|&(_, x)| x).collect(),
            ArenaVal::Func(kv) => kv.iter().flat_map(|&(k, x)| [k, x]).collect(),
            _ => Vec::new(),
        };
        for &c in &children {
            self.visit(seen, c)?;
        }
        let restored = Restored { walk: self, seen };
        let not_canonical = |d: warpspec_value::canon::Decline| bad(format!("{h}: {d}"));
        let sort = match v {
            ArenaVal::Bool(_) => SortId::BOOL,
            ArenaVal::Int(_) => SortId::INT,
            ArenaVal::Str(_) => SortId::STR,
            ArenaVal::Model(m) => a.sorts.model(model_type(a.model_name(*m))),
            ArenaVal::Set(xs) => CheckedSet::sorted(&restored, xs.to_vec())
                .map_err(not_canonical)?
                .sort(),
            ArenaVal::Unsorted(xs) => CheckedSet::unsorted(&restored, xs.to_vec())
                .map_err(not_canonical)?
                .sort(),
            ArenaVal::Seq(xs) => CheckedSeq::new(&restored, xs.to_vec())
                .map_err(not_canonical)?
                .sort(),
            ArenaVal::Record(fs) => CheckedFields::sorted(&restored, fs.to_vec())
                .map_err(not_canonical)?
                .sort(),
            ArenaVal::Func(kv) => CheckedGraph::sorted(&restored, kv.to_vec())
                .map_err(not_canonical)?
                .sort(),
        };
        let (hash, has_model) = a.hash_parts(v.key(), &mut |c: Handle| {
            let found = restored.found(c).expect("visited above");
            (found.hash, found.has_model)
        });
        if a.vals.shard_of(hash) != s {
            return Err(bad(format!(
                "{h} is not in the shard its content hashes to"
            )));
        }
        let found = Found {
            hash,
            has_model,
            sort,
        };
        seen[s][i] = Visit::Done(found);
        Ok(found)
    }
}

/// The snapshot's values a walk has finished, as a store the value core checks a collection
/// of them against: it owns exactly those values, with the names and sorts of the arena being
/// restored
struct Restored<'w, 'a> {
    walk: &'w Walk<'a>,
    seen: &'w Visits,
}

impl Restored<'_, '_> {
    fn found(&self, h: Handle) -> Option<Found> {
        let (s, i) = self.walk.at(h)?;
        match self.seen[s][i] {
            Visit::Done(found) => Some(found),
            Visit::Unseen | Visit::Open => None,
        }
    }
}

impl Read for Restored<'_, '_> {
    type Ref<'s>
        = Handle
    where
        Self: 's;
    type Child = Handle;
    type Str = StrId;
    type Model = ModelId;

    fn node(&self, v: Handle) -> Node<'_, Self> {
        let (s, i) = self.walk.at(v).expect("a value the walk finished");
        node_of(&self.walk.snap.vals[s][i])
    }

    fn child(&self, c: &Handle) -> Handle {
        *c
    }

    fn shorten<'a: 'b, 'b>(v: Handle) -> Handle
    where
        Self: 'a,
    {
        v
    }

    fn same(&self, a: Handle, b: Handle) -> bool {
        a == b
    }

    fn str_text<'s>(&'s self, s: &'s StrId) -> &'s str {
        self.walk.arena.str(*s)
    }

    fn model_name<'s>(&'s self, m: &'s ModelId) -> &'s str {
        self.walk.arena.model_name(*m)
    }

    fn made_string(&self, s: &StrId) -> bool {
        self.walk.arena.made_name(*s)
    }

    fn note_name_order(&self, _: &StrId) {
        self.walk.arena.uncertain_order();
    }

    fn str_rank(&self, s: &StrId) -> u32 {
        self.walk.arena.str_rank(*s)
    }

    fn model_rank(&self, m: &ModelId) -> u32 {
        self.walk.arena.model_rank(*m)
    }
}

impl Store for Restored<'_, '_> {
    fn sorts(&self) -> &Sorts {
        &self.walk.arena.sorts
    }

    fn sort(&self, v: Handle) -> SortId {
        self.found(v).expect("a value the walk finished").sort
    }

    fn owns(&self, v: Handle) -> bool {
        self.found(v).is_some()
    }

    fn owns_str(&self, s: &StrId) -> bool {
        self.walk.arena.owns_str(s)
    }
}

struct Out(Vec<u8>);

impl Out {
    fn u8(&mut self, x: u8) {
        self.0.push(x);
    }

    fn u32(&mut self, x: u32) {
        self.0.extend_from_slice(&x.to_le_bytes());
    }

    fn len(&mut self, n: usize) {
        self.u32(u32::try_from(n).expect("a snapshot list fits a u32 length"));
    }

    fn str(&mut self, s: &str) {
        self.len(s.len());
        self.0.extend_from_slice(s.as_bytes());
    }

    fn strings(&mut self, strings: &[String]) {
        self.len(strings.len());
        for s in strings {
            self.str(s);
        }
    }

    fn name(&mut self, n: &Name) {
        self.str(&n.text);
        self.u32(n.rank);
    }

    fn handles(&mut self, xs: &[Handle]) {
        self.len(xs.len());
        for x in xs {
            self.u32(x.0);
        }
    }
}

struct In<'a>(&'a [u8]);

impl<'a> In<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], SnapshotError> {
        if self.0.len() < n {
            return Err(bad("truncated"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }

    fn u8(&mut self) -> Result<u8, SnapshotError> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32, SnapshotError> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("4 bytes"),
        ))
    }

    /// A length, checked against the bytes left so a damaged length cannot allocate more
    /// than the input could hold
    fn len(&mut self, unit: usize) -> Result<usize, SnapshotError> {
        let n = self.u32()? as usize;
        if n.saturating_mul(unit) > self.0.len() {
            return Err(bad("a length runs past the end"));
        }
        Ok(n)
    }

    fn str(&mut self) -> Result<String, SnapshotError> {
        let n = self.len(1)?;
        String::from_utf8(self.take(n)?.to_vec()).map_err(|_| bad("a string is not UTF-8"))
    }

    fn strings(&mut self) -> Result<Vec<String>, SnapshotError> {
        (0..self.len(4)?).map(|_| self.str()).collect()
    }

    fn boolean(&mut self) -> Result<bool, SnapshotError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(bad("invalid Boolean")),
        }
    }

    fn name(&mut self) -> Result<Name, SnapshotError> {
        Ok(Name {
            text: self.str()?,
            rank: self.u32()?,
        })
    }

    fn handles(&mut self) -> Result<Box<[Handle]>, SnapshotError> {
        let n = self.len(4)?;
        (0..n).map(|_| Ok(Handle(self.u32()?))).collect()
    }
}

impl Snapshot {
    /// The seed of the compiled model the arena was of, or none
    pub(crate) fn seed(&self) -> Option<&SeedIdentity> {
        self.seed.as_deref()
    }

    /// Whether the snapshot adds to what `fresh` holds and renumbers none of it
    pub(crate) fn extends(&self, fresh: &Snapshot) -> bool {
        fn extends<T: PartialEq>(actual: &[Vec<T>], seed: &[Vec<T>]) -> bool {
            actual.len() == seed.len() && actual.iter().zip(seed).all(|(a, b)| a.starts_with(b))
        }
        self.models.starts_with(&fresh.models)
            && extends(&self.strs, &fresh.strs)
            && extends(&self.vals, &fresh.vals)
    }

    /// The snapshot as bytes: a magic number and version, the tables, little-endian, and a
    /// 64-bit checksum of everything before it
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = Out(Vec::new());
        o.0.extend_from_slice(MAGIC);
        o.u32(VERSION);
        o.u32(self.config.shard_bits);
        o.u32(self.config.shard_capacity);
        o.u8(u8::from(self.seed.is_some()));
        if let Some(seed) = &self.seed {
            o.strings(&seed.order);
            o.len(seed.steps.len());
            for &word in &seed.steps {
                o.u32(word);
            }
            o.strings(&seed.strs);
        }
        o.len(self.models.len());
        for m in &self.models {
            o.name(m);
        }
        o.len(self.strs.len());
        for shard in &self.strs {
            o.len(shard.len());
            for s in shard {
                o.name(s);
            }
        }
        o.len(self.vals.len());
        for shard in &self.vals {
            o.len(shard.len());
            for v in shard {
                match v {
                    ArenaVal::Bool(b) => {
                        o.u8(0);
                        o.u8(u8::from(*b));
                    }
                    ArenaVal::Int(i) => {
                        o.u8(1);
                        o.u32(*i as u32);
                    }
                    ArenaVal::Str(s) => {
                        o.u8(2);
                        o.u32(s.0);
                    }
                    ArenaVal::Model(m) => {
                        o.u8(3);
                        o.u32(m.0);
                    }
                    ArenaVal::Set(xs) => {
                        o.u8(4);
                        o.handles(xs);
                    }
                    ArenaVal::Unsorted(xs) => {
                        o.u8(8);
                        o.handles(xs);
                    }
                    ArenaVal::Seq(xs) => {
                        o.u8(5);
                        o.handles(xs);
                    }
                    ArenaVal::Record(fs) => {
                        o.u8(6);
                        o.len(fs.len());
                        for &(n, x) in fs.iter() {
                            o.u32(n.0);
                            o.u32(x.0);
                        }
                    }
                    ArenaVal::Func(kv) => {
                        o.u8(7);
                        o.len(kv.len());
                        for &(k, x) in kv.iter() {
                            o.u32(k.0);
                            o.u32(x.0);
                        }
                    }
                }
            }
        }
        let sum = hash_bytes(CHECKSUM_TAG, &o.0);
        o.0.extend_from_slice(&sum.to_le_bytes());
        o.0
    }

    /// A snapshot read back from [`Snapshot::to_bytes`]
    pub fn from_bytes(bytes: &[u8]) -> Result<Snapshot, SnapshotError> {
        if !bytes.starts_with(MAGIC) {
            return Err(bad("not an arena snapshot"));
        }
        let Some((body, sum)) = bytes.split_last_chunk::<8>() else {
            return Err(bad("truncated"));
        };
        if body.len() < MAGIC.len() || hash_bytes(CHECKSUM_TAG, body) != u64::from_le_bytes(*sum) {
            return Err(bad("checksum mismatch"));
        }
        let mut r = In(body);
        r.take(MAGIC.len())?;
        let version = r.u32()?;
        if version != VERSION {
            return Err(bad(format!("version {version}, expected {VERSION}")));
        }
        let config = ArenaConfig {
            shard_bits: r.u32()?,
            shard_capacity: r.u32()?,
        };
        let seed = if r.boolean()? {
            Some(Arc::new(SeedIdentity {
                order: r.strings()?,
                steps: (0..r.len(4)?).map(|_| r.u32()).collect::<Result<_, _>>()?,
                strs: r.strings()?,
            }))
        } else {
            None
        };
        let models = (0..r.len(8)?).map(|_| r.name()).collect::<Result<_, _>>()?;
        let mut strs = Vec::new();
        for _ in 0..r.len(4)? {
            strs.push((0..r.len(8)?).map(|_| r.name()).collect::<Result<_, _>>()?);
        }
        let mut vals = Vec::new();
        for _ in 0..r.len(4)? {
            let n = r.len(2)?;
            let mut shard = Vec::with_capacity(n);
            for _ in 0..n {
                shard.push(match r.u8()? {
                    0 => ArenaVal::Bool(r.boolean()?),
                    1 => ArenaVal::Int(r.u32()? as i32),
                    2 => ArenaVal::Str(StrId(r.u32()?)),
                    3 => ArenaVal::Model(ModelId(r.u32()?)),
                    4 => ArenaVal::Set(r.handles()?),
                    5 => ArenaVal::Seq(r.handles()?),
                    6 => {
                        let n = r.len(8)?;
                        ArenaVal::Record(
                            (0..n)
                                .map(|_| Ok((StrId(r.u32()?), Handle(r.u32()?))))
                                .collect::<Result<_, SnapshotError>>()?,
                        )
                    }
                    7 => {
                        let n = r.len(8)?;
                        ArenaVal::Func(
                            (0..n)
                                .map(|_| Ok((Handle(r.u32()?), Handle(r.u32()?))))
                                .collect::<Result<_, SnapshotError>>()?,
                        )
                    }
                    8 => ArenaVal::Unsorted(r.handles()?),
                    t => return Err(bad(format!("unknown value tag {t}"))),
                });
            }
            vals.push(shard);
        }
        if !r.0.is_empty() {
            return Err(bad("trailing bytes"));
        }
        Ok(Snapshot {
            seed,
            config,
            models,
            strs,
            vals,
        })
    }
}
