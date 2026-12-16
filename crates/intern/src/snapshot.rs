//! Checkpoints: exporting an arena and importing it with every handle unchanged
//!
//! A snapshot lists each table shard by shard in index order. Importing replays the
//! shards in that order, so each value lands at the same shard and index, and its handle,
//! [`StrId`] and [`ModelId`] are the ones the exporting arena gave it: state vectors saved
//! with the snapshot stay valid. Every value's content hash is recomputed from its
//! children and must place it in the shard it came from, and every set, record and
//! function must be in the canonical form interning gives it, sorted without duplicates.
//! The byte form ends in a checksum of everything before it, so a damaged snapshot is
//! refused rather than misread, even when the damage leaves it well formed. Values are not
//! re-sorted, so a snapshot must come from [`InternArena::export_arena`]
//!
//! Each string and model value keeps its rank in TLC's order, so names first interned
//! while checking keep the order they were interned in after a restore

use std::collections::HashSet;
use std::fmt;
use std::sync::atomic::AtomicU32;

use warpspec_value::canon::{self, Store};

use crate::arena::{
    ArenaConfig, InternArena, NameOrder, Named, STR_SHARD_BITS, hash_bytes, hash_str,
};
use crate::value::{ArenaVal, Handle, Key, ModelId, StrId};

/// A consistent copy of an arena's contents
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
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

/// Each snapshot value's content hash and whether it holds a model value: `None` before it
/// is visited, `Some(None)` while its children are
type Hashes = Vec<Vec<Option<Option<(u64, bool)>>>>;

const MAGIC: &[u8; 8] = b"WSARENA\0";
const VERSION: u32 = 2;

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
        if snap.config.shard_bits > 16 {
            return Err(bad("more than 2^16 shards"));
        }
        let mut a = InternArena::empty(snap.config);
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
        let bits = snap.config.shard_bits;
        let at = |h: Handle| -> Option<(usize, usize)> {
            let (s, i) = a.vals.split(h.0);
            snap.vals.get(s)?.get(i as usize)?;
            Some((s, i as usize))
        };
        let mut done: Hashes = snap.vals.iter().map(|s| vec![None; s.len()]).collect();
        for (s, shard) in snap.vals.iter().enumerate() {
            for i in 0..shard.len() {
                let h = Handle(((i as u32) << bits) | s as u32);
                hash_of(&a, snap, &at, &mut done, h)?;
            }
        }
        for (s, shard) in snap.vals.iter().enumerate() {
            for (i, v) in shard.iter().enumerate() {
                let (hash, has_model) = done[s][i].flatten().expect("hashed above");
                let key = v.key();
                let made = a.vals.intern(
                    hash,
                    &key,
                    |n, k| n.val.key() == *k,
                    || crate::arena::Node {
                        val: v.clone(),
                        has_model,
                    },
                );
                let want = ((i as u32) << bits) | s as u32;
                match made {
                    Ok((id, true)) if id == want => {}
                    Ok((_, false)) => return Err(bad(format!("value #{want} is listed twice"))),
                    Ok(_) => return Err(bad(format!("value #{want} is out of place"))),
                    Err(_) => return Err(bad("more values than the configuration holds")),
                }
            }
        }
        // every value is held now, so each can be compared with its neighbours
        for (s, shard) in snap.vals.iter().enumerate() {
            for (i, v) in shard.iter().enumerate() {
                if !a.is_canonical(v) {
                    let h = Handle(((i as u32) << bits) | s as u32);
                    return Err(bad(format!("{h} is not in canonical form")));
                }
            }
        }
        let c = |k: Key<'_>| a.intern_key(k).map_err(|e| bad(e.to_string()));
        a.consts = crate::arena::Consts {
            fls: c(Key::Bool(false))?,
            tru: c(Key::Bool(true))?,
            empty_seq: c(Key::Seq(&[]))?,
            empty_set: c(Key::Set(&[]))?,
        };
        Ok(a)
    }

    /// Whether a stored value is in the form the runtime gives it: a set's members and a
    /// function's keys distinct and in stored order, a record's fields strictly increasing,
    /// and a function neither a sequence nor a record in disguise
    fn is_canonical(&self, v: &ArenaVal) -> bool {
        match v {
            ArenaVal::Set(xs) => canon::in_stored_order(self, xs.iter().copied()),
            ArenaVal::Record(fs) => {
                !fs.is_empty()
                    && fs
                        .windows(2)
                        .all(|w| Store::str_cmp(self, &w[0].0, &w[1].0).is_lt())
            }
            ArenaVal::Func(kv) => {
                let on_1_to_n = kv.iter().enumerate().all(|(i, &(k, _))| {
                    matches!(self.get(k), ArenaVal::Int(n) if i64::from(*n) == i as i64 + 1)
                });
                let on_strings = kv
                    .iter()
                    .all(|&(k, _)| matches!(self.get(k), ArenaVal::Str(_)));
                !kv.is_empty()
                    && !on_1_to_n
                    && !on_strings
                    && canon::in_stored_order(self, kv.iter().map(|&(k, _)| k))
            }
            ArenaVal::Bool(_) | ArenaVal::Int(_) | ArenaVal::Str(_) | ArenaVal::Model(_) => true,
            ArenaVal::Seq(_) => true,
        }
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

/// The content hash of snapshot value `h`, computing its children's first
fn hash_of(
    a: &InternArena,
    snap: &Snapshot,
    at: &dyn Fn(Handle) -> Option<(usize, usize)>,
    done: &mut Hashes,
    h: Handle,
) -> Result<(u64, bool), SnapshotError> {
    let (s, i) = at(h).ok_or_else(|| bad(format!("{h} refers to no value")))?;
    match done[s][i] {
        Some(Some(r)) => return Ok(r),
        Some(None) => return Err(bad(format!("{h} contains itself"))),
        None => {}
    }
    done[s][i] = Some(None);
    let v = &snap.vals[s][i];
    let children: Vec<Handle> = match v {
        ArenaVal::Set(xs) | ArenaVal::Seq(xs) => xs.to_vec(),
        ArenaVal::Record(fs) => fs.iter().map(|&(_, x)| x).collect(),
        ArenaVal::Func(kv) => kv.iter().flat_map(|&(k, x)| [k, x]).collect(),
        _ => Vec::new(),
    };
    let names: Vec<StrId> = match v {
        ArenaVal::Str(n) => vec![*n],
        ArenaVal::Record(fs) => fs.iter().map(|&(n, _)| n).collect(),
        _ => Vec::new(),
    };
    if names.iter().any(|n| a.strs.try_get(n.0).is_none()) {
        return Err(bad(format!("{h} refers to a missing string")));
    }
    if let ArenaVal::Model(m) = v
        && a.try_model(ModelId(m.0)).is_none()
    {
        return Err(bad(format!("{h} refers to a missing model value")));
    }
    for &c in &children {
        hash_of(a, snap, at, done, c)?;
    }
    let mut child = |c: Handle| {
        let (s, i) = at(c).expect("visited above");
        done[s][i].flatten().expect("hashed above")
    };
    let r = a.hash_parts(v.key(), &mut child);
    if a.vals.shard_of(r.0) != s {
        return Err(bad(format!(
            "{h} is not in the shard its content hashes to"
        )));
    }
    done[s][i] = Some(Some(r));
    Ok(r)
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
    /// The snapshot as bytes: a magic number and version, the tables, little-endian, and a
    /// 64-bit checksum of everything before it
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = Out(Vec::new());
        o.0.extend_from_slice(MAGIC);
        o.u32(VERSION);
        o.u32(self.config.shard_bits);
        o.u32(self.config.shard_capacity);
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
                    0 => ArenaVal::Bool(r.u8()? != 0),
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
                    t => return Err(bad(format!("unknown value tag {t}"))),
                });
            }
            vals.push(shard);
        }
        if !r.0.is_empty() {
            return Err(bad("trailing bytes"));
        }
        Ok(Snapshot {
            config,
            models,
            strs,
            vals,
        })
    }
}
