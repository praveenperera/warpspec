//! A self-describing state layout: where each variable's bits sit in a state's words and how
//! they decode into TLA+ values, so a backend can print a state without compiling decoder
//! code for its spec
//!
//! The generator binds one to the verified model, mirroring the
//! decoders emitted into the generated Rust (`crates/lir/src/rust_emit/decode.rs`), so a state
//! decodes and prints here exactly as the CPU runner prints it

use std::{borrow::Cow, cmp::Ordering};

use serde::{Deserialize, Serialize};

use crate::value::Val;

fn function(v: &Val) -> Vec<(Cow<'_, Val>, &Val)> {
    match v {
        Val::Seq(xs) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (Cow::Owned(Val::Int(i as i64 + 1)), x))
            .collect(),
        Val::Rec(xs) => xs
            .iter()
            .map(|(k, x)| (Cow::Owned(Val::Str(k.clone())), x))
            .collect(),
        Val::Fun(xs) => xs.iter().map(|(k, x)| (Cow::Borrowed(k), x)).collect(),
        _ => unreachable!("function-like value"),
    }
}

/// Bits `off..off + width` of state word `word`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Pos {
    pub word: usize,
    pub off: u32,
    pub width: u32,
}

/// The members of a function-like value by key, keyed as TLC prints the function: one on
/// `1..n` as a sequence, one on names as a record, any other as `k :> v` pairs
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Map<T> {
    Seq(Vec<T>),
    Rec(Vec<(String, T)>),
    Fun(Vec<(Val, T)>),
}

impl<T> Map<T> {
    fn members(&self) -> Box<dyn Iterator<Item = &T> + '_> {
        match self {
            Map::Seq(xs) => Box::new(xs.iter()),
            Map::Rec(xs) => Box::new(xs.iter().map(|(_, x)| x)),
            Map::Fun(xs) => Box::new(xs.iter().map(|(_, x)| x)),
        }
    }

    /// The value with each member decoded by `f`
    fn decode(&self, mut f: impl FnMut(&T) -> Option<Val>) -> Option<Val> {
        Some(match self {
            Map::Seq(xs) => Val::Seq(xs.iter().map(f).collect::<Option<_>>()?),
            Map::Rec(xs) => Val::Rec(
                xs.iter()
                    .map(|(n, x)| Some((n.clone(), f(x)?)))
                    .collect::<Option<_>>()?,
            ),
            Map::Fun(xs) => Val::Fun(
                xs.iter()
                    .map(|(k, x)| Some((k.clone(), f(x)?)))
                    .collect::<Option<_>>()?,
            ),
        })
    }
}

/// A packed value's type: how the bits of one leaf, or of a wide sequence's two leaves, decode
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    /// The bits plus `lo`
    Int {
        lo: i64,
    },
    /// An integer with a closed upper bound, excluding unused bit patterns
    Range {
        lo: i64,
        hi: i64,
    },
    Bool,
    /// An index into universe `univ`
    Enum {
        univ: usize,
    },
    /// A bitset over the first `len` members of universe `univ`
    Set {
        univ: usize,
        len: u32,
    },
    /// A length of `len_bits` bits, at most `cap`, then the elements head first, `elem_bits` each
    Seq {
        elem: Box<Ty>,
        cap: u64,
        len_bits: u32,
        elem_bits: u32,
    },
    /// A record whose fields differ between values: the index of its field set in `tag_bits`
    /// bits, then every field any field set has, a field present when its `shapes` list the index.
    /// An index in `atoms` is a plain value, such as a `NULL` the records stand in for
    Var {
        tag_bits: u32,
        fields: Vec<VarField>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        atoms: Vec<(u64, Val)>,
    },
    /// A record or function with a fixed domain, its members packed in order from bit 0
    Map(Map<Field>),
    /// A function whose domain varies, such as a bag: a bitset over universe `univ` (its
    /// domain), then each key's value in `val.bits` bits, in universe order
    Dom(Dom<Box<Field>>),
    /// A handle into the model's interned-value arena, which only the arena decodes
    /// ([`Layout::decode_var_with`])
    Handle,
}

/// A function whose domain is a subset of universe `univ`, decoded as the generated model
/// decodes it: a sequence when its domain is `1..n`, else a record when every key in it is
/// a name (`names`, one per key of `univ`), else `k :> v` pairs
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dom<T> {
    pub univ: usize,
    pub names: Vec<bool>,
    pub val: T,
}

/// A member of a packed record or function
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Field {
    pub bits: u32,
    pub ty: Ty,
}

/// A field of a `Ty::Var` record
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VarField {
    pub name: String,
    /// The field set indices whose records have this field
    pub shapes: Vec<u64>,
    pub bits: u32,
    pub ty: Ty,
}

/// One part of a sparse set member's order key: the `width` bits at `key_off` of the key are
/// the member's bits at `off`, reversed and complemented when they are a bitset, as TLC
/// orders sets by their least differing member
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KeyPart {
    pub key_off: u32,
    pub off: u32,
    pub width: u32,
    pub set: bool,
}

/// Where a variable's value sits in the state
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Lay {
    /// A value stored whole in one leaf
    Leaf { at: Pos, ty: Ty },
    /// A sequence wider than a word, its bits from the lowest in `parts`: each part but the
    /// last fills its word, and the last holds the rest
    Wide { parts: Vec<Pos>, ty: Ty },
    /// A bitset over universe `univ` split into chunks, chunk `c` holding members from `64 * c`
    Set { univ: usize, chunks: Vec<Pos> },
    /// A set over a large universe: a member count, then one slot per possible member, the
    /// first `count` holding the members' order keys in value order, each mapped back to the
    /// member's packed bits through `key`
    Sparse {
        count: Pos,
        slots: Vec<Pos>,
        key: Vec<KeyPart>,
        ty: Ty,
    },
    /// A record or function whose members are placed apart
    Map(Map<Lay>),
    /// A length followed by independently placed sequence elements
    Sequence { len: Pos, elems: Vec<Lay> },
    /// A count followed by independently placed members in TLC order
    Members { count: Pos, elems: Vec<Lay> },
    /// A function whose domain varies: its domain as bitset chunks over the universe, chunk
    /// `c` holding keys from `64 * c`, then one leaf of type `val` per key in universe order
    Dom {
        dom: Dom<Ty>,
        chunks: Vec<Pos>,
        vals: Vec<Pos>,
    },
}

/// A state variable and where it sits
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Var {
    pub name: String,
    pub lay: Lay,
}

/// How a model's states decode: its variables, in the order TLC's traces name them by, the
/// action each successor slot belongs to, and the constants enums and sets index into. Built
/// only through `Layout::new` (or deserialized through it), so every position and universe a
/// decoder reads is in range
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Unchecked")]
pub struct Layout {
    words: usize,
    pub(crate) vars: Vec<Var>,
    slots: Vec<String>,
    pub(crate) univs: Vec<Vec<Val>>,
    #[serde(skip)]
    masks: std::collections::BTreeMap<usize, u64>,
}

impl Pos {
    fn mask(&self) -> u64 {
        if self.width == 0 {
            0
        } else {
            (u64::MAX >> (64 - self.width)) << self.off
        }
    }
}

impl Lay {
    fn positions(&self, f: &mut impl FnMut(&Pos) -> Result<(), String>) -> Result<(), String> {
        match self {
            Self::Leaf { at, .. } => f(at),
            Self::Wide { parts, .. } | Self::Set { chunks: parts, .. } => {
                parts.iter().try_for_each(f)
            }
            Self::Sparse { count, slots, .. } => {
                f(count)?;
                slots.iter().try_for_each(f)
            }
            Self::Map(m) => m.members().try_for_each(|x| x.positions(f)),
            Self::Sequence { len, elems } | Self::Members { count: len, elems } => {
                f(len)?;
                elems.iter().try_for_each(|x| x.positions(f))
            }
            Self::Dom { chunks, vals, .. } => chunks.iter().chain(vals).try_for_each(f),
        }
    }
}

/// A layout as read, before `Layout::new` checks it
#[derive(Deserialize)]
struct Unchecked {
    words: usize,
    vars: Vec<Var>,
    slots: Vec<String>,
    univs: Vec<Vec<Val>>,
}

impl TryFrom<Unchecked> for Layout {
    type Error = String;

    fn try_from(u: Unchecked) -> Result<Self, String> {
        Layout::new(u.words, u.vars, u.slots, u.univs)
    }
}

/// Bits `off..off + width` of the words `ws`, low word first, for `width` at most 64; 0
/// past them
fn words_bits(ws: &[u64], off: u32, width: u32) -> u128 {
    let i = (off / 64) as usize;
    let Some(&lo) = ws.get(i) else { return 0 };
    let hi = ws.get(i + 1).copied().unwrap_or(0);
    bits(
        u128::from(lo) | (u128::from(hi) << 64),
        off % 64,
        width.min(64),
    )
}

/// Bits `off..off + width` of `x`, 0 for an empty field
fn bits(x: u128, off: u32, width: u32) -> u128 {
    if width == 0 {
        return 0;
    }
    let mask = if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    };
    x.checked_shr(off).unwrap_or(0) & mask
}

/// The longest sequence a layout may hold. Elements of one value take no bits, so the
/// packed width does not bound their count; no generated model comes close
const MAX_SEQ_LEN: u64 = 1 << 16;

impl Layout {
    /// A layout of `words`-word states, refused when a position or universe falls outside it
    pub fn new(
        words: usize,
        vars: Vec<Var>,
        slots: Vec<String>,
        univs: Vec<Vec<Val>>,
    ) -> Result<Self, String> {
        let mut l = Self {
            masks: Default::default(),
            words,
            vars,
            slots,
            univs,
        };
        if words == 0 {
            return Err("a state needs at least one word".into());
        }
        for v in &l.vars {
            l.check_lay(&v.lay)
                .map_err(|e| format!("variable {}: {e}", v.name))?;
            v.lay.positions(&mut |p| {
                let used = l.masks.entry(p.word).or_default();
                let mask = p.mask();
                if *used & mask != 0 {
                    return Err(format!("overlapping bits in variable {}", v.name));
                }
                *used |= mask;
                Ok(())
            })?;
        }
        Ok(l)
    }

    fn check_pos(&self, p: &Pos) -> Result<(), String> {
        if p.word >= self.words || p.off.checked_add(p.width).is_none_or(|end| end > 64) {
            return Err(format!(
                "bits {}..{} of word {} lie outside a {}-word state",
                p.off,
                p.off.saturating_add(p.width),
                p.word,
                self.words
            ));
        }
        Ok(())
    }

    fn check_univ(&self, u: usize) -> Result<(), String> {
        if u >= self.univs.len() {
            return Err(format!(
                "universe {u} of {} does not exist",
                self.univs.len()
            ));
        }
        Ok(())
    }

    fn check_dom<T>(&self, d: &Dom<T>) -> Result<(), String> {
        self.check_univ(d.univ)?;
        let n = self.univs[d.univ].len();
        if d.names.len() != n {
            return Err(format!(
                "a map over {n} keys with {} name flags",
                d.names.len()
            ));
        }
        Ok(())
    }

    fn check_lay(&self, lay: &Lay) -> Result<(), String> {
        match lay {
            Lay::Leaf { at, ty } => {
                self.check_pos(at)?;
                self.check_ty(ty)
            }
            Lay::Wide { parts, ty } => {
                if parts.len() < 2 {
                    return Err("a wide value of fewer than two parts".into());
                }
                parts.iter().try_for_each(|p| self.check_pos(p))?;
                if parts.len() == 2 {
                    return self.check_ty(ty);
                }
                // past two words the decoder reads a sequence's fields word by word, each
                // inside the parts' bits
                let held: u64 = parts.iter().map(|p| u64::from(p.width)).sum();
                match ty {
                    Ty::Seq {
                        elem,
                        cap,
                        len_bits,
                        elem_bits,
                    } if *elem_bits <= 64 && *len_bits <= 64 => {
                        let bits = cap
                            .checked_mul(u64::from(*elem_bits))
                            .and_then(|b| b.checked_add(u64::from(*len_bits)));
                        if bits.is_none_or(|b| b > held) || *cap > MAX_SEQ_LEN {
                            return Err(format!(
                                "a sequence of up to {cap} {elem_bits}-bit elements in {held} bits"
                            ));
                        }
                        self.check_ty(elem)
                    }
                    _ => Err(format!(
                        "a value of {} words that is no sequence of elements of a word",
                        parts.len()
                    )),
                }
            }
            Lay::Set { univ, chunks } => {
                self.check_univ(*univ)?;
                chunks.iter().try_for_each(|p| self.check_pos(p))
            }
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            } => {
                self.check_pos(count)?;
                slots.iter().try_for_each(|p| self.check_pos(p))?;
                for k in key {
                    let fits = |at: u32| at.checked_add(k.width).is_some_and(|end| end <= 64);
                    if !fits(k.key_off) || !fits(k.off) {
                        return Err(format!(
                            "a sparse set's key part of {} bits at {} or {} lies outside a word",
                            k.width, k.key_off, k.off
                        ));
                    }
                }
                self.check_ty(ty)
            }
            Lay::Sequence { len, elems } | Lay::Members { count: len, elems } => {
                self.check_pos(len)?;
                elems.iter().try_for_each(|x| self.check_lay(x))
            }
            Lay::Map(m) => m.members().try_for_each(|x| self.check_lay(x)),
            Lay::Dom { dom, chunks, vals } => {
                self.check_dom(dom)?;
                let n = self.univs[dom.univ].len();
                if vals.len() != n || chunks.len() != n.div_ceil(64) {
                    return Err(format!(
                        "a map over {n} keys with {} values in {} chunks",
                        vals.len(),
                        chunks.len()
                    ));
                }
                chunks.iter().try_for_each(|p| self.check_pos(p))?;
                vals.iter().try_for_each(|p| self.check_pos(p))?;
                self.check_ty(&dom.val)
            }
        }
    }

    /// Every value is packed into at most 128 bits, so a type whose parts need more, or a
    /// sequence that could decode more elements than its bits hold, is no layout the
    /// generator writes; refusing it bounds what decoding one value builds
    fn check_ty(&self, ty: &Ty) -> Result<(), String> {
        let fits = |what: &str, bits: Option<u64>| match bits {
            Some(b) if b <= 128 => Ok(()),
            _ => Err(format!("{what} needs more than 128 bits")),
        };
        match ty {
            Ty::Int { .. } | Ty::Bool | Ty::Handle => Ok(()),
            Ty::Range { lo, hi } => {
                if lo <= hi {
                    Ok(())
                } else {
                    Err("empty integer range".into())
                }
            }
            Ty::Enum { univ } => {
                self.check_univ(*univ)?;
                if self.univs[*univ].is_empty() {
                    return Err("empty enumeration".into());
                }
                Ok(())
            }
            Ty::Set { univ, len } => {
                fits("a set", Some(u64::from(*len)))?;
                self.check_univ(*univ)?;
                if *len as usize > self.univs[*univ].len() {
                    return Err("set exceeds its universe".into());
                }
                Ok(())
            }
            Ty::Seq {
                elem,
                cap,
                len_bits,
                elem_bits,
            } => {
                let body = cap.checked_mul(u64::from(*elem_bits));
                fits(
                    "a sequence",
                    body.and_then(|b| b.checked_add(u64::from(*len_bits))),
                )?;
                // zero-bit elements take no bits, so their count is bounded apart
                if *cap > MAX_SEQ_LEN {
                    return Err(format!(
                        "a sequence of up to {cap} elements, past the {MAX_SEQ_LEN} a state can hold"
                    ));
                }
                self.check_ty(elem)
            }
            Ty::Var {
                tag_bits, fields, ..
            } => {
                let total = fields.iter().try_fold(u64::from(*tag_bits), |t, f| {
                    t.checked_add(u64::from(f.bits))
                });
                fits("a variant record", total)?;
                fields.iter().try_for_each(|f| self.check_ty(&f.ty))
            }
            Ty::Map(m) => {
                let total = m
                    .members()
                    .try_fold(0u64, |t, f| t.checked_add(u64::from(f.bits)));
                fits("a record or function", total)?;
                m.members().try_for_each(|f| self.check_ty(&f.ty))
            }
            Ty::Dom(d) => {
                self.check_dom(d)?;
                let n = self.univs[d.univ].len() as u64;
                fits(
                    "a map",
                    n.checked_mul(u64::from(d.val.bits))
                        .and_then(|b| b.checked_add(n)),
                )?;
                self.check_ty(&d.val.ty)
            }
        }
    }

    /// Words per state
    pub fn words(&self) -> usize {
        self.words
    }

    /// The state variables' names, in the order states print them
    pub fn var_names(&self) -> impl Iterator<Item = &str> {
        self.vars.iter().map(|v| v.name.as_str())
    }

    /// The TLC action of every successor slot, by slot
    pub fn slot_names(&self) -> &[String] {
        &self.slots
    }

    /// Decode one variable, rejecting an invalid index, state or code
    pub fn decode_var(&self, state: &[u64], i: usize) -> Option<Val> {
        self.check_state(state).ok()?;
        self.lay(state, &self.vars.get(i)?.lay, None)
    }

    /// Decode one variable, resolving handles through the model's arena
    pub fn decode_var_with(
        &self,
        state: &[u64],
        i: usize,
        handle: &dyn Fn(u32) -> Val,
    ) -> Option<Val> {
        self.check_state(state).ok()?;
        self.lay(state, &self.vars.get(i)?.lay, Some(handle))
    }

    fn check_state(&self, state: &[u64]) -> Result<(), String> {
        if state.len() != self.words {
            return Err(format!(
                "expected {} state words, got {}",
                self.words,
                state.len()
            ));
        }
        for (i, word) in state.iter().enumerate() {
            if word & !self.masks.get(&i).copied().unwrap_or(0) != 0 {
                return Err(format!("nonzero padding in state word {i}"));
            }
        }
        Ok(())
    }

    /// Look up a slot from an untrusted trace without inventing an action
    pub fn try_slot_name(&self, k: u32) -> Option<&str> {
        self.slots.get(k as usize).map(String::as_str)
    }

    /// The TLC action successor slot `k` belongs to, the name a trace gives its step
    pub fn slot_name(&self, k: u32) -> &str {
        self.try_slot_name(k).unwrap_or("Next")
    }

    /// Member `i` of universe `u`; a code past the universe is no value the encoding writes
    fn member(&self, u: usize, i: u128) -> Option<Val> {
        self.univs.get(u)?.get(usize::try_from(i).ok()?).cloned()
    }

    fn leaf(s: &[u64], p: &Pos) -> u128 {
        bits(u128::from(s[p.word]), p.off, p.width)
    }

    /// The sequence of type `ty` whose fields `get(off, width)` reads
    fn seq(
        &self,
        ty: &Ty,
        get: impl Fn(u32, u32) -> u128,
        h: Option<&dyn Fn(u32) -> Val>,
    ) -> Option<Val> {
        let Ty::Seq {
            elem,
            cap,
            len_bits,
            elem_bits,
        } = ty
        else {
            unreachable!("only a sequence is decoded as one")
        };
        let n = u32::try_from(get(0, *len_bits)).ok()?;
        if u64::from(n) > *cap {
            return None;
        }
        if *elem_bits != 0
            && (u64::from(n)..*cap).any(|i| {
                let at = u64::from(*len_bits) + i * u64::from(*elem_bits);
                u32::try_from(at).map_or(true, |at| get(at, *elem_bits) != 0)
            })
        {
            return None;
        }
        Some(Val::Seq(
            (0..n)
                .map(|i| {
                    let at = elem_bits
                        .checked_mul(i)
                        .and_then(|o| o.checked_add(*len_bits))
                        .unwrap_or(u32::MAX);
                    self.ty(elem, get(at, *elem_bits), h)
                })
                .collect::<Option<_>>()?,
        ))
    }

    fn ty(&self, ty: &Ty, raw: u128, h: Option<&dyn Fn(u32) -> Val>) -> Option<Val> {
        Some(match ty {
            Ty::Handle => h?(u32::try_from(raw).ok()?),
            // the generated decoder adds in i64, which wraps in a release build
            Ty::Int { lo } => Val::Int((raw as u64 as i64).wrapping_add(*lo)),
            Ty::Range { lo, hi } => {
                let i = i128::from(*lo)
                    .checked_add(i128::try_from(raw).ok()?)
                    .and_then(|n| i64::try_from(n).ok())?;
                if i > *hi {
                    return None;
                }
                Val::Int(i)
            }
            Ty::Bool if raw > 1 => return None,
            Ty::Bool => Val::Bool(raw != 0),
            Ty::Enum { univ } => return self.member(*univ, raw),
            Ty::Set { len, .. } if raw != bits(raw, 0, *len) => return None,
            Ty::Set { univ, len } => Val::Set(
                (0..*len)
                    .filter(|&i| bits(raw, i, 1) != 0)
                    .map(|i| self.member(*univ, u128::from(i)))
                    .collect::<Option<_>>()?,
            ),
            Ty::Seq { .. } => return self.seq(ty, |off, width| bits(raw, off, width), h),
            Ty::Var {
                tag_bits,
                fields,
                atoms,
            } => {
                let k = bits(raw, 0, *tag_bits);
                if let Some((_, v)) = atoms.iter().find(|(i, _)| u128::from(*i) == k) {
                    return Some(v.clone());
                }
                let mut off = *tag_bits;
                let mut out = Vec::new();
                for f in fields {
                    if f.shapes.iter().any(|&s| u128::from(s) == k) {
                        out.push((f.name.clone(), self.ty(&f.ty, bits(raw, off, f.bits), h)?));
                    }
                    off = off.saturating_add(f.bits);
                }
                if out.is_empty() && !fields.is_empty() {
                    return None;
                }
                Val::Rec(out)
            }
            Ty::Map(m) => {
                let mut off = 0u32;
                return m.decode(|f| {
                    let v = self.ty(&f.ty, bits(raw, off, f.bits), h);
                    off = off.saturating_add(f.bits);
                    v
                });
            }
            Ty::Dom(d) => {
                let n = self.univs[d.univ].len() as u32;
                return self.dom(
                    d.univ,
                    &d.names,
                    |i| bits(raw, i as u32, 1) != 0,
                    |i| {
                        let at = d
                            .val
                            .bits
                            .checked_mul(i as u32)
                            .and_then(|o| o.checked_add(n))
                            .unwrap_or(u32::MAX);
                        self.ty(&d.val.ty, bits(raw, at, d.val.bits), h)
                    },
                );
            }
        })
    }

    /// The function with domain `{k \in univ : has(k)}` and values `val(k)`, keyed as the
    /// generated decoder keys it (`crates/lir/src/rust_emit/decode.rs`)
    fn dom(
        &self,
        univ: usize,
        names: &[bool],
        has: impl Fn(usize) -> bool,
        mut val: impl FnMut(usize) -> Option<Val>,
    ) -> Option<Val> {
        let keys = &self.univs[univ];
        // the universe positions of keys 1, 2, ..., as far as it holds them
        let mut pre = Vec::new();
        while let Some(i) = keys
            .iter()
            .position(|k| *k == Val::Int(pre.len() as i64 + 1))
        {
            pre.push(i);
        }
        let n = (0..keys.len()).filter(|&i| has(i)).count();
        if n <= pre.len() && pre[..n].iter().all(|&i| has(i)) {
            return Some(Val::Seq(
                pre[..n].iter().map(|&i| val(i)).collect::<Option<_>>()?,
            ));
        }
        let present: Vec<usize> = (0..keys.len()).filter(|&i| has(i)).collect();
        Some(if present.iter().all(|&i| names[i]) {
            Val::Rec(
                present
                    .into_iter()
                    .map(|i| {
                        let name = match &keys[i] {
                            Val::Str(n) => n.clone(),
                            other => other.to_string(),
                        };
                        Some((name, val(i)?))
                    })
                    .collect::<Option<_>>()?,
            )
        } else {
            Val::Fun(
                present
                    .into_iter()
                    .map(|i| Some((keys[i].clone(), val(i)?)))
                    .collect::<Option<_>>()?,
            )
        })
    }

    // names follow TLC's intern order, not their spelling; without a common
    // universe there is no evidence for the order of two different names
    fn compare(&self, a: &Val, b: &Val) -> Option<Ordering> {
        use Val::{Bool, Fun, Int, Model, Rec, Seq, Set, Str};
        if a == b {
            return Some(Ordering::Equal);
        }
        let typed = |s: &str| {
            let mut chars = s.chars();
            match (chars.next(), chars.next(), chars.next()) {
                (Some(c), Some('_'), Some(_)) => Some(c),
                _ => None,
            }
        };
        match (a, b) {
            (Int(x), Int(y)) => Some(x.cmp(y)),
            (Bool(x), Bool(y)) => Some(x.cmp(y)),
            (Model(x), Model(y)) if matches!((typed(x),typed(y)), (Some(t),Some(u)) if t != u) => {
                None
            }
            (Str(_), Str(_)) | (Model(_), Model(_)) => self.univs.iter().find_map(|u| {
                let i = u.iter().position(|v| v == a)?;
                let j = u.iter().position(|v| v == b)?;
                Some(i.cmp(&j))
            }),
            (Model(x), _) => typed(x).is_none().then_some(Ordering::Less),
            (_, Model(y)) => typed(y).is_none().then_some(Ordering::Greater),
            (Set(x), Set(y)) | (Seq(x), Seq(y)) => {
                if x.len() != y.len() {
                    return Some(x.len().cmp(&y.len()));
                }
                self.lex(x.iter().zip(y))
            }
            (Seq(_) | Rec(_) | Fun(_), Seq(_) | Rec(_) | Fun(_)) => {
                let (x, y) = (function(a), function(b));
                if x.len() != y.len() {
                    return Some(x.len().cmp(&y.len()));
                }
                let keys = self.lex(x.iter().zip(&y).map(|(l, r)| (l.0.as_ref(), r.0.as_ref())))?;
                if keys.is_ne() {
                    return Some(keys);
                }
                self.lex(x.iter().zip(&y).map(|(l, r)| (l.1, r.1)))
            }
            _ => None,
        }
    }

    fn lex<'a>(&self, pairs: impl Iterator<Item = (&'a Val, &'a Val)>) -> Option<Ordering> {
        for (a, b) in pairs {
            let order = self.compare(a, b)?;
            if order.is_ne() {
                return Some(order);
            }
        }
        Some(Ordering::Equal)
    }

    fn lay(&self, s: &[u64], lay: &Lay, h: Option<&dyn Fn(u32) -> Val>) -> Option<Val> {
        match lay {
            Lay::Leaf { at, ty } => self.ty(ty, Self::leaf(s, at), h),
            Lay::Wide { parts, ty } if parts.len() > 2 => {
                let ws: Vec<u64> = parts.iter().map(|p| Self::leaf(s, p) as u64).collect();
                self.seq(ty, |off, width| words_bits(&ws, off, width), h)
            }
            Lay::Wide { parts, ty } => self.ty(
                ty,
                Self::leaf(s, &parts[0]) | (Self::leaf(s, &parts[1]) << 64),
                h,
            ),
            Lay::Set { univ, chunks } => {
                let mut out = Vec::new();
                for (c, p) in chunks.iter().enumerate() {
                    let b = Self::leaf(s, p);
                    for i in (0..p.width).filter(|&i| bits(b, i, 1) != 0) {
                        out.push(self.member(*univ, 64 * c as u128 + u128::from(i))?);
                    }
                }
                Some(Val::Set(out))
            }
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            } => {
                let n = usize::try_from(Self::leaf(s, count)).ok()?;
                if slots.get(n..)?.iter().any(|p| Self::leaf(s, p) != 0) {
                    return None;
                }
                Some(Val::Set(
                    slots[..n]
                        .iter()
                        .map(|p| self.ty(ty, Self::member_bits(key, Self::leaf(s, p)), h))
                        .collect::<Option<_>>()?,
                ))
            }
            Lay::Sequence { len, elems } | Lay::Members { count: len, elems } => {
                let n = usize::try_from(Self::leaf(s, len)).ok()?;
                for unused in elems.get(n..)? {
                    unused
                        .positions(&mut |p| {
                            if Self::leaf(s, p) == 0 {
                                Ok(())
                            } else {
                                Err("unused element".into())
                            }
                        })
                        .ok()?;
                }
                let values = elems[..n]
                    .iter()
                    .map(|x| self.lay(s, x, h))
                    .collect::<Option<Vec<_>>>()?;
                if matches!(lay, Lay::Members { .. })
                    && !values
                        .windows(2)
                        .all(|v| self.compare(&v[0], &v[1]) == Some(Ordering::Less))
                {
                    return None;
                }
                Some(if matches!(lay, Lay::Sequence { .. }) {
                    Val::Seq(values)
                } else {
                    Val::Set(values)
                })
            }
            Lay::Map(m) => m.decode(|x| self.lay(s, x, h)),
            Lay::Dom { dom, chunks, vals } => self.dom(
                dom.univ,
                &dom.names,
                |i| bits(Self::leaf(s, &chunks[i / 64]), (i % 64) as u32, 1) != 0,
                |i| self.ty(&dom.val, Self::leaf(s, &vals[i]), h),
            ),
        }
    }

    /// A sparse set member's packed bits from its order key (`gen/src/stage/sparse.rs`,
    /// `code_bits`)
    fn member_bits(key: &[KeyPart], k: u128) -> u128 {
        key.iter().fold(0, |c, p| {
            let b = bits(k, p.key_off, p.width);
            let b = if p.set {
                // the complement, reversed within the part's width
                (!b & bits(u128::MAX, 0, p.width))
                    .reverse_bits()
                    .checked_shr(128 - p.width)
                    .unwrap_or(0)
            } else {
                b
            };
            c | b << p.off
        })
    }

    /// Decode a complete state or identify the invalid word or variable
    pub fn try_decode(&self, state: &[u64]) -> Result<Vec<(&str, Val)>, String> {
        self.check_state(state)?;
        self.vars
            .iter()
            .map(|v| {
                let value = self
                    .lay(state, &v.lay, None)
                    .ok_or_else(|| format!("invalid packed value for {}", v.name))?;
                Ok((v.name.as_str(), value))
            })
            .collect()
    }

    /// Decode a trusted state for trace rendering
    ///
    /// # Panics
    /// If the state does not match the layout
    pub fn decode(&self, state: &[u64]) -> Vec<(&str, Val)> {
        self.try_decode(state).expect("invalid packed trace state")
    }

    /// `state` as TLC prints a state: one `/\ name = value` line per variable, or just
    /// `name = value` for a lone variable
    pub fn fmt_state(&self, state: &[u64]) -> String {
        crate::render::fmt_vars(&self.decode(state))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_members_compare_size_then_values() {
        let seq = |off| Lay::Sequence {
            len: pos(0, off, 2),
            elems: vec![
                Lay::Leaf {
                    at: pos(0, off + 2, 2),
                    ty: Ty::Int { lo: 0 },
                },
                Lay::Leaf {
                    at: pos(0, off + 4, 2),
                    ty: Ty::Int { lo: 0 },
                },
            ],
        };
        let layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![seq(2), seq(8)],
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        let short = 1 | (2 << 2);
        let long = 2 | (1 << 2) | (3 << 4);
        let words = |a: u64, b: u64| [2 | (a << 2) | (b << 8)];
        assert_eq!(
            layout.try_decode(&words(short, long)).unwrap(),
            [(
                "s",
                Val::Set(vec![
                    Val::Seq(vec![Val::Int(2)]),
                    Val::Seq(vec![Val::Int(1), Val::Int(3)])
                ])
            )]
        );
        assert!(layout.try_decode(&words(long, short)).is_err());
        assert!(layout.try_decode(&words(short, 1 | (1 << 2))).is_err());
    }

    fn pos(word: usize, off: u32, width: u32) -> Pos {
        Pos { word, off, width }
    }

    #[test]
    fn placed_elements_reject_unused_storage_and_invalid_counts() {
        let elems = [0, 2].map(|off| Lay::Leaf {
            at: pos(1, off, 2),
            ty: Ty::Range { lo: 1, hi: 3 },
        });
        let count = pos(0, 61, 2);
        for (lay, expected) in [
            (
                Lay::Sequence {
                    len: count,
                    elems: elems.to_vec(),
                },
                Val::Seq(vec![Val::Int(2)]),
            ),
            (
                Lay::Members {
                    count,
                    elems: elems.to_vec(),
                },
                Val::Set(vec![Val::Int(2)]),
            ),
        ] {
            let layout = Layout::new(
                2,
                vec![Var {
                    name: "x".into(),
                    lay,
                }],
                vec![],
                vec![],
            )
            .unwrap();
            let one = 1 << 61;
            assert_eq!(layout.try_decode(&[one, 1]).unwrap(), [("x", expected)]);
            for state in [[one, 5], [one, 3], [3 << 61, 0], [one | (1 << 63), 1]] {
                assert_eq!(layout.decode_var(&state, 0), None);
            }
        }
    }

    #[test]
    fn decodes_every_kind_of_leaf() {
        let procs = vec![Val::Model("p1".into()), Val::Model("p2".into())];
        let vars = vec![
            Var {
                name: "x".into(),
                lay: Lay::Leaf {
                    at: pos(0, 0, 3),
                    ty: Ty::Int { lo: -2 },
                },
            },
            Var {
                name: "who".into(),
                lay: Lay::Leaf {
                    at: pos(0, 3, 1),
                    ty: Ty::Enum { univ: 0 },
                },
            },
            // <<p2, p1>>: a length of 2 bits, then two 1-bit elements
            Var {
                name: "q".into(),
                lay: Lay::Leaf {
                    at: pos(0, 4, 4),
                    ty: Ty::Seq {
                        elem: Box::new(Ty::Enum { univ: 0 }),
                        cap: 2,
                        len_bits: 2,
                        elem_bits: 1,
                    },
                },
            },
            Var {
                name: "r".into(),
                lay: Lay::Map(Map::Fun(vec![
                    (
                        Val::Model("p1".into()),
                        Lay::Leaf {
                            at: pos(1, 0, 1),
                            ty: Ty::Bool,
                        },
                    ),
                    (
                        Val::Model("p2".into()),
                        Lay::Set {
                            univ: 0,
                            chunks: vec![pos(1, 1, 2)],
                        },
                    ),
                ])),
            },
            // a message with a tag of 1 bit: shape 0 has `a`, shape 1 has `a` and `b`
            Var {
                name: "m".into(),
                lay: Lay::Leaf {
                    at: pos(1, 3, 4),
                    ty: Ty::Var {
                        tag_bits: 1,
                        fields: vec![
                            VarField {
                                name: "a".into(),
                                shapes: vec![0, 1],
                                bits: 2,
                                ty: Ty::Int { lo: 0 },
                            },
                            VarField {
                                name: "b".into(),
                                shapes: vec![1],
                                bits: 1,
                                ty: Ty::Bool,
                            },
                        ],
                        atoms: vec![],
                    },
                },
            },
        ];
        let l = Layout::new(2, vars, vec!["Step".into()], vec![procs]).unwrap();
        // x = 5 - 2, who = p2, q = len 2 then p2 (1), p1 (0)
        let w0 = 5 | (1 << 3) | ((2 | (1 << 2)) << 4);
        // r[p1] = TRUE, r[p2] = {p2}; m = tag 1, a = 3, b = TRUE
        let w1 = 1 | (0b10 << 1) | ((1 | (3 << 1) | (1 << 3)) << 3);
        assert_eq!(
            l.fmt_state(&[w0, w1]),
            "/\\ x = 3\n/\\ who = p2\n/\\ q = <<p2, p1>>\n/\\ r = (p1 :> TRUE @@ p2 :> {p2})\n/\\ m = [a |-> 3, b |-> TRUE]"
        );
        assert_eq!(l.slot_name(0), "Step");
        assert_eq!(l.slot_name(7), "Next");
    }

    #[test]
    fn maps_decode_as_their_domain_prints() {
        // keys 2, z, 1: a domain of 1..n prints as a sequence, any other as pairs
        let keys = vec![Val::Int(2), Val::Model("z".into()), Val::Int(1)];
        let names = vec![Val::Str("a".into()), Val::Str("b".into())];
        let vars = vec![
            Var {
                name: "m".into(),
                lay: Lay::Leaf {
                    at: pos(0, 0, 9),
                    ty: Ty::Dom(Dom {
                        univ: 0,
                        names: vec![false; 3],
                        val: Box::new(Field {
                            bits: 2,
                            ty: Ty::Int { lo: 0 },
                        }),
                    }),
                },
            },
            Var {
                name: "r".into(),
                lay: Lay::Dom {
                    dom: Dom {
                        univ: 1,
                        names: vec![true; 2],
                        val: Ty::Bool,
                    },
                    chunks: vec![pos(0, 9, 2)],
                    vals: vec![pos(0, 11, 1), pos(0, 12, 1)],
                },
            },
            Var {
                name: "x".into(),
                lay: Lay::Dom {
                    dom: Dom {
                        univ: 2,
                        names: vec![false, true],
                        val: Ty::Bool,
                    },
                    chunks: vec![pos(0, 13, 2)],
                    vals: vec![pos(0, 15, 1), pos(0, 16, 1)],
                },
            },
        ];
        // a record only where every key in the domain is a name
        let mixed = vec![Val::Int(0), Val::Str("a".into())];
        let l = Layout::new(1, vars, vec![], vec![keys, names, mixed]).unwrap();
        // m: domain {2, 1} (bits 0 and 2), m[2] = 3, m[1] = 1; r: domain {b}, r.b = TRUE;
        // x: domain {"a"}, x.a = TRUE
        let seq = 0b101 | (3 << 3) | (1 << 7) | (0b10 << 9) | (1 << 12) | (0b10 << 13) | (1 << 16);
        assert_eq!(
            l.fmt_state(&[seq]),
            "/\\ m = <<1, 3>>\n/\\ r = [b |-> TRUE]\n/\\ x = [a |-> TRUE]"
        );
        // m: domain {2, z}, m[2] = 2, m[z] = 0; r: empty, which prints as a sequence; x:
        // domain {0, "a"}, x[0] = TRUE
        let fun = 0b011 | (2 << 3) | (0b11 << 13) | (1 << 15);
        assert_eq!(
            l.fmt_state(&[fun]),
            "/\\ m = (2 :> 2 @@ z :> 0)\n/\\ r = <<>>\n/\\ x = (0 :> TRUE @@ \"a\" :> FALSE)"
        );
        // m: domain {2} alone is no 1..n
        assert_eq!(
            l.fmt_state(&[0b001 | (1 << 3)]),
            "/\\ m = (2 :> 1)\n/\\ r = <<>>\n/\\ x = <<>>"
        );
    }

    #[test]
    fn wide_sequences_read_both_words() {
        let vars = vec![Var {
            name: "s".into(),
            lay: Lay::Wide {
                parts: vec![pos(0, 0, 64), pos(1, 0, 8)],
                ty: Ty::Seq {
                    elem: Box::new(Ty::Int { lo: 0 }),
                    cap: 8,
                    len_bits: 4,
                    elem_bits: 8,
                },
            },
        }];
        let l = Layout::new(2, vars, vec![], vec![]).unwrap();
        // 8 elements of 8 bits: the eighth (99) straddles the two words
        let mut raw: u128 = 8;
        for i in 0..8u128 {
            raw |= (10 + i) << (4 + 8 * i);
        }
        raw = (raw & !(0xffu128 << 60)) | (99u128 << 60);
        let st = [raw as u64, (raw >> 64) as u64];
        assert_eq!(l.fmt_state(&st), "s = <<10, 11, 12, 13, 14, 15, 16, 99>>");
    }

    #[test]
    fn sequences_past_two_words_read_each_word() {
        let seq = |cap| Ty::Seq {
            elem: Box::new(Ty::Int { lo: 0 }),
            cap,
            len_bits: 5,
            elem_bits: 10,
        };
        let wide = |cap| {
            let vars = vec![Var {
                name: "s".into(),
                lay: Lay::Wide {
                    parts: vec![pos(0, 0, 64), pos(1, 0, 64), pos(2, 0, 64), pos(3, 0, 13)],
                    ty: seq(cap),
                },
            }];
            Layout::new(4, vars, vec![], vec![])
        };
        // 20 elements of 10 bits after a 5-bit length: element k sits at bit 5 + 10 * k,
        // so elements 5, 11 and 18 straddle a word boundary
        let mut st = [0u64; 4];
        let mut put = |at: u32, x: u64| {
            let (i, off) = ((at / 64) as usize, at % 64);
            st[i] |= x << off;
            if off > 54 {
                st[i + 1] |= x >> (64 - off);
            }
        };
        put(0, 20);
        for k in 0..20 {
            put(5 + 10 * k, 1000 - u64::from(k));
        }
        let l = wide(20).unwrap();
        let want: Vec<String> = (0..20).map(|k| (1000 - k).to_string()).collect();
        assert_eq!(l.fmt_state(&st), format!("s = <<{}>>", want.join(", ")));
        // 21 such elements need 215 bits, past the 205 the parts hold
        assert!(wide(21).is_err());
    }

    #[test]
    fn refuses_positions_outside_the_state() {
        let bad = |lay| {
            Layout::new(
                1,
                vec![Var {
                    name: "v".into(),
                    lay,
                }],
                vec![],
                vec![],
            )
        };
        assert!(
            bad(Lay::Leaf {
                at: pos(1, 0, 1),
                ty: Ty::Bool
            })
            .is_err()
        );
        assert!(
            bad(Lay::Leaf {
                at: pos(0, 60, 8),
                ty: Ty::Bool
            })
            .is_err()
        );
        assert!(
            bad(Lay::Leaf {
                at: pos(0, 0, 1),
                ty: Ty::Enum { univ: 0 }
            })
            .is_err()
        );
        // a sparse set's key part must lie inside its one-word key and member
        let sparse = |key_off, off| Lay::Sparse {
            count: pos(0, 0, 2),
            slots: vec![pos(0, 2, 8)],
            key: vec![KeyPart {
                key_off,
                off,
                width: 8,
                set: true,
            }],
            ty: Ty::Int { lo: 0 },
        };
        assert!(bad(sparse(0, 0)).is_ok());
        let e = bad(sparse(60, 0)).unwrap_err();
        assert!(e.contains("key part"), "{e}");
        assert!(bad(sparse(0, 57)).is_err());
        // a 32-bit length over one-bit elements would decode billions of them
        let e = bad(Lay::Leaf {
            at: pos(0, 0, 32),
            ty: Ty::Seq {
                elem: Box::new(Ty::Bool),
                cap: u64::from(u32::MAX),
                len_bits: 32,
                elem_bits: 1,
            },
        })
        .unwrap_err();
        assert!(e.contains("a sequence needs more than 128 bits"), "{e}");
        // elements of one value take no bits, so a long queue of them fits in its length
        let ticks = Lay::Leaf {
            at: pos(0, 0, 8),
            ty: Ty::Seq {
                elem: Box::new(Ty::Bool),
                cap: 128,
                len_bits: 8,
                elem_bits: 0,
            },
        };
        assert!(bad(ticks).is_ok());
        let json = r#"{"words":1,"vars":[{"name":"v","lay":{"Leaf":{"at":{"word":2,"off":0,"width":1},"ty":"Bool"}}}],"slots":[],"univs":[]}"#;
        let e = serde_json::from_str::<Layout>(json)
            .unwrap_err()
            .to_string();
        assert!(e.contains("outside a 1-word state"), "{e}");
    }

    #[test]
    fn wide_range_addition_overflow_returns_none() {
        let layout = Layout::new(
            2,
            vec![Var {
                name: "x".into(),
                lay: Lay::Wide {
                    parts: vec![pos(0, 0, 64), pos(1, 0, 64)],
                    ty: Ty::Range { lo: 1, hi: 10 },
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        assert_eq!(layout.try_decode(&[u64::MAX, i64::MAX as u64]).ok(), None);
        assert_eq!(layout.try_decode(&[u64::MAX, u64::MAX]).ok(), None);
        assert_eq!(layout.try_decode(&[0, 0]).unwrap(), [("x", Val::Int(1))]);
    }

    #[test]
    fn members_rejects_duplicate_decoded_elements() {
        let layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![
                        Lay::Leaf {
                            at: pos(0, 2, 2),
                            ty: Ty::Range { lo: 1, hi: 3 },
                        },
                        Lay::Leaf {
                            at: pos(0, 4, 2),
                            ty: Ty::Range { lo: 1, hi: 3 },
                        },
                    ],
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        // count = 2, elem0 = 1 (value 2), elem1 = 1 (value 2) -> duplicate member rejected
        let dup = 2u64 | (1u64 << 2) | (1u64 << 4);
        assert!(layout.try_decode(&[dup]).is_err());
        // count = 2, elem0 = 2 (value 3), elem1 = 0 (value 1) -> out-of-order members rejected
        let reversed = 2u64 | (2u64 << 2);
        assert!(layout.try_decode(&[reversed]).is_err());
        // count = 2, elem0 = 0 (value 1), elem1 = 2 (value 3) -> strictly ascending accepted
        let distinct = 2u64 | (2u64 << 4);
        assert_eq!(
            layout.try_decode(&[distinct]).unwrap(),
            [("s", Val::Set(vec![Val::Int(1), Val::Int(3)]))]
        );

        let enum_layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![
                        Lay::Leaf {
                            at: pos(0, 2, 2),
                            ty: Ty::Enum { univ: 0 },
                        },
                        Lay::Leaf {
                            at: pos(0, 4, 2),
                            ty: Ty::Enum { univ: 0 },
                        },
                    ],
                },
            }],
            vec![],
            vec![vec![Val::Model("a".into()), Val::Model("b".into())]],
        )
        .unwrap();
        let reversed_enum = 2u64 | (1u64 << 2);
        assert!(enum_layout.try_decode(&[reversed_enum]).is_err());
        let ordered_enum = 2u64 | (1u64 << 4);
        assert_eq!(
            enum_layout.try_decode(&[ordered_enum]).unwrap(),
            [(
                "s",
                Val::Set(vec![Val::Model("a".into()), Val::Model("b".into())])
            )]
        );
    }
}
