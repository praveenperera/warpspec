// This file is also compiled inside standalone models, without serde or the trace crate.
// Only the trace crate persists descriptors; runner strings are static visitor arguments.
use std::{borrow::Cow, cmp::Ordering};

macro_rules! layout_types {
    ($text:ty; $($derive:path),*; $(#[$atoms:meta])*) => {
        /// Bits `off..off + width` of state word `word`
        #[derive(Clone, Copy, Debug, PartialEq, Eq, $($derive),*)]
        pub struct Pos {
            pub word: usize,
            pub off: u32,
            pub width: u32,
        }

        /// The members of a function-like value by key, keyed as TLC prints the function: one on
        /// `1..n` as a sequence, one on names as a record, any other as `k :> v` pairs
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
        pub enum Map<T> {
            Seq(Vec<T>),
            Rec(Vec<($text, T)>),
            Fun(Vec<(Val, T)>),
        }

        /// A packed value's type: how the bits of one leaf, or of a wide sequence's two leaves, decode
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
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
                $(#[$atoms])*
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
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
        pub struct Dom<T> {
            pub univ: usize,
            pub names: Vec<bool>,
            pub val: T,
        }

        /// A member of a packed record or function
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
        pub struct Field {
            pub bits: u32,
            pub ty: Ty,
        }

        /// A field of a `Ty::Var` record
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
        pub struct VarField {
            pub name: $text,
            /// The field set indices whose records have this field
            pub shapes: Vec<u64>,
            pub bits: u32,
            pub ty: Ty,
        }

        /// One part of a sparse set member's order key: the `width` bits at `key_off` of the key are
        /// the member's bits at `off`, reversed and complemented when they are a bitset, as TLC
        /// orders sets by their least differing member
        #[derive(Clone, Copy, Debug, PartialEq, Eq, $($derive),*)]
        pub struct KeyPart {
            pub key_off: u32,
            pub off: u32,
            pub width: u32,
            pub set: bool,
        }

        /// Where a variable's value sits in the state
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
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
        #[derive(Clone, Debug, PartialEq, Eq, $($derive),*)]
        pub struct Var {
            pub name: $text,
            pub lay: Lay,
        }
    };
}

/// Why a packed value is not a state the encoder could have written
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The decoder descriptor cannot describe a valid state
    Layout(String),
    /// The state does not have the declared word count
    WordCount { expected: usize, actual: usize },
    /// A bit outside all placed leaves is set
    Padding { word: usize },
    /// No variable has this index
    Variable(usize),
    /// The scalar code is outside its declared range
    Scalar(u128),
    /// No member has this index
    Member { universe: usize, index: u128 },
    /// No record shape or atom has this tag
    Tag(u128),
    /// The length or cardinality exceeds the allocated slots
    Length { count: u128, capacity: usize },
    /// An absent field, unused slot or packed tail contains data
    NonzeroTail,
    /// Set members are not in strict TLC order
    MemberOrder,
    /// A bit offset exceeds the reader width
    Width,
    /// The model did not supply a handle resolver
    MissingArena,
    /// The model's arena has no value for this state handle
    InvalidHandle(u32),
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Layout(why) => f.write_str(why),
            other => write!(f, "{other:?}"),
        }
    }
}

impl std::error::Error for DecodeError {}

type Decoded<T> = Result<T, DecodeError>;
type Resolver<'a> = Option<&'a dyn Fn(u32) -> Option<Val>>;

fn count(raw: u128, capacity: usize) -> Decoded<usize> {
    usize::try_from(raw)
        .ok()
        .filter(|&n| n <= capacity)
        .ok_or(DecodeError::Length {
            count: raw,
            capacity,
        })
}

fn zero(raw: u128) -> Decoded<()> {
    if raw == 0 {
        Ok(())
    } else {
        Err(DecodeError::NonzeroTail)
    }
}

fn function(v: &Val) -> Vec<(Cow<'_, Val>, &Val)> {
    match v {
        Val::Seq(xs) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (Cow::Owned(Val::Int(i as i64 + 1)), x))
            .collect(),
        Val::Rec(xs) => xs
            .iter()
            .map(|(k, x)| (Cow::Owned(Val::Str(Clone::clone(k))), x))
            .collect(),
        Val::Fun(xs) => xs.iter().map(|(k, x)| (Cow::Borrowed(k), x)).collect(),
        _ => unreachable!("function-like value"),
    }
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
    fn decode(&self, mut f: impl FnMut(&T) -> Decoded<Val>) -> Decoded<Val> {
        Ok(match self {
            Map::Seq(xs) => Val::Seq(xs.iter().map(f).collect::<Decoded<_>>()?),
            Map::Rec(xs) => Val::Rec(
                xs.iter()
                    .map(|(n, x)| Ok((Clone::clone(n), f(x)?)))
                    .collect::<Decoded<_>>()?,
            ),
            Map::Fun(xs) => Val::Fun(
                xs.iter()
                    .map(|(k, x)| Ok((k.clone(), f(x)?)))
                    .collect::<Decoded<_>>()?,
            ),
        })
    }
}
impl Lay {
    fn positions<E>(&self, f: &mut impl FnMut(&Pos) -> Result<(), E>) -> Result<(), E> {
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

/// Consume a packed field, leaving the remaining bits for its siblings
fn take(raw: &mut u128, width: u32) -> u128 {
    let field = bits(*raw, 0, width);
    *raw = raw.checked_shr(width).unwrap_or(0);
    field
}

impl Layout {
    /// Decode a variable before passing any part of it to a visitor
    pub fn try_decode_var(&self, state: &[u64], i: usize) -> Decoded<Val> {
        self.read_var(state, i, None)
    }

    fn read_var(&self, state: &[u64], i: usize, h: Resolver<'_>) -> Decoded<Val> {
        self.check_state(state)?;
        let var = self.vars.get(i).ok_or(DecodeError::Variable(i))?;
        self.lay(state, &var.lay, h)
    }

    fn check_state(&self, state: &[u64]) -> Decoded<()> {
        if state.len() != self.words {
            return Err(DecodeError::WordCount {
                expected: self.words,
                actual: state.len(),
            });
        }
        for (i, word) in state.iter().enumerate() {
            if word & !self.masks.get(&i).copied().unwrap_or(0) != 0 {
                return Err(DecodeError::Padding { word: i });
            }
        }
        Ok(())
    }

    fn member(&self, universe: usize, index: u128) -> Decoded<Val> {
        usize::try_from(index)
            .ok()
            .and_then(|i| self.univs[universe].get(i))
            .cloned()
            .ok_or(DecodeError::Member { universe, index })
    }

    fn leaf(s: &[u64], p: &Pos) -> u128 {
        bits(u128::from(s[p.word]), p.off, p.width)
    }

    fn seq(
        &self,
        ty: &Ty,
        get: impl Fn(u32, u32) -> u128,
        words: usize,
        h: Resolver<'_>,
    ) -> Decoded<Val> {
        let Ty::Seq {
            elem,
            cap,
            len_bits,
            elem_bits,
        } = ty
        else {
            unreachable!("only a sequence is decoded as one")
        };
        // layout construction bounds the count and proves the entire body fits
        let n = count(get(0, *len_bits), *cap as usize)?;
        let mut values = Vec::with_capacity(n);
        let mut at = *len_bits;
        for _ in 0..n {
            values.push(self.ty(elem, get(at, *elem_bits), h)?);
            at = at.checked_add(*elem_bits).ok_or(DecodeError::Width)?;
        }
        // include both the unused slots and padding after the last slot
        while ((at / 64) as usize) < words {
            zero(get(at, 64))?;
            at = at.checked_add(64).ok_or(DecodeError::Width)?;
        }
        Ok(Val::Seq(values))
    }

    fn ty(&self, ty: &Ty, mut raw: u128, h: Resolver<'_>) -> Decoded<Val> {
        Ok(match ty {
            Ty::Handle => {
                let id = u32::try_from(raw).map_err(|_| DecodeError::Scalar(raw))?;
                h.ok_or(DecodeError::MissingArena)?(id).ok_or(DecodeError::InvalidHandle(id))?
            }
            Ty::Int { lo } | Ty::Range { lo, .. } => {
                let i = i128::try_from(raw)
                    .ok()
                    .and_then(|x| x.checked_add(i128::from(*lo)))
                    .and_then(|x| i64::try_from(x).ok())
                    .ok_or(DecodeError::Scalar(raw))?;
                if matches!(ty, Ty::Range { hi, .. } if i > *hi) {
                    return Err(DecodeError::Scalar(raw));
                }
                Val::Int(i)
            }
            Ty::Bool if raw > 1 => return Err(DecodeError::Scalar(raw)),
            Ty::Bool => Val::Bool(raw != 0),
            Ty::Enum { univ } => return self.member(*univ, raw),
            Ty::Set { univ, len } => {
                let mask = take(&mut raw, *len);
                zero(raw)?;
                Val::Set(
                    (0..*len)
                        .filter(|&i| bits(mask, i, 1) != 0)
                        .map(|i| self.member(*univ, u128::from(i)))
                        .collect::<Decoded<_>>()?,
                )
            }
            Ty::Seq { .. } => return self.seq(ty, |off, width| bits(raw, off, width), 2, h),
            Ty::Var {
                tag_bits,
                fields,
                atoms,
            } => {
                let tag = take(&mut raw, *tag_bits);
                if let Some((_, value)) = atoms.iter().find(|(i, _)| u128::from(*i) == tag) {
                    zero(raw)?;
                    return Ok(value.clone());
                }
                let mut out = Vec::new();
                for f in fields {
                    let x = take(&mut raw, f.bits);
                    if f.shapes.iter().any(|&s| u128::from(s) == tag) {
                        out.push((Clone::clone(&f.name), self.ty(&f.ty, x, h)?));
                    } else {
                        zero(x)?;
                    }
                }
                if out.is_empty() {
                    return Err(DecodeError::Tag(tag));
                }
                zero(raw)?;
                Val::Rec(out)
            }
            Ty::Map(m) => {
                let v = m.decode(|f| self.ty(&f.ty, take(&mut raw, f.bits), h))?;
                zero(raw)?;
                v
            }
            Ty::Dom(d) => {
                let mut mask = take(
                    &mut raw,
                    u32::try_from(d.names.len()).map_err(|_| DecodeError::Width)?,
                );
                let v = self.dom(
                    d,
                    |_| take(&mut mask, 1) != 0,
                    |_| take(&mut raw, d.val.bits),
                    &d.val.ty,
                    h,
                )?;
                zero(raw)?;
                v
            }
        })
    }

    /// Consume every key slot once, including absent keys, before choosing the printed form
    fn dom<T>(
        &self,
        d: &Dom<T>,
        mut has: impl FnMut(usize) -> bool,
        mut raw: impl FnMut(usize) -> u128,
        ty: &Ty,
        h: Resolver<'_>,
    ) -> Decoded<Val> {
        let keys = &self.univs[d.univ];
        let mut present = Vec::new();
        for (i, key) in keys.iter().enumerate() {
            let x = raw(i);
            if has(i) {
                present.push((key, self.ty(ty, x, h)?, d.names[i]));
            } else {
                zero(x)?;
            }
        }
        if present.iter().all(|(key, _, _)| matches!(key, Val::Int(_))) {
            let mut sequence: Vec<_> = present.iter().collect();
            sequence.sort_unstable_by_key(|(key, _, _)| match key {
                Val::Int(n) => *n,
                _ => unreachable!(),
            });
            if sequence.iter().enumerate().all(
                |(i, (key, _, _))| matches!(key, Val::Int(n) if usize::try_from(*n) == Ok(i + 1)),
            ) {
                return Ok(Val::Seq(
                    sequence.into_iter().map(|(_, v, _)| v.clone()).collect(),
                ));
            }
        }
        if present.iter().all(|(_, _, name)| *name) {
            return Ok(Val::Rec(
                present
                    .into_iter()
                    .map(|(key, x, _)| {
                        let Val::Str(name) = key else {
                            unreachable!("checked name key")
                        };
                        (Clone::clone(name), x)
                    })
                    .collect(),
            ));
        }
        Ok(Val::Fun(
            present
                .into_iter()
                .map(|(k, v, _)| (k.clone(), v))
                .collect(),
        ))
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

    fn ordered_set(&self, values: Vec<Val>) -> Decoded<Val> {
        if values.windows(2).all(|v| self.compare(&v[0], &v[1]) == Some(Ordering::Less)) {
            Ok(Val::Set(values))
        } else {
            Err(DecodeError::MemberOrder)
        }
    }

    fn lay(&self, s: &[u64], lay: &Lay, h: Resolver<'_>) -> Decoded<Val> {
        match lay {
            Lay::Leaf { at, ty } => self.ty(ty, Self::leaf(s, at), h),
            Lay::Wide { parts, ty } if parts.len() > 2 => {
                let ws: Vec<u64> = parts.iter().map(|p| Self::leaf(s, p) as u64).collect();
                self.seq(ty, |off, width| words_bits(&ws, off, width), ws.len(), h)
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
                Ok(Val::Set(out))
            }
            Lay::Sparse {
                count: len,
                slots,
                key,
                ty,
            } => {
                let n = count(Self::leaf(s, len), slots.len())?;
                for p in &slots[n..] {
                    zero(Self::leaf(s, p))?;
                }
                let mask = key
                    .iter()
                    .fold(0, |m, p| m | (bits(u128::MAX, 0, p.width) << p.key_off));
                let mut out = Vec::with_capacity(n);
                for p in &slots[..n] {
                    let raw = Self::leaf(s, p);
                    zero(raw & !mask)?;
                    out.push(self.ty(ty, Self::member_bits(key, raw), h)?);
                }
                self.ordered_set(out)
            }
            Lay::Sequence { len, elems } | Lay::Members { count: len, elems } => {
                let n = count(Self::leaf(s, len), elems.len())?;
                for unused in &elems[n..] {
                    unused.positions(&mut |p| zero(Self::leaf(s, p)))?;
                }
                let values = elems[..n]
                    .iter()
                    .map(|x| self.lay(s, x, h))
                    .collect::<Decoded<Vec<_>>>()?;
                if matches!(lay, Lay::Sequence { .. }) {
                    Ok(Val::Seq(values))
                } else {
                    self.ordered_set(values)
                }
            }
            Lay::Map(m) => m.decode(|x| self.lay(s, x, h)),
            Lay::Dom { dom, chunks, vals } => {
                if let Some(p) = chunks.last() {
                    let used = dom.names.len() % 64;
                    if used != 0 {
                        zero(Self::leaf(s, p) >> used)?;
                    }
                }
                self.dom(
                    dom,
                    |i| Self::leaf(s, &chunks[i / 64]) & (1 << (i % 64)) != 0,
                    |i| Self::leaf(s, &vals[i]),
                    &dom.val,
                    h,
                )
            }
        }
    }

    /// Recover a sparse member from its order key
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
}
