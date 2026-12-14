//! CBOR (RFC 8949) encoding and decoding of constant values, as the CommunityModules CBOR
//! override for TLC (`tlc2/overrides/CBOR.java`) does it, byte for byte and error for error
//!
//! Integers, tags and lengths take their shortest form and all lengths are definite. A
//! string is a UTF-8 text string, a model value tag 39 around its name, a set tag 258 around
//! an array of its elements, a function with domain 1..n an array, a record a map, and any
//! other function tag 33000 around an array of `[x, f[x]]` arrays. Set elements, map keys
//! and the arguments of tag 33000 are sorted by the unsigned bytes of their encodings, so
//! equal values give identical bytes
//!
//! The decoder reads exactly one data item. Besides what the encoder writes it accepts
//! wider-than-necessary heads, any order of set elements, map keys and tag 33000 arguments,
//! and maps whose keys are not strings, and it rejects whatever the Java rejects, naming the
//! zero-based byte offset

use std::cmp::Ordering;

use crate::cv::{CV, Sym, model_type, module_error as eval_error};
use crate::stage::TlcOrder;
use std::collections::HashMap;

// major types, RFC 8949 section 3.1
const UNSIGNED: u8 = 0;
const NEGATIVE: u8 = 1;
const BYTES: u8 = 2;
const TEXT: u8 = 3;
const ARRAY: u8 = 4;
const MAP: u8 = 5;
const TAG: u8 = 6;
const SIMPLE: u8 = 7;

/// IANA tag 39, "Identifier", around a model value's name
const TAG_MODEL_VALUE: u64 = 39;
/// IANA tag 258, "Mathematical finite set", around the array of a set's elements
const TAG_SET: u64 = 258;
/// IANA tag 33000, around the `[x, f[x]]` pairs of a function that is neither a sequence nor
/// a record
const TAG_FUNCTION: u64 = 33000;

/// Below this many elements Java's `Arrays.sort` runs a binary insertion sort, whose
/// comparisons `java_sort` repeats exactly
const MIN_MERGE: usize = 32;

/// The CBOR encoding of `v`, as `ToCBOR` gives it; `op` names the operator in error
/// messages, such as `ToCBOR` or `CBORSerialize`
pub fn encode(v: &CV, op: &str) -> Result<Vec<u8>, crate::cv::Fault> {
    let mut out = Vec::new();
    Encoder { op, out: &mut out }.value(v)?;
    Ok(out)
}

/// The value of the one CBOR data item in `bytes`, as `FromCBOR` gives it; `op` starts every
/// error message, such as `FromCBOR` or `CBORDeserialize could not read FILE`, and
/// `model(name)` says whether the model defines a model value of that name, as the Java
/// reuses model values but never creates them. Strings and names compare in `order`, TLC's
/// order of the names it read, then in the order the decoder reads new ones, as the Java
/// interns each as it decodes it
pub fn decode(
    bytes: &[u8],
    op: &str,
    model: &dyn Fn(&str) -> bool,
    order: &TlcOrder,
    keep: Option<crate::cv::MadeAt>,
) -> Result<CV, crate::cv::Fault> {
    let mut d = Decoder {
        input: bytes,
        op,
        model,
        ranks: Ranks {
            order,
            made: HashMap::new(),
            keep,
        },
        pos: 0,
        owed: 0,
        depth: 0,
    };
    let v = d.item()?;
    if d.pos != bytes.len() {
        return Err(d.error(d.pos, "there are bytes after the first CBOR data item"));
    }
    Ok(v)
}

struct Encoder<'a> {
    op: &'a str,
    out: &'a mut Vec<u8>,
}

impl Encoder<'_> {
    fn value(&mut self, v: &CV) -> Result<(), crate::cv::Fault> {
        match v {
            CV::Int(i) => {
                let n = i32::try_from(*i).map_err(|_| {
                    eval_error(format!(
                        "{} cannot encode the integer {i}, outside TLC's range \
                         -2147483648..2147483647",
                        self.op
                    ))
                })?;
                if n >= 0 {
                    self.head(UNSIGNED, n as u64);
                } else {
                    self.head(NEGATIVE, (-1 - i64::from(n)) as u64);
                }
            }
            CV::Bool(b) => self.out.push(if *b { 0xf5 } else { 0xf4 }),
            CV::Str(s) => self.text(s),
            CV::Model(name) => {
                self.head(TAG, TAG_MODEL_VALUE);
                self.text(name);
            }
            CV::Tup(xs) => self.array(xs.iter())?,
            CV::Rec(fs) => {
                let kv: Vec<(CV, &CV)> = fs.iter().map(|(k, v)| (CV::Str(k.clone()), v)).collect();
                self.function(&kv)?;
            }
            CV::Fun(kv) => {
                let kv: Vec<(CV, &CV)> = kv.iter().map(|(k, v)| (k.clone(), v)).collect();
                self.function(&kv)?;
            }
            CV::Set(xs) => self.set(xs)?,
            CV::Sym(s) => match &**s {
                // TLC holds these as special constants, which it never enumerates, even
                // Seq({}) whose one member is <<>>
                Sym::Nat | Sym::Int | Sym::Str | Sym::Seq(_) | Sym::Any => {
                    return Err(eval_error(format!(
                        "{} cannot encode a special set constant:\n{v}",
                        self.op
                    )));
                }
                // TLC deems [D -> {x}] finite whatever D, then fails to enumerate D
                Sym::FuncSet(d, c) if !d.finite()? && c.count() == Some(1) => {
                    return Err(eval_error(format!(
                        "Attempted to enumerate a set of the form [D -> R],but the domain D:\n\
                         {d}\ncannot be enumerated."
                    )));
                }
                // a product with an empty factor is empty, whatever the other factors
                Sym::RecSet(fs) if fs.iter().any(|(_, x)| is_empty(x)) => self.set(&[])?,
                Sym::Product(xs) if xs.iter().any(is_empty) => self.set(&[])?,
                _ if !v.finite()? => {
                    return Err(eval_error(format!(
                        "{} cannot encode an infinite set:\n{v}",
                        self.op
                    )));
                }
                _ => self.set(&v.elems()?)?,
            },
        }
        Ok(())
    }

    /// A function by its graph, in the form TLC's domain selects: an array for domain 1..n
    /// (including the empty domain), a map for strings, and tag 33000 otherwise
    fn function(&mut self, kv: &[(CV, &CV)]) -> Result<(), crate::cv::Fault> {
        // a graph keeps its keys in value order, so 1..n comes in order
        let seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| *k == CV::Int(i as i64 + 1));
        if seq {
            return self.array(kv.iter().map(|(_, v)| *v));
        }
        let record = kv.iter().all(|(k, _)| matches!(k, CV::Str(_)));
        let mut keys = Vec::with_capacity(kv.len());
        for (k, v) in kv {
            keys.push((encode(k, self.op)?, *v));
        }
        keys.sort_by(|a, b| a.0.cmp(&b.0));
        if record {
            self.head(MAP, keys.len() as u64);
        } else {
            self.head(TAG, TAG_FUNCTION);
            self.head(ARRAY, keys.len() as u64);
        }
        for (k, v) in keys {
            if !record {
                self.head(ARRAY, 2);
            }
            self.out.extend_from_slice(&k);
            self.value(v)?;
        }
        Ok(())
    }

    fn array<'v>(
        &mut self,
        xs: impl ExactSizeIterator<Item = &'v CV>,
    ) -> Result<(), crate::cv::Fault> {
        self.head(ARRAY, xs.len() as u64);
        for x in xs {
            self.value(x)?;
        }
        Ok(())
    }

    /// Equal elements have equal encodings, so dropping equal neighbours after sorting
    /// drops exactly the duplicates TLC would
    fn set(&mut self, xs: &[CV]) -> Result<(), crate::cv::Fault> {
        let mut items = Vec::with_capacity(xs.len());
        for x in xs {
            items.push(encode(x, self.op)?);
        }
        items.sort();
        items.dedup();
        self.head(TAG, TAG_SET);
        self.head(ARRAY, items.len() as u64);
        for item in items {
            self.out.extend_from_slice(&item);
        }
        Ok(())
    }

    fn text(&mut self, s: &str) {
        self.head(TEXT, s.len() as u64);
        self.out.extend_from_slice(s.as_bytes());
    }

    /// The initial byte and the shortest argument
    fn head(&mut self, major: u8, n: u64) {
        let ib = major << 5;
        if n < 24 {
            self.out.push(ib | n as u8);
        } else if n <= 0xff {
            self.out.extend_from_slice(&[ib | 24, n as u8]);
        } else if n <= 0xffff {
            self.out.push(ib | 25);
            self.out.extend_from_slice(&(n as u16).to_be_bytes());
        } else if n <= 0xffff_ffff {
            self.out.push(ib | 26);
            self.out.extend_from_slice(&(n as u32).to_be_bytes());
        } else {
            self.out.push(ib | 27);
            self.out.extend_from_slice(&n.to_be_bytes());
        }
    }
}

fn is_empty(s: &CV) -> bool {
    s.count() == Some(0)
}

/// When TLC interned each string a decoded value holds, which orders strings, record names
/// and model values in its comparisons
struct Ranks<'a> {
    /// The names TLC read before evaluating anything
    order: &'a TlcOrder,
    /// The strings decoding met that `order` lacks, by when it first met each
    made: HashMap<String, usize>,
    /// When TLC keeps the strings decoding makes, if it does, as it does evaluating a value
    /// once, so they join `order` for what is evaluated after
    keep: Option<crate::cv::MadeAt>,
}

impl Ranks<'_> {
    fn meet(&mut self, s: &str) -> Result<(), crate::cv::Fault> {
        if let Some(at) = self.keep {
            return self.order.intern(s, at);
        }
        if self.order.rank(s).is_none() && !self.made.contains_key(s) {
            let next = self.made.len();
            self.made.insert(s.to_string(), next);
        }
        Ok(())
    }

    /// `x` against `y` as TLC's `UniqueString.compareTo`, by when each was interned; a string
    /// neither names, such as one evaluation made before the decoding, comes after both and
    /// then by its text
    fn cmp(&self, x: &str, y: &str) -> Ordering {
        let rank = |s: &str| match self.order.rank(s) {
            Some(r) => (0, r),
            None => self.made.get(s).map_or((2, 0), |&m| (1, m)),
        };
        rank(x).cmp(&rank(y)).then_with(|| x.cmp(y))
    }
}

struct Decoder<'a> {
    input: &'a [u8],
    op: &'a str,
    model: &'a dyn Fn(&str) -> bool,
    ranks: Ranks<'a>,
    pos: usize,
    /// The bytes that the unread items of the enclosing arrays and maps need, at one byte
    /// an item, which a nested length may not claim
    owed: i64,
    /// How many items enclose the one being read
    depth: usize,
}

/// The deepest nesting the decoder reads. TLC's recursive Java decoder overflows its stack
/// somewhere past this (between 4500 and 5000 items on a default JVM stack), which depends
/// on the JVM, so a deeper input is refused rather than decoded where TLC may fail
pub const MAX_DEPTH: usize = 4096;

impl Decoder<'_> {
    fn item(&mut self) -> Result<CV, crate::cv::Fault> {
        if self.depth == MAX_DEPTH {
            return Err(format!(
                "{}: CBOR nested more than {MAX_DEPTH} items deep at byte {}, which the generator does not decode",
                self.op, self.pos
            ).into());
        }
        self.depth += 1;
        let v = self.item_at_depth();
        self.depth -= 1;
        v
    }

    fn item_at_depth(&mut self) -> Result<CV, crate::cv::Fault> {
        let start = self.pos;
        let ib = self.initial()?;
        let major = ib >> 5;
        if major == SIMPLE {
            return self.simple(start, ib & 0x1f);
        }
        let arg = self.argument(start, major, ib & 0x1f)?;
        match major {
            UNSIGNED | NEGATIVE => self.integer(start, arg, major == NEGATIVE),
            BYTES => Err(self.error(start, "a byte string has no TLA+ counterpart")),
            TEXT => Ok(self.ranks.order.string(self.text(start, arg)?)),
            ARRAY => {
                let n = self.count(start, arg, 1)?;
                Ok(CV::Tup(self.items(n)?))
            }
            MAP => {
                let n = self.count(start, arg, 2)?;
                let mut kv = Vec::with_capacity(n);
                self.owed += 2 * n as i64;
                for _ in 0..n {
                    let k = self.member()?;
                    let v = self.member()?;
                    kv.push((k, v));
                }
                self.function(start, kv)
            }
            _ => self.tagged(start, arg),
        }
    }

    fn simple(&self, start: usize, ai: u8) -> Result<CV, crate::cv::Fault> {
        match ai {
            20 => Ok(CV::Bool(false)),
            21 => Ok(CV::Bool(true)),
            22 => Err(self.error(start, "null has no TLA+ counterpart")),
            23 => Err(self.error(start, "undefined has no TLA+ counterpart")),
            25..=27 => Err(self.error(start, "TLC cannot represent a floating-point number")),
            28..=31 => Err(self.not_well_formed(start)),
            _ => Err(self.error(start, "a CBOR simple value has no TLA+ counterpart")),
        }
    }

    fn tagged(&mut self, start: usize, tag: u64) -> Result<CV, crate::cv::Fault> {
        match tag {
            TAG_MODEL_VALUE => {
                let at = self.pos;
                let ib = self.initial()?;
                if ib >> 5 != TEXT {
                    return Err(self.error(start, "tag 39 must enclose a text string"));
                }
                let len = self.argument(at, TEXT, ib & 0x1f)?;
                let name = self.text(at, len)?;
                if !(self.model)(&name) {
                    return Err(eval_error(format!(
                        "{}: the model value {name} is not defined in the model at byte \
                         {start}. Declare it in the .cfg or create it with \
                         TLCExt!TLCModelValue(\"{name}\").",
                        self.op
                    )));
                }
                Ok(CV::Model(self.ranks.order.name(name)))
            }
            TAG_SET => {
                let n = self.array_head(start, "tag 258 must enclose an array")?;
                let xs = self.items(n)?;
                self.distinct(start, &xs, "element")?;
                Ok(CV::set(&self.ranks.order.tracker, xs))
            }
            TAG_FUNCTION => {
                let complaint = "tag 33000 must enclose an array of [key, value] arrays";
                let n = self.array_head(start, complaint)?;
                let mut kv = Vec::with_capacity(n);
                self.owed += n as i64;
                for _ in 0..n {
                    self.owed -= 1;
                    if self.array_head(start, complaint)? != 2 {
                        return Err(self.error(start, complaint));
                    }
                    self.owed += 2;
                    let k = self.member()?;
                    let v = self.member()?;
                    kv.push((k, v));
                }
                self.function(start, kv)
            }
            _ => Err(self.error(start, &format!("tag {tag} has no TLA+ counterpart"))),
        }
    }

    /// The length of the array that must follow the tag at `start`
    fn array_head(&mut self, start: usize, complaint: &str) -> Result<usize, crate::cv::Fault> {
        let at = self.pos;
        let ib = self.initial()?;
        if ib >> 5 != ARRAY {
            return Err(self.error(start, complaint));
        }
        let n = self.argument(at, ARRAY, ib & 0x1f)?;
        self.count(at, n, 1)
    }

    /// The function of a map or tag 33000, as a sequence, record or function by its domain
    fn function(&self, start: usize, kv: Vec<(CV, CV)>) -> Result<CV, crate::cv::Fault> {
        let keys: Vec<CV> = kv.iter().map(|(k, _)| k.clone()).collect();
        self.distinct(start, &keys, "key")?;
        Ok(CV::fun(kv))
    }

    /// Rejects two items TLC deems equal, such as 01 and 18 01, and two it cannot compare,
    /// such as 1 and "a", by sorting them with TLC's comparison as the Java does: a pair TLC
    /// compares one way but not the other, such as a tuple and a longer record, fails only
    /// when the sort compares it that way, and the duplicate scan then compares neighbours
    /// in sorted order outside the Java's catch, so its failure is TLC's own message
    fn distinct(&self, start: usize, items: &[CV], what: &str) -> Result<(), crate::cv::Fault> {
        let mut order: Vec<usize> = (0..items.len()).collect();
        java_sort(&mut order, &mut |i, j| {
            tlc_cmp(&self.ranks, &items[i], &items[j]).map_err(|_| {
                let (lo, hi) = (i.min(j), i.max(j));
                self.error(
                    start,
                    &format!(
                        "TLC cannot compare the {what}s {} and {}",
                        items[lo], items[hi]
                    ),
                )
            })
        })?;
        for k in 1..order.len() {
            let (a, b) = (&items[order[k - 1]], &items[order[k]]);
            if tlc_cmp(&self.ranks, a, b)? == Ordering::Equal {
                return Err(self.error(start, &format!("the {what} {b} occurs twice")));
            }
        }
        Ok(())
    }

    fn integer(&self, start: usize, arg: u64, negative: bool) -> Result<CV, crate::cv::Fault> {
        if arg > i32::MAX as u64 {
            let n = if negative {
                -1 - i128::from(arg)
            } else {
                i128::from(arg)
            };
            return Err(self.error(
                start,
                &format!("the integer {n} is outside TLC's range -2147483648..2147483647"),
            ));
        }
        let n = arg as i64;
        Ok(CV::Int(if negative { -1 - n } else { n }))
    }

    /// A strict decoder: malformed UTF-8 is an error, never U+FFFD
    fn text(&mut self, start: usize, len: u64) -> Result<String, crate::cv::Fault> {
        let n = self.count(start, len, 1)?;
        let s = std::str::from_utf8(&self.input[self.pos..self.pos + n])
            .map_err(|_| self.error(start, "a text string is not valid UTF-8"))?
            .to_string();
        self.pos += n;
        self.ranks.meet(&s)?;
        Ok(s)
    }

    fn items(&mut self, n: usize) -> Result<Vec<CV>, crate::cv::Fault> {
        let mut xs = Vec::with_capacity(n);
        self.owed += n as i64;
        for _ in 0..n {
            xs.push(self.member()?);
        }
        Ok(xs)
    }

    /// The next of the items that an array or a map has added to `owed`
    fn member(&mut self) -> Result<CV, crate::cv::Fault> {
        self.owed -= 1;
        self.item()
    }

    fn initial(&mut self) -> Result<u8, crate::cv::Fault> {
        let Some(&b) = self.input.get(self.pos) else {
            return Err(self.error(self.pos, "the input ends inside a CBOR data item"));
        };
        self.pos += 1;
        Ok(b)
    }

    fn argument(&mut self, start: usize, major: u8, ai: u8) -> Result<u64, crate::cv::Fault> {
        if ai < 24 {
            return Ok(u64::from(ai));
        }
        if ai == 31 && (BYTES..=MAP).contains(&major) {
            return Err(self.error(start, "indefinite-length items are not supported"));
        }
        if ai > 27 {
            return Err(self.not_well_formed(start));
        }
        let size = 1 << (ai - 24);
        if self.input.len() - self.pos < size {
            return Err(self.error(start, "the input ends inside a CBOR data item"));
        }
        let arg = self.input[self.pos..self.pos + size]
            .iter()
            .fold(0u64, |acc, &b| acc << 8 | u64::from(b));
        self.pos += size;
        Ok(arg)
    }

    /// Checked before anything is allocated: the bytes owed to the enclosing arrays and maps
    /// are not available, or each nested array could claim the rest of the input and total
    /// allocation would grow with nesting depth rather than with the input
    fn count(
        &self,
        start: usize,
        n: u64,
        min_bytes_per_item: i64,
    ) -> Result<usize, crate::cv::Fault> {
        // truncating division, as Java's, when the owed bytes exceed what is left
        let avail = (self.input.len() as i64 - self.pos as i64 - self.owed) / min_bytes_per_item;
        if i128::from(n) > i128::from(avail) {
            return Err(self.error(start, "the input ends inside a CBOR data item"));
        }
        Ok(n as usize)
    }

    fn not_well_formed(&self, start: usize) -> crate::cv::Fault {
        self.error(
            start,
            &format!(
                "the initial byte 0x{:02x} is not well-formed",
                self.input[start]
            ),
        )
    }

    fn error(&self, offset: usize, problem: &str) -> crate::cv::Fault {
        eval_error(format!("{}: {problem} at byte {offset}.", self.op))
    }
}

/// Sorts `a` making the comparisons Java's `Arrays.sort` makes, in the same order and
/// direction, for fewer than `MIN_MERGE` items; a longer slice is merge sorted, whose
/// comparisons can differ from TimSort's only for pairs TLC compares one way but not the other
fn java_sort(
    a: &mut [usize],
    cmp: &mut impl FnMut(usize, usize) -> Result<Ordering, crate::cv::Fault>,
) -> Result<(), crate::cv::Fault> {
    let n = a.len();
    if n < 2 {
        return Ok(());
    }
    if n >= MIN_MERGE {
        return merge_sort(a, cmp);
    }
    // TimSort.countRunAndMakeAscending
    let mut run = 2;
    if cmp(a[1], a[0])?.is_lt() {
        while run < n && cmp(a[run], a[run - 1])?.is_lt() {
            run += 1;
        }
        a[..run].reverse();
    } else {
        while run < n && cmp(a[run], a[run - 1])?.is_ge() {
            run += 1;
        }
    }
    // TimSort.binarySort
    for start in run..n {
        let pivot = a[start];
        let (mut left, mut right) = (0, start);
        while left < right {
            let mid = (left + right) / 2;
            if cmp(pivot, a[mid])?.is_lt() {
                right = mid;
            } else {
                left = mid + 1;
            }
        }
        a.copy_within(left..start, left + 1);
        a[left] = pivot;
    }
    Ok(())
}

/// A stable merge sort with a comparison that can fail, which `slice::sort_by` cannot take
fn merge_sort(
    a: &mut [usize],
    cmp: &mut impl FnMut(usize, usize) -> Result<Ordering, crate::cv::Fault>,
) -> Result<(), crate::cv::Fault> {
    if a.len() < 2 {
        return Ok(());
    }
    let mid = a.len() / 2;
    merge_sort(&mut a[..mid], cmp)?;
    merge_sort(&mut a[mid..], cmp)?;
    let (left, right) = (a[..mid].to_vec(), a[mid..].to_vec());
    let (mut i, mut j) = (0, 0);
    for slot in a.iter_mut() {
        let take_right = i == left.len() || (j < right.len() && cmp(right[j], left[i])?.is_lt());
        if take_right {
            *slot = right[j];
            j += 1;
        } else {
            *slot = left[i];
            i += 1;
        }
    }
    Ok(())
}

/// A function as TLC's `toFcnRcd` gives it: its domain, none for a tuple's 1..n, and its
/// values in domain order
struct Fcn<'a> {
    dom: Option<Vec<CV>>,
    vals: Vec<&'a CV>,
}

fn to_fcn<'v>(r: &Ranks, v: &'v CV) -> Result<Option<Fcn<'v>>, crate::cv::Fault> {
    let graph: Vec<(CV, &CV)> = match v {
        CV::Tup(xs) => {
            return Ok(Some(Fcn {
                dom: None,
                vals: xs.iter().collect(),
            }));
        }
        CV::Rec(fs) => fs.iter().map(|(k, v)| (CV::Str(k.clone()), v)).collect(),
        CV::Fun(kv) => kv.iter().map(|(k, v)| (k.clone(), v)).collect(),
        _ => return Ok(None),
    };
    // TLC normalizes the domain by its own comparison, which differs from value order on
    // strings and model values, also inside a key such as a tuple of strings
    let mut ix: Vec<usize> = (0..graph.len()).collect();
    merge_sort(&mut ix, &mut |i, j| tlc_cmp(r, &graph[i].0, &graph[j].0))?;
    let (dom, vals) = ix.into_iter().map(|i| graph[i].clone()).unzip();
    Ok(Some(Fcn {
        dom: Some(dom),
        vals,
    }))
}

/// `a.compareTo(b)` as TLC's value classes run it, failing where TLC fails, which is not
/// always symmetric: a record compares only with records (and `<<>>`), while a tuple or
/// function compares with any function. Strings, record names and model values compare by
/// when TLC interned each (`r`), which decides which of two incomparable positions is
/// reached first
fn tlc_cmp(r: &Ranks, a: &CV, b: &CV) -> Result<Ordering, crate::cv::Fault> {
    match (a, b) {
        (CV::Model(x), _) => model_cmp(r, x, b),
        (CV::Int(x), CV::Int(y)) => Ok(x.cmp(y)),
        (CV::Str(x), CV::Str(y)) => Ok(r.cmp(x, y)),
        (CV::Bool(x), CV::Bool(y)) => Ok(x.cmp(y)),
        (CV::Int(_) | CV::Str(_) | CV::Bool(_), CV::Model(m)) => model_vs_other(m, a),
        (CV::Int(_), _) => Err(eval_error(format!(
            "Attempted to compare integer {a} with non-integer:\n{b}"
        ))),
        (CV::Str(_), _) => Err(eval_error(format!(
            "Attempted to compare string {a} with non-string:\n{b}"
        ))),
        (CV::Bool(_), _) => Err(eval_error(format!(
            "Attempted to compare boolean {a} with non-boolean:\n{b}"
        ))),
        (CV::Tup(xs), CV::Tup(ys)) => xs.len().cmp(&ys.len()).then_try(|| lex(r, xs, ys)),
        // TLC compares a tuple with a value that is no tuple as the function it is
        (CV::Tup(_), _) => fcn_cmp(r, a, b),
        (CV::Rec(fs), _) => {
            let gs: &[(crate::cv::Name, CV)] = match b {
                CV::Rec(gs) => gs,
                CV::Tup(ys) if ys.is_empty() => &[],
                CV::Model(m) => return model_vs_other(m, a),
                _ => {
                    return Err(eval_error(format!(
                        "Attempted to compare record:\n{a}\nwith non-record\n{b}"
                    )));
                }
            };
            // the names, then the values, each record's fields in TLC's order of their names
            fn sorted<'f>(
                r: &Ranks,
                fs: &'f [(crate::cv::Name, CV)],
            ) -> Vec<&'f (crate::cv::Name, CV)> {
                let mut fs: Vec<&(crate::cv::Name, CV)> = fs.iter().collect();
                fs.sort_by(|a, b| r.cmp(&a.0, &b.0));
                fs
            }
            let (fs, gs) = (sorted(r, fs), sorted(r, gs));
            let names = fs.len().cmp(&gs.len()).then_with(|| {
                fs.iter()
                    .zip(&gs)
                    .map(|(x, y)| r.cmp(&x.0, &y.0))
                    .find(|o| o.is_ne())
                    .unwrap_or(Ordering::Equal)
            });
            names.then_try(|| lex(r, fs.iter().map(|f| &f.1), gs.iter().map(|g| &g.1)))
        }
        (CV::Fun(_), _) => fcn_cmp(r, a, b),
        (CV::Set(_) | CV::Sym(_), _) => {
            let other = match b {
                CV::Set(_) | CV::Sym(_) => b.elems()?,
                CV::Model(m) => return model_vs_other(m, a),
                _ => {
                    return Err(eval_error(format!(
                        "Attempted to compare the set {a} with the value:\n{b}"
                    )));
                }
            };
            let this = a.elems()?;
            this.len()
                .cmp(&other.len())
                .then_try(|| lex(r, &this, &other))
        }
    }
}

/// TLC's `FcnRcdValue.compareTo`, for a tuple or function `a`: by size, then the domains,
/// where a tuple's 1..n compares only with integers, then the values
fn fcn_cmp(r: &Ranks, a: &CV, b: &CV) -> Result<Ordering, crate::cv::Fault> {
    let this = to_fcn(r, a)?.expect("a tuple or function");
    let Some(that) = to_fcn(r, b)? else {
        if let CV::Model(m) = b {
            return model_vs_other(m, a);
        }
        return Err(eval_error(format!(
            "Attempted to compare the function {a} with the value:\n{b}"
        )));
    };
    let size = this.vals.len().cmp(&that.vals.len());
    if size.is_ne() || this.vals.is_empty() {
        return Ok(size);
    }
    // an interval's ith element is i + 1
    let interval = |d: &[CV], flip: bool| -> Result<Ordering, crate::cv::Fault> {
        for (i, k) in d.iter().enumerate() {
            let CV::Int(k) = k else {
                return Err(eval_error(format!(
                    "Attempted to compare integer with non-integer:\n{k}."
                )));
            };
            let o = (i as i64 + 1).cmp(k);
            let o = if flip { o.reverse() } else { o };
            if o.is_ne() {
                return Ok(o);
            }
        }
        Ok(Ordering::Equal)
    };
    let dom = match (&this.dom, &that.dom) {
        (None, None) => Ordering::Equal,
        (None, Some(d)) => interval(d, false)?,
        (Some(d), None) => interval(d, true)?,
        (Some(x), Some(y)) => lex(r, x, y)?,
    };
    dom.then_try(|| lex(r, this.vals, that.vals))
}

/// TLC's `ModelValue.compareTo`: an untyped model value comes before any other value, and
/// a typed one compares only with model values of its type or untyped ones
fn model_cmp(r: &Ranks, x: &str, b: &CV) -> Result<Ordering, crate::cv::Fault> {
    let Some(t) = model_type(x) else {
        return Ok(match b {
            CV::Model(y) => r.cmp(x, y),
            _ => Ordering::Less,
        });
    };
    match b {
        CV::Model(y) if model_type(y).is_none_or(|u| u == t) => Ok(r.cmp(x, y)),
        CV::Model(y) => Err(eval_error(format!(
            "Attempted to compare the differently-typed model values {x} and {y}"
        ))),
        _ => Err(eval_error(format!(
            "Attempted to compare the typed model value {x} and non-model value\n{b}"
        ))),
    }
}

/// TLC's `ModelValue.modelValueCompareTo`, by which a value other than a model value
/// compares itself with model value `m`
fn model_vs_other(m: &str, other: &CV) -> Result<Ordering, crate::cv::Fault> {
    match model_type(m) {
        Some(_) => Err(eval_error(format!(
            "Attempted to compare the typed model value {m} and the non-model value\n{other}"
        ))),
        None => Ok(Ordering::Greater),
    }
}

/// Two sequences of one length compared element by element, stopping at the first that
/// differs, as TLC stops before reaching a later pair it cannot compare
fn lex<'a, 'b>(
    r: &Ranks,
    xs: impl IntoIterator<Item = &'a CV>,
    ys: impl IntoIterator<Item = &'b CV>,
) -> Result<Ordering, crate::cv::Fault> {
    for (x, y) in xs.into_iter().zip(ys) {
        let o = tlc_cmp(r, x, y)?;
        if o.is_ne() {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

trait ThenTry {
    /// `then_with` for a tie-breaker that can fail
    fn then_try(
        self,
        f: impl FnOnce() -> Result<Ordering, crate::cv::Fault>,
    ) -> Result<Ordering, crate::cv::Fault>;
}

impl ThenTry for Ordering {
    fn then_try(
        self,
        f: impl FnOnce() -> Result<Ordering, crate::cv::Fault>,
    ) -> Result<Ordering, crate::cv::Fault> {
        match self {
            Ordering::Equal => f(),
            o => Ok(o),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cv::module_error;

    fn i(n: i64) -> CV {
        CV::Int(n)
    }

    fn s(x: &str) -> CV {
        TlcOrder::default().string(x.to_string())
    }

    fn m(x: &str) -> CV {
        CV::Model(TlcOrder::default().name(x.to_string()))
    }

    fn rec(fs: &[(&str, CV)]) -> CV {
        TlcOrder::default().record(fs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect())
    }

    fn fun(kv: &[(CV, CV)]) -> CV {
        CV::fun(kv.to_vec())
    }

    fn set(xs: &[CV]) -> CV {
        CV::set(&Default::default(), xs.to_vec())
    }

    fn sym(s: Sym) -> CV {
        crate::cv::OrderTracker::default().describe(s)
    }

    /// The model values of the cfg the TLC runs declared
    fn known(name: &str) -> bool {
        ["m", "n", "A_x", "A_y", "B_x"].contains(&name)
    }

    fn dec(b: &[u8]) -> Result<CV, crate::cv::Fault> {
        decode(b, "FromCBOR", &known, &TlcOrder::default(), None)
    }

    // each pair is a value and the bytes TLC's ToCBOR gave for it
    #[test]
    fn encodes_as_tlc() {
        let long = "héllo wörld, this string is long enough";
        let mut long_bytes = vec![120, 41];
        long_bytes.extend_from_slice(long.as_bytes());
        let cases: Vec<(CV, Vec<u8>)> = vec![
            (i(0), vec![0]),
            (i(23), vec![23]),
            (i(24), vec![24, 24]),
            (i(255), vec![24, 255]),
            (i(256), vec![25, 1, 0]),
            (i(65535), vec![25, 255, 255]),
            (i(65536), vec![26, 0, 1, 0, 0]),
            (i(-1), vec![32]),
            (i(-24), vec![55]),
            (i(-25), vec![56, 24]),
            (i(-256), vec![56, 255]),
            (i(-257), vec![57, 1, 0]),
            (i(-2147483648), vec![58, 127, 255, 255, 255]),
            (i(2147483647), vec![26, 127, 255, 255, 255]),
            (CV::Bool(true), vec![245]),
            (CV::Bool(false), vec![244]),
            (s(""), vec![96]),
            (s("a"), vec![97, 97]),
            (s("é"), vec![98, 195, 169]),
            (s(long), long_bytes),
            (CV::Tup(vec![]), vec![128]),
            (CV::Tup(vec![i(1), s("a")]), vec![130, 1, 97, 97]),
            (
                rec(&[("a", i(1)), ("bb", i(2))]),
                vec![162, 97, 97, 1, 98, 98, 98, 2],
            ),
            (
                rec(&[("bb", i(1)), ("a", i(2)), ("c", CV::Tup(vec![]))]),
                vec![163, 97, 97, 2, 97, 99, 128, 98, 98, 98, 1],
            ),
            (fun(&[(s("a"), i(1))]), vec![161, 97, 97, 1]),
            (
                fun(&[(i(2), i(3)), (i(5), i(7))]),
                vec![217, 128, 232, 130, 130, 2, 3, 130, 5, 7],
            ),
            (fun(&[(i(0), i(1))]), vec![217, 128, 232, 129, 130, 0, 1]),
            (
                fun(&[
                    (i(-1), s("x")),
                    (i(300), CV::Bool(true)),
                    (i(7), CV::Bool(false)),
                ]),
                vec![
                    217, 128, 232, 131, 130, 7, 244, 130, 25, 1, 44, 245, 130, 32, 97, 120,
                ],
            ),
            (
                fun(&[(m("m"), m("m")), (m("n"), m("n"))]),
                vec![
                    217, 128, 232, 130, 130, 216, 39, 97, 109, 216, 39, 97, 109, 130, 216, 39, 97,
                    110, 216, 39, 97, 110,
                ],
            ),
            (set(&[]), vec![217, 1, 2, 128]),
            (
                set(&[i(10), i(100), i(-1)]),
                vec![217, 1, 2, 131, 10, 24, 100, 32],
            ),
            (
                set(&[set(&[i(1)]), set(&[])]),
                vec![217, 1, 2, 130, 217, 1, 2, 128, 217, 1, 2, 129, 1],
            ),
            (
                set(&[s("b"), s("a"), s("aa")]),
                vec![217, 1, 2, 131, 97, 97, 97, 98, 98, 97, 97],
            ),
            (
                set(&[
                    CV::Tup(vec![i(1)]),
                    CV::Tup(vec![]),
                    CV::Tup(vec![i(1), i(2)]),
                ]),
                vec![217, 1, 2, 131, 128, 129, 1, 130, 1, 2],
            ),
            (
                CV::Tup(vec![
                    set(&[i(1), i(2)]),
                    rec(&[("a", set(&[m("m")]))]),
                    CV::Tup(vec![CV::Tup(vec![])]),
                ]),
                vec![
                    131, 217, 1, 2, 130, 1, 2, 161, 97, 97, 217, 1, 2, 129, 216, 39, 97, 109, 129,
                    128,
                ],
            ),
            (m("m"), vec![216, 39, 97, 109]),
            (m("A_x"), vec![216, 39, 99, 65, 95, 120]),
            (
                set(&[m("m"), m("n")]),
                vec![217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97, 110],
            ),
            (
                CV::Tup((1..=30).map(i).collect()),
                [152, 30]
                    .into_iter()
                    .chain(1..=23)
                    .chain((24..=30).flat_map(|n| [24, n]))
                    .collect(),
            ),
            (
                CV::Tup(vec![i(100), i(200), i(300)]),
                vec![131, 24, 100, 24, 200, 25, 1, 44],
            ),
            (
                CV::powerset(&Default::default(), set(&[i(1), i(2)])),
                vec![
                    217, 1, 2, 132, 217, 1, 2, 128, 217, 1, 2, 129, 1, 217, 1, 2, 129, 2, 217, 1,
                    2, 130, 1, 2,
                ],
            ),
            (
                sym(Sym::FuncSet(set(&[i(1), i(2)]), set(&[CV::Bool(true)]))),
                vec![217, 1, 2, 129, 130, 245, 245],
            ),
            (
                sym(Sym::RecSet(vec![
                    ("a".to_string(), set(&[i(1), i(2)])),
                    ("b".to_string(), set(&[s("x")])),
                ])),
                vec![
                    217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 97, 120, 162, 97, 97, 2, 97, 98, 97,
                    120,
                ],
            ),
            (
                sym(Sym::Product(vec![set(&[i(1), i(2)]), set(&[s("y")])])),
                vec![217, 1, 2, 130, 130, 1, 97, 121, 130, 2, 97, 121],
            ),
            (
                set(&(1..=5).map(i).collect::<Vec<_>>()),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                fun(&[(s("a"), i(1)), (m("m"), i(2))]),
                vec![217, 128, 232, 130, 130, 97, 97, 1, 130, 216, 39, 97, 109, 2],
            ),
            (
                fun(&[
                    (CV::Tup(vec![i(1)]), i(2)),
                    (CV::Tup(vec![i(2), i(3)]), i(4)),
                ]),
                vec![217, 128, 232, 130, 130, 129, 1, 2, 130, 130, 2, 3, 4],
            ),
            (
                fun(&[(set(&[i(1)]), s("s")), (set(&[]), s("e"))]),
                vec![
                    217, 128, 232, 130, 130, 217, 1, 2, 128, 97, 101, 130, 217, 1, 2, 129, 1, 97,
                    115,
                ],
            ),
            // TLC's [{} -> Nat] and [a : {}, b : Nat]
            (
                sym(Sym::FuncSet(set(&[]), sym(Sym::Nat))),
                vec![217, 1, 2, 129, 128],
            ),
            (
                sym(Sym::RecSet(vec![
                    ("a".to_string(), set(&[])),
                    ("b".to_string(), sym(Sym::Nat)),
                ])),
                vec![217, 1, 2, 128],
            ),
        ];
        for (v, bytes) in cases {
            assert_eq!(encode(&v, "ToCBOR").as_ref(), Ok(&bytes), "{v}");
            // TLC's FromCBOR(ToCBOR(v)) = v holds for every value here, a described set
            // coming back listed, and an empty one that cannot list itself as {}
            let listed = match &v {
                CV::Sym(_) => CV::set(&Default::default(), v.elems().unwrap_or_default()),
                _ => v.clone(),
            };
            assert_eq!(dec(&bytes), Ok(listed), "{v}");
        }
    }

    #[test]
    fn empty_record_and_function_encode_as_empty_tuple() {
        assert_eq!(encode(&CV::Rec(vec![]), "ToCBOR"), Ok(vec![128]));
        assert_eq!(encode(&CV::Fun(vec![]), "ToCBOR"), Ok(vec![128]));
    }

    #[test]
    fn refuses_what_tlc_cannot_encode() {
        let cases = [
            (
                sym(Sym::Nat),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Sym::Int),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Sym::Str),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Sym::Seq(set(&[]))),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Sym::Seq(set(&[i(1)]))),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Sym::Subset(sym(Sym::Nat))),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Sym::RecSet(vec![("a".to_string(), sym(Sym::Nat))])),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Sym::Product(vec![sym(Sym::Nat), set(&[i(1)])])),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Sym::Diff(sym(Sym::Nat), set(&[i(0)]))),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                CV::cup(&Default::default(), set(&[i(1)]), sym(Sym::Nat)).unwrap(),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Sym::FuncSet(sym(Sym::Nat), set(&[i(1)]))),
                "Attempted to enumerate a set of the form [D -> R]",
            ),
            (i(1 << 31), "ToCBOR cannot encode the integer 2147483648"),
            (
                CV::Tup(vec![i(-(1 << 31) - 1)]),
                "ToCBOR cannot encode the integer -2147483649",
            ),
        ];
        for (v, msg) in cases {
            let e = encode(&v, "ToCBOR").unwrap_err();
            assert!(
                matches!(&e, crate::cv::Fault::Module(m) if m.starts_with(msg)),
                "{v}: {e}"
            );
        }
    }

    // arrays nested past the limit fail without recursing further, where the limit itself
    // decodes
    #[test]
    fn bounds_the_nesting_it_decodes() {
        // on a stack like the generator thread's, which this depth needs in a debug build
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(|| {
                let nested = |depth: usize| {
                    let mut b = vec![0x81; depth - 1];
                    b.push(0);
                    b
                };
                let order = TlcOrder::default();
                let mut v = i(0);
                for _ in 1..MAX_DEPTH {
                    v = CV::Tup(vec![v]);
                }
                assert_eq!(
                    decode(&nested(MAX_DEPTH), "FromCBOR", &|_| false, &order, None),
                    Ok(v)
                );
                let e = decode(&nested(MAX_DEPTH + 1), "FromCBOR", &|_| false, &order, None)
                    .unwrap_err();
                assert_eq!(
                    e,
                    format!(
                        "FromCBOR: CBOR nested more than {MAX_DEPTH} items deep at byte {MAX_DEPTH}, which the generator does not decode"
                    ).into()
                );
                // a million levels, which would overflow the stack without the bound
                assert!(decode(&vec![0x81; 1_000_000], "FromCBOR", &|_| false, &order, None).is_err());
            })
            .expect("spawn the decoding thread")
            .join()
            .expect("decode without overflowing");
    }

    // each pair is the bytes and the value TLC's FromCBOR gave for them
    #[test]
    fn decodes_as_tlc() {
        let ab = rec(&[("a", i(1)), ("b", i(2))]);
        let cases: Vec<(&[u8], CV)> = vec![
            (&[0], i(0)),
            (&[24, 5], i(5)),
            (&[25, 0, 5], i(5)),
            (&[26, 0, 0, 0, 5], i(5)),
            (&[27, 0, 0, 0, 0, 0, 0, 0, 5], i(5)),
            (&[58, 127, 255, 255, 255], i(-2147483648)),
            (&[26, 127, 255, 255, 255], i(2147483647)),
            (&[59, 0, 0, 0, 0, 127, 255, 255, 255], i(-2147483648)),
            (&[245], CV::Bool(true)),
            (&[244], CV::Bool(false)),
            (&[96], s("")),
            (&[98, 195, 169], s("é")),
            (&[120, 1, 97], s("a")),
            (&[128], CV::Tup(vec![])),
            (&[152, 2, 1, 2], CV::Tup(vec![i(1), i(2)])),
            (&[160], CV::Tup(vec![])),
            (&[162, 1, 10, 2, 20], CV::Tup(vec![i(10), i(20)])),
            (&[162, 2, 20, 1, 10], CV::Tup(vec![i(10), i(20)])),
            (
                &[162, 97, 98, 1, 97, 97, 2],
                rec(&[("a", i(2)), ("b", i(1))]),
            ),
            (&[162, 2, 3, 5, 7], fun(&[(i(2), i(3)), (i(5), i(7))])),
            (&[217, 1, 2, 131, 3, 1, 2], set(&[i(1), i(2), i(3)])),
            (&[217, 1, 2, 128], set(&[])),
            (&[218, 0, 0, 1, 2, 128], set(&[])),
            (
                &[217, 128, 232, 130, 130, 5, 7, 130, 2, 3],
                fun(&[(i(2), i(3)), (i(5), i(7))]),
            ),
            (&[217, 128, 232, 128], CV::Tup(vec![])),
            (&[217, 128, 232, 129, 130, 1, 9], CV::Tup(vec![i(9)])),
            (&[217, 128, 232, 129, 130, 97, 97, 9], rec(&[("a", i(9))])),
            (&[216, 39, 97, 109], m("m")),
            (&[216, 39, 99, 65, 95, 120], m("A_x")),
            (&[217, 1, 2, 130, 216, 39, 97, 109, 1], set(&[m("m"), i(1)])),
            (&[161, 129, 1, 2], fun(&[(CV::Tup(vec![i(1)]), i(2))])),
            (&[161, 216, 39, 97, 109, 1], fun(&[(m("m"), i(1))])),
            (
                &[217, 1, 2, 130, 130, 1, 1, 130, 2, 97, 97],
                set(&[CV::Tup(vec![i(1), i(1)]), CV::Tup(vec![i(2), s("a")])]),
            ),
            (
                &[162, 97, 97, 1, 216, 39, 97, 109, 2],
                fun(&[(s("a"), i(1)), (m("m"), i(2))]),
            ),
            // a longer record listed before a tuple or function: the sort compares the
            // tuple or function with the record, which TLC can do
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 129, 1],
                set(&[CV::Tup(vec![i(1)]), ab.clone()]),
            ),
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 161, 5, 7],
                set(&[fun(&[(i(5), i(7))]), ab.clone()]),
            ),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 97, 109],
                set(&[m("m"), m("A_x")]),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 121, 216, 39, 99, 65, 95, 120,
                ],
                set(&[m("A_x"), m("A_y")]),
            ),
            (
                &[
                    217, 1, 2, 131, 217, 1, 2, 129, 1, 217, 1, 2, 128, 217, 1, 2, 130, 1, 2,
                ],
                set(&[set(&[]), set(&[i(1)]), set(&[i(1), i(2)])]),
            ),
        ];
        for (bytes, v) in cases {
            assert_eq!(dec(bytes), Ok(v), "{bytes:?}");
        }
    }

    // each pair is the bytes and the message TLC's FromCBOR stopped with
    #[test]
    fn rejects_as_tlc() {
        let ends = "the input ends inside a CBOR data item";
        let float = "TLC cannot represent a floating-point number";
        let indefinite = "indefinite-length items are not supported";
        let pairs = "tag 33000 must enclose an array of [key, value] arrays";
        let utf8 = "a text string is not valid UTF-8";
        let cases: Vec<(&[u8], String)> = vec![
            (&[], format!("{ends} at byte 0.")),
            (&[24], format!("{ends} at byte 0.")),
            (
                &[0, 0],
                "there are bytes after the first CBOR data item at byte 1.".into(),
            ),
            (&[97], format!("{ends} at byte 0.")),
            (&[130, 1], format!("{ends} at byte 0.")),
            (
                &[26, 128, 0, 0, 0],
                "the integer 2147483648 is outside TLC's range -2147483648..2147483647 at \
                 byte 0."
                    .into(),
            ),
            (
                &[58, 128, 0, 0, 0],
                "the integer -2147483649 is outside TLC's range -2147483648..2147483647 at \
                 byte 0."
                    .into(),
            ),
            (
                &[59, 255, 255, 255, 255, 255, 255, 255, 255],
                "the integer -18446744073709551616 is outside TLC's range \
                 -2147483648..2147483647 at byte 0."
                    .into(),
            ),
            (
                &[27, 255, 255, 255, 255, 255, 255, 255, 255],
                "the integer 18446744073709551615 is outside TLC's range \
                 -2147483648..2147483647 at byte 0."
                    .into(),
            ),
            (&[249, 0, 0], format!("{float} at byte 0.")),
            (&[250, 0, 0, 0, 0], format!("{float} at byte 0.")),
            (&[251], format!("{float} at byte 0.")),
            (
                &[64],
                "a byte string has no TLA+ counterpart at byte 0.".into(),
            ),
            (&[246], "null has no TLA+ counterpart at byte 0.".into()),
            (
                &[247],
                "undefined has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[224],
                "a CBOR simple value has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[248, 32],
                "a CBOR simple value has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[252],
                "the initial byte 0xfc is not well-formed at byte 0.".into(),
            ),
            (
                &[255],
                "the initial byte 0xff is not well-formed at byte 0.".into(),
            ),
            (&[95], format!("{indefinite} at byte 0.")),
            (&[127], format!("{indefinite} at byte 0.")),
            (&[159], format!("{indefinite} at byte 0.")),
            (&[191], format!("{indefinite} at byte 0.")),
            (
                &[28],
                "the initial byte 0x1c is not well-formed at byte 0.".into(),
            ),
            (
                &[31],
                "the initial byte 0x1f is not well-formed at byte 0.".into(),
            ),
            (
                &[223],
                "the initial byte 0xdf is not well-formed at byte 0.".into(),
            ),
            (&[192, 0], "tag 0 has no TLA+ counterpart at byte 0.".into()),
            (
                &[217, 1, 3, 128],
                "tag 259 has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[216, 39, 1],
                "tag 39 must enclose a text string at byte 0.".into(),
            ),
            (
                &[216, 39, 97, 122],
                "the model value z is not defined in the model at byte 0. Declare it in the \
                 .cfg or create it with TLCExt!TLCModelValue(\"z\")."
                    .into(),
            ),
            (
                &[217, 1, 2, 1],
                "tag 258 must enclose an array at byte 0.".into(),
            ),
            (&[217, 128, 232, 1], format!("{pairs} at byte 0.")),
            (&[217, 128, 232, 129, 1], format!("{pairs} at byte 0.")),
            (&[217, 128, 232, 129, 129, 1], format!("{pairs} at byte 0.")),
            (&[98, 255, 254], format!("{utf8} at byte 0.")),
            (&[98, 192, 128], format!("{utf8} at byte 0.")),
            (&[99, 237, 160, 128], format!("{utf8} at byte 0.")),
            (
                &[217, 1, 2, 130, 1, 24, 1],
                "the element 1 occurs twice at byte 0.".into(),
            ),
            (
                &[162, 1, 2, 1, 3],
                "the key 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 1, 97, 97],
                "TLC cannot compare the elements 1 and \"a\" at byte 0.".into(),
            ),
            (
                &[162, 1, 2, 97, 97, 3],
                "TLC cannot compare the keys 1 and \"a\" at byte 0.".into(),
            ),
            (
                &[217, 128, 232, 130, 130, 1, 2, 130, 1, 3],
                "the key 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 1],
                "TLC cannot compare the elements A_x and 1 at byte 0.".into(),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 99, 66, 95, 120,
                ],
                "TLC cannot compare the elements A_x and B_x at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 217, 1, 2, 129, 1, 217, 1, 2, 129, 97, 97],
                "TLC cannot compare the elements {1} and {\"a\"} at byte 0.".into(),
            ),
            (
                &[187, 64, 0, 0, 0, 0, 0, 0, 0],
                format!("{ends} at byte 0."),
            ),
            (
                &[155, 255, 255, 255, 255, 255, 255, 255, 255],
                format!("{ends} at byte 0."),
            ),
            // the outer array's second item is owed a byte, which the inner array may not claim
            (&[130, 131, 0, 0, 0], format!("{ends} at byte 1.")),
            (&[130, 98, 97, 97], format!("{ends} at byte 1.")),
            (
                &[217, 1, 2, 130, 129, 1, 162, 97, 97, 1, 97, 98, 2],
                "TLC cannot compare the elements <<1>> and [a |-> 1, b |-> 2] at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 162, 5, 7, 6, 8, 161, 97, 97, 1],
                "TLC cannot compare the elements (5 :> 7 @@ 6 :> 8) and [a |-> 1] at byte 0."
                    .into(),
            ),
            (
                &[217, 1, 2, 130, 161, 5, 7, 162, 97, 97, 1, 97, 98, 2],
                "TLC cannot compare the elements (5 :> 7) and [a |-> 1, b |-> 2] at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 129, 1, 161, 216, 39, 97, 109, 1],
                "TLC cannot compare the elements <<1>> and (m :> 1) at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 1, 1],
                "the element 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 131, 2, 97, 97, 1],
                "TLC cannot compare the elements 2 and \"a\" at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 245, 0],
                "TLC cannot compare the elements TRUE and 0 at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 217, 1, 2, 128, 128],
                "TLC cannot compare the elements {} and <<>> at byte 0.".into(),
            ),
            (
                &[216, 39, 0],
                "tag 39 must enclose a text string at byte 0.".into(),
            ),
            (&[216, 39], format!("{ends} at byte 2.")),
            (&[217, 1, 2], format!("{ends} at byte 3.")),
            (
                &[217, 128, 232, 129, 131, 1, 2, 3],
                format!("{pairs} at byte 0."),
            ),
            (&[217, 128, 232, 129, 130, 1], format!("{ends} at byte 4.")),
            (
                &[217, 1, 2, 132, 1, 2, 3, 2],
                "the element 2 occurs twice at byte 0.".into(),
            ),
        ];
        for (bytes, msg) in cases {
            assert_eq!(
                dec(bytes),
                Err(module_error(format!("FromCBOR: {msg}"))),
                "{bytes:?}"
            );
        }
    }

    // a shorter record sorts before a tuple, and the Java's duplicate scan then compares the
    // record with the tuple outside its catch, so TLC reports its own comparison failure
    #[test]
    fn reports_tlc_failure_from_duplicate_scan() {
        assert_eq!(
            dec(&[217, 1, 2, 130, 161, 97, 97, 1, 130, 1, 2]),
            Err(module_error(
                "Attempted to compare record:\n[a |-> 1]\nwith non-record\n<<1, 2>>".into()
            ))
        );
    }

    #[test]
    fn names_the_operator_in_errors() {
        let e = decode(
            &[246],
            "CBORDeserialize could not read /tmp/x.cbor",
            &known,
            &TlcOrder::default(),
            None,
        );
        assert_eq!(
            e,
            Err(module_error(
                "CBORDeserialize could not read /tmp/x.cbor: null has no TLA+ counterpart at \
                 byte 0."
                    .into()
            ))
        );
    }

    // sets of 32 or more elements take the merge sort rather than the binary insertion sort
    #[test]
    fn long_sets_sort_and_reject() {
        let mut bytes = vec![217, 1, 2, 152, 40];
        bytes.extend(
            (0..40u8)
                .rev()
                .flat_map(|n| if n < 24 { vec![n] } else { vec![24, n] }),
        );
        assert_eq!(dec(&bytes), Ok(set(&(0..40).map(i).collect::<Vec<_>>())));
        let mut dup = vec![217, 1, 2, 152, 33];
        dup.extend(0..23u8);
        dup.extend([
            24, 30, 24, 31, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 24, 0,
        ]);
        assert!(
            dec(&dup)
                .unwrap_err()
                .message()
                .ends_with("occurs twice at byte 0.")
        );
        let mut mixed = vec![217, 1, 2, 152, 33];
        mixed.extend(0..23u8);
        mixed.extend([
            24, 23, 24, 24, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 31, 97, 97,
        ]);
        let e = dec(&mixed).unwrap_err();
        assert!(
            matches!(&e, crate::cv::Fault::Module(m) if m.starts_with("FromCBOR: TLC cannot compare the elements")),
            "{e}"
        );
    }
}
