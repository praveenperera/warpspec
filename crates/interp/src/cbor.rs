//! CBOR (RFC 8949) encoding and decoding of values, as the CommunityModules CBOR override for
//! TLC (`tlc2/overrides/CBOR.java`) does it, byte for byte and error for error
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
//!
//! Values here are canonical: a function on 1..n is a [`Value::Seq`] and one on a nonempty
//! set of strings a [`Value::Rec`], whichever way it was built, so the decoder compares a
//! decoded function in the form its domain gives it, as the generator's decoder does. A
//! decoded set or function whose members TLC orders but the interpreter's canonical order
//! does not, such as a set holding both a tuple and a record, stops with
//! [`Fault::Unsupported`] when it is built

use std::cmp::Ordering;

use crate::error::{Fault, R};
use crate::value::{Atom, Budget, Dom, Interner, Lazy, Value, finite, lazy_len, model_type};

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

/// The deepest nesting the decoder reads. TLC's recursive Java decoder overflows its stack
/// somewhere past this (between 4500 and 5000 items on a default JVM stack), which depends
/// on the JVM, so a deeper input is refused rather than decoded where TLC may fail
pub(crate) const MAX_DEPTH: usize = 4096;

/// The CBOR encoding of `v`, as `ToCBOR` gives it; `op` names the operator in error
/// messages, such as `ToCBOR` or `CBORSerialize`
pub(crate) fn encode(v: &Value, op: &str, budget: Budget<'_>) -> R<Vec<u8>> {
    let mut out = Vec::new();
    Encoder {
        op,
        out: &mut out,
        budget,
    }
    .value(v)?;
    Ok(out)
}

/// The value of the one CBOR data item in `bytes`, as `FromCBOR` gives it; `op` starts every
/// error message, such as `FromCBOR` or `CBORDeserialize could not read FILE`, and
/// `model(name)` says whether the model defines a model value of that name, as the Java
/// reuses model values but never creates them. Each string is interned through `interner`
/// as the decoder reads it, as the Java interns each as it decodes it, so a new string ranks
/// after every string interned before
pub(crate) fn decode(
    bytes: &[u8],
    op: &str,
    interner: &Interner,
    model: &dyn Fn(&str) -> bool,
    budget: Budget<'_>,
) -> R<Value> {
    let mut d = Decoder {
        input: bytes,
        op,
        model,
        interner,
        budget,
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
    budget: Budget<'a>,
}

impl Encoder<'_> {
    fn value(&mut self, v: &Value) -> R<()> {
        match v {
            Value::Int(i) => {
                let n = i32::try_from(*i).map_err(|_| {
                    Fault::eval(format!(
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
            Value::Bool(b) => self.out.push(if *b { 0xf5 } else { 0xf4 }),
            Value::Str(s) => self.text(s.as_str()),
            Value::Model(name) => {
                self.head(TAG, TAG_MODEL_VALUE);
                self.text(name.as_str());
            }
            Value::Seq(xs, _) => self.array(xs.iter())?,
            Value::Rec(fs) => {
                let kv: Vec<(Value, &Value)> =
                    fs.iter().map(|(k, v)| (Value::Str(k.clone()), v)).collect();
                self.function(&kv)?;
            }
            Value::Fun(kv, _) => {
                let kv: Vec<(Value, &Value)> = kv.iter().map(|(k, v)| (k.clone(), v)).collect();
                self.function(&kv)?;
            }
            Value::LazyFun(id) => {
                let mat = self.budget.lazy_eval()?.fun_materialize(**id)?;
                self.value(&mat)?;
            }
            Value::Set(xs) => self.set(xs)?,
            Value::Lazy(l) => match &**l {
                // TLC holds these as special constants, which it never enumerates, even
                // Seq({}) whose one member is <<>>
                Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
                    return Err(Fault::eval(format!(
                        "{} cannot encode a special set constant:\n{v}",
                        self.op
                    )));
                }
                // TLC deems [D -> {x}] finite whatever D, then fails to enumerate D
                Lazy::FunSet(d, c) if !self.finite(d)? && count(c, self.budget)? == Some(1) => {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate a set of the form [D -> R],but the domain D:\n\
                         {d}\ncannot be enumerated."
                    )));
                }
                // the one function on an empty domain, whatever the codomain, which the
                // interpreter would otherwise fail to list when the codomain is infinite
                Lazy::FunSet(d, _) if count(d, self.budget)? == Some(0) => {
                    self.set(&[Value::empty_seq()])?
                }
                // a product with an empty factor is empty, whatever the other factors
                Lazy::RecSet(fs) if any_empty(fs.iter().map(|(_, x)| x), self.budget)? => {
                    self.set(&[])?
                }
                Lazy::Product(xs) if any_empty(xs.iter(), self.budget)? => self.set(&[])?,
                _ if !self.finite(v)? => {
                    return Err(Fault::eval(format!(
                        "{} cannot encode an infinite set:\n{v}",
                        self.op
                    )));
                }
                _ => self.set(&v.members(self.budget)?)?,
            },
        }
        Ok(())
    }

    /// Whether the set `s` is finite as the encoder asks it. TLC fails to tell whether some
    /// differences are finite, and which of that failure and ToCBOR's own refusal of an
    /// infinite set TLC reports is not known, so the interpreter gives neither
    fn finite(&self, s: &Value) -> R<bool> {
        match s {
            Value::Lazy(l) => finite(l, self.budget).map_err(|f| match f {
                Fault::Eval(why) => Fault::unsupported(format!(
                    "{} on the set {s}, which TLC may fail to tell finite ({why}) or refuse \
                     as infinite",
                    self.op
                )),
                f => f,
            }),
            _ => Ok(true),
        }
    }

    /// A function by its graph, in the form TLC's domain selects: an array for domain 1..n
    /// (including the empty domain), a map for strings, and tag 33000 otherwise
    fn function(&mut self, kv: &[(Value, &Value)]) -> R<()> {
        // a graph keeps its keys in value order, so 1..n comes in order
        let seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| matches!(k, Value::Int(n) if *n == i as i64 + 1));
        if seq {
            return self.array(kv.iter().map(|(_, v)| *v));
        }
        let record = kv.iter().all(|(k, _)| matches!(k, Value::Str(_)));
        let mut keys = Vec::with_capacity(kv.len());
        for (k, v) in kv {
            keys.push((encode(k, self.op, self.budget)?, *v));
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

    fn array<'v>(&mut self, xs: impl ExactSizeIterator<Item = &'v Value>) -> R<()> {
        self.head(ARRAY, xs.len() as u64);
        for x in xs {
            self.value(x)?;
        }
        Ok(())
    }

    /// Equal elements have equal encodings, so dropping equal neighbours after sorting
    /// drops exactly the duplicates TLC would
    fn set(&mut self, xs: &[Value]) -> R<()> {
        let mut items = Vec::with_capacity(xs.len());
        for x in xs {
            items.push(encode(x, self.op, self.budget)?);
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

/// How many members a set has, told without listing it; none when it is infinite or too
/// many to count
fn count(s: &Value, budget: Budget<'_>) -> R<Option<u64>> {
    match s {
        Value::Set(xs) => Ok(Some(xs.len() as u64)),
        Value::Lazy(l) => lazy_len(l, budget),
        _ => Ok(None),
    }
}

fn any_empty<'v>(mut xs: impl Iterator<Item = &'v Value>, budget: Budget<'_>) -> R<bool> {
    xs.try_fold(false, |any, x| Ok(any || count(x, budget)? == Some(0)))
}

struct Decoder<'a> {
    input: &'a [u8],
    op: &'a str,
    model: &'a dyn Fn(&str) -> bool,
    interner: &'a Interner,
    budget: Budget<'a>,
    pos: usize,
    /// The bytes that the unread items of the enclosing arrays and maps need, at one byte
    /// an item, which a nested length may not claim
    owed: i64,
    /// How many items enclose the one being read
    depth: usize,
}

impl Decoder<'_> {
    fn item(&mut self) -> R<Value> {
        if self.depth == MAX_DEPTH {
            return Err(Fault::unsupported(format!(
                "{}: CBOR nested more than {MAX_DEPTH} items deep at byte {}, which the \
                 interpreter does not decode",
                self.op, self.pos
            )));
        }
        self.depth += 1;
        let v = self.item_at_depth();
        self.depth -= 1;
        v
    }

    fn item_at_depth(&mut self) -> R<Value> {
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
            TEXT => Ok(Value::Str(self.text(start, arg)?)),
            ARRAY => {
                let n = self.count(start, arg, 1)?;
                Value::seq(self.items(n)?, self.budget)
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

    fn simple(&self, start: usize, ai: u8) -> R<Value> {
        match ai {
            20 => Ok(Value::FALSE),
            21 => Ok(Value::TRUE),
            22 => Err(self.error(start, "null has no TLA+ counterpart")),
            23 => Err(self.error(start, "undefined has no TLA+ counterpart")),
            25..=27 => Err(self.error(start, "TLC cannot represent a floating-point number")),
            28..=31 => Err(self.not_well_formed(start)),
            _ => Err(self.error(start, "a CBOR simple value has no TLA+ counterpart")),
        }
    }

    fn tagged(&mut self, start: usize, tag: u64) -> R<Value> {
        match tag {
            TAG_MODEL_VALUE => {
                let at = self.pos;
                let ib = self.initial()?;
                if ib >> 5 != TEXT {
                    return Err(self.error(start, "tag 39 must enclose a text string"));
                }
                let len = self.argument(at, TEXT, ib & 0x1f)?;
                let name = self.text(at, len)?;
                if !(self.model)(name.as_str()) {
                    return Err(Fault::eval(format!(
                        "{}: the model value {name} is not defined in the model at byte \
                         {start}. Declare it in the .cfg or create it with \
                         TLCExt!TLCModelValue(\"{name}\").",
                        self.op,
                        name = name.as_str()
                    )));
                }
                Ok(Value::Model(name))
            }
            TAG_SET => {
                let n = self.array_head(start, "tag 258 must enclose an array")?;
                let xs = self.items(n)?;
                self.distinct(start, &xs, "element")?;
                Value::set(xs, self.budget, true)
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
    fn array_head(&mut self, start: usize, complaint: &str) -> R<usize> {
        let at = self.pos;
        let ib = self.initial()?;
        if ib >> 5 != ARRAY {
            return Err(self.error(start, complaint));
        }
        let n = self.argument(at, ARRAY, ib & 0x1f)?;
        self.count(at, n, 1)
    }

    /// The function of a map or tag 33000, as a sequence, record or function by its domain
    fn function(&self, start: usize, kv: Vec<(Value, Value)>) -> R<Value> {
        let keys: Vec<Value> = kv.iter().map(|(k, _)| k.clone()).collect();
        self.distinct(start, &keys, "key")?;
        // the Java builds a function on the keys it read, which `DOMAIN` lists
        Value::fun(kv, Dom::Listed, self.budget)
    }

    /// Rejects two items TLC deems equal, such as 01 and 18 01, and two it cannot compare,
    /// such as 1 and "a", by sorting them with TLC's comparison as the Java does: a pair TLC
    /// compares one way but not the other, such as a tuple and a longer record, fails only
    /// when the sort compares it that way, and the duplicate scan then compares neighbours
    /// in sorted order outside the Java's catch, so its failure is TLC's own message
    fn distinct(&self, start: usize, items: &[Value], what: &str) -> R<()> {
        let mut order: Vec<usize> = (0..items.len()).collect();
        java_sort(&mut order, &mut |i, j| {
            tlc_cmp(&items[i], &items[j], self.budget).map_err(|f| match f {
                Fault::Eval(_) => {
                    let (lo, hi) = (i.min(j), i.max(j));
                    self.error(
                        start,
                        &format!(
                            "TLC cannot compare the {what}s {} and {}",
                            items[lo], items[hi]
                        ),
                    )
                }
                // a refusal is no comparison TLC failed, so it stays a refusal
                f => f,
            })
        })?;
        for k in 1..order.len() {
            let (a, b) = (&items[order[k - 1]], &items[order[k]]);
            if tlc_cmp(a, b, self.budget)? == Ordering::Equal {
                return Err(self.error(start, &format!("the {what} {b} occurs twice")));
            }
        }
        Ok(())
    }

    fn integer(&self, start: usize, arg: u64, negative: bool) -> R<Value> {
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
        Ok(Value::Int(if negative { -1 - n } else { n }))
    }

    /// A strict decoder: malformed UTF-8 is an error, never U+FFFD
    fn text(&mut self, start: usize, len: u64) -> R<Atom> {
        let n = self.count(start, len, 1)?;
        let s = std::str::from_utf8(&self.input[self.pos..self.pos + n])
            .map_err(|_| self.error(start, "a text string is not valid UTF-8"))?;
        let a = self.interner.atom(s);
        self.pos += n;
        Ok(a)
    }

    fn items(&mut self, n: usize) -> R<Vec<Value>> {
        let mut xs = Vec::with_capacity(n);
        self.owed += n as i64;
        for _ in 0..n {
            xs.push(self.member()?);
        }
        Ok(xs)
    }

    /// The next of the items that an array or a map has added to `owed`
    fn member(&mut self) -> R<Value> {
        self.owed -= 1;
        self.item()
    }

    fn initial(&mut self) -> R<u8> {
        let Some(&b) = self.input.get(self.pos) else {
            return Err(self.error(self.pos, "the input ends inside a CBOR data item"));
        };
        self.pos += 1;
        Ok(b)
    }

    fn argument(&mut self, start: usize, major: u8, ai: u8) -> R<u64> {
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
    fn count(&self, start: usize, n: u64, min_bytes_per_item: i64) -> R<usize> {
        // truncating division, as Java's, when the owed bytes exceed what is left
        let avail = (self.input.len() as i64 - self.pos as i64 - self.owed) / min_bytes_per_item;
        if i128::from(n) > i128::from(avail) {
            return Err(self.error(start, "the input ends inside a CBOR data item"));
        }
        Ok(n as usize)
    }

    fn not_well_formed(&self, start: usize) -> Fault {
        self.error(
            start,
            &format!(
                "the initial byte 0x{:02x} is not well-formed",
                self.input[start]
            ),
        )
    }

    fn error(&self, offset: usize, problem: &str) -> Fault {
        Fault::eval(format!("{}: {problem} at byte {offset}.", self.op))
    }
}

/// Sorts `a` making the comparisons Java's `Arrays.sort` makes, in the same order and
/// direction, for fewer than `MIN_MERGE` items; a longer slice is merge sorted, whose
/// comparisons can differ from TimSort's only for pairs TLC compares one way but not the other
fn java_sort(a: &mut [usize], cmp: &mut impl FnMut(usize, usize) -> R<Ordering>) -> R<()> {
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
fn merge_sort(a: &mut [usize], cmp: &mut impl FnMut(usize, usize) -> R<Ordering>) -> R<()> {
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
    dom: Option<Vec<Value>>,
    vals: Vec<&'a Value>,
}

fn to_fcn<'v>(v: &'v Value, budget: Budget<'_>) -> R<Option<Fcn<'v>>> {
    let graph: Vec<(Value, &Value)> = match v {
        Value::Seq(xs, _) => {
            return Ok(Some(Fcn {
                dom: None,
                vals: xs.iter().collect(),
            }));
        }
        Value::Rec(fs) => fs.iter().map(|(k, v)| (Value::Str(k.clone()), v)).collect(),
        Value::Fun(kv, _) => kv.iter().map(|(k, v)| (k.clone(), v)).collect(),
        _ => return Ok(None),
    };
    // TLC normalizes the domain by its own comparison, sorting it as the Java does, so a
    // pair it cannot compare fails as it does there
    let mut ix: Vec<usize> = (0..graph.len()).collect();
    merge_sort(&mut ix, &mut |i, j| {
        tlc_cmp(&graph[i].0, &graph[j].0, budget)
    })?;
    let (dom, vals) = ix.into_iter().map(|i| graph[i].clone()).unzip();
    Ok(Some(Fcn {
        dom: Some(dom),
        vals,
    }))
}

/// `a.compareTo(b)` as TLC's value classes run it, failing where TLC fails, which is not
/// always symmetric: a record compares only with records (and `<<>>`), while a tuple or
/// function compares with any function. Strings, record names and model values compare by
/// when TLC interned each, their atoms' order, which decides which of two incomparable
/// positions is reached first
fn tlc_cmp(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    match (a, b) {
        (Value::Model(x), _) => model_cmp(x, b),
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        (Value::Int(_) | Value::Str(_) | Value::Bool(_), Value::Model(m)) => model_vs_other(m, a),
        (Value::Int(_), _) => Err(Fault::eval(format!(
            "Attempted to compare integer {a} with non-integer:\n{b}"
        ))),
        (Value::Str(_), _) => Err(Fault::eval(format!(
            "Attempted to compare string {a} with non-string:\n{b}"
        ))),
        (Value::Bool(_), _) => Err(Fault::eval(format!(
            "Attempted to compare boolean {a} with non-boolean:\n{b}"
        ))),
        (Value::Seq(xs, _), Value::Seq(ys, _)) => xs
            .len()
            .cmp(&ys.len())
            .then_try(|| lex(xs.iter(), ys.iter(), budget)),
        // TLC compares a tuple with a value that is no tuple as the function it is
        (Value::Seq(..), _) => fcn_cmp(a, b, budget),
        (Value::Rec(fs), _) => {
            let gs: &[(Atom, Value)] = match b {
                Value::Rec(gs) => gs,
                Value::Seq(ys, _) if ys.is_empty() => &[],
                Value::Model(m) => return model_vs_other(m, a),
                _ => {
                    return Err(Fault::eval(format!(
                        "Attempted to compare record:\n{a}\nwith non-record\n{b}"
                    )));
                }
            };
            // the names, then the values, each record's fields already in TLC's order of
            // their names, which is their atoms' order
            let names = fs.len().cmp(&gs.len()).then_with(|| {
                fs.iter()
                    .zip(gs)
                    .map(|(x, y)| x.0.cmp(&y.0))
                    .find(|o| o.is_ne())
                    .unwrap_or(Ordering::Equal)
            });
            names.then_try(|| lex(fs.iter().map(|f| &f.1), gs.iter().map(|g| &g.1), budget))
        }
        (Value::LazyFun(id), _) => {
            let mat = budget.lazy_eval()?.fun_materialize(**id)?;
            tlc_cmp(&mat, b, budget)
        }
        (_, Value::LazyFun(id)) => {
            let mat = budget.lazy_eval()?.fun_materialize(**id)?;
            tlc_cmp(a, &mat, budget)
        }
        (Value::Fun(..), _) => fcn_cmp(a, b, budget),
        (Value::Set(_) | Value::Lazy(_), _) => {
            let other = match b {
                Value::Set(_) | Value::Lazy(_) => b.members(budget)?,
                Value::Model(m) => return model_vs_other(m, a),
                _ => {
                    return Err(Fault::eval(format!(
                        "Attempted to compare the set {a} with the value:\n{b}"
                    )));
                }
            };
            // members listed in TLC's order, as TLC normalizes a set before comparing it
            let this = a.members(budget)?;
            this.len()
                .cmp(&other.len())
                .then_try(|| lex(this.iter(), other.iter(), budget))
        }
    }
}

/// TLC's `FcnRcdValue.compareTo`, for a tuple or function `a`: by size, then the domains,
/// where a tuple's 1..n compares only with integers, then the values
fn fcn_cmp(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    let this = to_fcn(a, budget)?.expect("a tuple or function");
    let Some(that) = to_fcn(b, budget)? else {
        if let Value::Model(m) = b {
            return model_vs_other(m, a);
        }
        return Err(Fault::eval(format!(
            "Attempted to compare the function {a} with the value:\n{b}"
        )));
    };
    let size = this.vals.len().cmp(&that.vals.len());
    if size.is_ne() || this.vals.is_empty() {
        return Ok(size);
    }
    // an interval's ith element is i + 1
    let interval = |d: &[Value], flip: bool| -> R<Ordering> {
        for (i, k) in d.iter().enumerate() {
            let Value::Int(k) = k else {
                return Err(Fault::eval(format!(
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
        (Some(x), Some(y)) => lex(x, y, budget)?,
    };
    dom.then_try(|| lex(this.vals, that.vals, budget))
}

/// TLC's `ModelValue.compareTo`: an untyped model value comes before any other value, and
/// a typed one compares only with model values of its type or untyped ones
fn model_cmp(x: &Atom, b: &Value) -> R<Ordering> {
    let Some(t) = model_type(x) else {
        return Ok(match b {
            Value::Model(y) => x.cmp(y),
            _ => Ordering::Less,
        });
    };
    match b {
        Value::Model(y) if model_type(y).is_none_or(|u| u == t) => Ok(x.cmp(y)),
        Value::Model(y) => Err(Fault::eval(format!(
            "Attempted to compare the differently-typed model values {} and {}",
            x.as_str(),
            y.as_str()
        ))),
        _ => Err(Fault::eval(format!(
            "Attempted to compare the typed model value {} and non-model value\n{b}",
            x.as_str()
        ))),
    }
}

/// TLC's `ModelValue.modelValueCompareTo`, by which a value other than a model value
/// compares itself with model value `m`
fn model_vs_other(m: &Atom, other: &Value) -> R<Ordering> {
    match model_type(m) {
        Some(_) => Err(Fault::eval(format!(
            "Attempted to compare the typed model value {} and the non-model value\n{other}",
            m.as_str()
        ))),
        None => Ok(Ordering::Greater),
    }
}

/// Two sequences of one length compared element by element, stopping at the first that
/// differs, as TLC stops before reaching a later pair it cannot compare
fn lex<'a, 'b>(
    xs: impl IntoIterator<Item = &'a Value>,
    ys: impl IntoIterator<Item = &'b Value>,
    budget: Budget<'_>,
) -> R<Ordering> {
    for (x, y) in xs.into_iter().zip(ys) {
        let o = tlc_cmp(x, y, budget)?;
        if o.is_ne() {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

trait ThenTry {
    /// `then_with` for a tie-breaker that can fail
    fn then_try(self, f: impl FnOnce() -> R<Ordering>) -> R<Ordering>;
}

impl ThenTry for Ordering {
    fn then_try(self, f: impl FnOnce() -> R<Ordering>) -> R<Ordering> {
        match self {
            Ordering::Equal => f(),
            o => Ok(o),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::value::Items;

    fn lazy(l: Lazy) -> Value {
        Value::Lazy(Rc::new(l))
    }

    /// Builds values with one interner, as decoding them does
    struct T(Interner);

    impl T {
        fn new() -> Self {
            T(Interner::default())
        }

        fn s(&self, x: &str) -> Value {
            Value::Str(self.0.atom(x))
        }

        fn m(&self, x: &str) -> Value {
            Value::Model(self.0.atom(x))
        }

        fn a(&self, x: &str) -> Atom {
            self.0.atom(x)
        }

        fn rec(&self, fs: &[(&str, Value)]) -> Value {
            Value::rec(
                fs.iter().map(|(k, v)| (self.a(k), v.clone())).collect(),
                Budget::OUTSIDE_EVAL,
            )
            .unwrap()
        }

        fn dec(&self, b: &[u8]) -> R<Value> {
            decode(b, "FromCBOR", &self.0, &known, Budget::OUTSIDE_EVAL)
        }
    }

    fn i(n: i64) -> Value {
        Value::Int(n)
    }

    fn seq(xs: &[Value]) -> Value {
        Value::seq(xs.to_vec(), Budget::OUTSIDE_EVAL).unwrap()
    }

    fn fun(kv: &[(Value, Value)]) -> Value {
        Value::fun(kv.to_vec(), Dom::Listed, Budget::OUTSIDE_EVAL).unwrap()
    }

    fn set(xs: &[Value]) -> Value {
        Value::set(xs.to_vec(), Budget::OUTSIDE_EVAL, true).unwrap()
    }

    /// The model values of the cfg the TLC runs declared
    fn known(name: &str) -> bool {
        ["m", "n", "A_x", "A_y", "B_x"].contains(&name)
    }

    // each pair is a value and the bytes TLC's ToCBOR gave for it
    #[test]
    fn encodes_as_tlc() {
        let t = T::new();
        let long = "héllo wörld, this string is long enough";
        let mut long_bytes = vec![120, 41];
        long_bytes.extend_from_slice(long.as_bytes());
        let cases: Vec<(Value, Vec<u8>)> = vec![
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
            (Value::TRUE, vec![245]),
            (Value::FALSE, vec![244]),
            (t.s(""), vec![96]),
            (t.s("a"), vec![97, 97]),
            (t.s("é"), vec![98, 195, 169]),
            (t.s(long), long_bytes),
            (seq(&[]), vec![128]),
            (seq(&[i(1), t.s("a")]), vec![130, 1, 97, 97]),
            (
                t.rec(&[("a", i(1)), ("bb", i(2))]),
                vec![162, 97, 97, 1, 98, 98, 98, 2],
            ),
            (
                t.rec(&[("bb", i(1)), ("a", i(2)), ("c", seq(&[]))]),
                vec![163, 97, 97, 2, 97, 99, 128, 98, 98, 98, 1],
            ),
            (fun(&[(t.s("a"), i(1))]), vec![161, 97, 97, 1]),
            (
                fun(&[(i(2), i(3)), (i(5), i(7))]),
                vec![217, 128, 232, 130, 130, 2, 3, 130, 5, 7],
            ),
            (fun(&[(i(0), i(1))]), vec![217, 128, 232, 129, 130, 0, 1]),
            (
                fun(&[
                    (i(-1), t.s("x")),
                    (i(300), Value::TRUE),
                    (i(7), Value::FALSE),
                ]),
                vec![
                    217, 128, 232, 131, 130, 7, 244, 130, 25, 1, 44, 245, 130, 32, 97, 120,
                ],
            ),
            (
                fun(&[(t.m("m"), t.m("m")), (t.m("n"), t.m("n"))]),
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
                set(&[t.s("b"), t.s("a"), t.s("aa")]),
                vec![217, 1, 2, 131, 97, 97, 97, 98, 98, 97, 97],
            ),
            (
                set(&[seq(&[i(1)]), seq(&[]), seq(&[i(1), i(2)])]),
                vec![217, 1, 2, 131, 128, 129, 1, 130, 1, 2],
            ),
            (
                seq(&[
                    set(&[i(1), i(2)]),
                    t.rec(&[("a", set(&[t.m("m")]))]),
                    seq(&[seq(&[])]),
                ]),
                vec![
                    131, 217, 1, 2, 130, 1, 2, 161, 97, 97, 217, 1, 2, 129, 216, 39, 97, 109, 129,
                    128,
                ],
            ),
            (t.m("m"), vec![216, 39, 97, 109]),
            (t.m("A_x"), vec![216, 39, 99, 65, 95, 120]),
            (
                set(&[t.m("m"), t.m("n")]),
                vec![217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97, 110],
            ),
            (
                seq(&(1..=30).map(i).collect::<Vec<_>>()),
                [152, 30]
                    .into_iter()
                    .chain(1..=23)
                    .chain((24..=30).flat_map(|n| [24, n]))
                    .collect(),
            ),
            (
                seq(&[i(100), i(200), i(300)]),
                vec![131, 24, 100, 24, 200, 25, 1, 44],
            ),
            (
                lazy(Lazy::Subset(set(&[i(1), i(2)]))),
                vec![
                    217, 1, 2, 132, 217, 1, 2, 128, 217, 1, 2, 129, 1, 217, 1, 2, 129, 2, 217, 1,
                    2, 130, 1, 2,
                ],
            ),
            (
                lazy(Lazy::FunSet(set(&[i(1), i(2)]), set(&[Value::TRUE]))),
                vec![217, 1, 2, 129, 130, 245, 245],
            ),
            (
                lazy(Lazy::RecSet(vec![
                    (t.a("a"), set(&[i(1), i(2)])),
                    (t.a("b"), set(&[t.s("x")])),
                ])),
                vec![
                    217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 97, 120, 162, 97, 97, 2, 97, 98, 97,
                    120,
                ],
            ),
            (
                lazy(Lazy::Product(vec![set(&[i(1), i(2)]), set(&[t.s("y")])])),
                vec![217, 1, 2, 130, 130, 1, 97, 121, 130, 2, 97, 121],
            ),
            (
                lazy(Lazy::Interval(1, 5)),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                set(&(1..=5).map(i).collect::<Vec<_>>()),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                fun(&[(t.s("a"), i(1)), (t.m("m"), i(2))]),
                vec![217, 128, 232, 130, 130, 97, 97, 1, 130, 216, 39, 97, 109, 2],
            ),
            (
                fun(&[(seq(&[i(1)]), i(2)), (seq(&[i(2), i(3)]), i(4))]),
                vec![217, 128, 232, 130, 130, 129, 1, 2, 130, 130, 2, 3, 4],
            ),
            (
                fun(&[(set(&[i(1)]), t.s("s")), (set(&[]), t.s("e"))]),
                vec![
                    217, 128, 232, 130, 130, 217, 1, 2, 128, 97, 101, 130, 217, 1, 2, 129, 1, 97,
                    115,
                ],
            ),
        ];
        for (v, bytes) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::OUTSIDE_EVAL).as_ref(),
                Ok(&bytes),
                "{v}"
            );
            // TLC's FromCBOR(ToCBOR(v)) = v holds for every value here, a lazy set coming
            // back listed
            let listed = v.clone().normalized(Budget::OUTSIDE_EVAL).unwrap();
            assert_eq!(t.dec(&bytes), Ok(listed), "{v}");
        }
    }

    // TLC's [{} -> Nat] is {<<>>} and [a : {}, b : Nat] is {}, though the interpreter lists
    // neither
    #[test]
    fn encodes_empty_domains_and_factors_as_tlc() {
        let t = T::new();
        let nat = lazy(Lazy::Nat);
        let cases = [
            (
                lazy(Lazy::FunSet(set(&[]), nat.clone())),
                vec![217, 1, 2, 129, 128],
                set(&[seq(&[])]),
            ),
            (
                lazy(Lazy::RecSet(vec![
                    (t.a("a"), set(&[])),
                    (t.a("b"), nat.clone()),
                ])),
                vec![217, 1, 2, 128],
                set(&[]),
            ),
            (
                lazy(Lazy::Product(vec![nat, lazy(Lazy::Interval(1, 0))])),
                vec![217, 1, 2, 128],
                set(&[]),
            ),
        ];
        for (v, bytes, back) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::OUTSIDE_EVAL).as_ref(),
                Ok(&bytes),
                "{v}"
            );
            assert_eq!(t.dec(&bytes), Ok(back), "{v}");
        }
    }

    #[test]
    fn empty_record_and_function_encode_as_empty_tuple() {
        assert_eq!(
            encode(&Value::Rec(Items::empty()), "ToCBOR", Budget::OUTSIDE_EVAL),
            Ok(vec![128])
        );
        assert_eq!(
            encode(
                &Value::Fun(Items::empty(), Dom::Listed),
                "ToCBOR",
                Budget::OUTSIDE_EVAL
            ),
            Ok(vec![128])
        );
    }

    #[test]
    fn refuses_what_tlc_cannot_encode() {
        let nat = || lazy(Lazy::Nat);
        let t = T::new();
        let cases = [
            (nat(), "ToCBOR cannot encode a special set constant:\nNat"),
            (
                lazy(Lazy::Int),
                "ToCBOR cannot encode a special set constant:\nInt",
            ),
            (
                lazy(Lazy::Strings),
                "ToCBOR cannot encode a special set constant:\nSTRING",
            ),
            (
                lazy(Lazy::Seq(set(&[]))),
                "ToCBOR cannot encode a special set constant:\nSeq({})",
            ),
            (
                lazy(Lazy::Seq(set(&[i(1)]))),
                "ToCBOR cannot encode a special set constant:\nSeq({1})",
            ),
            (
                lazy(Lazy::Subset(nat())),
                "ToCBOR cannot encode an infinite set:\nSUBSET Nat",
            ),
            (
                lazy(Lazy::RecSet(vec![(t.a("a"), nat())])),
                "ToCBOR cannot encode an infinite set:\n[a : Nat]",
            ),
            (
                lazy(Lazy::Product(vec![nat(), set(&[i(1)])])),
                "ToCBOR cannot encode an infinite set:\nNat \\X {1}",
            ),
            (
                lazy(Lazy::Diff(nat(), set(&[i(0)]))),
                "ToCBOR cannot encode an infinite set:\nNat \\ {0}",
            ),
            (
                lazy(Lazy::cup(set(&[i(1)]), nat())),
                "ToCBOR cannot encode an infinite set:\n{1} \\cup Nat",
            ),
            (
                lazy(Lazy::FunSet(nat(), set(&[i(1)]))),
                "Attempted to enumerate a set of the form [D -> R],but the domain D:\nNat\n\
                 cannot be enumerated.",
            ),
            (
                i(1 << 31),
                "ToCBOR cannot encode the integer 2147483648, outside TLC's range \
                 -2147483648..2147483647",
            ),
            (
                seq(&[i(-(1 << 31) - 1)]),
                "ToCBOR cannot encode the integer -2147483649, outside TLC's range \
                 -2147483648..2147483647",
            ),
        ];
        for (v, msg) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::OUTSIDE_EVAL),
                Err(Fault::eval(msg)),
                "{v}"
            );
        }
    }

    // TLC fails to tell whether Nat \ Nat is finite, and whether ToCBOR reports that or its
    // own refusal is not known
    #[test]
    fn refuses_a_set_tlc_cannot_tell_finite() {
        let v = lazy(Lazy::Diff(lazy(Lazy::Nat), lazy(Lazy::Nat)));
        assert!(
            matches!(encode(&v, "ToCBOR", Budget::OUTSIDE_EVAL), Err(Fault::Unsupported(m)) if m.starts_with("ToCBOR on the set Nat \\ Nat"))
        );
    }

    // arrays nested past the limit fail without recursing further, where the limit itself
    // decodes
    #[test]
    fn bounds_the_nesting_it_decodes() {
        // on a stack like the interpreter thread's, which this depth needs in a debug build
        std::thread::Builder::new()
            .stack_size(crate::eval::STACK)
            .spawn(|| {
                let nested = |depth: usize| {
                    let mut b = vec![0x81; depth - 1];
                    b.push(0);
                    b
                };
                let it = Interner::default();
                let mut v = i(0);
                for _ in 1..MAX_DEPTH {
                    v = seq(&[v]);
                }
                assert!(
                    decode(
                        &nested(MAX_DEPTH),
                        "FromCBOR",
                        &it,
                        &|_| false,
                        Budget::OUTSIDE_EVAL
                    ) == Ok(v)
                );
                let e = decode(
                    &nested(MAX_DEPTH + 1),
                    "FromCBOR",
                    &it,
                    &|_| false,
                    Budget::OUTSIDE_EVAL,
                )
                .unwrap_err();
                assert_eq!(
                    e,
                    Fault::unsupported(format!(
                        "FromCBOR: CBOR nested more than {MAX_DEPTH} items deep at byte \
                         {MAX_DEPTH}, which the interpreter does not decode"
                    ))
                );
                // a million levels, which would overflow the stack without the bound
                assert!(
                    decode(
                        &vec![0x81; 1_000_000],
                        "FromCBOR",
                        &it,
                        &|_| false,
                        Budget::OUTSIDE_EVAL
                    )
                    .is_err()
                );
            })
            .expect("spawn the decoding thread")
            .join()
            .expect("decode without overflowing");
    }

    // each pair is the bytes and the value TLC's FromCBOR gave for them, the value built
    // after decoding so the decoder interns each string first
    #[test]
    fn decodes_as_tlc() {
        type Want = fn(&T) -> Value;
        let cases: Vec<(&[u8], Want)> = vec![
            (&[0], |_| i(0)),
            (&[24, 5], |_| i(5)),
            (&[25, 0, 5], |_| i(5)),
            (&[26, 0, 0, 0, 5], |_| i(5)),
            (&[27, 0, 0, 0, 0, 0, 0, 0, 5], |_| i(5)),
            (&[58, 127, 255, 255, 255], |_| i(-2147483648)),
            (&[26, 127, 255, 255, 255], |_| i(2147483647)),
            (&[59, 0, 0, 0, 0, 127, 255, 255, 255], |_| i(-2147483648)),
            (&[245], |_| Value::TRUE),
            (&[244], |_| Value::FALSE),
            (&[96], |t| t.s("")),
            (&[98, 195, 169], |t| t.s("é")),
            (&[120, 1, 97], |t| t.s("a")),
            (&[128], |_| seq(&[])),
            (&[152, 2, 1, 2], |_| seq(&[i(1), i(2)])),
            (&[160], |_| seq(&[])),
            (&[162, 1, 10, 2, 20], |_| seq(&[i(10), i(20)])),
            (&[162, 2, 20, 1, 10], |_| seq(&[i(10), i(20)])),
            (&[162, 97, 98, 1, 97, 97, 2], |t| {
                t.rec(&[("a", i(2)), ("b", i(1))])
            }),
            (&[162, 2, 3, 5, 7], |_| fun(&[(i(2), i(3)), (i(5), i(7))])),
            (&[217, 1, 2, 131, 3, 1, 2], |_| set(&[i(1), i(2), i(3)])),
            (&[217, 1, 2, 128], |_| set(&[])),
            (&[218, 0, 0, 1, 2, 128], |_| set(&[])),
            (&[217, 128, 232, 130, 130, 5, 7, 130, 2, 3], |_| {
                fun(&[(i(2), i(3)), (i(5), i(7))])
            }),
            (&[217, 128, 232, 128], |_| seq(&[])),
            (&[217, 128, 232, 129, 130, 1, 9], |_| seq(&[i(9)])),
            (&[217, 128, 232, 129, 130, 97, 97, 9], |t| {
                t.rec(&[("a", i(9))])
            }),
            (&[216, 39, 97, 109], |t| t.m("m")),
            (&[216, 39, 99, 65, 95, 120], |t| t.m("A_x")),
            (&[217, 1, 2, 130, 216, 39, 97, 109, 1], |t| {
                set(&[t.m("m"), i(1)])
            }),
            (&[161, 129, 1, 2], |_| fun(&[(seq(&[i(1)]), i(2))])),
            (&[161, 216, 39, 97, 109, 1], |t| fun(&[(t.m("m"), i(1))])),
            (&[217, 1, 2, 130, 130, 1, 1, 130, 2, 97, 97], |t| {
                set(&[seq(&[i(1), i(1)]), seq(&[i(2), t.s("a")])])
            }),
            (&[162, 97, 97, 1, 216, 39, 97, 109, 2], |t| {
                fun(&[(t.s("a"), i(1)), (t.m("m"), i(2))])
            }),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 97, 109],
                |t| set(&[t.m("m"), t.m("A_x")]),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 121, 216, 39, 99, 65, 95, 120,
                ],
                |t| set(&[t.m("A_x"), t.m("A_y")]),
            ),
            (
                &[
                    217, 1, 2, 131, 217, 1, 2, 129, 1, 217, 1, 2, 128, 217, 1, 2, 130, 1, 2,
                ],
                |_| set(&[set(&[]), set(&[i(1)]), set(&[i(1), i(2)])]),
            ),
        ];
        for (bytes, want) in cases {
            let t = T::new();
            let got = t.dec(bytes);
            assert_eq!(got, Ok(want(&t)), "{bytes:?}");
        }
    }

    // strings rank as the decoder reads them, after every string interned before
    #[test]
    fn interns_strings_in_reading_order() {
        let t = T::new();
        t.s("z");
        let v = t.dec(&[217, 1, 2, 131, 97, 98, 97, 122, 97, 97]).unwrap();
        assert_eq!(v.to_string(), "{\"z\", \"b\", \"a\"}");
    }

    // TLC orders a tuple before a longer record, or a function before one, but the
    // interpreter's canonical order does not compare the two forms, so it gives no answer
    #[test]
    fn refuses_sets_mixing_function_forms() {
        let cases: [&[u8]; 2] = [
            &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 129, 1],
            &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 161, 5, 7],
        ];
        for bytes in cases {
            assert!(
                matches!(T::new().dec(bytes), Err(Fault::Unsupported(_))),
                "{bytes:?}"
            );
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
                T::new().dec(bytes),
                Err(Fault::eval(format!("FromCBOR: {msg}"))),
                "{bytes:?}"
            );
        }
    }

    // a shorter record sorts before a tuple, and the Java's duplicate scan then compares the
    // record with the tuple outside its catch, so TLC reports its own comparison failure
    #[test]
    fn reports_tlc_failure_from_duplicate_scan() {
        assert_eq!(
            T::new().dec(&[217, 1, 2, 130, 161, 97, 97, 1, 130, 1, 2]),
            Err(Fault::eval(
                "Attempted to compare record:\n[a |-> 1]\nwith non-record\n<<1, 2>>"
            ))
        );
    }

    #[test]
    fn names_the_operator_in_errors() {
        let it = Interner::default();
        let e = decode(
            &[246],
            "CBORDeserialize could not read /tmp/x.cbor",
            &it,
            &known,
            Budget::OUTSIDE_EVAL,
        );
        assert_eq!(
            e,
            Err(Fault::eval(
                "CBORDeserialize could not read /tmp/x.cbor: null has no TLA+ counterpart at \
                 byte 0."
            ))
        );
    }

    // sets of 32 or more elements take the merge sort rather than the binary insertion sort
    #[test]
    fn long_sets_sort_and_reject() {
        let t = T::new();
        let mut bytes = vec![217, 1, 2, 152, 40];
        bytes.extend(
            (0..40u8)
                .rev()
                .flat_map(|n| if n < 24 { vec![n] } else { vec![24, n] }),
        );
        assert_eq!(t.dec(&bytes), Ok(set(&(0..40).map(i).collect::<Vec<_>>())));
        let mut dup = vec![217, 1, 2, 152, 33];
        dup.extend(0..23u8);
        dup.extend([
            24, 30, 24, 31, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 24, 0,
        ]);
        let e = t.dec(&dup).unwrap_err();
        assert!(
            matches!(&e, Fault::Eval(m) if m.ends_with("occurs twice at byte 0.")),
            "{e}"
        );
        let mut mixed = vec![217, 1, 2, 152, 33];
        mixed.extend(0..23u8);
        mixed.extend([
            24, 23, 24, 24, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 31, 97, 97,
        ]);
        let e = t.dec(&mixed).unwrap_err();
        assert!(
            matches!(&e, Fault::Eval(m) if m.starts_with("FromCBOR: TLC cannot compare the elements")),
            "{e}"
        );
    }
}
