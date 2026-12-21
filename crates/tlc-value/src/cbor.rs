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
//! Each engine builds canonical sequences and records from the decoded domain. The
//! interpreter can refuse mixed function forms when its own ordering cannot represent
//! a collection that TLC accepts

use std::cmp::Ordering;
use std::fmt::Display;
use warpspec_sema::model_type;
use warpspec_value::{Fault, R};

mod runtime;
pub use runtime::decode_value;
mod sort;
use sort::java_sort;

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

/// The deepest nesting the decoder reads. TLC's recursive Java decoder overflows its stack
/// somewhere past this (between 4500 and 5000 items on a default JVM stack), which depends
/// on the JVM, so a deeper input is refused rather than decoded where TLC may fail
pub const MAX_DEPTH: usize = 4096;

/// Borrowed representation of a TLC value, before wire normalization
pub enum View<'a, V: Data> {
    /// Signed integer
    Int(i64),
    /// Truth value
    Bool(bool),
    /// Interned or owned text
    Str(&'a V::Name),
    /// Model identifier
    Model(&'a V::Name),
    /// Tuple in index order
    Seq(&'a [V]),
    /// Record in the engine's field order
    Rec(&'a [(V::Name, V)]),
    /// Graph in domain order
    Fun(&'a [(V, V)]),
    /// Listed members
    Set(&'a [V]),
    /// A set or function requiring engine evaluation
    Lazy,
}

/// Engine representation and fault classification for the CommunityModules override
pub trait Data: Clone + Display {
    /// Representation of a string or model identifier
    type Name: Clone;
    /// Engine name in depth refusals
    const ENGINE: &'static str;
    /// Inspect this value without forcing lazy evaluation
    fn view(&self) -> View<'_, Self>;
    /// Borrow the UTF-8 spelling
    fn text(name: &Self::Name) -> &str;
    /// Construct a string, including a record key
    fn string(name: Self::Name) -> Self;
    /// Classify a TLC override error
    fn error(message: String) -> Fault;
}

/// Engine evaluation needed only when writing a deferred value
pub trait Expand<V: Data> {
    /// Check the integer width required by the Java encoder
    fn integer(&self, value: i64, error: impl FnOnce() -> Fault) -> R<i32>;
    /// Materialize the next layer under the engine's evaluation limits
    fn expand(&self, v: &V, op: &str) -> R<V>;
}

/// Per-read name order and canonical construction under the engine's allocation limits
pub trait Build<V: Data> {
    /// Intern each occurrence in input order, including model identifiers
    fn intern(&mut self, s: &str) -> R<V::Name>;
    /// Compare names in TLC interning order
    fn compare(&self, a: &V::Name, b: &V::Name) -> Ordering;
    /// Construct a known model value
    fn model(&self, name: V::Name) -> V;
    /// Construct an integer in TLC's range
    fn integer(&self, n: i64) -> V;
    /// Construct a truth value
    fn boolean(&self, b: bool) -> V;
    /// Construct a tuple
    fn sequence(&self, xs: Vec<V>) -> R<V>;
    /// Build a set from distinct members in TLC's normalized order
    fn set(&self, xs: Vec<V>) -> R<V>;
    /// Preserve the record returned by TLC for a nonempty map on strings
    fn record(&self, fields: Vec<(V::Name, V)>) -> R<V>;
    /// Build a graph from distinct keys in TLC's normalized domain order
    fn function(&self, kv: Vec<(V, V)>) -> R<V>;
    /// Restore a decoded set compressed by canonical construction
    fn listed(&self, v: &V) -> R<V>;
}

/// The CBOR encoding of `v`, as `ToCBOR` gives it; `op` names the operator in error
/// messages, such as `ToCBOR` or `CBORSerialize`
pub fn encode<V: Data>(v: &V, op: &str, adapter: &impl Expand<V>) -> R<Vec<u8>> {
    let mut out = Vec::new();
    Encoder {
        op,
        out: &mut out,
        adapter,
    }
    .value(v)?;
    Ok(out)
}

/// Decode exactly one item, checking model identifiers against the caller's model
pub fn decode<V: Data>(
    bytes: &[u8],
    op: &str,
    model: &dyn Fn(&str) -> bool,
    build: impl Build<V>,
) -> R<V> {
    let mut d = Decoder {
        input: bytes,
        op,
        model,
        build,
        marker: std::marker::PhantomData,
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

struct Encoder<'a, A> {
    op: &'a str,
    out: &'a mut Vec<u8>,
    adapter: &'a A,
}
impl<A> Encoder<'_, A> {
    fn value<V: Data>(&mut self, v: &V) -> R<()>
    where
        A: Expand<V>,
    {
        match v.view() {
            View::Int(i) => {
                let n = self.adapter.integer(i, || {
                    V::error(format!(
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
            View::Bool(b) => self.out.push(if b { 0xf5 } else { 0xf4 }),
            View::Str(s) => self.text(V::text(s)),
            View::Model(name) => {
                self.head(TAG, TAG_MODEL_VALUE);
                self.text(V::text(name));
            }
            View::Seq(xs) => self.array(xs.iter())?,
            View::Rec(fs) => self.function(&fields(fs))?,
            View::Fun(kv) => self.function(&graph(kv))?,
            View::Set(xs) => self.set(xs)?,
            View::Lazy => self.value(&self.adapter.expand(v, self.op)?)?,
        }
        Ok(())
    }
    /// A function by its graph, in the form TLC's domain selects: an array for domain 1..n
    /// (including the empty domain), a map for strings, and tag 33000 otherwise
    fn function<V: Data>(&mut self, kv: &[(V, &V)]) -> R<()>
    where
        A: Expand<V>,
    {
        // a graph keeps its keys in value order, so 1..n comes in order
        let seq = kv
            .iter()
            .enumerate()
            .all(|(i, (k, _))| matches!(k.view(), View::Int(n) if n == i as i64 + 1));
        if seq {
            return self.array(kv.iter().map(|(_, v)| *v));
        }
        let record = kv.iter().all(|(k, _)| matches!(k.view(), View::Str(_)));
        let mut keys = Vec::with_capacity(kv.len());
        for (k, v) in kv {
            keys.push((encode(k, self.op, self.adapter)?, *v));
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

    fn array<'v, V: Data + 'v>(&mut self, xs: impl ExactSizeIterator<Item = &'v V>) -> R<()>
    where
        A: Expand<V>,
    {
        self.head(ARRAY, xs.len() as u64);
        for x in xs {
            self.value(x)?;
        }
        Ok(())
    }

    /// Equal elements have equal encodings, so dropping equal neighbours after sorting
    /// drops exactly the duplicates TLC would
    fn set<V: Data>(&mut self, xs: &[V]) -> R<()>
    where
        A: Expand<V>,
    {
        let mut items = Vec::with_capacity(xs.len());
        for x in xs {
            items.push(encode(x, self.op, self.adapter)?);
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
struct Decoder<'a, V, B> {
    input: &'a [u8],
    op: &'a str,
    model: &'a dyn Fn(&str) -> bool,
    build: B,
    marker: std::marker::PhantomData<V>,
    pos: usize,
    /// The bytes that the unread items of the enclosing arrays and maps need, at one byte
    /// an item, which a nested length may not claim
    owed: i64,
    /// How many items enclose the one being read
    depth: usize,
}

impl<V: Data, B: Build<V>> Decoder<'_, V, B> {
    fn item(&mut self) -> R<V> {
        if self.depth == MAX_DEPTH {
            return Err(Fault::unsupported(format!(
                "{}: CBOR nested more than {MAX_DEPTH} items deep at byte {}, which the \
                 {} does not decode",
                self.op,
                self.pos,
                V::ENGINE
            )));
        }
        self.depth += 1;
        let v = self.item_at_depth();
        self.depth -= 1;
        v
    }

    fn item_at_depth(&mut self) -> R<V> {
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
            TEXT => Ok(V::string(self.text(start, arg)?)),
            ARRAY => {
                let n = self.count(start, arg, 1)?;
                let xs = self.items(n)?;
                self.build.sequence(xs)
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

    fn simple(&self, start: usize, ai: u8) -> R<V> {
        match ai {
            20 => Ok(self.build.boolean(false)),
            21 => Ok(self.build.boolean(true)),
            22 => Err(self.error(start, "null has no TLA+ counterpart")),
            23 => Err(self.error(start, "undefined has no TLA+ counterpart")),
            25..=27 => Err(self.error(start, "TLC cannot represent a floating-point number")),
            28..=31 => Err(self.not_well_formed(start)),
            _ => Err(self.error(start, "a CBOR simple value has no TLA+ counterpart")),
        }
    }

    fn tagged(&mut self, start: usize, tag: u64) -> R<V> {
        match tag {
            TAG_MODEL_VALUE => {
                let at = self.pos;
                let ib = self.initial()?;
                if ib >> 5 != TEXT {
                    return Err(self.error(start, "tag 39 must enclose a text string"));
                }
                let len = self.argument(at, TEXT, ib & 0x1f)?;
                let name = self.text(at, len)?;
                if !(self.model)(V::text(&name)) {
                    return Err(V::error(format!(
                        "{}: the model value {name} is not defined in the model at byte \
                         {start}. Declare it in the .cfg or create it with \
                         TLCExt!TLCModelValue(\"{name}\").",
                        self.op,
                        name = V::text(&name)
                    )));
                }
                Ok(self.build.model(name))
            }
            TAG_SET => {
                let n = self.array_head(start, "tag 258 must enclose an array")?;
                let mut xs = self.items(n)?;
                self.distinct(start, &mut xs, "element", |x| x)?;
                self.build.set(xs)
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
    fn function(&self, start: usize, mut kv: Vec<(V, V)>) -> R<V> {
        self.distinct(start, &mut kv, "key", |(key, _)| key)?;
        // the override converts a nonempty string domain to a RecordValue, even for "0"
        if !kv.is_empty() && kv.iter().all(|(k, _)| matches!(k.view(), View::Str(_))) {
            let fields = kv
                .into_iter()
                .map(|(k, v)| {
                    let View::Str(name) = k.view() else {
                        unreachable!()
                    };
                    (name.clone(), v)
                })
                .collect();
            return self.build.record(fields);
        }
        self.build.function(kv)
    }

    /// Rejects two items TLC deems equal, such as 01 and 18 01, and two it cannot compare,
    /// such as 1 and "a", by sorting them with TLC's comparison as the Java does: a pair TLC
    /// compares one way but not the other, such as a tuple and a longer record, fails only
    /// when the sort compares it that way, and the duplicate scan then compares neighbours
    /// in sorted order outside the Java's catch, so its failure is TLC's own message
    fn distinct<T>(
        &self,
        start: usize,
        items: &mut [T],
        what: &str,
        key: impl Fn(&T) -> &V,
    ) -> R<()> {
        let mut order: Vec<usize> = (0..items.len()).collect();
        let at = |i: usize| key(&items[i]);
        java_sort(&mut order, &mut |i, j| {
            tlc_cmp(&self.build, at(i), at(j)).map_err(|f| match f {
                Fault::Eval(_) | Fault::Module(_) => {
                    let (lo, hi) = (i.min(j), i.max(j));
                    self.error(
                        start,
                        &format!("TLC cannot compare the {what}s {} and {}", at(lo), at(hi)),
                    )
                }
                // a refusal is no comparison TLC failed, so it stays a refusal
                f => f,
            })
        })?;
        for k in 1..order.len() {
            let (a, b) = (at(order[k - 1]), at(order[k]));
            if tlc_cmp(&self.build, a, b)? == Ordering::Equal {
                return Err(self.error(start, &format!("the {what} {b} occurs twice")));
            }
        }
        // each destination points to its source. Move whole entries along each cycle
        // so a second sort cannot compare asymmetric keys in the other direction
        for start in 0..order.len() {
            let mut i = start;
            loop {
                let source = std::mem::replace(&mut order[i], i);
                if source == start {
                    break;
                }
                items.swap(i, source);
                i = source;
            }
        }
        Ok(())
    }

    fn integer(&self, start: usize, arg: u64, negative: bool) -> R<V> {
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
        Ok(self.build.integer(if negative { -1 - n } else { n }))
    }

    /// A strict decoder: malformed UTF-8 is an error, never U+FFFD
    fn text(&mut self, start: usize, len: u64) -> R<V::Name> {
        let n = self.count(start, len, 1)?;
        let s = std::str::from_utf8(&self.input[self.pos..self.pos + n])
            .map_err(|_| self.error(start, "a text string is not valid UTF-8"))?;
        let a = self.build.intern(s)?;
        self.pos += n;
        Ok(a)
    }

    fn items(&mut self, n: usize) -> R<Vec<V>> {
        let mut xs = Vec::with_capacity(n);
        self.owed += n as i64;
        for _ in 0..n {
            xs.push(self.member()?);
        }
        Ok(xs)
    }

    /// The next of the items that an array or a map has added to `owed`
    fn member(&mut self) -> R<V> {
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
        V::error(format!("{}: {problem} at byte {offset}.", self.op))
    }
}

fn fields<V: Data>(fs: &[(V::Name, V)]) -> Vec<(V, &V)> {
    fs.iter().map(|(k, v)| (V::string(k.clone()), v)).collect()
}
fn graph<V: Data>(kv: &[(V, V)]) -> Vec<(V, &V)> {
    kv.iter().map(|(k, v)| (k.clone(), v)).collect()
}

/// Restore the order already established by CBOR.java before engine normalization.
/// A comparison made only to undo storage order cannot establish a TLC error. For
/// asymmetric pairs the successful direction still determines the relative order
fn normalized_order<'a, V: Data + 'a>(
    r: &impl Build<V>,
    len: usize,
    at: impl Fn(usize) -> &'a V,
) -> R<Vec<usize>> {
    let mut indices: Vec<_> = (0..len).collect();
    java_sort(&mut indices, &mut |i, j| match tlc_cmp(r, at(i), at(j)) {
        Err(Fault::Eval(_) | Fault::Module(_)) => match tlc_cmp(r, at(j), at(i)) {
            Ok(order) => Ok(order.reverse()),
            Err(Fault::Eval(_) | Fault::Module(_)) => Err(Fault::unsupported(
                "cannot recover TLC's normalized CBOR order",
            )),
            Err(f) => Err(f),
        },
        result => result,
    })?;
    Ok(indices)
}

/// A function as TLC's `toFcnRcd` gives it: its domain, none for a tuple's 1..n, and its
/// values in domain order
struct Fcn<'a, V> {
    dom: Option<Vec<V>>,
    vals: Vec<&'a V>,
}

fn to_fcn<'v, V: Data>(r: &impl Build<V>, v: &'v V) -> R<Option<Fcn<'v, V>>> {
    let graph: Vec<(V, &V)> = match v.view() {
        View::Seq(xs) => {
            return Ok(Some(Fcn {
                dom: None,
                vals: xs.iter().collect(),
            }));
        }
        View::Rec(fs) => fields(fs),
        View::Fun(kv) => graph(kv),
        _ => return Ok(None),
    };
    let ix = normalized_order(r, graph.len(), |i| &graph[i].0)?;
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
fn tlc_cmp<V: Data>(r: &impl Build<V>, a: &V, b: &V) -> R<Ordering> {
    match (a.view(), b.view()) {
        (View::Model(x), _) => model_cmp(r, x, b),
        (View::Int(x), View::Int(y)) => Ok(x.cmp(&y)),
        (View::Str(x), View::Str(y)) => Ok(r.compare(x, y)),
        (View::Bool(x), View::Bool(y)) => Ok(x.cmp(&y)),
        (View::Int(_) | View::Str(_) | View::Bool(_), View::Model(m)) => model_vs_other(m, a),
        (View::Int(_), _) => Err(V::error(format!(
            "Attempted to compare integer {a} with non-integer:\n{b}"
        ))),
        (View::Str(_), _) => Err(V::error(format!(
            "Attempted to compare string {a} with non-string:\n{b}"
        ))),
        (View::Bool(_), _) => Err(V::error(format!(
            "Attempted to compare boolean {a} with non-boolean:\n{b}"
        ))),
        (View::Seq(xs), View::Seq(ys)) => xs.len().cmp(&ys.len()).then_try(|| lex(r, xs, ys)),
        // TLC compares a tuple with a value that is no tuple as the function it is
        (View::Seq(_), _) => fcn_cmp(r, a, b),
        (View::Rec(fs), _) => {
            let gs: &[(V::Name, V)] = match b.view() {
                View::Rec(gs) => gs,
                View::Seq([]) => &[],
                View::Model(m) => return model_vs_other(m, a),
                _ => {
                    return Err(V::error(format!(
                        "Attempted to compare record:\n{a}\nwith non-record\n{b}"
                    )));
                }
            };
            // the names, then the values, each record's fields in TLC's order of their names
            fn sorted<'f, V: Data>(
                r: &impl Build<V>,
                fs: &'f [(V::Name, V)],
            ) -> Vec<&'f (V::Name, V)> {
                let mut fs: Vec<&(V::Name, V)> = fs.iter().collect();
                fs.sort_by(|a, b| r.compare(&a.0, &b.0));
                fs
            }
            let (fs, gs) = (sorted(r, fs), sorted(r, gs));
            let names = fs.len().cmp(&gs.len()).then_with(|| {
                fs.iter()
                    .zip(&gs)
                    .map(|(x, y)| r.compare(&x.0, &y.0))
                    .find(|o| o.is_ne())
                    .unwrap_or(Ordering::Equal)
            });
            names.then_try(|| lex(r, fs.iter().map(|f| &f.1), gs.iter().map(|g| &g.1)))
        }
        (View::Fun(_), _) => fcn_cmp(r, a, b),
        (View::Lazy, View::Set(_) | View::Lazy) => tlc_cmp(r, &r.listed(a)?, b),
        (View::Set(_), View::Lazy) => tlc_cmp(r, a, &r.listed(b)?),
        (View::Set(xs), View::Set(ys)) => xs.len().cmp(&ys.len()).then_try(|| {
            let left = normalized_order(r, xs.len(), |i| &xs[i])?;
            let right = normalized_order(r, ys.len(), |i| &ys[i])?;
            lex(
                r,
                left.into_iter().map(|i| &xs[i]),
                right.into_iter().map(|i| &ys[i]),
            )
        }),
        (View::Set(_) | View::Lazy, View::Model(m)) => model_vs_other(m, a),
        (View::Set(_) | View::Lazy, _) => Err(V::error(format!(
            "Attempted to compare the set {a} with the value:\n{b}"
        ))),
    }
}

/// TLC's `FcnRcdValue.compareTo`, for a tuple or function `a`: by size, then the domains,
/// where a tuple's 1..n compares only with integers, then the values
fn fcn_cmp<V: Data>(r: &impl Build<V>, a: &V, b: &V) -> R<Ordering> {
    let this = to_fcn(r, a)?.expect("a tuple or function");
    let Some(that) = to_fcn(r, b)? else {
        if let View::Model(m) = b.view() {
            return model_vs_other(m, a);
        }
        return Err(V::error(format!(
            "Attempted to compare the function {a} with the value:\n{b}"
        )));
    };
    let size = this.vals.len().cmp(&that.vals.len());
    if size.is_ne() || this.vals.is_empty() {
        return Ok(size);
    }
    // an interval's ith element is i + 1
    let interval = |d: &[V], flip: bool| -> R<Ordering> {
        for (i, k) in d.iter().enumerate() {
            let View::Int(k) = k.view() else {
                return Err(V::error(format!(
                    "Attempted to compare integer with non-integer:\n{k}."
                )));
            };
            let o = (i as i64 + 1).cmp(&k);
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
fn model_cmp<V: Data>(r: &impl Build<V>, x: &V::Name, b: &V) -> R<Ordering> {
    let Some(t) = model_type(V::text(x)) else {
        return Ok(match b.view() {
            View::Model(y) => r.compare(x, y),
            _ => Ordering::Less,
        });
    };
    match b.view() {
        View::Model(y) if model_type(V::text(y)).is_none_or(|u| u == t) => Ok(r.compare(x, y)),
        View::Model(y) => Err(V::error(format!(
            "Attempted to compare the differently-typed model values {} and {}",
            V::text(x),
            V::text(y)
        ))),
        _ => Err(V::error(format!(
            "Attempted to compare the typed model value {} and non-model value\n{b}",
            V::text(x)
        ))),
    }
}

/// TLC's `ModelValue.modelValueCompareTo`, by which a value other than a model value
/// compares itself with model value `m`
fn model_vs_other<V: Data>(m: &V::Name, other: &V) -> R<Ordering> {
    match model_type(V::text(m)) {
        Some(_) => Err(V::error(format!(
            "Attempted to compare the typed model value {} and the non-model value\n{other}",
            V::text(m)
        ))),
        None => Ok(Ordering::Greater),
    }
}

/// Two sequences of one length compared element by element, stopping at the first that
/// differs, as TLC stops before reaching a later pair it cannot compare
fn lex<'a, 'b, V: Data + 'a + 'b>(
    r: &impl Build<V>,
    xs: impl IntoIterator<Item = &'a V>,
    ys: impl IntoIterator<Item = &'b V>,
) -> R<Ordering> {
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
    use super::*;
    use crate::{Budget, Interner, Value};

    fn read(bytes: &[u8]) -> R<Value> {
        decode_value(
            bytes,
            "FromCBOR",
            &Interner::default(),
            &|s| s == "x",
            Budget::OUTSIDE_EVAL,
        )
    }

    #[test]
    fn decoded_set_does_not_grow_a_value_vec() {
        let mut budget = Budget::OUTSIDE_EVAL;
        budget.max_set_size = 10;
        let bytes = [217, 1, 2, 139, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
        let value = decode_value(
            &bytes,
            "CBORDeserialize",
            &Interner::default(),
            &|_| false,
            budget,
        )
        .unwrap();
        let Value::Set(items) = value else {
            panic!("expected a set")
        };
        assert_eq!(items.as_ref(), (0..=10).map(Value::Int).collect::<Vec<_>>());
    }

    #[test]
    fn wide_heads_reencode_in_shortest_form() {
        for (n, expected) in [
            (23, &[23][..]),
            (24, &[24, 24]),
            (255, &[24, 255]),
            (256, &[25, 1, 0]),
            (65535, &[25, 255, 255]),
            (65536, &[26, 0, 1, 0, 0]),
        ] {
            let mut wide = vec![27];
            wide.extend(u64::to_be_bytes(n));
            assert_eq!(
                encode(&read(&wide).unwrap(), "ToCBOR", &Budget::OUTSIDE_EVAL).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn tagged_items_use_unsigned_byte_order() {
        for (wire, canonical) in [
            (&[0xd8, 39, 0x61, b'x'][..], &[0xd8, 39, 0x61, b'x'][..]),
            (&[0xd9, 1, 2, 0x82, 0x20, 0], &[0xd9, 1, 2, 0x82, 0, 0x20]),
            (
                &[0xd9, 0x80, 0xe8, 0x82, 0x82, 0x20, 1, 0x82, 0, 2],
                &[0xd9, 0x80, 0xe8, 0x82, 0x82, 0, 2, 0x82, 0x20, 1],
            ),
        ] {
            assert_eq!(
                encode(&read(wire).unwrap(), "ToCBOR", &Budget::OUTSIDE_EVAL).unwrap(),
                canonical
            );
        }
    }

    #[test]
    fn malformed_items_report_the_offending_head() {
        for (bytes, problem) in [
            (&[0x81, 0x61, 0xff][..], "a text string is not valid UTF-8"),
            (&[0x81, 0x9f], "indefinite-length items are not supported"),
            (&[0x81, 0xd9, 1, 2, 0], "tag 258 must enclose an array"),
            (&[0x81, 0x19, 0], "the input ends inside a CBOR data item"),
        ] {
            assert_eq!(
                read(bytes).unwrap_err(),
                Fault::eval(format!("FromCBOR: {problem} at byte 1."))
            );
        }
    }

    #[test]
    fn comparisons_follow_java_arrays_sort() {
        // OpenJDK comparison counts and rolling hashes of ordered index pairs
        for (n, count, hash) in [
            (5, 8, 1923303406169406u64),
            (31, 112, 4109886201784300547),
            (32, 121, 1004714292765542672),
            (4097, 38417, 1590727433025629123),
        ] {
            let mut indices: Vec<usize> = (0..n).collect();
            let key = |i: usize| (i * 37 + i * i * 13) % 101;
            let mut calls = 0;
            let mut trace = 0u64;
            java_sort(&mut indices, &mut |x, y| {
                calls += 1;
                trace = trace.wrapping_mul(31).wrapping_add((x * 65537 + y) as u64);
                Ok(key(x).cmp(&key(y)))
            })
            .unwrap();
            assert_eq!((calls, trace), (count, hash));
            assert!(indices.is_sorted_by_key(|&i| (key(i), i)));
        }
    }
}
