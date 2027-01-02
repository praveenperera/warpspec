//! TLC's binary value serialization format (`tlc2.value.ValueOutputStream` / `ValueInputStream`)
//! plus pure-Rust RFC 1952 gzip (RFC 1951 deflate/inflate) for `IOUtils!IOSerialize` and
//! `IOUtils!IODeserialize`.

use warpspec_tlc_value::order;
use warpspec_tlc_value::{LazySet, RecordForm};

use crate::error::{Fault, R};
use crate::value::{Budget, Dom, Interner, Lazy, Value};

const BOOL_VALUE: u8 = 0;
const INT_VALUE: u8 = 1;
const STRING_VALUE: u8 = 3;
const RECORD_VALUE: u8 = 4;
const SET_ENUM_VALUE: u8 = 5;
const TUPLE_VALUE: u8 = 7;
const FCN_RCD_VALUE: u8 = 9;
const MODEL_VALUE: u8 = 21;
const INTERVAL_VALUE: u8 = 23;
const DUMMY_VALUE: u8 = 26;

const MAX_DEPTH: usize = 512;

/// Encodes `v` in TLC's `ValueOutputStream` binary format, optionally wrapped in RFC 1952 gzip.
pub(crate) fn encode(
    v: &Value,
    model_index: &dyn Fn(&str) -> usize,
    compress: bool,
    budget: Budget<'_>,
) -> R<Vec<u8>> {
    let mut out = Vec::new();
    encode_val(v, model_index, budget, 0, &mut out)?;
    if compress {
        Ok(gzip_compress(&out))
    } else {
        Ok(out)
    }
}

/// Decodes a TLC `ValueInputStream` binary payload (optionally gzip-compressed) into a [`Value`].
pub(crate) fn decode(
    raw: &[u8],
    compressed: bool,
    interner: &Interner,
    models: &[String],
    budget: Budget<'_>,
) -> R<Value> {
    let owned;
    let bytes = if compressed {
        owned = gzip_decompress(raw, budget)?;
        owned.as_slice()
    } else {
        raw
    };
    let mut cur = Decoder {
        bytes,
        pos: 0,
        interner,
        models,
        handles: Vec::new(),
        budget,
    };
    cur.read_value(0)
}

fn write_nat(budget: Budget<'_>, out: &mut Vec<u8>, n: usize) -> R<()> {
    // TLC's ValueOutputStream.writeNat writes a 16-bit non-negative short for 0..=32767
    // and a 32-bit negated signed int (-n) for 32768..=i32::MAX.
    let n = budget.java_int(n, || {
        Fault::eval("IOSerialize: size exceeds TLC's 31-bit nat")
    })?;
    if n <= 0x7FFF {
        out.extend_from_slice(&(n as i16).to_be_bytes());
    } else {
        out.extend_from_slice(&(-n).to_be_bytes());
    }
    Ok(())
}

fn write_unique_string(budget: Budget<'_>, out: &mut Vec<u8>, s: &str, rank: usize) -> R<()> {
    // TLC's UniqueString.write writes UTF-16 char count and the low byte of each UTF-16 unit
    // (exact ISO-8859-1 for codepoints <= U+00FF; refuse higher codepoints whose high byte
    // TLC truncates).
    let mut latin1 = Vec::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if cp > 0xFF {
            return Err(Fault::unsupported(format!(
                "IOSerialize of string containing non-Latin-1 character U+{cp:04X}, whose high byte TLC truncates"
            )));
        }
        latin1.push(cp as u8);
    }
    out.push(STRING_VALUE);
    out.extend_from_slice(
        &budget
            .java_int(rank, || {
                Fault::eval("IOSerialize: string rank exceeds 32 bits")
            })?
            .to_be_bytes(),
    );
    out.extend_from_slice(&(-1i32).to_be_bytes());
    let len = budget.java_int(latin1.len(), || {
        Fault::eval("IOSerialize: string length exceeds 32 bits")
    })?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(&latin1);
    Ok(())
}

fn listed_header(budget: Budget<'_>, out: &mut Vec<u8>, len: usize) -> R<()> {
    if len > 1 {
        return Err(Fault::unsupported(
            "IOSerialize of a multi-key non-interval function, whose TLC domain normalization and key order are not tracked",
        ));
    }
    out.push(FCN_RCD_VALUE);
    write_nat(budget, out, len)?;
    out.push(1);
    Ok(())
}

fn interval_bounds(lo: i64, hi: i64, budget: Budget<'_>) -> R<(i32, i32)> {
    let bound = |n| {
        budget.java_int(n, || {
            Fault::overflow("IOSerialize: interval bounds exceed 32 bits")
        })
    };
    Ok((bound(lo)?, bound(hi)?))
}

fn encode_val(
    v: &Value,
    model_index: &dyn Fn(&str) -> usize,
    budget: Budget<'_>,
    depth: usize,
    out: &mut Vec<u8>,
) -> R<()> {
    if depth > MAX_DEPTH {
        return Err(Fault::eval("IOSerialize: value nesting depth exceeded"));
    }
    budget.tick()?;
    match v {
        Value::Misread(m) => encode_val(m.look(), model_index, budget, depth, out)?,
        Value::Bool(b) => {
            out.push(BOOL_VALUE);
            out.push(u8::from(*b));
        }
        Value::Int(i) => {
            let n = budget.java_int(*i, || {
                Fault::overflow(format!(
                    "IOSerialize: integer {i} exceeds TLC's 32-bit range"
                ))
            })?;
            out.push(INT_VALUE);
            out.extend_from_slice(&n.to_be_bytes());
        }
        Value::Str(a) => {
            write_unique_string(budget, out, a.as_str(), a.rank())?;
        }
        Value::Model(a) => {
            let idx = i16::try_from(model_index(a.as_str()))
                .map_err(|_| Fault::eval("IOSerialize: model value index exceeds 16 bits"))?;
            out.push(MODEL_VALUE);
            out.extend_from_slice(&idx.to_be_bytes());
        }
        Value::Set(xs) => {
            let len = budget.java_int(xs.len(), || {
                Fault::eval("IOSerialize: set size exceeds 32 bits")
            })?;
            out.push(SET_ENUM_VALUE);
            // Negative length marks the set as normalized in TLC's ValueOutputStream.
            out.extend_from_slice(&(-len).to_be_bytes());
            for x in xs.iter() {
                encode_val(x, model_index, budget, depth + 1, out)?;
            }
        }
        Value::Seq(xs, Dom::Tuple) => {
            out.push(TUPLE_VALUE);
            write_nat(budget, out, xs.len())?;
            for x in xs.iter() {
                encode_val(x, model_index, budget, depth + 1, out)?;
            }
        }
        Value::Seq(xs, Dom::Interval) => {
            if xs.is_empty() {
                return Err(Fault::unsupported(
                    "IOSerialize of an empty interval function whose original bounds are unknown",
                ));
            }
            let hi = budget.java_int(xs.len(), || {
                Fault::eval("IOSerialize: interval exceeds 32 bits")
            })?;
            out.push(FCN_RCD_VALUE);
            write_nat(budget, out, xs.len())?;
            out.push(0);
            out.extend_from_slice(&1i32.to_be_bytes());
            out.extend_from_slice(&hi.to_be_bytes());
            for x in xs.iter() {
                encode_val(x, model_index, budget, depth + 1, out)?;
            }
        }
        // A function on `1..n` built with listed keys (e.g. `1 :> 0`) is held by TLC as a
        // FcnRcdValue, not a TupleValue, so its `DOMAIN` stays `{1}` rather than `1..1`.
        // TLC tracks key construction order and normalization flag (`1` vs `2`) for multi-key
        // listed functions, which the interpreter's sorted function form does not preserve.
        Value::Seq(xs, Dom::Listed | Dom::Unbuilt) => {
            listed_header(budget, out, xs.len())?;
            for (idx, x) in xs.iter().enumerate() {
                let k = Value::Int(idx as i64 + 1);
                encode_val(&k, model_index, budget, depth + 1, out)?;
                encode_val(x, model_index, budget, depth + 1, out)?;
            }
        }
        Value::Rec(fs, RecordForm::Function) => {
            listed_header(budget, out, fs.len())?;
            for (key, val) in fs.iter() {
                write_unique_string(budget, out, key.as_str(), key.rank())?;
                encode_val(val, model_index, budget, depth + 1, out)?;
            }
        }
        Value::Rec(fs, RecordForm::Record) => {
            let len = budget.java_int(fs.len(), || {
                Fault::eval("IOSerialize: record size exceeds 32 bits")
            })?;
            out.push(RECORD_VALUE);
            // TLC writes the names in the order it holds them, the length negated unless it
            // normalized the record
            let len = if fs.order().is_normalized() {
                len
            } else {
                -len
            };
            out.extend_from_slice(&len.to_be_bytes());
            for (k, val) in order::fields_in_tlc_order(fs) {
                write_unique_string(budget, out, k.as_str(), k.rank())?;
                encode_val(val, model_index, budget, depth + 1, out)?;
            }
        }
        Value::Fun(kv, dom) => {
            if *dom == Dom::Interval
                && let (Some((Value::Int(lo), _)), Some((Value::Int(hi), _))) =
                    (kv.first(), kv.last())
            {
                let (lo32, hi32) = interval_bounds(*lo, *hi, budget)?;
                out.push(FCN_RCD_VALUE);
                write_nat(budget, out, kv.len())?;
                out.push(0);
                out.extend_from_slice(&lo32.to_be_bytes());
                out.extend_from_slice(&hi32.to_be_bytes());
                for (_, val) in kv.iter() {
                    encode_val(val, model_index, budget, depth + 1, out)?;
                }
            } else {
                listed_header(budget, out, kv.len())?;
                for (k, val) in kv.iter() {
                    encode_val(k, model_index, budget, depth + 1, out)?;
                    encode_val(val, model_index, budget, depth + 1, out)?;
                }
            }
        }
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            encode_val(&mat, model_index, budget, depth + 1, out)?;
        }
        Value::Lazy(l) => match &**l {
            Lazy::Interval(lo, hi) => {
                let (lo32, hi32) = interval_bounds(*lo, *hi, budget)?;
                out.push(INTERVAL_VALUE);
                out.extend_from_slice(&lo32.to_be_bytes());
                out.extend_from_slice(&hi32.to_be_bytes());
            }
            _ => {
                let xs = v.members(budget)?;
                // Writing a SetPredValue in TLC caches its listing.
                crate::value::fingerprinted(v)?;
                let len = budget.java_int(xs.len(), || {
                    Fault::eval("IOSerialize: set size exceeds 32 bits")
                })?;
                out.push(SET_ENUM_VALUE);
                out.extend_from_slice(&(-len).to_be_bytes());
                for x in xs.iter() {
                    encode_val(x, model_index, budget, depth + 1, out)?;
                }
            }
        },
    }
    Ok(())
}

/// TLC's ValueInputStream HandleTable keeps StringValue and UniqueString (record field names)
/// as distinct object types, so a DUMMY_VALUE back-reference in value position cannot resolve
/// to a field-name handle and vice versa.
enum HandleEntry {
    Val(Value),
    FieldName(crate::value::Atom),
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
    interner: &'a Interner,
    models: &'a [String],
    handles: Vec<Option<HandleEntry>>,
    budget: Budget<'a>,
}

impl<'a> Decoder<'a> {
    fn read_u8(&mut self) -> R<u8> {
        let b = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| Fault::eval("IODeserialize: unexpected end of stream"))?;
        self.pos += 1;
        Ok(b)
    }

    fn read_exact(&mut self, n: usize) -> R<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| Fault::eval("IODeserialize: unexpected end of stream"))?;
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_i16(&mut self) -> R<i16> {
        let b = self.read_exact(2)?;
        Ok(i16::from_be_bytes([b[0], b[1]]))
    }

    fn read_i32(&mut self) -> R<i32> {
        let b = self.read_exact(4)?;
        Ok(i32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_nat(&mut self) -> R<usize> {
        let hi = self.read_exact(2)?;
        let s = i16::from_be_bytes([hi[0], hi[1]]);
        if s >= 0 {
            Ok(s as usize)
        } else {
            let lo = self.read_exact(2)?;
            let neg = i32::from_be_bytes([hi[0], hi[1], lo[0], lo[1]]);
            let n = neg
                .checked_neg()
                .filter(|&v| v > 0x7FFF)
                .ok_or_else(|| Fault::eval(format!("IODeserialize: invalid nat {neg}")))?;
            Ok(n as usize)
        }
    }

    fn read_unique_string_body(&mut self) -> R<String> {
        let _tok = self.read_i32()?;
        let _var_loc = self.read_i32()?;
        let len = self.read_i32()?;
        if len < 0 {
            return Err(Fault::eval("IODeserialize: negative string length"));
        }
        let raw = self.read_exact(len as usize)?;
        // TLC's UniqueString.write emits one low byte per Java UTF-16 char (Latin-1).
        Ok(raw.iter().map(|&b| char::from(b)).collect())
    }

    fn alloc_handle(&mut self) -> usize {
        let idx = self.handles.len();
        self.handles.push(None);
        idx
    }

    fn read_value(&mut self, depth: usize) -> R<Value> {
        if depth > MAX_DEPTH {
            return Err(Fault::eval("IODeserialize: value nesting depth exceeded"));
        }
        self.budget.tick()?;
        let tag = self.read_u8()?;
        match tag {
            BOOL_VALUE => Ok(Value::Bool(self.read_u8()? != 0)),
            INT_VALUE => Ok(Value::Int(i64::from(self.read_i32()?))),
            STRING_VALUE => {
                // TLC's ValueInputStream registers ordinary StringValues in HandleTable just
                // like record field UniqueStrings, shifting subsequent handle indices.
                let h = self.alloc_handle();
                let s = self.read_unique_string_body()?;
                let val = Value::Str(self.interner.atom(&s));
                self.handles[h] = Some(HandleEntry::Val(val.clone()));
                Ok(val)
            }
            MODEL_VALUE => {
                let idx = self.read_i16()?;
                let name = self.models.get(idx as usize).ok_or_else(|| {
                    Fault::eval(format!("IODeserialize: unknown model value index {idx}"))
                })?;
                Ok(Value::Model(self.interner.atom(name)))
            }
            INTERVAL_VALUE => {
                let lo = i64::from(self.read_i32()?);
                let hi = i64::from(self.read_i32()?);
                Ok(Value::Lazy(LazySet::new(Lazy::Interval(lo, hi))))
            }
            SET_ENUM_VALUE => {
                let h = self.alloc_handle();
                let raw_len = self.read_i32()?;
                let len = raw_len.unsigned_abs() as usize;
                let mut xs = self.budget.vec(len)?;
                for _ in 0..len {
                    xs.push(self.read_value(depth + 1)?);
                }
                let val = Value::set_unsized(xs, self.budget, false)?;
                self.handles[h] = Some(HandleEntry::Val(val.clone()));
                Ok(val)
            }
            TUPLE_VALUE => {
                let h = self.alloc_handle();
                let len = self.read_nat()?;
                let mut xs = self.budget.vec(len)?;
                for _ in 0..len {
                    xs.push(self.read_value(depth + 1)?);
                }
                let val = Value::tuple(self.budget.items(xs)?);
                self.handles[h] = Some(HandleEntry::Val(val.clone()));
                Ok(val)
            }
            RECORD_VALUE => {
                let h = self.alloc_handle();
                let raw_len = self.read_i32()?;
                let len = raw_len.unsigned_abs() as usize;
                let mut fs = self.budget.vec(len)?;
                for _ in 0..len {
                    let ktag = self.read_u8()?;
                    let atom = match ktag {
                        STRING_VALUE => {
                            // Record field names register in TLC's stream HandleTable as
                            // UniqueStrings (distinct from StringValue handles).
                            let kh = self.alloc_handle();
                            let name = self.read_unique_string_body()?;
                            let a = self.interner.atom(&name);
                            self.handles[kh] = Some(HandleEntry::FieldName(a.clone()));
                            a
                        }
                        DUMMY_VALUE => {
                            let idx = self.read_nat()?;
                            match self.handles.get(idx).and_then(Option::as_ref) {
                                Some(HandleEntry::FieldName(a)) => a.clone(),
                                _ => {
                                    return Err(Fault::eval(format!(
                                        "IODeserialize: invalid field-name back-reference {idx}"
                                    )));
                                }
                            }
                        }
                        _ => {
                            return Err(Fault::eval(format!(
                                "IODeserialize: expected string field key, got tag {ktag}"
                            )));
                        }
                    };
                    let val = self.read_value(depth + 1)?;
                    fs.push((atom, val));
                }
                // TLC keeps the names in the order written; one marked normalized whose names
                // are out of order here never sorts, unlike any record the interpreter holds
                if raw_len >= 0 && !fs.is_sorted_by(|a, b| a.0 <= b.0) {
                    return Err(Fault::unsupported(
                        "IODeserialize of a record written as normalized whose names are not in TLC's order of them here",
                    ));
                }
                let val = if fs.is_empty() {
                    Value::empty_seq()
                } else {
                    Value::insertion_record(fs, self.budget)?
                };
                self.handles[h] = Some(HandleEntry::Val(val.clone()));
                Ok(val)
            }
            FCN_RCD_VALUE => {
                let h = self.alloc_handle();
                let len = self.read_nat()?;
                let flag = self.read_u8()?;
                let val = match flag {
                    0 => {
                        let lo = i64::from(self.read_i32()?);
                        let hi = i64::from(self.read_i32()?);
                        let mut kv = self.budget.vec(len)?;
                        for i in 0..len {
                            let k = Value::Int(lo + i as i64);
                            let v = self.read_value(depth + 1)?;
                            kv.push((k, v));
                        }
                        if lo == 1 && hi == len as i64 {
                            let items: Vec<Value> = kv.into_iter().map(|(_, v)| v).collect();
                            Value::Seq(self.budget.items(items)?, Dom::Interval)
                        } else {
                            Value::fun(kv, Dom::Interval, self.budget)?
                        }
                    }
                    1 | 2 => {
                        let mut kv = self.budget.vec(len)?;
                        for _ in 0..len {
                            let k = self.read_value(depth + 1)?;
                            let v = self.read_value(depth + 1)?;
                            kv.push((k, v));
                        }
                        Value::fun(kv, Dom::Listed, self.budget)?
                    }
                    _ => {
                        return Err(Fault::eval(format!(
                            "IODeserialize: unsupported function flag {flag}"
                        )));
                    }
                };
                self.handles[h] = Some(HandleEntry::Val(val.clone()));
                Ok(val)
            }
            DUMMY_VALUE => {
                let idx = self.read_nat()?;
                match self.handles.get(idx).and_then(Option::as_ref) {
                    Some(HandleEntry::Val(v)) => Ok(v.clone()),
                    _ => Err(Fault::eval(format!(
                        "IODeserialize: invalid back-reference {idx}"
                    ))),
                }
            }
            other => Err(Fault::eval(format!(
                "IODeserialize: unsupported TLC value tag {other}"
            ))),
        }
    }
}

// ---------------------------------------------------------------------------
// Pure-Rust RFC 1952 gzip + RFC 1951 deflate/inflate (no external crates)
// ---------------------------------------------------------------------------

fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

/// Wraps `raw` in a standard RFC 1952 gzip stream using RFC 1951 stored deflate blocks.
pub(crate) fn gzip_compress(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len() + 32);
    // RFC 1952 10-byte header: ID1, ID2, CM=8, FLG=0, MTIME=0, XFL=0, OS=255
    out.extend_from_slice(&[0x1f, 0x8b, 0x08, 0x00, 0, 0, 0, 0, 0x00, 0xff]);
    if raw.is_empty() {
        out.extend_from_slice(&[0x01, 0x00, 0x00, 0xff, 0xff]);
    } else {
        let chunks: Vec<&[u8]> = raw.chunks(65_535).collect();
        for (idx, chunk) in chunks.iter().enumerate() {
            let bfinal = u8::from(idx + 1 == chunks.len());
            out.push(bfinal); // BFINAL | BTYPE=00
            let len = chunk.len() as u16;
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&(!len).to_le_bytes());
            out.extend_from_slice(chunk);
        }
    }
    out.extend_from_slice(&crc32(raw).to_le_bytes());
    out.extend_from_slice(&(raw.len() as u32).to_le_bytes());
    out
}

/// Decompresses an RFC 1952 gzip stream (supporting stored, fixed, and dynamic Huffman deflate).
pub(crate) fn gzip_decompress(data: &[u8], budget: Budget<'_>) -> R<Vec<u8>> {
    if data.len() < 18 || data[0] != 0x1f || data[1] != 0x8b || data[2] != 8 {
        return Err(Fault::eval("IODeserialize: invalid gzip header"));
    }
    let flg = data[3];
    let mut pos = 10usize;
    if flg & 0x04 != 0 {
        // FEXTRA
        if pos + 2 > data.len() {
            return Err(Fault::eval("IODeserialize: truncated gzip extra field"));
        }
        let xlen = u16::from_le_bytes([data[pos], data[pos + 1]]) as usize;
        pos = pos
            .checked_add(2 + xlen)
            .filter(|&p| p <= data.len())
            .ok_or_else(|| Fault::eval("IODeserialize: truncated gzip extra field"))?;
    }
    if flg & 0x08 != 0 {
        // FNAME
        while pos < data.len() && data[pos] != 0 {
            pos += 1;
        }
        pos += 1;
    }
    if flg & 0x10 != 0 {
        // FCOMMENT
        while pos < data.len() && data[pos] != 0 {
            pos += 1;
        }
        pos += 1;
    }
    if flg & 0x02 != 0 {
        // FHCRC
        pos += 2;
    }
    if pos + 8 > data.len() {
        return Err(Fault::eval("IODeserialize: truncated gzip stream"));
    }
    let mut br = BitReader::new(&data[pos..data.len() - 8]);
    let mut out = Vec::new();
    inflate(&mut br, &mut out, budget)?;
    let trailer = &data[data.len() - 8..];
    let want_crc = u32::from_le_bytes([trailer[0], trailer[1], trailer[2], trailer[3]]);
    let want_len = u32::from_le_bytes([trailer[4], trailer[5], trailer[6], trailer[7]]);
    if crc32(&out) != want_crc || (out.len() as u32) != want_len {
        return Err(Fault::eval("IODeserialize: gzip checksum/length mismatch"));
    }
    Ok(out)
}

struct BitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_buf: u32,
    bit_cnt: u32,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            byte_pos: 0,
            bit_buf: 0,
            bit_cnt: 0,
        }
    }

    fn read_bits(&mut self, n: u32) -> R<u32> {
        while self.bit_cnt < n {
            let b = *self
                .data
                .get(self.byte_pos)
                .ok_or_else(|| Fault::eval("IODeserialize: truncated deflate stream"))?;
            self.byte_pos += 1;
            self.bit_buf |= u32::from(b) << self.bit_cnt;
            self.bit_cnt += 8;
        }
        let mask = (1u32 << n) - 1;
        let val = self.bit_buf & mask;
        self.bit_buf >>= n;
        self.bit_cnt -= n;
        Ok(val)
    }

    fn align_byte(&mut self) {
        self.bit_buf = 0;
        self.bit_cnt = 0;
    }

    fn read_u16_aligned(&mut self) -> R<u16> {
        if self.byte_pos + 2 > self.data.len() {
            return Err(Fault::eval("IODeserialize: truncated stored block"));
        }
        let v = u16::from_le_bytes([self.data[self.byte_pos], self.data[self.byte_pos + 1]]);
        self.byte_pos += 2;
        Ok(v)
    }
}

struct Huff {
    counts: [u16; 16],
    symbols: Vec<u16>,
}

impl Huff {
    fn build(lengths: &[u8]) -> R<Self> {
        let mut counts = [0u16; 16];
        for &l in lengths {
            if usize::from(l) >= counts.len() {
                return Err(Fault::eval("IODeserialize: invalid Huffman code length"));
            }
            if l > 0 {
                counts[usize::from(l)] += 1;
            }
        }
        let mut offsets = [0u16; 16];
        let mut sum = 0u16;
        for bits in 1..16 {
            offsets[bits] = sum;
            sum = sum
                .checked_add(counts[bits])
                .ok_or_else(|| Fault::eval("IODeserialize: Huffman table overflow"))?;
        }
        let mut symbols = vec![0u16; usize::from(sum)];
        for (sym, &l) in lengths.iter().enumerate() {
            if l > 0 {
                let idx = usize::from(offsets[usize::from(l)]);
                symbols[idx] = sym as u16;
                offsets[usize::from(l)] += 1;
            }
        }
        Ok(Self { counts, symbols })
    }

    fn decode(&self, br: &mut BitReader<'_>) -> R<u16> {
        let mut code = 0i32;
        let mut first = 0i32;
        let mut index = 0i32;
        for len in 1..16 {
            code |= br.read_bits(1)? as i32;
            let count = i32::from(self.counts[len]);
            if code - count < first {
                return Ok(self.symbols[(index + (code - first)) as usize]);
            }
            index += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err(Fault::eval("IODeserialize: invalid Huffman symbol"))
    }
}

fn inflate(br: &mut BitReader<'_>, out: &mut Vec<u8>, budget: Budget<'_>) -> R<()> {
    const LEN_BASE: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
        131, 163, 195, 227, 258,
    ];
    const LEN_EXTRA: [u32; 29] = [
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ];
    const DIST_BASE: [u16; 30] = [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
        2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ];
    const DIST_EXTRA: [u32; 30] = [
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
        13, 13,
    ];
    const CL_ORDER: [usize; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];

    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                br.align_byte();
                let len = br.read_u16_aligned()?;
                let nlen = br.read_u16_aligned()?;
                if len != !nlen {
                    return Err(Fault::eval("IODeserialize: corrupt stored deflate block"));
                }
                let n = usize::from(len);
                if br.byte_pos + n > br.data.len() {
                    return Err(Fault::eval("IODeserialize: truncated stored deflate block"));
                }
                for &b in &br.data[br.byte_pos..br.byte_pos + n] {
                    budget.push(out, b)?;
                }
                br.byte_pos += n;
            }
            1 | 2 => {
                let (lit_huff, dist_huff) = if btype == 1 {
                    let mut lit_lens = [0u8; 288];
                    lit_lens[..144].fill(8);
                    lit_lens[144..256].fill(9);
                    lit_lens[256..280].fill(7);
                    lit_lens[280..288].fill(8);
                    let dist_lens = [5u8; 32];
                    (Huff::build(&lit_lens)?, Huff::build(&dist_lens)?)
                } else {
                    let hlit = br.read_bits(5)? as usize + 257;
                    let hdist = br.read_bits(5)? as usize + 1;
                    let hclen = br.read_bits(4)? as usize + 4;
                    let mut cl_lens = [0u8; 19];
                    for i in 0..hclen {
                        cl_lens[CL_ORDER[i]] = br.read_bits(3)? as u8;
                    }
                    let cl_huff = Huff::build(&cl_lens)?;
                    let total = hlit + hdist;
                    let mut lens = Vec::with_capacity(total);
                    while lens.len() < total {
                        let sym = cl_huff.decode(br)?;
                        match sym {
                            0..=15 => lens.push(sym as u8),
                            16 => {
                                let prev = *lens.last().ok_or_else(|| {
                                    Fault::eval("IODeserialize: repeat with no previous length")
                                })?;
                                let rep = br.read_bits(2)? as usize + 3;
                                for _ in 0..rep {
                                    lens.push(prev);
                                }
                            }
                            17 => {
                                let rep = br.read_bits(3)? as usize + 3;
                                lens.resize(lens.len() + rep, 0);
                            }
                            18 => {
                                let rep = br.read_bits(7)? as usize + 11;
                                lens.resize(lens.len() + rep, 0);
                            }
                            _ => {
                                return Err(Fault::eval(
                                    "IODeserialize: invalid code length symbol",
                                ));
                            }
                        }
                    }
                    if lens.len() != total {
                        return Err(Fault::eval(
                            "IODeserialize: dynamic Huffman length mismatch",
                        ));
                    }
                    (Huff::build(&lens[..hlit])?, Huff::build(&lens[hlit..])?)
                };

                loop {
                    budget.tick()?;
                    let sym = lit_huff.decode(br)?;
                    match sym {
                        0..=255 => budget.push(out, sym as u8)?,
                        256 => break,
                        257..=285 => {
                            let idx = usize::from(sym - 257);
                            let length =
                                usize::from(LEN_BASE[idx]) + br.read_bits(LEN_EXTRA[idx])? as usize;
                            let dsym = dist_huff.decode(br)? as usize;
                            if dsym >= DIST_BASE.len() {
                                return Err(Fault::eval("IODeserialize: invalid distance symbol"));
                            }
                            let dist = usize::from(DIST_BASE[dsym])
                                + br.read_bits(DIST_EXTRA[dsym])? as usize;
                            if dist == 0 || dist > out.len() {
                                return Err(Fault::eval(
                                    "IODeserialize: distance past start of output",
                                ));
                            }
                            for _ in 0..length {
                                let b = out[out.len() - dist];
                                budget.push(out, b)?;
                            }
                        }
                        _ => {
                            return Err(Fault::eval(
                                "IODeserialize: invalid literal/length symbol",
                            ));
                        }
                    }
                }
            }
            _ => return Err(Fault::eval("IODeserialize: invalid deflate block type")),
        }
        if bfinal != 0 {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{Interner, Items};

    #[test]
    fn equal_records_and_functions_keep_their_binary_and_printed_forms() {
        let b = Budget::TLC32_TEST;
        let interner = Interner::with_order(["0".to_owned()]);
        let name = interner.atom("0");
        let rec = Value::rec(vec![(name.clone(), Value::Int(1))], b).unwrap();
        let fun = Value::fun(vec![(Value::Str(name), Value::Int(1))], Dom::Listed, b).unwrap();
        assert_eq!(rec, fun);
        assert!(!rec.identical(&fun));
        for (v, tag, text) in [
            (rec, RECORD_VALUE, "[0 |-> 1]"),
            (fun, FCN_RCD_VALUE, r#"("0" :> 1)"#),
        ] {
            let bytes = encode(&v, &|_| unreachable!(), false, b).unwrap();
            assert_eq!(bytes[0], tag);
            let got = decode(&bytes, false, &interner, &[], b).unwrap();
            assert!(got.identical(&v));
            assert_eq!(got.to_string(), text);
        }
    }

    #[test]
    fn binary_values_preserve_tuple_and_interval_function_forms() {
        let b = Budget::TLC32_TEST;
        let interner = Interner::with_order(Vec::<String>::new());
        for (form, tag) in [(Dom::Tuple, TUPLE_VALUE), (Dom::Interval, FCN_RCD_VALUE)] {
            let v = Value::Seq(Items::small(vec![Value::TRUE]), form);
            let bytes = encode(&v, &|_| unreachable!(), false, b).unwrap();
            assert_eq!(bytes[0], tag);
            let got = decode(&bytes, false, &interner, &[], b).unwrap();
            assert!(matches!(got, Value::Seq(xs, d) if d == form && xs[0] == Value::TRUE));
        }
    }

    #[test]
    fn round_trips_raw_and_gzip_values() {
        let interner = Interner::with_order(["a", "b", "hello", "m1"].map(String::from));
        let models = vec!["m1".to_string()];
        let mv_idx = |name: &str| models.iter().position(|m| m == name).unwrap_or(0);
        let b = Budget::TLC32_TEST;

        let val = Value::rec(
            vec![
                (interner.atom("a"), Value::Int(42)),
                (
                    interner.atom("b"),
                    Value::tuple(Items::small(vec![
                        Value::TRUE,
                        Value::Str(interner.atom("hello")),
                        Value::Model(interner.atom("m1")),
                        Value::set_sorted(Items::small(vec![Value::Int(1), Value::Int(2)])),
                    ])),
                ),
            ],
            b,
        )
        .unwrap();

        for compress in [false, true] {
            let bytes = encode(&val, &mv_idx, compress, b).unwrap();
            let got = decode(&bytes, compress, &interner, &models, b).unwrap();
            assert_eq!(got, val, "compress={compress}");
        }
    }

    #[test]
    fn decodes_tlc_emitted_back_reference_payload() {
        // Exact bytes produced by TLC's IOSerialize(LET S == {1, 2} IN <<S, S>>, ..., FALSE)
        let hex = "07000205fffffffe010000000101000000021a0001";
        let bytes: Vec<u8> = (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect();
        let interner = Interner::with_order(std::iter::empty::<String>());
        let b = Budget::TLC32_TEST;
        let got = decode(&bytes, false, &interner, &[], b).unwrap();
        let s = Value::set_sorted(Items::small(vec![Value::Int(1), Value::Int(2)]));
        let want = Value::tuple(Items::small(vec![s.clone(), s]));
        assert_eq!(got, want);
    }

    #[test]
    fn decodes_tlc_record_field_handles_large_nat_and_latin1() {
        // Exact bytes produced by TLC for <<[a |-> 1, b |-> 2], [a |-> 3, b |-> 4]>>
        let recs_hex = "07000204fffffffe030000016effffffff000000016101000000010300000172ffffffff0000000162010000000204fffffffe1a000201000000031a00030100000004";
        let bytes: Vec<u8> = (0..recs_hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&recs_hex[i..i + 2], 16).unwrap())
            .collect();
        let interner = Interner::with_order(["a", "b"].map(String::from));
        let b = Budget::TLC32_TEST;
        let got = decode(&bytes, false, &interner, &[], b).unwrap();
        let r1 = Value::rec(
            vec![
                (interner.atom("a"), Value::Int(1)),
                (interner.atom("b"), Value::Int(2)),
            ],
            b,
        )
        .unwrap();
        let r2 = Value::rec(
            vec![
                (interner.atom("a"), Value::Int(3)),
                (interner.atom("b"), Value::Int(4)),
            ],
            b,
        )
        .unwrap();
        assert_eq!(got, Value::tuple(Items::small(vec![r1, r2])));

        // Exact bytes produced by TLC for "café" (Latin-1 low byte 0xe9)
        let lat_hex = "03000002e4ffffffff00000004636166e9";
        let lat_bytes: Vec<u8> = (0..lat_hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&lat_hex[i..i + 2], 16).unwrap())
            .collect();
        let lat_val = decode(&lat_bytes, false, &interner, &[], b).unwrap();
        assert_eq!(lat_val, Value::Str(interner.atom("café")));

        // Large nat encoding matches TLC: 32768 -> ff ff 80 00 (-32768 BE i32)
        let mut buf = Vec::new();
        write_nat(b, &mut buf, 32767).unwrap();
        assert_eq!(buf, vec![0x7f, 0xff]);
        buf.clear();
        write_nat(b, &mut buf, 32768).unwrap();
        assert_eq!(buf, vec![0xff, 0xff, 0x80, 0x00]);
        let mut dec = Decoder {
            bytes: &buf,
            pos: 0,
            interner: &interner,
            models: &[],
            handles: Vec::new(),
            budget: b,
        };
        assert_eq!(dec.read_nat().unwrap(), 32768);

        // Exact bytes produced by TLC for <<"dup", [dup |-> 1], [dup |-> 2]> where the
        // ordinary string takes handle 1, record 1 takes handle 2, field "dup" takes handle 3,
        // and record 2 back-references handle 3 via DUMMY_VALUE (1a 00 03).
        let s1_hex = "0700030300000170ffffffff0000000364757004ffffffff0300000170ffffffff00000003647570010000000104ffffffff1a00030100000002";
        let s1_bytes: Vec<u8> = (0..s1_hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s1_hex[i..i + 2], 16).unwrap())
            .collect();
        let dup_i = Interner::with_order(["dup"].map(String::from));
        let s1_got = decode(&s1_bytes, false, &dup_i, &[], b).unwrap();
        let s1_want = Value::tuple(Items::small(vec![
            Value::Str(dup_i.atom("dup")),
            Value::rec(vec![(dup_i.atom("dup"), Value::Int(1))], b).unwrap(),
            Value::rec(vec![(dup_i.atom("dup"), Value::Int(2))], b).unwrap(),
        ]));
        assert_eq!(s1_got, s1_want);

        // Listed-domain function `1 :> 0` round-trips as FcnRcdValue preserving `Dom::Listed` (`{1}`)
        let listed_fn = Value::fun(vec![(Value::Int(1), Value::Int(0))], Dom::Listed, b).unwrap();
        assert!(matches!(listed_fn, Value::Seq(_, Dom::Listed)));
        let fn_bytes = encode(&listed_fn, &|_| 0, false, b).unwrap();
        assert_eq!(fn_bytes[0], FCN_RCD_VALUE);
        assert_eq!(fn_bytes[3], 1, "normalized listed FcnRcdValue uses flag 1");
        let fn_got = decode(&fn_bytes, false, &interner, &[], b).unwrap();
        assert!(matches!(fn_got, Value::Seq(_, Dom::Listed)));
    }
}
