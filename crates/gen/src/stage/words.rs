//! The Rust value a packed sequence lives in, and the code that works on it
//!
//! A sequence of one word is a u64 and one of two words a u128, which every backend
//! handles natively. A wider one is a `[u64; n]`, low word first, whose operations are
//! calls to helper functions the model defines (`w3_shl`, `w3_to2`, ...): each staging
//! records the helpers it uses, its model owns them, and the generated file defines exactly
//! those and the ones its emission adds

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write;

use crate::ty::Ty;

use super::{BinOp, Int, Root, mask, operand::Wide};

/// A group of helpers the generated model defines
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Helper {
    /// Bitwise and shift operations on `[u64; n]`
    Ops(u32),
    /// A conversion from a carrier of `from` words to one of `to` words, keeping the low
    /// words; one side has at least three words
    Conv { from: u32, to: u32 },
}

/// The helpers one model's code calls: what its staging recorded, owned by the model so a
/// later generation that fails cannot take them from it
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Helpers(BTreeSet<Helper>);

thread_local! {
    /// The helpers the staging or emission running on this thread calls
    static USED: RefCell<BTreeSet<Helper>> = const { RefCell::new(BTreeSet::new()) };
}

fn need(h: Helper) {
    USED.with(|u| {
        u.borrow_mut().insert(h);
    });
}

/// Starts a staging with no helpers used
pub fn reset() {
    USED.with(|u| u.borrow_mut().clear());
}

/// The helpers the staging that just ran used, for its model to own
pub fn take() -> Helpers {
    Helpers(USED.with(|u| std::mem::take(&mut *u.borrow_mut())))
}

/// Runs `f`, the emission of a model whose staging used `staged`, with those helpers as the
/// ones in use, so `names` and `source` inside it list them and the ones `f` adds
pub fn emitting<T>(staged: &Helpers, f: impl FnOnce() -> T) -> T {
    let was = USED.with(|u| u.replace(staged.0.clone()));
    let r = f();
    USED.with(|u| u.replace(was));
    r
}

/// The names of the helpers in use, for a module that imports them
pub fn names() -> Vec<String> {
    USED.with(|u| {
        u.borrow()
            .iter()
            .flat_map(|h| match *h {
                Helper::Ops(n) => ["and", "or", "not", "shl", "shr"]
                    .iter()
                    .map(|op| format!("w{n}_{op}"))
                    .collect::<Vec<_>>(),
                Helper::Conv { from, to } => vec![format!("w{from}_to{to}")],
            })
            .collect()
    })
}

/// The Rust source of the helpers in use
pub fn source() -> String {
    let mut o = String::new();
    USED.with(|u| {
        for h in u.borrow().iter() {
            match *h {
                Helper::Ops(n) => ops(n, &mut o),
                Helper::Conv { from, to } => conv(from, to, &mut o),
            }
        }
    });
    o
}

/// Word `i` of carrier `x` of `n` words, as a u64
fn word_of(n: u32, x: &str, i: u32) -> String {
    match n {
        1 if i == 0 => x.to_string(),
        2 if i == 0 => format!("({x} as u64)"),
        2 if i == 1 => format!("(({x} >> 64) as u64)"),
        _ if i < n => format!("{x}[{i}]"),
        _ => "0u64".into(),
    }
}

/// A carrier of `n` words from its words, low first
fn from_words(n: u32, ws: &[String]) -> String {
    match n {
        1 => ws[0].clone(),
        2 => format!("(({} as u128) | (({} as u128) << 64))", ws[0], ws[1]),
        _ => format!("[{}]", ws.join(", ")),
    }
}

fn ops(n: u32, o: &mut String) {
    let t = Word { n }.ty();
    let each = |f: &dyn Fn(u32) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    writeln!(
        o,
        "fn w{n}_and(a: {t}, b: {t}) -> {t} {{ [{}] }}",
        each(&|i| format!("a[{i}] & b[{i}]"))
    )
    .unwrap();
    writeln!(
        o,
        "fn w{n}_or(a: {t}, b: {t}) -> {t} {{ [{}] }}",
        each(&|i| format!("a[{i}] | b[{i}]"))
    )
    .unwrap();
    writeln!(
        o,
        "fn w{n}_not(a: {t}) -> {t} {{ [{}] }}",
        each(&|i| format!("!a[{i}]"))
    )
    .unwrap();
    // whole words move by each set bit of s / 64, then bits move by s % 64; a shift of
    // the carrier's width or more leaves nothing, as no index past it holds bits
    for (name, left) in [("shl", true), ("shr", false)] {
        writeln!(
            o,
            "fn w{n}_{name}(a: {t}, s: u32) -> {t} {{ if s >= {} {{ [0u64; {n}] }} else {{ let q = s / 64; let r = s % 64;",
            64 * n
        )
        .unwrap();
        let mut d = 1;
        while d < n {
            let moved = each(&|i| {
                if left && i >= d {
                    format!("a[{}]", i - d)
                } else if !left && i + d < n {
                    format!("a[{}]", i + d)
                } else {
                    "0u64".into()
                }
            });
            writeln!(o, " let a = if q & {d} != 0 {{ [{moved}] }} else {{ a }};").unwrap();
            d *= 2;
        }
        // `(x >> 1) >> (63 - r)` is `x >> (64 - r)` without a shift by 64 where r is 0
        let bits = each(&|i| {
            if left {
                if i == 0 {
                    "a[0] << r".into()
                } else {
                    format!("(a[{i}] << r) | ((a[{}] >> 1) >> (63 - r))", i - 1)
                }
            } else if i + 1 == n {
                format!("a[{i}] >> r")
            } else {
                format!("(a[{i}] >> r) | ((a[{}] << 1) << (63 - r))", i + 1)
            }
        });
        writeln!(o, " [{bits}] }} }}").unwrap();
    }
}

fn conv(from: u32, to: u32, o: &mut String) {
    let (ft, tt) = (Word { n: from }.ty(), Word { n: to }.ty());
    let ws: Vec<String> = (0..to).map(|i| word_of(from, "x", i)).collect();
    writeln!(
        o,
        "fn w{from}_to{to}(x: {ft}) -> {tt} {{ {} }}",
        from_words(to, &ws)
    )
    .unwrap();
}

/// The Rust value a packed sequence lives in: `n` 64-bit words, as a u64 for one, a u128
/// for two, and a `[u64; n]` past that
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word {
    n: u32,
}

impl Word {
    /// The carrier of a value of type `t`: only a sequence spans more than one word
    pub fn of(t: &Ty) -> Word {
        let n = match t {
            Ty::Seq { .. } => t.width().map_or(1, |w| w.div_ceil(64).max(1)),
            _ => 1,
        };
        Word { n }
    }

    fn big(self) -> bool {
        self.n > 2
    }

    pub(super) fn helper(n: u32, op: Wide) -> String {
        let suffix = match op {
            Wide::Convert(to) => {
                need(Helper::Conv { from: n, to });
                return format!("w{n}_to{to}");
            }
            Wide::And => "and",
            Wide::Or => "or",
            Wide::Not => "not",
            Wide::Shl => "shl",
            Wide::Shr => "shr",
        };
        need(Helper::Ops(n));
        format!("w{n}_{suffix}")
    }

    /// The bits a sequence in this carrier may grow to
    pub fn room(self) -> u32 {
        64 * self.n
    }

    /// The binding type of this carrier
    pub fn ty(self) -> super::BindTy {
        match self.n {
            1 => super::BindTy::U64,
            2 => super::BindTy::Int(Int::U128),
            n => super::BindTy::Words(n as usize),
        }
    }

    /// Zero in this carrier
    pub fn zero(self) -> Root {
        self.lit(0)
    }
    /// Guard the element before widening so a missing element contributes no bits
    pub(super) fn guarded_element(self, guard: &Root, raw: &Root) -> Root {
        self.up(&guard.select(raw, Root::u64(0)))
    }
    /// A u64 extended to this carrier
    pub fn up(self, e: &Root) -> Root {
        match self.n {
            1 => e.clone(),
            2 => e.cast(Int::U128),
            n => {
                let mut ws = vec![Root::u64(0); n as usize];
                ws[0] = e.clone();
                Root::array(ws)
            }
        }
    }
    /// The low word as a u64
    pub fn down(self, e: &Root) -> Root {
        match self.n {
            1 => e.clone(),
            2 => e.cast(Int::U64),
            _ => e.index(0),
        }
    }
    /// The low `bits` bits, at most 64, as a u64
    pub fn low(self, e: &Root, bits: u32) -> Root {
        self.down(e).binary(BinOp::BitAnd, mask(bits))
    }
    /// The `width` bits from position `at`, at most 64, as a u64
    pub fn field(self, e: &Root, at: u32, width: u32) -> Root {
        if !self.big() {
            return self.low(&self.shr(e, at), width);
        }
        let (i, off) = (at / 64, at % 64);
        let mut value = e.index(i).binary(BinOp::Shr, off);
        if off + width > 64 && i + 1 < self.n {
            value = value.binary(BinOp::BitOr, e.index(i + 1).binary(BinOp::Shl, 64 - off))
        }
        value.binary(BinOp::BitAnd, mask(width))
    }
    /// A field at a runtime u32 offset, returned as a u64
    pub fn field_dyn(self, e: &Root, at: &Root, width: u32) -> Root {
        self.low(&self.shr_dyn(e, at), width)
    }
    /// A mask with the low `width` bits set
    pub fn mask(self, width: u32) -> Root {
        match self.n {
            1 => Root::u64(mask(width)),
            2 => Root::u128(if width >= 128 {
                u128::MAX
            } else {
                (1u128 << width) - 1
            }),
            n => Root::array(
                (0..n)
                    .map(|i| Root::u64(mask(width.saturating_sub(64 * i).min(64))))
                    .collect(),
            ),
        }
    }
    /// A mask with all but the low `width` bits set
    pub fn not_mask(self, width: u32) -> Root {
        self.not(&self.mask(width))
    }
    /// A u64 literal in this carrier
    pub fn lit(self, n: u64) -> Root {
        match self.n {
            1 => Root::u64(n),
            2 => Root::u128(n.into()),
            _ => self.up(&Root::u64(n)),
        }
    }
    /// The bits set in both operands
    pub fn and(self, a: &Root, b: &Root) -> Root {
        if self.big() {
            a.wide(self.n, Wide::And, Some(b))
        } else {
            a.binary(BinOp::BitAnd, b)
        }
    }
    /// The bits set in either operand
    pub fn or(self, a: &Root, b: &Root) -> Root {
        if self.big() {
            a.wide(self.n, Wide::Or, Some(b))
        } else {
            a.binary(BinOp::BitOr, b)
        }
    }
    /// The complement across the entire carrier
    pub fn not(self, e: &Root) -> Root {
        if self.big() {
            e.wide(self.n, Wide::Not, None)
        } else {
            e.not()
        }
    }
    /// The union of all parts, or zero for an empty list
    pub fn or_all(self, parts: &[Root]) -> Root {
        match parts {
            [] => self.zero(),
            [one] => one.clone(),
            _ => {
                let (left, right) = parts.split_at(parts.len() / 2);
                self.or(&self.or_all(left), &self.or_all(right))
            }
        }
    }
    /// Shift left by a constant within the carrier width
    pub fn shl(self, e: &Root, k: u32) -> Root {
        if self.big() {
            self.shl_dyn(e, &k.into())
        } else {
            e.binary(BinOp::Shl, k)
        }
    }
    /// Shift right by a constant within the carrier width
    pub fn shr(self, e: &Root, k: u32) -> Root {
        if self.big() {
            self.shr_dyn(e, &k.into())
        } else {
            e.binary(BinOp::Shr, k)
        }
    }
    /// Shift left by a runtime u32 count. Counts at or above the width wrap for u64
    /// and u128 and give zero for wider carriers
    pub fn shl_dyn(self, e: &Root, s: &Root) -> Root {
        if self.big() {
            e.wide(self.n, Wide::Shl, Some(s))
        } else {
            e.wrapping_shl(s)
        }
    }
    /// Shift right with the same count rules as `shl_dyn`
    pub fn shr_dyn(self, e: &Root, s: &Root) -> Root {
        if self.big() {
            e.wide(self.n, Wide::Shr, Some(s))
        } else {
            e.wrapping_shr(s)
        }
    }
    /// Set the low `bits` bits. The runtime count may equal the carrier width
    pub fn mask_dyn(self, bits: &Root) -> Root {
        if self.big() {
            self.not(&self.shl_dyn(&Root::u64(u64::MAX).fill(self.n), bits))
        } else {
            bits.binary(BinOp::Ge, self.room()).select(
                self.mask(self.room()),
                self.lit(1).binary(BinOp::Shl, bits).binary(BinOp::Sub, 1),
            )
        }
    }
    /// Convert between carriers, keeping the low words when narrowing
    pub fn conv(from: Word, to: Word, e: &Root) -> Root {
        match (from.n, to.n) {
            (f, t) if f == t => e.clone(),
            (1, _) => to.up(e),
            (_, 1) => from.down(e),
            (_, t) => e.wide(from.n, Wide::Convert(t), None),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helpers_spell_each_word_and_shift() {
        reset();
        let w = Word { n: 3 };
        let x = Root::local(super::super::operand::Binding::Family);
        assert_eq!(w.shl(&x, 70), "w3_shl(it, 70)");
        assert_eq!(Word::conv(Word { n: 2 }, w, &x), "w2_to3(it)");
        let src = source();
        assert!(
            src.contains("fn w3_and(a: [u64; 3], b: [u64; 3]) -> [u64; 3] { [a[0] & b[0], a[1] & b[1], a[2] & b[2]] }"),
            "{src}"
        );
        assert!(
            src.contains("let a = if q & 2 != 0 { [0u64, 0u64, a[0]] } else { a };"),
            "{src}"
        );
        assert!(
            src.contains(
                "fn w2_to3(x: u128) -> [u64; 3] { [(x as u64), ((x >> 64) as u64), 0u64] }"
            ),
            "{src}"
        );
        assert_eq!(
            w.mask(130),
            "[18446744073709551615u64, 18446744073709551615u64, 3u64]"
        );
        assert_eq!(
            w.field(&x, 60, 8),
            "(((it[0 as usize] >> 60) | (it[1 as usize] << 4)) & 255)"
        );
        assert!(names().contains(&"w3_shr".to_string()));
        reset();
        assert!(names().is_empty());
    }
}
