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

use super::{
    mask,
    scalar::{self, Op, Wide},
};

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

    fn helper(self, op: Wide) -> String {
        let n = self.n;
        let suffix = match op {
            Wide::Convert(to) => {
                need(Helper::Conv { from: n, to });
                return scalar::register(format!("w{n}_to{to}"), Op::Wide(n, op));
            }
            Wide::And => "and",
            Wide::Or => "or",
            Wide::Not => "not",
            Wide::Shl => "shl",
            Wide::Shr => "shr",
        };
        need(Helper::Ops(n));
        scalar::register(format!("w{n}_{suffix}"), Op::Wide(n, op))
    }

    /// The bits a sequence in this carrier may grow to
    pub fn room(self) -> u32 {
        64 * self.n
    }

    pub fn ty(self) -> String {
        match self.n {
            1 => "u64".into(),
            2 => "u128".into(),
            n => format!("[u64; {n}]"),
        }
    }

    pub fn zero(self) -> String {
        match self.n {
            1 => "0u64".into(),
            2 => "0u128".into(),
            n => format!("[0u64; {n}]"),
        }
    }

    /// Guard the element before widening so the shift never needs a statement in a select arm
    pub(super) fn guarded_element(self, guard: &str, raw: &str) -> String {
        self.up(&format!("(if {guard} {{ {raw} }} else {{ 0u64 }})"))
    }

    /// `e`, a u64, in this carrier
    pub fn up(self, e: &str) -> String {
        match self.n {
            1 => e.to_string(),
            2 => format!("(({e}) as u128)"),
            n => {
                let mut ws = vec![format!("({e})")];
                ws.extend((1..n).map(|_| "0u64".to_string()));
                format!("[{}]", ws.join(", "))
            }
        }
    }

    /// The low 64 bits of `e`, of this carrier, as a u64
    pub fn down(self, e: &str) -> String {
        match self.n {
            1 => e.to_string(),
            2 => format!("(({e}) as u64)"),
            _ => format!("({e})[0]"),
        }
    }

    /// The low `bits` bits of `e`, at most 64, as a u64
    pub fn low(self, e: &str, bits: u32) -> String {
        let m = mask(bits);
        match self.n {
            1 => format!("{e} & {m:#x}"),
            2 => format!("((({e}) & {m:#x}) as u64)"),
            _ => format!("(({e})[0] & {m:#x})"),
        }
    }

    /// The `width` bits of `e` from bit `at`, at most 64, as a u64
    pub fn field(self, e: &str, at: u32, width: u32) -> String {
        let m = mask(width);
        if !self.big() {
            return self.down(&format!("({e} >> {at}) & {m:#x}"));
        }
        let (i, off) = (at / 64, at % 64);
        if off + width <= 64 || i + 1 >= self.n {
            format!("((({e})[{i}] >> {off}) & {m:#x})")
        } else {
            format!(
                "(((({e})[{i}] >> {off}) | (({e})[{}] << {})) & {m:#x})",
                i + 1,
                64 - off
            )
        }
    }

    /// The `width` bits of `e` from bit `at`, a u32 expression, as a u64
    pub fn field_dyn(self, e: &str, at: &str, width: u32) -> String {
        let m = mask(width);
        if !self.big() {
            return self.down(&format!("{e}.wrapping_shr({at}) & {m:#x}"));
        }
        format!("({}({e}, {at})[0] & {m:#x})", self.helper(Wide::Shr))
    }

    /// The low `width` bits set, as a literal of this carrier
    pub fn mask(self, width: u32) -> String {
        match self.n {
            1 => format!("{:#x}", mask(width)),
            2 => {
                let m = if width >= 128 {
                    u128::MAX
                } else {
                    (1u128 << width) - 1
                };
                format!("{m:#x}")
            }
            n => self.words(n, |i| mask(width.saturating_sub(64 * i).min(64))),
        }
    }

    /// Every bit but the low `width` set, as a literal of this carrier
    pub fn not_mask(self, width: u32) -> String {
        match self.n {
            1 | 2 => format!("!{}", self.mask(width)),
            n => self.words(n, |i| !mask(width.saturating_sub(64 * i).min(64))),
        }
    }

    fn words(self, n: u32, f: impl Fn(u32) -> u64) -> String {
        let ws: Vec<String> = (0..n).map(|i| format!("{:#x}u64", f(i))).collect();
        format!("[{}]", ws.join(", "))
    }

    /// The literal `n`, a u64, in this carrier
    pub fn lit(self, n: impl std::fmt::Display) -> String {
        match self.n {
            1 | 2 => format!("{n}{}", self.ty()),
            _ => self.up(&format!("{n}u64")),
        }
    }

    pub fn and(self, a: &str, b: &str) -> String {
        if self.big() {
            format!("{}({a}, {b})", self.helper(Wide::And))
        } else {
            format!("({a} & {b})")
        }
    }

    pub fn or(self, a: &str, b: &str) -> String {
        if self.big() {
            format!("{}({a}, {b})", self.helper(Wide::Or))
        } else {
            format!("({a} | {b})")
        }
    }

    /// Every bit of `e` flipped; `e` binds as tightly as a call
    pub fn not(self, e: &str) -> String {
        if self.big() {
            format!("{}({e})", self.helper(Wide::Not))
        } else {
            format!("!{e}")
        }
    }

    /// Every part OR-ed together, the zero of this carrier for none
    pub fn or_all(self, parts: &[String]) -> String {
        match parts {
            [] => self.zero(),
            [one] => one.clone(),
            _ if !self.big() => format!("({})", parts.join(" | ")),
            [first, rest @ ..] => rest.iter().fold(first.clone(), |acc, p| self.or(&acc, p)),
        }
    }

    /// `e` shifted left by the constant `k`, which stays inside the carrier
    pub fn shl(self, e: &str, k: u32) -> String {
        if self.big() {
            format!("{}({e}, {k})", self.helper(Wide::Shl))
        } else {
            format!("({e} << {k})")
        }
    }

    /// `e` shifted right by the constant `k`, which stays inside the carrier
    pub fn shr(self, e: &str, k: u32) -> String {
        if self.big() {
            format!("{}({e}, {k})", self.helper(Wide::Shr))
        } else {
            format!("({e} >> {k})")
        }
    }

    /// `e` shifted left by `s`, a u32 expression; past a u64 or u128 the shift wraps as
    /// `wrapping_shl` does, and past a wider carrier it leaves nothing
    pub fn shl_dyn(self, e: &str, s: &str) -> String {
        if self.big() {
            format!("{}({e}, {s})", self.helper(Wide::Shl))
        } else {
            format!("{e}.wrapping_shl({s})")
        }
    }

    /// `e` shifted right by `s`, a u32 expression, as `shl_dyn` shifts left
    pub fn shr_dyn(self, e: &str, s: &str) -> String {
        if self.big() {
            format!("{}({e}, {s})", self.helper(Wide::Shr))
        } else {
            format!("{e}.wrapping_shr({s})")
        }
    }

    /// The low `bits` bits set, for `bits` a u32 expression that may reach the carrier's
    /// width
    pub fn mask_dyn(self, bits: &str) -> String {
        if self.big() {
            let n = self.n;
            let not = self.helper(Wide::Not);
            let shl = self.helper(Wide::Shl);
            format!("{not}({shl}([u64::MAX; {n}], {bits}))")
        } else {
            let (t, room) = (self.ty(), self.room());
            format!("(if {bits} >= {room} {{ {t}::MAX }} else {{ (1{t} << {bits}) - 1 }})")
        }
    }

    /// `e`, held in carrier `from`, in carrier `to`; narrowing keeps the low words, which
    /// hold all of a value that fits `to`
    pub fn conv(from: Word, to: Word, e: &str) -> String {
        match (from.n, to.n) {
            (f, t) if f == t => e.to_string(),
            (1, _) => to.up(e),
            (_, 1) => from.down(e),
            (_, t) => format!("{}({e})", from.helper(Wide::Convert(t))),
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
        assert_eq!(w.shl("x", 70), "w3_shl(x, 70)");
        assert_eq!(Word::conv(Word { n: 2 }, w, "y"), "w2_to3(y)");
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
            "[0xffffffffffffffffu64, 0xffffffffffffffffu64, 0x3u64]"
        );
        assert_eq!(
            w.field("c", 60, 8),
            "((((c)[0] >> 60) | ((c)[1] << 4)) & 0xff)"
        );
        assert!(names().contains(&"w3_shr".to_string()));
        reset();
        assert!(names().is_empty());
    }
}
