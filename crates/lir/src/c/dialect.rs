//! [`Dialect`]: the spellings, limits and helpers MSL and CUDA C++ differ in

use super::R;
use super::guard::TRAP;
use crate::gpu::IntegerLimit;
use crate::ir::{Int, Ty};

/// The language the emitter writes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dialect {
    /// Metal Shading Language, for metal/msl/bfs.metal; its 128-bit integers are the
    /// prelude's two-word `ws_u128` and `ws_i128`
    Msl,
    /// CUDA C++ for NVRTC; the same text compiles as host C++ under `WS_HOST`, where the
    /// prelude's `WS_FN` and `WS_CONST` drop the device qualifiers
    Cuda,
}

impl Dialect {
    /// Widest integer the dialect's compiler accepts on this platform, the one owner of that
    /// limit for the lowering, the options NVRTC takes and what it is asked to compile. NVRTC
    /// has `__int128` only where the host's C++ does, which MSVC on Windows does not
    pub const fn integer_limit(self) -> IntegerLimit {
        match self {
            Self::Cuda if cfg!(windows) => IntegerLimit::Bits64,
            Self::Cuda | Self::Msl => IntegerLimit::Bits128,
        }
    }

    /// The GPU backend that compiles this dialect
    pub fn backend(self) -> &'static str {
        match self {
            Dialect::Msl => "Metal",
            Dialect::Cuda => "CUDA",
        }
    }
}

impl Dialect {
    pub(super) fn int(self, i: Int) -> R<&'static str> {
        Ok(match (self, i) {
            (Dialect::Msl, Int::I8) => "char",
            (Dialect::Msl, Int::I16) => "short",
            (Dialect::Msl, Int::I32) => "int",
            (Dialect::Msl, Int::I64) => "long",
            (Dialect::Msl, Int::U8) => "uchar",
            (Dialect::Msl, Int::U16) => "ushort",
            (Dialect::Msl, Int::U32) => "uint",
            (Dialect::Msl, Int::U64) => "ulong",
            (Dialect::Msl, Int::I128) => "ws_i128",
            (Dialect::Msl, Int::U128) => "ws_u128",
            (Dialect::Cuda, Int::I8) => "ws_i8",
            (Dialect::Cuda, Int::I16) => "ws_i16",
            (Dialect::Cuda, Int::I32) => "ws_i32",
            (Dialect::Cuda, Int::I64) => "ws_i64",
            (Dialect::Cuda, Int::I128) => "ws_i128",
            (Dialect::Cuda, Int::U8) => "ws_u8",
            (Dialect::Cuda, Int::U16) => "ws_u16",
            (Dialect::Cuda, Int::U32) => "ws_u32",
            (Dialect::Cuda, Int::U64) => "ws_u64",
            (Dialect::Cuda, Int::U128) => "ws_u128",
        })
    }

    /// The qualifier of a reference to a function's own memory
    pub(super) fn thread(self) -> &'static str {
        match self {
            Dialect::Msl => "thread ",
            Dialect::Cuda => "",
        }
    }

    /// How a function is declared
    pub(super) fn func(self) -> &'static str {
        match self {
            Dialect::Msl => "inline",
            Dialect::Cuda => "WS_FN",
        }
    }

    /// How a program-scope constant is declared
    pub(super) fn constant(self) -> &'static str {
        match self {
            Dialect::Msl => "constant",
            Dialect::Cuda => "WS_CONST",
        }
    }

    pub(super) fn array(self, elem: &str, n: u64) -> String {
        // a zero-length C array cannot bind a reference, even for a comparison
        let n = n.max(1);
        match self {
            Dialect::Msl => format!("array<{elem}, {n}>"),
            Dialect::Cuda => format!("ws_array<{elem}, {n}>"),
        }
    }

    /// An array value from its elements
    pub(super) fn array_lit(self, ty: &str, parts: &[String]) -> String {
        match self {
            Dialect::Msl => format!("{ty}{{{}}}", parts.join(", ")),
            // ws_array is a struct around a C array
            Dialect::Cuda => format!("{ty}{{{{{}}}}}", parts.join(", ")),
        }
    }

    pub(super) fn cast(self, ty: &str, code: &str) -> String {
        match self {
            Dialect::Msl => format!("{ty}({code})"),
            Dialect::Cuda => format!("(({ty})({code}))"),
        }
    }

    /// `c`, an integer of type `from`, cast to another integer type `to`. MSL's 128-bit struct
    /// widens through a 64-bit value of the source's signedness, which the prelude zero- or
    /// sign-extends, and narrows by its low half, which C++'s own conversion truncates
    pub(super) fn int_cast(self, from: Int, to: Int, c: &str) -> R<String> {
        let name = self.int(to)?;
        if self == Dialect::Cuda || (from.bits() < 128 && to.bits() < 128) {
            return Ok(self.cast(name, c));
        }
        Ok(if to.bits() < 128 {
            self.cast(name, &format!("ws_lo({c})"))
        } else if from.bits() == 128 {
            format!("{name}_of({c})")
        } else {
            let via = if from.signed() { "long" } else { "ulong" };
            format!("{name}_of({})", self.cast(via, c))
        })
    }

    /// The parameter by which every function takes the trap flag, in MSL alone
    pub(super) fn trap_param(self) -> Option<String> {
        match self {
            Dialect::Msl => Some(format!("thread uint& {TRAP}")),
            Dialect::Cuda => None,
        }
    }

    /// The argument that passes the trap flag on
    pub(super) fn trap_arg(self) -> Option<String> {
        match self {
            Dialect::Msl => Some(TRAP.into()),
            Dialect::Cuda => None,
        }
    }

    /// The statement that traps. MSL's only marks the trap, so a return follows it
    pub(super) fn trap(self) -> String {
        match self {
            Dialect::Msl => format!("{TRAP} = 1u;"),
            Dialect::Cuda => format!("{TRAP}();"),
        }
    }

    /// Whether `t` is an integer of 64-bit words, whose equality MSL takes by `module.rs`'s `word_equality`
    pub(super) fn by_halves(self, t: &Ty) -> bool {
        self == Dialect::Msl && t.int().is_some_and(|i| i.bits() >= 64)
    }

    /// The test that `a` and `b`, scalars of type `t`, are equal
    pub(super) fn equal(self, t: &Ty, a: &str, b: &str) -> String {
        if self.by_halves(t) {
            format!("ws_eq({a}, {b})")
        } else {
            format!("({a} == {b})")
        }
    }

    /// The test that `a` and `b`, scalars of type `t`, differ
    pub(super) fn unequal(self, t: &Ty, a: &str, b: &str) -> String {
        if self.by_halves(t) {
            format!("(!ws_eq({a}, {b}))")
        } else {
            format!("({a} != {b})")
        }
    }

    pub(super) fn min_max(self, max: bool) -> &'static str {
        match (self, max) {
            (Dialect::Msl, false) => "min",
            (Dialect::Msl, true) => "max",
            (Dialect::Cuda, false) => "ws_min",
            (Dialect::Cuda, true) => "ws_max",
        }
    }

    /// `v` as a literal of type `i`, `v` in range (u128 above i128::MAX as its twin)
    pub(super) fn lit(self, i: Int, v: i128) -> R<String> {
        let name = self.int(i)?;
        if !i.holds(v) && !(i == Int::U128 && v < 0) {
            return Err(format!("literal {v} is out of range for {i:?}"));
        }
        let (l, ul) = match self {
            Dialect::Msl => ("l", "ul"),
            Dialect::Cuda => ("ll", "ull"),
        };
        Ok(match i {
            Int::U64 => format!("{v}{ul}"),
            Int::U32 => format!("{v}u"),
            Int::U8 | Int::U16 => self.cast(name, &format!("{v}u")),
            // the most negative value has no positive literal to negate
            Int::I64 if v == i.min() => format!("(-9223372036854775807{l} - 1{l})"),
            Int::I64 => format!("{v}{l}"),
            Int::I32 if v == i.min() => "(-2147483647 - 1)".into(),
            Int::I32 => format!("{v}"),
            Int::I8 | Int::I16 => self.cast(name, &v.to_string()),
            // MSL's 128-bit integers are the prelude's structs, built from their halves
            Int::U128 | Int::I128 if self == Dialect::Msl => {
                let bits = v as u128;
                format!("{name}({}ul, {}ul)", bits as u64, (bits >> 64) as u64)
            }
            // C has no 128-bit literals: build one from its 64-bit halves
            Int::U128 | Int::I128 => {
                let bits = v as u128;
                let (hi, lo) = ((bits >> 64) as u64, bits as u64);
                let wide = if hi == 0 {
                    format!("((ws_u128){lo}{ul})")
                } else {
                    format!("((((ws_u128){hi}{ul}) << 64) | (ws_u128){lo}{ul})")
                };
                if i == Int::I128 {
                    format!("((ws_i128){wide})")
                } else {
                    wide
                }
            }
        })
    }
}
