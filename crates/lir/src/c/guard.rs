//! The checked helpers for what traps in Rust and is undefined in C++

use super::R;
use super::dialect::Dialect;
use crate::analysis::{Division, DivisionOp};
use crate::ir::{Int, Ty};

/// The flag a trap sets, which every function takes
pub(super) const TRAP: &str = "ws_trap";

/// The statement that traps. It only marks the trap, so a return follows it
pub(super) fn trap_stmt() -> String {
    format!("{TRAP} = 1u;")
}

/// An operation undefined in C++ for some operands, emitted as a helper function that traps on
/// those and does the operation on the rest
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Guard {
    /// `i` as a 64-bit index into an array of `n`, for `i` of this type
    Index(Int),
    Divide(Division),
}

impl Guard {
    fn name(self) -> String {
        match self {
            Self::Index(i) => format!("ws_index_{}", i.rust_name()),
            Self::Divide(Division { op, int }) => {
                let op = match op {
                    DivisionOp::Div => "div",
                    DivisionOp::Rem => "rem",
                    DivisionOp::DivEuclid => "div_euclid",
                    DivisionOp::RemEuclid => "rem_euclid",
                };
                format!("ws_checked_{op}_{}", int.rust_name())
            }
        }
    }

    pub(super) fn call(self, args: &[&str]) -> String {
        let mut args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        args.push(TRAP.into());
        format!("{}({})", self.name(), args.join(", "))
    }

    pub(super) fn define(self, d: Dialect) -> R<String> {
        let u64_ = d.int(Int::U64)?;
        let (ret, params, bad, value) = match self {
            Self::Index(i) => {
                // sign extension puts a negative index past every length
                let wide = if i.bits() == 128 { Int::U128 } else { Int::U64 };
                let (at, len) = (
                    if i == wide {
                        "i".into()
                    } else {
                        d.int_cast(i, wide, "i")?
                    },
                    if wide == Int::U64 {
                        "n".into()
                    } else {
                        d.int_cast(Int::U64, wide, "n")?
                    },
                );
                let value = if i == Int::U64 {
                    "i".into()
                } else {
                    d.int_cast(i, Int::U64, "i")?
                };
                let params = format!("{} i, {u64_} n", d.int(i)?);
                (Int::U64, params, format!("{at} >= {len}"), value)
            }
            Self::Divide(division) => {
                let i = division.int;
                let t = d.int(i)?;
                let ty = Ty::Int(i);
                let bad = division
                    .trap_tests()
                    .map(|test| {
                        let divisor = d.equal(&ty, "b", &d.lit(i, test.divisor)?);
                        Ok(match test.dividend {
                            Some(x) => {
                                let dividend = d.equal(&ty, "a", &d.lit(i, x)?);
                                format!("({divisor} && {dividend})")
                            }
                            None => divisor,
                        })
                    })
                    .collect::<R<Vec<_>>>()?
                    .join(" || ");
                let value = match division.op {
                    DivisionOp::Div => "a / b",
                    DivisionOp::Rem => "a % b",
                    DivisionOp::DivEuclid => "ws_div_euclid(a, b)",
                    DivisionOp::RemEuclid => "ws_rem_euclid(a, b)",
                };
                // C++ promotes an 8- or 16-bit operand to int
                let value = if i.bits() < 32 {
                    d.cast(t, value)
                } else {
                    value.into()
                };
                (i, format!("{t} a, {t} b"), bad, value)
            }
        };
        Ok(format!(
            "{} {} {}({params}, {}) {{\n    if ({bad}) {{ {} return {}; }}\n    return {value};\n}}\n",
            d.func(),
            d.int(ret)?,
            self.name(),
            d.trap_param(),
            trap_stmt(),
            d.lit(ret, 0)?,
        ))
    }
}
