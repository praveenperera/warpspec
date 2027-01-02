//! Checked integer arithmetic for constant evaluation and the interpreter

use crate::{ArithmeticFault, Fault, R};

#[cfg(kani)]
#[path = "../proofs/diagnostic.rs"]
mod diagnostic;
#[cfg(kani)]
use crate::integer_diagnostic as format;

/// Evaluate integer exponentiation with TLC's argument and overflow diagnostics
pub fn power(base: i64, exponent: i64) -> R<i64> {
    if exponent < 0 {
        return Err(Fault::Arithmetic(
            ArithmeticFault::NegativeExponent,
            format!(
                "The second argument of ^ should be a natural number, but instead it is:\n{exponent}"
            ),
        ));
    }
    if base == 0 && exponent == 0 {
        return Err(Fault::Arithmetic(
            ArithmeticFault::ZeroPower,
            crate::error::ZERO_POWER_ZERO.into(),
        ));
    }
    match base {
        0 => Ok(0),
        1 => Ok(1),
        -1 => Ok(if exponent % 2 == 0 { 1 } else { -1 }),
        _ => u32::try_from(exponent)
            .ok()
            .and_then(|e| base.checked_pow(e))
            .ok_or_else(|| Fault::integer_overflow(&format!("{base}^{exponent}"))),
    }
}

/// The two integer operations with a divisor in TLC's Integers module
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Division {
    /// Floor division with a nonzero divisor
    Quotient,
    /// Remainder with a strictly positive divisor
    Modulo,
}

impl Division {
    /// Evaluate on signed 64-bit integers, also rejecting a machine-width overflow before division
    pub fn eval(self, x: i64, y: i64) -> R<i64> {
        match self {
            Self::Quotient if y == 0 => Err(Fault::Arithmetic(
                ArithmeticFault::DivisionByZero,
                crate::error::DIVISION_BY_ZERO.into(),
            )),
            Self::Quotient => {
                let overflow = || Fault::integer_overflow(&format!("{x} \\div {y}"));
                floor_quotient(x, y).ok_or_else(overflow)
            }
            Self::Modulo if y <= 0 => Err(Fault::Arithmetic(
                ArithmeticFault::InvalidModulo,
                format!(
                    "The second argument of % should be a positive number, but instead it is:\n{y}"
                ),
            )),
            Self::Modulo => Ok(x.rem_euclid(y)),
        }
    }
}

/// Floor quotient for range analysis, where bounds can exceed TLC's integer width
pub fn floor_quotient(x: i64, y: i64) -> Option<i64> {
    let q = x.checked_div_euclid(y)?;
    Some(if y < 0 && x.rem_euclid(y) != 0 {
        q - 1
    } else {
        q
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FaultClass, TlcException};

    /// The messages and `-tool` codes are TLC 2026.11.28's
    #[test]
    fn invalid_arithmetic_keeps_tlcs_messages_and_codes() {
        let negative =
            "The second argument of ^ should be a natural number, but instead it is:\n-1";
        let modulo = "The second argument of % should be a positive number, but instead it is:\n0";
        for (result, message, code) in [
            (power(0, 0), "0^0 is undefined.", 2180),
            (power(2, -1), negative, 2169),
            (power(0, -1), negative, 2169),
            (Division::Modulo.eval(1, 0), modulo, 2169),
            (
                Division::Quotient.eval(1, 0),
                crate::error::DIVISION_BY_ZERO,
                2179,
            ),
            (
                Division::Quotient.eval(i64::MIN, -1),
                "Overflow when computing -9223372036854775808 \\div -1",
                2178,
            ),
        ] {
            let fault = result.unwrap_err();
            assert_eq!(fault.message(), message);
            let error = crate::TlcError::of(&fault).unwrap();
            assert_eq!(error.message_code(), Some(code), "{message}");
        }
        assert_eq!(power(2, 31), Ok(2147483648));
    }

    #[test]
    fn division_keeps_module_and_overflow_provenance() {
        for (x, y, class) in [
            (i64::MIN, -1, FaultClass::Overflow),
            (1, 0, FaultClass::Module),
        ] {
            let fault = Division::Quotient.eval(x, y).unwrap_err();
            assert_eq!(fault.class(), class);
            assert_eq!(class.tlc_exception(), Some(TlcException::Eval));
            assert!(fault.message().contains("\\div"));
        }
        let zero = Division::Quotient.eval(7, 0).unwrap_err();
        assert!(matches!(
            zero,
            Fault::Arithmetic(ArithmeticFault::DivisionByZero, _)
        ));
        assert_eq!(zero.clone().into_deferred().unwrap().into_fault(), zero);
        assert_eq!(Division::Quotient.eval(7, -3), Ok(-3));
        assert_eq!(Division::Modulo.eval(-7, 3), Ok(2));
        assert_eq!(
            Division::Modulo.eval(i64::MIN, -1).unwrap_err().class(),
            FaultClass::Module
        );
    }
}

#[cfg(kani)]
#[path = "../proofs/division.rs"]
mod kani_division;
