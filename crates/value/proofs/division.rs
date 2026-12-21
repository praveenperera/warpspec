use super::{ArithmeticFault, Division, Fault};

#[kani::proof]
fn floor_and_modulo() {
    let x = i64::from(kani::any::<i8>());
    let y = i64::from(kani::any::<i8>());
    let a = i128::from(x);
    let b = i128::from(y);
    let quotient = Division::Quotient.eval(x, y);
    let modulo = Division::Modulo.eval(x, y);
    kani::cover!(quotient.is_ok() && a > 0 && b < 0 && a % b != 0);
    kani::cover!(modulo.is_ok() && a < 0 && b > 0 && a % b != 0);
    kani::cover!(quotient.is_err() && modulo.is_err() && b == 0);
    if b == 0 {
        assert!(matches!(
            quotient,
            Err(Fault::Arithmetic(ArithmeticFault::DivisionByZero, _))
        ));
    } else {
        // truncation rounds toward zero, so only a negative noninteger needs adjustment
        let floor = a / b - i128::from((a < 0) != (b < 0) && a % b != 0);
        assert!(matches!(quotient, Ok(q) if i128::from(q) == floor));
    }
    if b > 0 {
        let r = a % b;
        let expected = if r < 0 { r + b } else { r };
        assert!(matches!(modulo, Ok(m) if i128::from(m) == expected));
    } else {
        assert!(matches!(
            modulo,
            Err(Fault::Arithmetic(ArithmeticFault::InvalidModulo, _))
        ));
    }
}

#[kani::proof]
fn machine_overflow() {
    let x: i64 = kani::any();
    let quotient = Division::Quotient.eval(x, -1);
    kani::cover!(quotient.is_err() && x == i64::MIN);
    kani::cover!(quotient.is_ok() && x == i64::MIN + 1);
    if x == i64::MIN {
        assert!(matches!(quotient, Err(Fault::Overflow(_))));
    } else {
        assert!(matches!(quotient, Ok(q) if i128::from(q) == -i128::from(x)));
    }
}
