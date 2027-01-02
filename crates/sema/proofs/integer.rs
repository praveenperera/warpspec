use super::{Division, Fault, IntegerPolicy};
use warpspec_value::ArithmeticFault;

fn policy() -> IntegerPolicy {
    if kani::any() {
        IntegerPolicy::Math
    } else {
        IntegerPolicy::Tlc32
    }
}

fn bounds(p: IntegerPolicy) -> (i128, i128) {
    let bits = match p {
        IntegerPolicy::Math => 64,
        IntegerPolicy::Tlc32 => 32,
    };
    let half = 1_i128 << (bits - 1);
    (-half, half - 1)
}

fn check(p: IntegerPolicy, result: Result<i64, Fault>, expected: i128) {
    let (min, max) = bounds(p);
    if (min..=max).contains(&expected) {
        assert!(matches!(result, Ok(n) if i128::from(n) == expected));
    } else {
        match p {
            IntegerPolicy::Math => {
                assert!(matches!(result, Err(Fault::Unsupported(_))));
            }
            IntegerPolicy::Tlc32 => {
                assert!(matches!(result, Err(Fault::Overflow(_))));
            }
        }
    }
}

#[kani::proof]
fn range_and_conversion() {
    let p = policy();
    let x: i64 = kani::any();
    let (min, max) = bounds(p);
    assert!(i128::from(*p.range().start()) == min);
    assert!(i128::from(*p.range().end()) == max);
    let n = p.checked(Some(x), String::new);
    kani::cover!(n.is_ok() && i128::from(x) == max);
    kani::cover!(n.is_err() && i128::from(x) == min - 1);
    kani::cover!(n.is_err() && i128::from(x) == max + 1);
    check(p, n, i128::from(x));
    check(p, p.checked(None, String::new), max + 1);
}

#[kani::proof]
fn add_subtract_and_negate() {
    let p = policy();
    let x: i64 = kani::any();
    let y: i64 = kani::any();
    let (a, b) = (i128::from(x), i128::from(y));
    let (min, max) = bounds(p);
    let add = p.add(x, y);
    let sub = p.subtract(x, y);
    let neg = p.negate(x);
    kani::cover!(add.is_ok() && sub.is_ok() && neg.is_ok());
    kani::cover!(add.is_err() && a == max && b == 1);
    kani::cover!(sub.is_err() && a == min && b == 1);
    kani::cover!(neg.is_err() && x == i64::MIN);
    kani::cover!(neg.is_err() && x == i64::from(i32::MIN) && p == IntegerPolicy::Tlc32);
    check(p, add, a + b);
    check(p, sub, a - b);
    check(p, neg, -a);
}

#[kani::proof]
#[kani::solver(kissat)]
fn multiply() {
    let p = policy();
    let x: i64 = kani::any();
    let y: i64 = kani::any();
    let result = p.multiply(x, y);
    let product = i128::from(x) * i128::from(y);
    kani::cover!(result.is_ok() && product < 0);
    kani::cover!(
        result.is_err() && product == i128::from(i64::MAX) + 1 && p == IntegerPolicy::Math
    );
    kani::cover!(
        result.is_err() && product == i128::from(i32::MAX) + 1 && p == IntegerPolicy::Tlc32
    );
    check(p, result, product);
}

#[kani::proof]
fn division_boundaries() {
    let p = policy();
    let x: i64 = kani::any();
    let a = i128::from(x);
    let quotient = p.divide(Division::Quotient, x, -1);
    kani::cover!(quotient.is_ok() && x < 0);
    kani::cover!(quotient.is_err() && p == IntegerPolicy::Math && x == i64::MIN);
    kani::cover!(quotient.is_err() && p == IntegerPolicy::Tlc32 && x == i64::from(i32::MIN));
    check(p, quotient, -a);
    check(p, p.divide(Division::Quotient, x, 1), a);
    check(p, p.divide(Division::Quotient, x, 2), a.div_euclid(2));
    check(p, p.divide(Division::Quotient, x, -2), (-a).div_euclid(2));
    check(p, p.divide(Division::Modulo, x, 2), a.rem_euclid(2));
    assert!(matches!(
        p.divide(Division::Quotient, x, 0),
        Err(Fault::Arithmetic(ArithmeticFault::DivisionByZero, _))
    ));
    let y: i64 = kani::any();
    kani::assume(y <= 0);
    let modulo = p.divide(Division::Modulo, x, y);
    kani::cover!(modulo.is_err() && y == 0);
    kani::cover!(modulo.is_err() && x == i64::MIN && y == -1);
    assert!(matches!(
        modulo,
        Err(Fault::Arithmetic(ArithmeticFault::InvalidModulo, _))
    ));
}

#[kani::proof]
fn modulo_range() {
    let p = policy();
    let y: i64 = kani::any();
    kani::assume(y > 0);
    let result = p.divide(Division::Modulo, -1, y);
    kani::cover!(result.is_ok() && y == i64::MAX);
    kani::cover!(result.is_err() && y == i64::from(i32::MAX) + 2);
    check(p, result, i128::from(y) - 1);
}
