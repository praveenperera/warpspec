//! Statistics' ChiSquare, in the arithmetic of Apache Commons Math

use super::java_text::java_parse_double;
use super::record_fields::materialized;
use crate::diagnostic::Method;
use crate::{Budget, Value, unsorted_enum};
use warpspec_value::error::{Fault, R};

/// Statistics' ChiSquare as Apache Commons Math's `ChiSquareTest.chiSquareTest(expected,
/// observed, alpha)` decides it, negated: TRUE when the test does not reject that the
/// observed counts follow the expected ones at significance `alpha`. The counts pair up in
/// the order of their functions' domains, a record's in its stored order, which is TLC's
pub fn chi_square(expected: &Value, actual: &Value, alpha: &str, budget: Budget<'_>) -> R<Value> {
    // Java normalizes and converts both arguments before it casts the first count
    let expected = graph(expected, 0, budget)?;
    let actual = graph(actual, 1, budget)?;
    let (expected, observed) = (counts(&expected, budget)?, counts(&actual, budget)?);
    let Significance(alpha) = Significance::parse(alpha)?;
    let sample = Sample::new(expected, observed)?;
    let stat = sample.statistic();
    let Some(below) = regularized_gamma_p(sample.degrees_of_freedom() / 2.0, stat / 2.0) else {
        return Err(Fault::unsupported(format!(
            "ChiSquare's continued fraction for the statistic {stat} fails to converge, which commons-math raises in words of its own"
        )));
    };
    let p = 1.0 - below;
    // commons-math's log-gamma and FastMath round otherwise than these, by far less than
    // this band, so a p-value inside it is no decision this computation can make as the Java
    // does
    if (p - alpha).abs() <= 1e-9 * alpha + 1e-15 {
        return Err(Fault::unsupported(format!(
            "ChiSquare's p-value {p} lies within the rounding error of the significance {alpha}, where commons-math's own arithmetic decides the test"
        )));
    }
    // the Java answers FALSE only when the test rejects, so a p-value that is NaN, as when
    // every observed count is 0, answers TRUE
    Ok(Value::Bool(
        p.partial_cmp(&alpha) != Some(std::cmp::Ordering::Less),
    ))
}

fn invalid(m: String) -> Fault {
    Fault::eval(format!("ChiSquare: {m}"))
}

/// The function an argument converts to. `slot` is the argument's number in the Java's message
fn graph(f: &Value, slot: usize, budget: Budget<'_>) -> R<Value> {
    if unsorted_enum(f).is_some() {
        f.members(budget)
            .map_err(|fault| Method::ChiSquare.wrap(fault.wrapped()))?;
    }
    let f = materialized(f, budget)?;
    f.normalize_order_in(budget)?;
    f.to_fcn_rcd(budget)?.ok_or_else(|| {
        Method::ChiSquare.null(&format!(
            r#"Cannot invoke "tlc2.value.impl.Value.toString()" because "<local{slot}>" is null"#,
        ))
    })
}

fn counts(graph: &Value, budget: Budget<'_>) -> R<Vec<i64>> {
    let count = |v: &Value| match v {
        Value::Int(i) => Ok(*i),
        _ => Err(Method::ChiSquare.cast(v)),
    };
    match graph {
        Value::Seq(xs, _) => budget.try_collect(xs.iter().map(count)),
        Value::Rec(fs, _) => budget.try_collect(fs.iter().map(|(_, v)| count(v))),
        Value::Fun(kv, _) => budget.try_collect(kv.iter().map(|(_, v)| count(v))),
        _ => unreachable!("converted function has a graph"),
    }
}

/// A significance level commons-math accepts: in (0, 0.5], or NaN, which passes the Java's
/// range check and with which the test never rejects
struct Significance(f64);

impl Significance {
    fn parse(text: &str) -> R<Self> {
        let alpha = java_parse_double(text)
            .ok_or_else(|| Method::ChiSquare.core(&format!("For input string: \"{text}\"")))??;
        if alpha <= 0.0 || alpha > 0.5 {
            return Err(invalid(format!(
                "the significance {alpha} is outside (0, 0.5]"
            )));
        }
        Ok(Self(alpha))
    }
}

/// At least two cells, each an expected count above 0 and an observed one of at least 0
struct Sample(Vec<(i64, i64)>);

impl Sample {
    fn new(expected: Vec<i64>, observed: Vec<i64>) -> R<Self> {
        if expected.len() < 2 {
            return Err(invalid(format!(
                "{} expected counts, fewer than 2",
                expected.len()
            )));
        }
        if expected.len() != observed.len() {
            return Err(invalid(format!(
                "{} expected counts against {} observed",
                expected.len(),
                observed.len()
            )));
        }
        let cells: Vec<_> = expected.into_iter().zip(observed).collect();
        if cells.iter().any(|&(e, o)| e <= 0 || o < 0) {
            return Err(invalid(
                "an expected count that is not positive or a negative observed one".into(),
            ));
        }
        Ok(Self(cells))
    }

    fn degrees_of_freedom(&self) -> f64 {
        (self.0.len() - 1) as f64
    }

    fn statistic(&self) -> f64 {
        let expected: f64 = self.0.iter().map(|&(e, _)| e as f64).sum();
        let observed: f64 = self.0.iter().map(|&(_, o)| o as f64).sum();
        // commons-math rescales the expected counts when the totals differ
        let ratio = if (expected - observed).abs() > 10e-6 {
            observed / expected
        } else {
            1.0
        };
        self.0
            .iter()
            .map(|&(e, o)| {
                let e = ratio * e as f64;
                let d = o as f64 - e;
                d * d / e
            })
            .sum()
    }
}

/// The regularized lower incomplete gamma function P(a, x) as commons-math 3.2's
/// `Gamma.regularizedGammaP` computes it: the series below `a + 1`, and above it 1 less the
/// continued fraction for Q by the modified Lentz method; None where that fraction diverges
/// or fails to converge, which the Java raises
fn regularized_gamma_p(a: f64, x: f64) -> Option<f64> {
    const EPS: f64 = 1e-14;
    if a.is_nan() || x.is_nan() || a <= 0.0 || x < 0.0 {
        return Some(f64::NAN);
    }
    if x == 0.0 {
        return Some(0.0);
    }
    let front = || (-x + a * x.ln() - ln_gamma(a)).exp();
    if x < a + 1.0 {
        let (mut n, mut an) = (0.0, 1.0 / a);
        let mut sum = an;
        while (an / sum).abs() > EPS && sum < f64::INFINITY {
            n += 1.0;
            an *= x / (a + n);
            sum += an;
        }
        return Some(if sum.is_infinite() {
            1.0
        } else {
            front() * sum
        });
    }
    // Q(a, x) = front / (b0 + a1 / (b1 + a2 / ...)), which the Java takes as front times the
    // reciprocal of the fraction
    let small = 1e-50;
    let ca = |n: f64| 2.0 * n + 1.0 - a + x;
    let cb = |n: f64| n * (a - n);
    let mut h = ca(0.0);
    if h.abs() <= small {
        h = small;
    }
    let (mut d, mut c) = (0.0, h);
    let mut n = 1.0;
    loop {
        // the Java iterates up to Integer.MAX_VALUE times, so one this slow is left to it
        if n >= 100_000.0 {
            return None;
        }
        let mut dn = ca(n) + cb(n) * d;
        if dn.abs() <= small {
            dn = small;
        }
        let mut cn = ca(n) + cb(n) / c;
        if cn.abs() <= small {
            cn = small;
        }
        dn = 1.0 / dn;
        let delta = cn * dn;
        h *= delta;
        if !h.is_finite() {
            return None;
        }
        if (delta - 1.0).abs() < EPS {
            break;
        }
        d = dn;
        c = cn;
        n += 1.0;
    }
    Some(1.0 - front() * (1.0 / h))
}

/// ln Γ(x) for x > 0, by the Lanczos approximation (g = 7, 9 terms), accurate to about 15
/// digits
fn ln_gamma(x: f64) -> f64 {
    const G: f64 = 7.0;
    const C: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    if x < 0.5 {
        // reflection
        let pi = std::f64::consts::PI;
        return (pi / (pi * x).sin()).ln() - ln_gamma(1.0 - x);
    }
    let x = x - 1.0;
    let mut a = C[0];
    let t = x + G + 0.5;
    for (i, c) in C.iter().enumerate().skip(1) {
        a += c / (x + i as f64);
    }
    0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + a.ln()
}

#[cfg(test)]
mod tests {
    use super::{ln_gamma, regularized_gamma_p};

    #[test]
    fn the_gamma_functions_agree_with_closed_forms() {
        assert!(
            (regularized_gamma_p(1.0, 1.0).expect("the series converges")
                - (1.0 - (-1.0f64).exp()))
            .abs()
                < 1e-14
        );
        assert!((ln_gamma(5.0) - 24f64.ln()).abs() < 1e-13);
    }
}
