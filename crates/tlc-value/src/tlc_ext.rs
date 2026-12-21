//! TLC's 64-bit value fingerprinting (`tlc2.value.impl.Value.fingerPrint`) for `TLCExt!TLCFP`
//! and `GraphViz!DotDiGraph`, over the polynomials and steps of `warpspec_modules::fp64`

use warpspec_modules::fp64::Fp64;

use crate::diagnostic::{Position, argument};
use crate::{Budget, Lazy, Value};
use warpspec_value::error::{Fault, MessageProvenance, R};

/// TLC's value fingerprints under the polynomial of one `-fp N`
#[derive(Clone, Debug)]
pub struct ValueFp64(Fp64);

impl ValueFp64 {
    /// Select the configured polynomial or refuse an unknown index
    pub fn new(index: usize) -> R<Self> {
        Fp64::new(index)
            .map(Self)
            .ok_or_else(|| Fault::unsupported("unknown TLC fingerprint polynomial"))
    }

    /// TLCFP returns the signed low word of the fingerprint
    pub fn tlc_fp(&self, v: &Value, b: Budget<'_>) -> R<Value> {
        Ok(Value::Int(i64::from(self.fingerprint(v, b)? as i32)))
    }

    /// Computes TLC's 64-bit `Value.fingerPrint(FP64.New())` for `v`.
    /// Refuses model values because TLC hashes their internal SANY `UniqueString` token id.
    pub fn fingerprint(&self, v: &Value, budget: Budget<'_>) -> R<i64> {
        self.extend(self.0.start(), v, budget)
    }

    fn extend(&self, fp: i64, v: &Value, budget: Budget<'_>) -> R<i64> {
        budget.tick()?;
        let f = &self.0;
        v.normalize_order_in(budget)?;
        match v {
            Value::Bool(b) => Ok(f.bool_value(fp, *b)),
            Value::Int(i) => Ok(f.int_value(fp, int(*i, budget)?)),
            Value::Str(a) => Ok(f.string_value(fp, a.as_str())),
            Value::Model(a) => Err(Fault::unsupported(format!(
                "fingerprinting model value {}, whose TLC FP64 depends on SANY's internal UniqueString token numbering",
                a.as_str()
            ))),
            Value::Set(xs) => {
                let mut fp = f.set_value(fp, size(xs.len(), budget)?);
                for x in xs.iter() {
                    fp = self.extend(fp, x, budget)?;
                }
                Ok(fp)
            }
            Value::Seq(xs, _) => {
                let mut fp = f.fcn_value(fp, size(xs.len(), budget)?);
                for (i, x) in xs.iter().enumerate() {
                    fp = f.int_value(fp, size(i + 1, budget)?);
                    fp = self.extend(fp, x, budget)?;
                }
                Ok(fp)
            }
            Value::Rec(fs, _) => {
                let mut fp = f.fcn_value(fp, size(fs.len(), budget)?);
                for (k, val) in fs.iter() {
                    fp = f.string_value(fp, k.as_str());
                    fp = self.extend(fp, val, budget)?;
                }
                Ok(fp)
            }
            Value::Fun(kv, _) => {
                let mut fp = f.fcn_value(fp, size(kv.len(), budget)?);
                for (k, val) in kv.iter() {
                    fp = self.extend(fp, k, budget)?;
                    fp = self.extend(fp, val, budget)?;
                }
                Ok(fp)
            }
            Value::LazyFun(id) => {
                let mat = budget.lazy_eval()?.fun_materialize(*id)?;
                self.extend(fp, &mat, budget)
            }
            Value::Lazy(l) => match &**l {
                Lazy::Interval(lo, hi) => {
                    // IntervalValue.size raises a core error before any member is visited
                    let len = size(crate::tlc_size(v, budget)?, budget)?;
                    let mut fp = f.set_value(fp, len);
                    for i in *lo..=*hi {
                        budget.tick()?;
                        fp = f.int_value(fp, int(i, budget)?);
                    }
                    Ok(fp)
                }
                _ => {
                    let xs = v.members(budget)?;
                    // Fingerprinting a SetPredValue in TLC caches its listing.
                    crate::fingerprinted(v);
                    let mut fp = f.set_value(fp, size(xs.len(), budget)?);
                    for x in xs.iter() {
                        fp = self.extend(fp, x, budget)?;
                    }
                    Ok(fp)
                }
            },
        }
    }
}

/// Integer `i` as the 32-bit `IntValue` TLC holds it in
fn int(i: i64, budget: Budget<'_>) -> R<i32> {
    budget.java_int(i, || {
        Fault::overflow(format!("TLCFP: integer {i} is outside TLC's 32-bit range"))
    })
}

/// A count of members as the Java int TLC sizes a set or a domain by
fn size(n: impl TryInto<i32>, budget: Budget<'_>) -> R<i32> {
    budget.java_int(n, || {
        Fault::overflow("TLCFP: more members than a Java int counts")
    })
}

/// TLCModelValue constructs the value without mutating the engine's model registry
pub fn model_value(name: &Value, b: Budget<'_>) -> R<Value> {
    match name {
        Value::Str(s) => Ok(Value::Model(s.clone())),
        _ => Err(argument(Position::Only, "ModelValue", "string", name, b)),
    }
}

/// AssertError compares a completed evaluation with the expected TLC message
pub fn assert_error(expected: &str, result: R<Value>) -> R<bool> {
    match result {
        Ok(_) => Ok(false),
        Err(f) if f.is_refusal() => Err(f),
        Err(f) => match f.message_provenance() {
            MessageProvenance::Exact(text) => Ok(text == expected),
            MessageProvenance::Diagnostic => Err(Fault::unsupported(
                "cannot establish the exact TLC exception text",
            )),
        },
    }
}
/// ToTrace for the numbered states of a native counterexample supplied by the engine
pub fn to_trace(states: &Value, b: Budget<'_>) -> R<Value> {
    let invalid = || argument(Position::Only, "ToTrace", "CounterExample", states, b);
    if !crate::tlc_enumerable(states) {
        return Err(invalid());
    }
    let mut numbered = Vec::new();
    for pair in states.members(b)?.iter() {
        b.tick()?;
        let Value::Seq(xs, _) = pair else {
            return Err(invalid());
        };
        let [Value::Int(n), state] = &xs[..] else {
            return Err(invalid());
        };
        b.push(&mut numbered, (*n, state.clone()))?;
    }
    numbered.sort_by_key(|(i, _)| *i);
    Ok(Value::tuple(b.items_from(
        numbered.len(),
        numbered.into_iter().map(|(_, x)| x),
    )?))
}

/// TLCNoOp returns its evaluated argument unchanged
pub fn no_op(v: Value) -> Value {
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LazySet;
    use crate::{Dom, Interner, Items};

    #[test]
    fn value_fp64_matches_tlc_fp0_exact() {
        let fp = ValueFp64::new(0).unwrap();
        let interner = Interner::with_order(["a", "b", "x", "y", "hello", "m1"].map(String::from));
        let b = Budget::OUTSIDE_EVAL;

        assert_eq!(
            fp.fingerprint(&Value::Int(42), b).unwrap() as i32,
            451678074
        );
        assert_eq!(
            fp.fingerprint(&Value::Str(interner.atom("hello")), b)
                .unwrap() as i32,
            -1730004112
        );
        assert_eq!(fp.fingerprint(&Value::TRUE, b).unwrap() as i32, -767817129);
        let s = Value::set_sorted(Items::small(vec![Value::Int(1), Value::Int(2)]));
        assert_eq!(fp.fingerprint(&s, b).unwrap() as i32, 2120042859);
        let seq = Value::tuple(Items::small(vec![Value::Int(1), Value::Int(2)]));
        assert_eq!(fp.fingerprint(&seq, b).unwrap() as i32, 690999242);
        let rec = Value::rec(
            vec![
                (interner.atom("a"), Value::Int(1)),
                (interner.atom("b"), Value::Int(2)),
            ],
            b,
        )
        .unwrap();
        assert_eq!(fp.fingerprint(&rec, b).unwrap() as i32, -1753829290);
        let fun = Value::fun(
            vec![
                (Value::Int(10), Value::Str(interner.atom("x"))),
                (Value::Int(20), Value::Str(interner.atom("y"))),
            ],
            Dom::Listed,
            b,
        )
        .unwrap();
        assert_eq!(fp.fingerprint(&fun, b).unwrap() as i32, 1374396000);
        let intv = Value::Lazy(LazySet::new(Lazy::Interval(1, 5)));
        assert_eq!(fp.fingerprint(&intv, b).unwrap() as i32, 1328395697);
        assert_eq!(
            fp.fingerprint(&Value::set_sorted(Items::small(vec![])), b)
                .unwrap() as i32,
            439769674
        );
        assert_eq!(
            fp.fingerprint(&Value::empty_seq(), b).unwrap() as i32,
            1056418748
        );
        assert!(matches!(
            fp.fingerprint(&Value::Model(interner.atom("m1")), b),
            Err(Fault::Unsupported(_))
        ));
        assert_eq!(
            fp.fingerprint(&Value::Int(1), b).unwrap(),
            -686636423115914061
        );
        assert_eq!(
            fp.fingerprint(&Value::Int(2), b).unwrap(),
            -7115858903467826205
        );
    }

    /// TLCFP's values under `-fp 3` with "zeta" interned before "alpha" (TLC 2026.11.28): a
    /// value has one fingerprint whatever form holds it, its members and fields in TLC's order
    #[test]
    fn value_fp64_matches_tlc_fp3_in_every_form() {
        let fp = ValueFp64::new(3).unwrap();
        let i = Interner::with_order(["zeta", "alpha"].map(String::from));
        let b = Budget::OUTSIDE_EVAL;
        let low = |v: &Value| fp.fingerprint(v, b).map(|x| x as i32);
        let st = |x: &str| Value::Str(i.atom(x));
        let set = |xs: Vec<Value>| Value::set(xs, b, true).expect("a set");
        let lazy = |l: Lazy| Value::Lazy(LazySet::new(l));
        let names = || set(vec![st("alpha"), st("zeta")]);
        assert_eq!(low(&names()), Ok(-1513802782));
        let rec = Value::rec(
            vec![
                (i.atom("alpha"), Value::Int(2)),
                (i.atom("zeta"), Value::Int(1)),
            ],
            b,
        )
        .unwrap();
        assert_eq!(low(&rec), Ok(237457325));
        let fun = Value::fun(
            vec![(st("alpha"), Value::Int(0)), (st("zeta"), Value::Int(0))],
            Dom::Listed,
            b,
        )
        .unwrap();
        assert_eq!(low(&fun), Ok(-240215558));
        // an interval and its enumeration
        assert_eq!(low(&lazy(Lazy::Interval(1, 3))), Ok(-606207455));
        assert_eq!(
            low(&set(vec![Value::Int(3), Value::Int(1), Value::Int(2)])),
            Ok(-606207455)
        );
        // the empty function over an empty interval and the empty tuple
        let over_empty = Value::fun(vec![], Dom::Interval, b).unwrap();
        assert_eq!(low(&over_empty), Ok(-1747993664));
        assert_eq!(low(&Value::empty_seq()), Ok(-1747993664));
        let pairs = set(vec![
            Value::tuple(Items::small(vec![Value::Int(1), st("zeta")])),
            Value::tuple(Items::small(vec![Value::Int(1), st("alpha")])),
        ]);
        assert_eq!(low(&pairs), Ok(2083187189));
        // a set of functions and SUBSET, listed to fingerprint them
        let onto_true = lazy(Lazy::FunSet(names(), set(vec![Value::TRUE])));
        assert_eq!(low(&onto_true), Ok(-1499971630));
        assert_eq!(low(&lazy(Lazy::Subset(names()))), Ok(-660455260));
        assert_eq!(low(&Value::Int(-5)), Ok(-389910166));
        let nested = set(vec![
            set(vec![Value::Int(2)]),
            set(vec![Value::Int(1), Value::Int(3)]),
            set(vec![]),
        ]);
        assert_eq!(low(&nested), Ok(-1281910619));
    }
}
