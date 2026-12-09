//! TLC's 64-bit value fingerprinting (`tlc2.util.FP64` and `tlc2.value.impl.Value.fingerPrint`)
//! for `TLCExt!TLCFP` and `GraphViz!DotDiGraph`.

use warpspec_modules::fp64::POLYS;

use crate::error::{Fault, R};
use crate::value::{Budget, Lazy, Value};

const BOOL_VALUE: u8 = 0;
const INT_VALUE: u8 = 1;
const STRING_VALUE: u8 = 3;
const SET_ENUM_VALUE: u8 = 5;
const FCN_RCD_VALUE: u8 = 9;
const MODEL_VALUE: u8 = 21;

/// TLC's FP64 fingerprint tables for one polynomial index (`-fp N`).
#[derive(Clone, Debug)]
pub(crate) struct ValueFp64 {
    poly: i64,
    table: [i64; 256],
}

impl ValueFp64 {
    /// Builds the FP64 table for polynomial `index` (`0..POLYS.len()`), falling back to 0.
    pub(crate) fn new(index: usize) -> Self {
        let poly = POLYS.get(index).copied().unwrap_or(POLYS[0]);
        let mut powers = [0i64; 72];
        let mut t: i64 = i64::MIN;
        for p in &mut powers {
            *p = t;
            let mask = if t & 1 != 0 { poly } else { 0 };
            t = ((t as u64) >> 1) as i64 ^ mask;
        }
        let mut table = [0i64; 256];
        for (j, slot) in table.iter_mut().enumerate() {
            for k in 0..8 {
                if j & (1 << k) != 0 {
                    *slot ^= powers[127 - 7 * 8 - k];
                }
            }
        }
        Self { poly, table }
    }

    #[inline]
    fn ext_byte(&self, fp: i64, b: u8) -> i64 {
        ((fp as u64) >> 8) as i64 ^ self.table[usize::from(b ^ fp as u8)]
    }

    #[inline]
    fn ext_i32(&self, fp: i64, x: i32) -> i64 {
        x.to_le_bytes()
            .iter()
            .fold(fp, |acc, &b| self.ext_byte(acc, b))
    }

    fn ext_str(&self, fp: i64, s: &str) -> i64 {
        let units: Vec<u16> = s.encode_utf16().collect();
        let fp = self.ext_byte(fp, STRING_VALUE);
        let fp = self.ext_i32(fp, units.len() as i32);
        units.iter().fold(fp, |acc, &u| self.ext_byte(acc, u as u8))
    }

    /// Computes TLC's 64-bit `Value.fingerPrint(FP64.New())` for `v`.
    pub(crate) fn fingerprint(
        &self,
        v: &Value,
        model_index: &dyn Fn(&str) -> usize,
        budget: Budget<'_>,
    ) -> R<i64> {
        self.extend(self.poly, v, model_index, budget)
    }

    fn extend(
        &self,
        fp: i64,
        v: &Value,
        model_index: &dyn Fn(&str) -> usize,
        budget: Budget<'_>,
    ) -> R<i64> {
        budget.tick()?;
        match v {
            Value::Bool(b) => {
                let fp = self.ext_byte(fp, BOOL_VALUE);
                Ok(self.ext_byte(fp, if *b { b't' } else { b'f' }))
            }
            Value::Int(i) => {
                let n = i32::try_from(*i).map_err(|_| {
                    Fault::overflow(format!("TLCFP: integer {i} is outside TLC's 32-bit range"))
                })?;
                let fp = self.ext_byte(fp, INT_VALUE);
                Ok(self.ext_i32(fp, n))
            }
            Value::Str(a) => Ok(self.ext_str(fp, a.as_str())),
            Value::Model(a) => {
                let idx = model_index(a.as_str()) as i32 + 1;
                let fp = self.ext_byte(fp, MODEL_VALUE);
                Ok(self.ext_i32(fp, idx))
            }
            Value::Set(xs) => {
                let mut fp = self.ext_byte(fp, SET_ENUM_VALUE);
                fp = self.ext_i32(fp, xs.len() as i32);
                for x in xs.iter() {
                    fp = self.extend(fp, x, model_index, budget)?;
                }
                Ok(fp)
            }
            Value::Seq(xs, _) => {
                let mut fp = self.ext_byte(fp, FCN_RCD_VALUE);
                fp = self.ext_i32(fp, xs.len() as i32);
                for (i, x) in xs.iter().enumerate() {
                    let k = i32::try_from(i + 1)
                        .map_err(|_| Fault::overflow("TLCFP: sequence length overflow"))?;
                    fp = self.ext_byte(fp, INT_VALUE);
                    fp = self.ext_i32(fp, k);
                    fp = self.extend(fp, x, model_index, budget)?;
                }
                Ok(fp)
            }
            Value::Rec(fs) => {
                let mut fp = self.ext_byte(fp, FCN_RCD_VALUE);
                fp = self.ext_i32(fp, fs.len() as i32);
                for (k, val) in fs.iter() {
                    fp = self.ext_str(fp, k.as_str());
                    fp = self.extend(fp, val, model_index, budget)?;
                }
                Ok(fp)
            }
            Value::Fun(kv, _) => {
                let mut fp = self.ext_byte(fp, FCN_RCD_VALUE);
                fp = self.ext_i32(fp, kv.len() as i32);
                for (k, val) in kv.iter() {
                    fp = self.extend(fp, k, model_index, budget)?;
                    fp = self.extend(fp, val, model_index, budget)?;
                }
                Ok(fp)
            }
            Value::Lazy(l) => match &**l {
                Lazy::Interval(lo, hi) => {
                    let len = if hi < lo {
                        0
                    } else {
                        i32::try_from(*hi - *lo + 1)
                            .map_err(|_| Fault::overflow("TLCFP: interval too large"))?
                    };
                    let mut fp = self.ext_byte(fp, SET_ENUM_VALUE);
                    fp = self.ext_i32(fp, len);
                    for i in *lo..=*hi {
                        budget.tick()?;
                        let n = i32::try_from(i)
                            .map_err(|_| Fault::overflow("TLCFP: interval integer overflow"))?;
                        fp = self.ext_byte(fp, INT_VALUE);
                        fp = self.ext_i32(fp, n);
                    }
                    Ok(fp)
                }
                _ => {
                    let xs = v.members(budget)?;
                    let mut fp = self.ext_byte(fp, SET_ENUM_VALUE);
                    fp = self.ext_i32(fp, xs.len() as i32);
                    for x in xs.iter() {
                        fp = self.extend(fp, x, model_index, budget)?;
                    }
                    Ok(fp)
                }
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{Dom, Interner, Items};
    use std::rc::Rc;

    #[test]
    fn value_fp64_matches_tlc_fp0_exact() {
        let fp = ValueFp64::new(0);
        let interner =
            Interner::with_order(["a", "b", "x", "y", "hello", "m1", "m2", "m3"].map(String::from));
        let models = ["m1", "m2", "m3"];
        let mv_idx = |name: &str| models.iter().position(|&m| m == name).unwrap_or(0);
        let b = Budget::OUTSIDE_EVAL;

        assert_eq!(
            fp.fingerprint(&Value::Int(42), &mv_idx, b).unwrap() as i32,
            451678074
        );
        assert_eq!(
            fp.fingerprint(&Value::Str(interner.atom("hello")), &mv_idx, b)
                .unwrap() as i32,
            -1730004112
        );
        assert_eq!(
            fp.fingerprint(&Value::TRUE, &mv_idx, b).unwrap() as i32,
            -767817129
        );
        let s = Value::set_sorted(Items::small(vec![Value::Int(1), Value::Int(2)]));
        assert_eq!(fp.fingerprint(&s, &mv_idx, b).unwrap() as i32, 2120042859);
        let seq = Value::tuple(Items::small(vec![Value::Int(1), Value::Int(2)]));
        assert_eq!(fp.fingerprint(&seq, &mv_idx, b).unwrap() as i32, 690999242);
        let rec = Value::rec(
            vec![
                (interner.atom("a"), Value::Int(1)),
                (interner.atom("b"), Value::Int(2)),
            ],
            b,
        )
        .unwrap();
        assert_eq!(
            fp.fingerprint(&rec, &mv_idx, b).unwrap() as i32,
            -1753829290
        );
        let fun = Value::fun(
            vec![
                (Value::Int(10), Value::Str(interner.atom("x"))),
                (Value::Int(20), Value::Str(interner.atom("y"))),
            ],
            Dom::Listed,
            b,
        )
        .unwrap();
        assert_eq!(fp.fingerprint(&fun, &mv_idx, b).unwrap() as i32, 1374396000);
        let intv = Value::Lazy(Rc::new(Lazy::Interval(1, 5)));
        assert_eq!(
            fp.fingerprint(&intv, &mv_idx, b).unwrap() as i32,
            1328395697
        );
        assert_eq!(
            fp.fingerprint(&Value::set_sorted(Items::small(vec![])), &mv_idx, b)
                .unwrap() as i32,
            439769674
        );
        assert_eq!(
            fp.fingerprint(&Value::empty_seq(), &mv_idx, b).unwrap() as i32,
            1056418748
        );
        assert_eq!(
            fp.fingerprint(&Value::Model(interner.atom("m1")), &mv_idx, b)
                .unwrap() as i32,
            -887695703
        );
        assert_eq!(
            fp.fingerprint(&Value::Model(interner.atom("m2")), &mv_idx, b)
                .unwrap() as i32,
            935195129
        );
        assert_eq!(
            fp.fingerprint(&Value::Model(interner.atom("m3")), &mv_idx, b)
                .unwrap() as i32,
            -1675301687
        );
        // DotDiGraph node IDs for Int(1) and Int(2) under -fp 0
        assert_eq!(
            fp.fingerprint(&Value::Int(1), &mv_idx, b).unwrap(),
            -686636423115914061
        );
        assert_eq!(
            fp.fingerprint(&Value::Int(2), &mv_idx, b).unwrap(),
            -7115858903467826205
        );
    }
}
