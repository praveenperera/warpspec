//! Java methods that compute a value from their arguments alone. Each is a method of
//! [`Call`], which holds no machine, so none of them can reach the host, a register or a draw

use std::num::IntErrorKind;

use warpspec_sema::hir::JavaNative;
use warpspec_sema::overrides::call::Fails;
use warpspec_tlc_value::bags;
use warpspec_tlc_value::java_call::{check_values, rejected};
use warpspec_tlc_value::stdlib::{self, Bitwise};

use super::Call;
use super::java_form::{JavaForm, unheld};
use crate::error::{Fault, R};
use crate::value::{Atom, Budget, Value};
use crate::{cbor, formats};

impl Call<'_> {
    /// The value of a method CommunityModules defines over sequences, functions and sets, or
    /// `None` where this is no such method or its arguments fit none
    pub(super) fn community_method(&self) -> Option<R<Value>> {
        stdlib::community_method(self.op().id(), self.vals, self.budget)
    }

    /// The value of any other method that only computes
    pub(super) fn compute(&self) -> R<Value> {
        let (budget, interner) = (self.budget, self.interner);
        match (self.op(), self.vals) {
            (JavaNative::Atoi, [v]) => self.atoi(v),
            (JavaNative::DyadicReduce, [p]) => self.dyadic_reduce(p),
            (JavaNative::ConnectedComponents, [g]) => self.connected_components(g),
            (JavaNative::ToJson, [v]) => Ok(self.string(&formats::to_json(v, budget)?)),
            // the Java picks the JSON form by how TLC holds the value: a function on 1..n is
            // an array, a tuple an object keyed from 0, a function on strings an object and a
            // record no array
            (JavaNative::ToJsonArray, [v]) => Ok(self.string(&formats::to_json_array(v, budget)?)),
            (JavaNative::ToJsonObject, [v]) => {
                Ok(self.string(&formats::to_json_object(v, budget)?))
            }
            (JavaNative::ToCbor, [v]) => bytes_tuple(cbor::encode(v, "ToCBOR", budget)?, budget),
            (JavaNative::SvgElemToString, [e]) => {
                // each child's text is interned as it returns, before its parent's, so
                // later strings rank after it as TLC's do
                let made = |child: &str| {
                    interner.atom(child);
                };
                Ok(self.string(&formats::svg_elem_made(e, budget, &made)?))
            }
            (JavaNative::NodesOfDirectedMultiGraph, [_, _, _]) => Err(Fault::unsupported(
                "SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm",
            )),
            (JavaNative::NodeOfRingNetwork, [a, b, c, d, e]) => {
                formats::ring_node([a, b, c, d, e], interner, budget)
            }
            (JavaNative::PointOnLine, [from, to, k]) => {
                formats::point_on_line(from, to, k, interner, budget)
            }
            (JavaNative::ChiSquare, [e, a, Value::Str(alpha)]) => {
                formats::chi_square(e, a, alpha.as_str(), budget)
            }
            (JavaNative::SetToSeq, [s]) => stdlib::set_to_seq(s, budget),
            (JavaNative::LongestCommonPrefix, [s]) => {
                stdlib::longest_common_prefix(s, interner, budget)
            }
            (JavaNative::IsABag, [v]) => bags::is_a_bag(v, budget).map(Value::Bool),
            (JavaNative::BagIn, [x, bag]) => bags::bag_in(x, bag, budget).map(Value::Bool),
            (JavaNative::CopiesIn, [x, bag]) => bags::copies_in(x, bag, budget),
            (JavaNative::BagCardinality, [bag]) => bags::bag_cardinality(bag, budget),
            (JavaNative::BagCup, [a, b]) => bags::bag_cup(a, b, budget),
            (JavaNative::And, [Value::Int(a), Value::Int(b), Value::Int(n), Value::Int(m)]) => {
                bitwise(Bitwise::And, [a, b, n, m])
            }
            (JavaNative::Or, [Value::Int(a), Value::Int(b), Value::Int(n), Value::Int(m)]) => {
                bitwise(Bitwise::Or, [a, b, n, m])
            }
            (JavaNative::Xor, [Value::Int(a), Value::Int(b), Value::Int(n), Value::Int(m)]) => {
                bitwise(Bitwise::Xor, [a, b, n, m])
            }
            (JavaNative::BitNot, [Value::Int(a)]) => Ok(Bitwise::Not(bits(a)?).eval()),
            (JavaNative::BitShiftR, [Value::Int(n), Value::Int(pos)]) => {
                Ok(Bitwise::ShiftRight(bits(n)?, bits(pos)?).eval())
            }
            _ => Err(self.rejected()),
        }
    }

    /// Json's `ToJsonObject` of sequence `v`, an array where TLC holds it as a function and an
    /// object keyed from 0 where it holds a tuple
    pub(super) fn sequence_to_json_object(&self, v: &Value, form: JavaForm) -> R<Value> {
        match form {
            JavaForm::Function => Ok(self.string(&formats::to_json(v, self.budget)?)),
            JavaForm::Plain => Ok(self.string(&formats::to_json_object(v, self.budget)?)),
            JavaForm::Unknown => Err(unheld(self.op(), v)),
        }
    }

    /// The text three strings give `ReplaceFirstSubSeq` and `ReplaceAllSubSeqs`, or `None` for
    /// other arguments, of which TLC evaluates the definition
    pub(super) fn replace_sub_strings(&self) -> Option<R<Value>> {
        let [Value::Str(r), Value::Str(s), Value::Str(t)] = self.vals else {
            return None;
        };
        let replaced = warpspec_sema::overrides::replace_string(
            self.op().id(),
            r.as_str(),
            s.as_str(),
            t.as_str(),
        );
        Some(
            replaced
                .map(|text| self.string(&text))
                .ok_or_else(|| Fault::unsupported(self.op().name())),
        )
    }

    fn atoi(&self, v: &Value) -> R<Value> {
        let Value::Str(s) = v else {
            return Err(Fault::eval(format!("atoi of a non-string {v}")));
        };
        let s = s.as_str();
        // Java parses every Unicode decimal digit, which this does not
        if !s.is_ascii() {
            return Err(Fault::unsupported(format!(
                "atoi of \"{s}\", which holds characters past ASCII"
            )));
        }
        s.parse::<i32>().map(|n| Value::Int(n.into())).map_err(|e| {
            let fault = Fault::eval(format!("atoi of \"{s}\""));
            match e.kind() {
                IntErrorKind::PosOverflow | IntErrorKind::NegOverflow => {
                    self.budget.java_range_error(fault)
                }
                _ => fault,
            }
        })
    }

    /// DyadicRationals!Reduce as its Java computes it: `p` itself when `gcd(p.num, p.den)` is
    /// 1, else `[den |-> p.den / gcd, num |-> p.num / gcd]`. Only the module's own operators
    /// call it, each with a record of both fields
    fn dyadic_reduce(&self, p: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "DyadicRationals!Reduce of {p}, {why}"
            )))
        };
        let call = check_values(self.op().id(), &[p], self.budget)?;
        let Value::Rec(fs, _) = p else {
            return decline("no record");
        };
        // the Java normalizes its argument in place before reading it
        p.normalize_order_in(self.budget)?;
        let i = self.interner;
        let (Some(den), Some(num)) = (i.get("den"), i.get("num")) else {
            return decline("a record without den and num");
        };
        let field = |a: &Atom| fs.iter().find(|(k, _)| k == a).map(|(_, v)| v);
        let integer = |name: &Atom| match field(name) {
            Some(&Value::Int(i)) => Ok(i),
            Some(v) => Err(rejected(
                call,
                Fails::Cast { to: "IntValue" },
                v,
                self.budget,
            )),
            None => decline("a record without den and num").map(|_| 0),
        };
        // the Java casts den first
        let (d, n) = (integer(&den)?, integer(&num)?);
        let (Ok(d32), Ok(n32)) = (i32::try_from(d), i32::try_from(n)) else {
            return decline("whose den or num is past TLC's 32-bit integers");
        };
        // ArithmeticUtils.gcd: |gcd| of the two, 0 for two zeros, and an exception for 2^31
        let gcd = gcd(u64::from(d32.unsigned_abs()), u64::from(n32.unsigned_abs()));
        if gcd == 1 {
            return Ok(p.clone());
        }
        if gcd == 0 {
            return Err(Fault::eval(call.exception("/ by zero")));
        }
        if gcd > i32::MAX as u64 {
            return decline("whose gcd no Java integer holds");
        }
        let g = gcd as i64;
        // the Java builds the result unnormalized, den before num
        Value::insertion_record(
            vec![(den, Value::Int(d / g)), (num, Value::Int(n / g))],
            self.budget,
        )
    }
}

/// A binary method of Bitwise, which takes the width and the bit it starts at beside its two
/// operands `a` and `b`
fn bitwise(method: fn(i32, i32) -> Bitwise, [a, b, n, m]: [&i64; 4]) -> R<Value> {
    let (a, b) = (bits(a)?, bits(b)?);
    bits(n)?;
    bits(m)?;
    Ok(method(a, b).eval())
}

/// An operand of Bitwise, a 32-bit Java integer
fn bits(n: &i64) -> R<i32> {
    i32::try_from(*n).map_err(|_| Fault::unsupported("Bitwise: integer outside 32-bit range"))
}

/// A sequence of bytes, as ToCBOR gives one
fn bytes_tuple(bytes: Vec<u8>, budget: Budget<'_>) -> R<Value> {
    Ok(Value::tuple(budget.items_from(
        bytes.len(),
        bytes.into_iter().map(|b| Value::Int(b.into())),
    )?))
}

/// The greatest common divisor of `a` and `b`, 0 for two zeros
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
