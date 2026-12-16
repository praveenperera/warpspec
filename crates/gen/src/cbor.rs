//! CBOR adapter for generator constants
use crate::univ::Staged;
use std::cmp::Ordering;
use warpspec_value::{
    R,
    cbor::{self, Build, Expand},
};

use crate::stage::TlcOrder;
use crate::univ::{Lazy, Value, module_error as eval_error};
use std::collections::HashMap;
// a CBOR exception crosses the Java module boundary before it reaches the compiled evaluator
fn module_fault(fault: warpspec_value::Fault) -> warpspec_value::Fault {
    match fault {
        warpspec_value::Fault::Eval(m) => eval_error(m),
        other => other,
    }
}

/// The CBOR encoding of `v`, as `ToCBOR` gives it; `op` names the operator in error
/// messages, such as `ToCBOR` or `CBORSerialize`
pub fn encode(v: &Value, op: &str) -> Result<Vec<u8>, crate::univ::Fault> {
    cbor::encode(v, op, &Constants).map_err(module_fault)
}

/// The value of the one CBOR data item in `bytes`, as `FromCBOR` gives it; `op` starts every
/// error message, such as `FromCBOR` or `CBORDeserialize could not read FILE`, and
/// `model(name)` says whether the model defines a model value of that name, as the Java
/// reuses model values but never creates them. Strings and names compare in `order`, TLC's
/// order of the names it read, then in the order the decoder reads new ones, as the Java
/// interns each as it decodes it
pub fn decode(
    bytes: &[u8],
    op: &str,
    model: &dyn Fn(&str) -> bool,
    order: &TlcOrder,
    keep: Option<crate::univ::MadeAt>,
    mode: crate::univ::RecordMode<'_>,
) -> Result<Value, crate::univ::Fault> {
    cbor::decode(
        bytes,
        op,
        model,
        Ranks {
            order,
            made: HashMap::new(),
            keep,
            mode,
        },
    )
    .map_err(module_fault)
}

struct Constants;
impl Expand<Value> for Constants {
    fn expand(&self, v: &Value, op: &str) -> R<Value> {
        let Value::Lazy(s) = v else { unreachable!() };
        Ok(match &**s {
            // TLC holds these as special constants, which it never enumerates, even
            // Seq({}) whose one member is <<>>
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Any => {
                return Err(eval_error(format!(
                    "{op} cannot encode a special set constant:\n{v}"
                )));
            }
            // TLC deems [D -> {x}] finite whatever D, then fails to enumerate D
            Lazy::FunSet(d, c) if !d.finite()? && c.count() == Some(1) => {
                return Err(eval_error(format!(
                    "Attempted to enumerate a set of the form [D -> R],but the domain D:\n\
                         {d}\ncannot be enumerated."
                )));
            }
            // a product with an empty factor is empty, whatever the other factors
            Lazy::RecSet(fs) if fs.iter().any(|(_, x)| is_empty(x)) => Value::set_entries(vec![]),
            Lazy::Product(xs) if xs.iter().any(is_empty) => Value::set_entries(vec![]),
            _ if !v.finite()? => {
                return Err(eval_error(format!(
                    "{op} cannot encode an infinite set:\n{v}"
                )));
            }
            _ => Value::set_entries(v.elems()?),
        })
    }
}

fn is_empty(s: &Value) -> bool {
    s.count() == Some(0)
}

/// When TLC interned each string a decoded value holds, which orders strings, record names
/// and model values in its comparisons
struct Ranks<'a> {
    /// The names TLC read before evaluating anything
    order: &'a TlcOrder,
    /// The strings decoding met that `order` lacks, by when it first met each
    made: HashMap<String, usize>,
    /// When TLC keeps the strings decoding makes, if it does, as it does evaluating a value
    /// once, so they join `order` for what is evaluated after
    keep: Option<crate::univ::MadeAt>,
    mode: crate::univ::RecordMode<'a>,
}

impl Ranks<'_> {
    fn meet(&mut self, s: &str) -> Result<(), crate::univ::Fault> {
        if let Some(at) = self.keep {
            return self.order.intern(s, at);
        }
        if self.order.rank(s).is_none() && !self.made.contains_key(s) {
            let next = self.made.len();
            self.made.insert(s.to_string(), next);
        }
        Ok(())
    }

    /// `x` against `y` as TLC's `UniqueString.compareTo`, by when each was interned; a string
    /// neither names, such as one evaluation made before the decoding, comes after both and
    /// then by its text
    fn cmp(&self, x: &str, y: &str) -> Ordering {
        let rank = |s: &str| match self.order.rank(s) {
            Some(r) => (0, r),
            None => self.made.get(s).map_or((2, 0), |&m| (1, m)),
        };
        rank(x).cmp(&rank(y)).then_with(|| x.cmp(y))
    }
}

impl Build<Value> for Ranks<'_> {
    fn intern(&mut self, s: &str) -> R<warpspec_value::Atom> {
        self.meet(s)?;
        Ok(self.order.name(s.to_owned()))
    }
    fn compare(&self, a: &warpspec_value::Atom, b: &warpspec_value::Atom) -> Ordering {
        self.cmp(a, b)
    }
    fn model(&self, n: warpspec_value::Atom) -> Value {
        Value::Model(n)
    }
    fn boolean(&self, b: bool) -> Value {
        Value::Bool(b)
    }
    fn integer(&self, n: i64) -> Value {
        Value::Int(n)
    }
    fn sequence(&self, xs: Vec<Value>) -> R<Value> {
        Ok(Value::tuple_entries(xs))
    }
    fn set(&self, xs: Vec<Value>) -> R<Value> {
        Ok(self.order.tracker.stage_set(xs))
    }
    fn record(&self, fields: Vec<(warpspec_value::Atom, Value)>) -> R<Value> {
        Value::input_record(fields, self.mode)
    }
    fn function(&self, kv: Vec<(Value, Value)>) -> R<Value> {
        // the decoder has already normalized these keys using TLC's comparisons
        Ok(match self.order.tracker.stage_fun(kv) {
            Value::Fun(kv, dom) => Value::Fun(
                warpspec_value::Items::normalized_domain(kv.to_vec(), self.order.budget())?,
                dom,
            ),
            v => v,
        })
    }
    fn listed(&self, v: &Value) -> R<Value> {
        Ok(Value::set_entries(v.elems()?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::univ::module_error;
    use cbor::MAX_DEPTH;

    fn i(n: i64) -> Value {
        Value::Int(n)
    }

    fn s(x: &str) -> Value {
        crate::stage::TlcOrder::default().string(x.to_string())
    }

    fn m(x: &str) -> Value {
        crate::stage::TlcOrder::default().model(x.to_string())
    }

    fn rec(fs: &[(&str, Value)]) -> Value {
        crate::stage::TlcOrder::default()
            .record(fs.iter().map(|(k, v)| ((*k).into(), v.clone())).collect())
    }

    fn fun(kv: &[(Value, Value)]) -> Value {
        Value::stage_fun(kv.to_vec())
    }

    fn set(xs: &[Value]) -> Value {
        crate::univ::OrderTracker::default().stage_set(xs.to_vec())
    }

    fn sym(s: Lazy) -> Value {
        crate::univ::OrderTracker::default().describe(s)
    }

    /// The model values of the cfg the TLC runs declared
    fn known(name: &str) -> bool {
        ["m", "n", "A_x", "A_y", "B_x"].contains(&name)
    }

    fn dec(b: &[u8]) -> Result<Value, crate::univ::Fault> {
        decode(
            b,
            "FromCBOR",
            &known,
            &TlcOrder::default(),
            None,
            crate::univ::RecordMode::Compile,
        )
    }

    // each pair is a value and the bytes TLC's ToCBOR gave for it
    #[test]
    fn encodes_as_tlc() {
        let long = "héllo wörld, this string is long enough";
        let mut long_bytes = vec![120, 41];
        long_bytes.extend_from_slice(long.as_bytes());
        let cases: Vec<(Value, Vec<u8>)> = vec![
            (i(0), vec![0]),
            (i(23), vec![23]),
            (i(24), vec![24, 24]),
            (i(255), vec![24, 255]),
            (i(256), vec![25, 1, 0]),
            (i(65535), vec![25, 255, 255]),
            (i(65536), vec![26, 0, 1, 0, 0]),
            (i(-1), vec![32]),
            (i(-24), vec![55]),
            (i(-25), vec![56, 24]),
            (i(-256), vec![56, 255]),
            (i(-257), vec![57, 1, 0]),
            (i(-2147483648), vec![58, 127, 255, 255, 255]),
            (i(2147483647), vec![26, 127, 255, 255, 255]),
            (Value::Bool(true), vec![245]),
            (Value::Bool(false), vec![244]),
            (s(""), vec![96]),
            (s("a"), vec![97, 97]),
            (s("é"), vec![98, 195, 169]),
            (s(long), long_bytes),
            (Value::tuple_entries(vec![]), vec![128]),
            (
                Value::tuple_entries(vec![i(1), s("a")]),
                vec![130, 1, 97, 97],
            ),
            (
                rec(&[("a", i(1)), ("bb", i(2))]),
                vec![162, 97, 97, 1, 98, 98, 98, 2],
            ),
            (
                rec(&[
                    ("bb", i(1)),
                    ("a", i(2)),
                    ("c", Value::tuple_entries(vec![])),
                ]),
                vec![163, 97, 97, 2, 97, 99, 128, 98, 98, 98, 1],
            ),
            (fun(&[(s("a"), i(1))]), vec![161, 97, 97, 1]),
            (
                fun(&[(i(2), i(3)), (i(5), i(7))]),
                vec![217, 128, 232, 130, 130, 2, 3, 130, 5, 7],
            ),
            (fun(&[(i(0), i(1))]), vec![217, 128, 232, 129, 130, 0, 1]),
            (
                fun(&[
                    (i(-1), s("x")),
                    (i(300), Value::Bool(true)),
                    (i(7), Value::Bool(false)),
                ]),
                vec![
                    217, 128, 232, 131, 130, 7, 244, 130, 25, 1, 44, 245, 130, 32, 97, 120,
                ],
            ),
            (
                fun(&[(m("m"), m("m")), (m("n"), m("n"))]),
                vec![
                    217, 128, 232, 130, 130, 216, 39, 97, 109, 216, 39, 97, 109, 130, 216, 39, 97,
                    110, 216, 39, 97, 110,
                ],
            ),
            (set(&[]), vec![217, 1, 2, 128]),
            (
                set(&[i(10), i(100), i(-1)]),
                vec![217, 1, 2, 131, 10, 24, 100, 32],
            ),
            (
                set(&[set(&[i(1)]), set(&[])]),
                vec![217, 1, 2, 130, 217, 1, 2, 128, 217, 1, 2, 129, 1],
            ),
            (
                set(&[s("b"), s("a"), s("aa")]),
                vec![217, 1, 2, 131, 97, 97, 97, 98, 98, 97, 97],
            ),
            (
                set(&[
                    Value::tuple_entries(vec![i(1)]),
                    Value::tuple_entries(vec![]),
                    Value::tuple_entries(vec![i(1), i(2)]),
                ]),
                vec![217, 1, 2, 131, 128, 129, 1, 130, 1, 2],
            ),
            (
                Value::tuple_entries(vec![
                    set(&[i(1), i(2)]),
                    rec(&[("a", set(&[m("m")]))]),
                    Value::tuple_entries(vec![Value::tuple_entries(vec![])]),
                ]),
                vec![
                    131, 217, 1, 2, 130, 1, 2, 161, 97, 97, 217, 1, 2, 129, 216, 39, 97, 109, 129,
                    128,
                ],
            ),
            (m("m"), vec![216, 39, 97, 109]),
            (m("A_x"), vec![216, 39, 99, 65, 95, 120]),
            (
                set(&[m("m"), m("n")]),
                vec![217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97, 110],
            ),
            (
                Value::tuple_entries((1..=30).map(i).collect()),
                [152, 30]
                    .into_iter()
                    .chain(1..=23)
                    .chain((24..=30).flat_map(|n| [24, n]))
                    .collect(),
            ),
            (
                Value::tuple_entries(vec![i(100), i(200), i(300)]),
                vec![131, 24, 100, 24, 200, 25, 1, 44],
            ),
            (
                crate::univ::OrderTracker::default().powerset(set(&[i(1), i(2)])),
                vec![
                    217, 1, 2, 132, 217, 1, 2, 128, 217, 1, 2, 129, 1, 217, 1, 2, 129, 2, 217, 1,
                    2, 130, 1, 2,
                ],
            ),
            (
                sym(Lazy::FunSet(set(&[i(1), i(2)]), set(&[Value::Bool(true)]))),
                vec![217, 1, 2, 129, 130, 245, 245],
            ),
            (
                sym(Lazy::RecSet(vec![
                    (
                        crate::stage::TlcOrder::default().name("a".into()),
                        set(&[i(1), i(2)]),
                    ),
                    (
                        crate::stage::TlcOrder::default().name("b".into()),
                        set(&[s("x")]),
                    ),
                ])),
                vec![
                    217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 97, 120, 162, 97, 97, 2, 97, 98, 97,
                    120,
                ],
            ),
            (
                sym(Lazy::Product(vec![set(&[i(1), i(2)]), set(&[s("y")])])),
                vec![217, 1, 2, 130, 130, 1, 97, 121, 130, 2, 97, 121],
            ),
            (
                set(&(1..=5).map(i).collect::<Vec<_>>()),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                fun(&[(s("a"), i(1)), (m("m"), i(2))]),
                vec![217, 128, 232, 130, 130, 97, 97, 1, 130, 216, 39, 97, 109, 2],
            ),
            (
                fun(&[
                    (Value::tuple_entries(vec![i(1)]), i(2)),
                    (Value::tuple_entries(vec![i(2), i(3)]), i(4)),
                ]),
                vec![217, 128, 232, 130, 130, 129, 1, 2, 130, 130, 2, 3, 4],
            ),
            (
                fun(&[(set(&[i(1)]), s("s")), (set(&[]), s("e"))]),
                vec![
                    217, 128, 232, 130, 130, 217, 1, 2, 128, 97, 101, 130, 217, 1, 2, 129, 1, 97,
                    115,
                ],
            ),
            // TLC's [{} -> Nat] and [a : {}, b : Nat]
            (
                sym(Lazy::FunSet(set(&[]), sym(Lazy::Nat))),
                vec![217, 1, 2, 129, 128],
            ),
            (
                sym(Lazy::RecSet(vec![
                    (crate::stage::TlcOrder::default().name("a".into()), set(&[])),
                    (
                        crate::stage::TlcOrder::default().name("b".into()),
                        sym(Lazy::Nat),
                    ),
                ])),
                vec![217, 1, 2, 128],
            ),
        ];
        for (v, bytes) in cases {
            assert_eq!(encode(&v, "ToCBOR").as_ref(), Ok(&bytes), "{v}");
            // TLC's FromCBOR(ToCBOR(v)) = v holds for every value here, a described set
            // coming back listed, and an empty one that cannot list itself as {}
            let listed = match &v {
                Value::Lazy(_) => {
                    crate::univ::OrderTracker::default().stage_set(v.elems().unwrap_or_default())
                }
                _ => v.clone(),
            };
            assert_eq!(dec(&bytes), Ok(listed), "{v}");
        }
    }

    #[test]
    fn empty_record_and_function_encode_as_empty_tuple() {
        assert_eq!(
            encode(&crate::stage::TlcOrder::default().record(vec![]), "ToCBOR"),
            Ok(vec![128])
        );
        assert_eq!(
            encode(&Value::function_entries(vec![]), "ToCBOR"),
            Ok(vec![128])
        );
    }

    #[test]
    fn refuses_what_tlc_cannot_encode() {
        let cases = [
            (
                sym(Lazy::Nat),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Lazy::Int),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Lazy::Strings),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Lazy::Seq(set(&[]))),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Lazy::Seq(set(&[i(1)]))),
                "ToCBOR cannot encode a special set constant:",
            ),
            (
                sym(Lazy::Subset(sym(Lazy::Nat))),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Lazy::RecSet(vec![(
                    crate::stage::TlcOrder::default().name("a".into()),
                    sym(Lazy::Nat),
                )])),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Lazy::Product(vec![sym(Lazy::Nat), set(&[i(1)])])),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Lazy::Diff(sym(Lazy::Nat), set(&[i(0)]))),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                crate::univ::OrderTracker::default()
                    .cup(set(&[i(1)]), sym(Lazy::Nat))
                    .unwrap(),
                "ToCBOR cannot encode an infinite set:",
            ),
            (
                sym(Lazy::FunSet(sym(Lazy::Nat), set(&[i(1)]))),
                "Attempted to enumerate a set of the form [D -> R]",
            ),
            (i(1 << 31), "ToCBOR cannot encode the integer 2147483648"),
            (
                Value::tuple_entries(vec![i(-(1 << 31) - 1)]),
                "ToCBOR cannot encode the integer -2147483649",
            ),
        ];
        for (v, msg) in cases {
            let e = encode(&v, "ToCBOR").unwrap_err();
            assert!(
                matches!(&e, crate::univ::Fault::Module(m) if m.starts_with(msg)),
                "{v}: {e}"
            );
        }
    }

    // arrays nested past the limit fail without recursing further, where the limit itself
    // decodes
    #[test]
    fn bounds_the_nesting_it_decodes() {
        // on a stack like the generator thread's, which this depth needs in a debug build
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn(|| {
                let nested = |depth: usize| {
                    let mut b = vec![0x81; depth - 1];
                    b.push(0);
                    b
                };
                let order = TlcOrder::default();
                let mut v = i(0);
                for _ in 1..MAX_DEPTH {
                    v = Value::tuple_entries(vec![v]);
                }
                assert_eq!(
                    decode(&nested(MAX_DEPTH), "FromCBOR", &|_| false, &order, None, crate::univ::RecordMode::Compile),
                    Ok(v)
                );
                let e = decode(&nested(MAX_DEPTH + 1), "FromCBOR", &|_| false, &order, None, crate::univ::RecordMode::Compile)
                    .unwrap_err();
                assert_eq!(
                    e,
                    format!(
                        "FromCBOR: CBOR nested more than {MAX_DEPTH} items deep at byte {MAX_DEPTH}, which the interpreter does not decode"
                    ).into()
                );
                // a million levels, which would overflow the stack without the bound
                assert!(decode(&vec![0x81; 1_000_000], "FromCBOR", &|_| false, &order, None, crate::univ::RecordMode::Compile).is_err());
            })
            .expect("spawn the decoding thread")
            .join()
            .expect("decode without overflowing");
    }

    // each pair is the bytes and the value TLC's FromCBOR gave for them
    #[test]
    fn decodes_as_tlc() {
        let ab = rec(&[("a", i(1)), ("b", i(2))]);
        let cases: Vec<(&[u8], Value)> = vec![
            (&[0], i(0)),
            (&[24, 5], i(5)),
            (&[25, 0, 5], i(5)),
            (&[26, 0, 0, 0, 5], i(5)),
            (&[27, 0, 0, 0, 0, 0, 0, 0, 5], i(5)),
            (&[58, 127, 255, 255, 255], i(-2147483648)),
            (&[26, 127, 255, 255, 255], i(2147483647)),
            (&[59, 0, 0, 0, 0, 127, 255, 255, 255], i(-2147483648)),
            (&[245], Value::Bool(true)),
            (&[244], Value::Bool(false)),
            (&[96], s("")),
            (&[98, 195, 169], s("é")),
            (&[120, 1, 97], s("a")),
            (&[128], Value::tuple_entries(vec![])),
            (&[152, 2, 1, 2], Value::tuple_entries(vec![i(1), i(2)])),
            (&[160], Value::tuple_entries(vec![])),
            (
                &[162, 1, 10, 2, 20],
                Value::tuple_entries(vec![i(10), i(20)]),
            ),
            (
                &[162, 2, 20, 1, 10],
                Value::tuple_entries(vec![i(10), i(20)]),
            ),
            (
                &[162, 97, 98, 1, 97, 97, 2],
                rec(&[("a", i(2)), ("b", i(1))]),
            ),
            (&[162, 2, 3, 5, 7], fun(&[(i(2), i(3)), (i(5), i(7))])),
            (&[217, 1, 2, 131, 3, 1, 2], set(&[i(1), i(2), i(3)])),
            (&[217, 1, 2, 128], set(&[])),
            (&[218, 0, 0, 1, 2, 128], set(&[])),
            (
                &[217, 128, 232, 130, 130, 5, 7, 130, 2, 3],
                fun(&[(i(2), i(3)), (i(5), i(7))]),
            ),
            (&[217, 128, 232, 128], Value::tuple_entries(vec![])),
            (
                &[217, 128, 232, 129, 130, 1, 9],
                Value::tuple_entries(vec![i(9)]),
            ),
            (&[217, 128, 232, 129, 130, 97, 97, 9], rec(&[("a", i(9))])),
            (&[216, 39, 97, 109], m("m")),
            (&[216, 39, 99, 65, 95, 120], m("A_x")),
            (&[217, 1, 2, 130, 216, 39, 97, 109, 1], set(&[m("m"), i(1)])),
            (
                &[161, 129, 1, 2],
                fun(&[(Value::tuple_entries(vec![i(1)]), i(2))]),
            ),
            (&[161, 216, 39, 97, 109, 1], fun(&[(m("m"), i(1))])),
            (
                &[217, 1, 2, 130, 130, 1, 1, 130, 2, 97, 97],
                set(&[
                    Value::tuple_entries(vec![i(1), i(1)]),
                    Value::tuple_entries(vec![i(2), s("a")]),
                ]),
            ),
            (
                &[162, 97, 97, 1, 216, 39, 97, 109, 2],
                fun(&[(s("a"), i(1)), (m("m"), i(2))]),
            ),
            // a longer record listed before a tuple or function: the sort compares the
            // tuple or function with the record, which TLC can do
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 129, 1],
                set(&[Value::tuple_entries(vec![i(1)]), ab.clone()]),
            ),
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 161, 5, 7],
                set(&[fun(&[(i(5), i(7))]), ab.clone()]),
            ),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 97, 109],
                set(&[m("m"), m("A_x")]),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 121, 216, 39, 99, 65, 95, 120,
                ],
                set(&[m("A_x"), m("A_y")]),
            ),
            (
                &[
                    217, 1, 2, 131, 217, 1, 2, 129, 1, 217, 1, 2, 128, 217, 1, 2, 130, 1, 2,
                ],
                set(&[set(&[]), set(&[i(1)]), set(&[i(1), i(2)])]),
            ),
        ];
        for (bytes, v) in cases {
            assert_eq!(dec(bytes), Ok(v), "{bytes:?}");
        }
    }

    // each pair is the bytes and the message TLC's FromCBOR stopped with
    #[test]
    fn rejects_as_tlc() {
        let ends = "the input ends inside a CBOR data item";
        let float = "TLC cannot represent a floating-point number";
        let indefinite = "indefinite-length items are not supported";
        let pairs = "tag 33000 must enclose an array of [key, value] arrays";
        let utf8 = "a text string is not valid UTF-8";
        let cases: Vec<(&[u8], String)> = vec![
            (&[], format!("{ends} at byte 0.")),
            (&[24], format!("{ends} at byte 0.")),
            (
                &[0, 0],
                "there are bytes after the first CBOR data item at byte 1.".into(),
            ),
            (&[97], format!("{ends} at byte 0.")),
            (&[130, 1], format!("{ends} at byte 0.")),
            (
                &[26, 128, 0, 0, 0],
                "the integer 2147483648 is outside TLC's range -2147483648..2147483647 at \
                 byte 0."
                    .into(),
            ),
            (
                &[58, 128, 0, 0, 0],
                "the integer -2147483649 is outside TLC's range -2147483648..2147483647 at \
                 byte 0."
                    .into(),
            ),
            (
                &[59, 255, 255, 255, 255, 255, 255, 255, 255],
                "the integer -18446744073709551616 is outside TLC's range \
                 -2147483648..2147483647 at byte 0."
                    .into(),
            ),
            (
                &[27, 255, 255, 255, 255, 255, 255, 255, 255],
                "the integer 18446744073709551615 is outside TLC's range \
                 -2147483648..2147483647 at byte 0."
                    .into(),
            ),
            (&[249, 0, 0], format!("{float} at byte 0.")),
            (&[250, 0, 0, 0, 0], format!("{float} at byte 0.")),
            (&[251], format!("{float} at byte 0.")),
            (
                &[64],
                "a byte string has no TLA+ counterpart at byte 0.".into(),
            ),
            (&[246], "null has no TLA+ counterpart at byte 0.".into()),
            (
                &[247],
                "undefined has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[224],
                "a CBOR simple value has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[248, 32],
                "a CBOR simple value has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[252],
                "the initial byte 0xfc is not well-formed at byte 0.".into(),
            ),
            (
                &[255],
                "the initial byte 0xff is not well-formed at byte 0.".into(),
            ),
            (&[95], format!("{indefinite} at byte 0.")),
            (&[127], format!("{indefinite} at byte 0.")),
            (&[159], format!("{indefinite} at byte 0.")),
            (&[191], format!("{indefinite} at byte 0.")),
            (
                &[28],
                "the initial byte 0x1c is not well-formed at byte 0.".into(),
            ),
            (
                &[31],
                "the initial byte 0x1f is not well-formed at byte 0.".into(),
            ),
            (
                &[223],
                "the initial byte 0xdf is not well-formed at byte 0.".into(),
            ),
            (&[192, 0], "tag 0 has no TLA+ counterpart at byte 0.".into()),
            (
                &[217, 1, 3, 128],
                "tag 259 has no TLA+ counterpart at byte 0.".into(),
            ),
            (
                &[216, 39, 1],
                "tag 39 must enclose a text string at byte 0.".into(),
            ),
            (
                &[216, 39, 97, 122],
                "the model value z is not defined in the model at byte 0. Declare it in the \
                 .cfg or create it with TLCExt!TLCModelValue(\"z\")."
                    .into(),
            ),
            (
                &[217, 1, 2, 1],
                "tag 258 must enclose an array at byte 0.".into(),
            ),
            (&[217, 128, 232, 1], format!("{pairs} at byte 0.")),
            (&[217, 128, 232, 129, 1], format!("{pairs} at byte 0.")),
            (&[217, 128, 232, 129, 129, 1], format!("{pairs} at byte 0.")),
            (&[98, 255, 254], format!("{utf8} at byte 0.")),
            (&[98, 192, 128], format!("{utf8} at byte 0.")),
            (&[99, 237, 160, 128], format!("{utf8} at byte 0.")),
            (
                &[217, 1, 2, 130, 1, 24, 1],
                "the element 1 occurs twice at byte 0.".into(),
            ),
            (
                &[162, 1, 2, 1, 3],
                "the key 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 1, 97, 97],
                "TLC cannot compare the elements 1 and \"a\" at byte 0.".into(),
            ),
            (
                &[162, 1, 2, 97, 97, 3],
                "TLC cannot compare the keys 1 and \"a\" at byte 0.".into(),
            ),
            (
                &[217, 128, 232, 130, 130, 1, 2, 130, 1, 3],
                "the key 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 1],
                "TLC cannot compare the elements A_x and 1 at byte 0.".into(),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 99, 66, 95, 120,
                ],
                "TLC cannot compare the elements A_x and B_x at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 217, 1, 2, 129, 1, 217, 1, 2, 129, 97, 97],
                "TLC cannot compare the elements {1} and {\"a\"} at byte 0.".into(),
            ),
            (
                &[187, 64, 0, 0, 0, 0, 0, 0, 0],
                format!("{ends} at byte 0."),
            ),
            (
                &[155, 255, 255, 255, 255, 255, 255, 255, 255],
                format!("{ends} at byte 0."),
            ),
            // the outer array's second item is owed a byte, which the inner array may not claim
            (&[130, 131, 0, 0, 0], format!("{ends} at byte 1.")),
            (&[130, 98, 97, 97], format!("{ends} at byte 1.")),
            (
                &[217, 1, 2, 130, 129, 1, 162, 97, 97, 1, 97, 98, 2],
                "TLC cannot compare the elements <<1>> and [a |-> 1, b |-> 2] at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 162, 5, 7, 6, 8, 161, 97, 97, 1],
                "TLC cannot compare the elements (5 :> 7 @@ 6 :> 8) and [a |-> 1] at byte 0."
                    .into(),
            ),
            (
                &[217, 1, 2, 130, 161, 5, 7, 162, 97, 97, 1, 97, 98, 2],
                "TLC cannot compare the elements (5 :> 7) and [a |-> 1, b |-> 2] at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 129, 1, 161, 216, 39, 97, 109, 1],
                "TLC cannot compare the elements <<1>> and (m :> 1) at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 1, 1],
                "the element 1 occurs twice at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 131, 2, 97, 97, 1],
                "TLC cannot compare the elements 2 and \"a\" at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 245, 0],
                "TLC cannot compare the elements TRUE and 0 at byte 0.".into(),
            ),
            (
                &[217, 1, 2, 130, 217, 1, 2, 128, 128],
                "TLC cannot compare the elements {} and <<>> at byte 0.".into(),
            ),
            (
                &[216, 39, 0],
                "tag 39 must enclose a text string at byte 0.".into(),
            ),
            (&[216, 39], format!("{ends} at byte 2.")),
            (&[217, 1, 2], format!("{ends} at byte 3.")),
            (
                &[217, 128, 232, 129, 131, 1, 2, 3],
                format!("{pairs} at byte 0."),
            ),
            (&[217, 128, 232, 129, 130, 1], format!("{ends} at byte 4.")),
            (
                &[217, 1, 2, 132, 1, 2, 3, 2],
                "the element 2 occurs twice at byte 0.".into(),
            ),
        ];
        for (bytes, msg) in cases {
            assert_eq!(
                dec(bytes),
                Err(module_error(format!("FromCBOR: {msg}"))),
                "{bytes:?}"
            );
        }
    }

    // a shorter record sorts before a tuple, and the Java's duplicate scan then compares the
    // record with the tuple outside its catch, so TLC reports its own comparison failure
    #[test]
    fn reports_tlc_failure_from_duplicate_scan() {
        assert_eq!(
            dec(&[217, 1, 2, 130, 161, 97, 97, 1, 130, 1, 2]),
            Err(module_error(
                "Attempted to compare record:\n[a |-> 1]\nwith non-record\n<<1, 2>>".into()
            ))
        );
    }

    #[test]
    fn names_the_operator_in_errors() {
        let e = decode(
            &[246],
            "CBORDeserialize could not read /tmp/x.cbor",
            &known,
            &TlcOrder::default(),
            None,
            crate::univ::RecordMode::Compile,
        );
        assert_eq!(
            e,
            Err(module_error(
                "CBORDeserialize could not read /tmp/x.cbor: null has no TLA+ counterpart at \
                 byte 0."
                    .into()
            ))
        );
    }

    // TimSort starts a new run only after comparing adjacent elements
    #[test]
    fn long_sets_sort_and_reject() {
        let mut bytes = vec![217, 1, 2, 152, 40];
        bytes.extend(
            (0..40u8)
                .rev()
                .flat_map(|n| if n < 24 { vec![n] } else { vec![24, n] }),
        );
        assert_eq!(dec(&bytes), Ok(set(&(0..40).map(i).collect::<Vec<_>>())));
        let mut dup = vec![217, 1, 2, 152, 33];
        dup.extend(0..23u8);
        dup.extend([
            24, 30, 24, 31, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 24, 0,
        ]);
        assert!(
            dec(&dup)
                .unwrap_err()
                .message()
                .ends_with("occurs twice at byte 0.")
        );
        let mut mixed = vec![217, 1, 2, 152, 33];
        mixed.extend(0..23u8);
        mixed.extend([
            24, 23, 24, 24, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 31, 97, 97,
        ]);
        let e = dec(&mixed).unwrap_err();
        assert!(
            matches!(&e, crate::univ::Fault::Module(m) if m.starts_with("FromCBOR: TLC cannot compare the elements")),
            "{e}"
        );
        // a pairwise merge would compare TRUE with 3 before reaching 1
        let mut mixed = vec![217, 1, 2, 152, 32, 0, 1, 245];
        mixed.extend(3..24);
        mixed.extend(32..40);
        assert_eq!(
            dec(&mixed),
            Err(warpspec_value::Fault::Module(
                "FromCBOR: TLC cannot compare the elements 1 and TRUE at byte 0.".into()
            ))
        );
    }
}
