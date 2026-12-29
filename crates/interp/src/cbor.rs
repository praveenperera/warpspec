//! CBOR adapter for budgeted interpreter values
use crate::error::{Fault, R};
use crate::value::{Budget, Interner, Value};

pub(crate) use warpspec_tlc_value::cbor::decode_value as decode;

/// Decodes FromCBOR's bytes at the Java method boundary.
pub(crate) fn from_cbor(
    bytes: &[u8],
    interner: &Interner,
    known_model: &dyn Fn(&str) -> bool,
    budget: Budget<'_>,
) -> R<Value> {
    decode(bytes, "FromCBOR", interner, known_model, budget).map_err(|fault| match fault {
        // Decoder diagnostics carry the operator prefix. Errors from comparing
        // decoded TLC values directly have no prefix and keep their own class.
        Fault::Eval(message) if message.starts_with("FromCBOR: ") => Fault::Module(message),
        fault => fault,
    })
}

/// The CBOR encoding of `v`, as `ToCBOR` gives it; `op` names the operator in error
/// messages, such as `ToCBOR` or `CBORSerialize`
pub(crate) fn encode(v: &Value, op: &str, budget: Budget<'_>) -> R<Vec<u8>> {
    warpspec_tlc_value::cbor::encode(v, op, &budget)
}

#[cfg(test)]
mod tests {
    use warpspec_tlc_value::LazySet;

    use super::*;
    use crate::value::Items;
    use warpspec_tlc_value::{Atom, Dom, Interner, Lazy, cbor::MAX_DEPTH};
    use warpspec_value::Fault;

    fn lazy(l: Lazy) -> Value {
        Value::Lazy(LazySet::new(l))
    }

    /// Builds values with one interner, as decoding them does
    struct T(Interner);

    impl T {
        fn new() -> Self {
            T(Interner::default())
        }

        fn s(&self, x: &str) -> Value {
            Value::Str(self.0.atom(x))
        }

        fn m(&self, x: &str) -> Value {
            Value::Model(self.0.atom(x))
        }

        fn a(&self, x: &str) -> Atom {
            self.0.atom(x)
        }

        fn rec(&self, fs: &[(&str, Value)]) -> Value {
            Value::rec(
                fs.iter().map(|(k, v)| (self.a(k), v.clone())).collect(),
                Budget::TLC32_TEST,
            )
            .unwrap()
        }

        fn dec(&self, b: &[u8]) -> R<Value> {
            decode(b, "FromCBOR", &self.0, &known, Budget::TLC32_TEST)
        }
    }

    fn i(n: i64) -> Value {
        Value::Int(n)
    }

    fn seq(xs: &[Value]) -> Value {
        Value::seq(xs.to_vec(), Budget::TLC32_TEST).unwrap()
    }

    fn fun(kv: &[(Value, Value)]) -> Value {
        Value::fun(kv.to_vec(), Dom::Listed, Budget::TLC32_TEST).unwrap()
    }

    fn set(xs: &[Value]) -> Value {
        Value::set(xs.to_vec(), Budget::TLC32_TEST, true).unwrap()
    }

    /// The model values of the cfg the TLC runs declared
    fn known(name: &str) -> bool {
        ["m", "n", "A_x", "A_y", "B_x"].contains(&name)
    }

    // each pair is a value and the bytes TLC's ToCBOR gave for it
    #[test]
    fn encodes_as_tlc() {
        let t = T::new();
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
            (Value::TRUE, vec![245]),
            (Value::FALSE, vec![244]),
            (t.s(""), vec![96]),
            (t.s("a"), vec![97, 97]),
            (t.s("é"), vec![98, 195, 169]),
            (t.s(long), long_bytes),
            (seq(&[]), vec![128]),
            (seq(&[i(1), t.s("a")]), vec![130, 1, 97, 97]),
            (
                t.rec(&[("a", i(1)), ("bb", i(2))]),
                vec![162, 97, 97, 1, 98, 98, 98, 2],
            ),
            (
                t.rec(&[("bb", i(1)), ("a", i(2)), ("c", seq(&[]))]),
                vec![163, 97, 97, 2, 97, 99, 128, 98, 98, 98, 1],
            ),
            (fun(&[(t.s("a"), i(1))]), vec![161, 97, 97, 1]),
            (
                fun(&[(i(2), i(3)), (i(5), i(7))]),
                vec![217, 128, 232, 130, 130, 2, 3, 130, 5, 7],
            ),
            (fun(&[(i(0), i(1))]), vec![217, 128, 232, 129, 130, 0, 1]),
            (
                fun(&[
                    (i(-1), t.s("x")),
                    (i(300), Value::TRUE),
                    (i(7), Value::FALSE),
                ]),
                vec![
                    217, 128, 232, 131, 130, 7, 244, 130, 25, 1, 44, 245, 130, 32, 97, 120,
                ],
            ),
            (
                fun(&[(t.m("m"), t.m("m")), (t.m("n"), t.m("n"))]),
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
                set(&[t.s("b"), t.s("a"), t.s("aa")]),
                vec![217, 1, 2, 131, 97, 97, 97, 98, 98, 97, 97],
            ),
            (
                set(&[seq(&[i(1)]), seq(&[]), seq(&[i(1), i(2)])]),
                vec![217, 1, 2, 131, 128, 129, 1, 130, 1, 2],
            ),
            (
                seq(&[
                    set(&[i(1), i(2)]),
                    t.rec(&[("a", set(&[t.m("m")]))]),
                    seq(&[seq(&[])]),
                ]),
                vec![
                    131, 217, 1, 2, 130, 1, 2, 161, 97, 97, 217, 1, 2, 129, 216, 39, 97, 109, 129,
                    128,
                ],
            ),
            (t.m("m"), vec![216, 39, 97, 109]),
            (t.m("A_x"), vec![216, 39, 99, 65, 95, 120]),
            (
                set(&[t.m("m"), t.m("n")]),
                vec![217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97, 110],
            ),
            (
                seq(&(1..=30).map(i).collect::<Vec<_>>()),
                [152, 30]
                    .into_iter()
                    .chain(1..=23)
                    .chain((24..=30).flat_map(|n| [24, n]))
                    .collect(),
            ),
            (
                seq(&[i(100), i(200), i(300)]),
                vec![131, 24, 100, 24, 200, 25, 1, 44],
            ),
            (
                lazy(Lazy::Subset(set(&[i(1), i(2)]))),
                vec![
                    217, 1, 2, 132, 217, 1, 2, 128, 217, 1, 2, 129, 1, 217, 1, 2, 129, 2, 217, 1,
                    2, 130, 1, 2,
                ],
            ),
            (
                lazy(Lazy::FunSet(set(&[i(1), i(2)]), set(&[Value::TRUE]))),
                vec![217, 1, 2, 129, 130, 245, 245],
            ),
            (
                lazy(Lazy::RecSet(vec![
                    (t.a("a"), set(&[i(1), i(2)])),
                    (t.a("b"), set(&[t.s("x")])),
                ])),
                vec![
                    217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 97, 120, 162, 97, 97, 2, 97, 98, 97,
                    120,
                ],
            ),
            (
                lazy(Lazy::Product(vec![set(&[i(1), i(2)]), set(&[t.s("y")])])),
                vec![217, 1, 2, 130, 130, 1, 97, 121, 130, 2, 97, 121],
            ),
            (
                lazy(Lazy::Interval(1, 5)),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                set(&(1..=5).map(i).collect::<Vec<_>>()),
                vec![217, 1, 2, 133, 1, 2, 3, 4, 5],
            ),
            (
                fun(&[(t.s("a"), i(1)), (t.m("m"), i(2))]),
                vec![217, 128, 232, 130, 130, 97, 97, 1, 130, 216, 39, 97, 109, 2],
            ),
            (
                fun(&[(seq(&[i(1)]), i(2)), (seq(&[i(2), i(3)]), i(4))]),
                vec![217, 128, 232, 130, 130, 129, 1, 2, 130, 130, 2, 3, 4],
            ),
            (
                fun(&[(set(&[i(1)]), t.s("s")), (set(&[]), t.s("e"))]),
                vec![
                    217, 128, 232, 130, 130, 217, 1, 2, 128, 97, 101, 130, 217, 1, 2, 129, 1, 97,
                    115,
                ],
            ),
        ];
        for (v, bytes) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::TLC32_TEST).as_ref(),
                Ok(&bytes),
                "{v}"
            );
            // TLC's FromCBOR(ToCBOR(v)) = v holds for every value here, a lazy set coming
            // back listed
            let listed = v.clone().normalized(Budget::TLC32_TEST).unwrap();
            assert_eq!(t.dec(&bytes), Ok(listed), "{v}");
        }
    }

    // TLC's [{} -> Nat] is {<<>>} and [a : {}, b : Nat] is {}, though the interpreter lists
    // neither
    #[test]
    fn encodes_empty_domains_and_factors_as_tlc() {
        let t = T::new();
        let nat = lazy(Lazy::Nat);
        let cases = [
            (
                lazy(Lazy::FunSet(set(&[]), nat.clone())),
                vec![217, 1, 2, 129, 128],
                set(&[seq(&[])]),
            ),
            (
                lazy(Lazy::RecSet(vec![
                    (t.a("a"), set(&[])),
                    (t.a("b"), nat.clone()),
                ])),
                vec![217, 1, 2, 128],
                set(&[]),
            ),
            (
                lazy(Lazy::Product(vec![nat, lazy(Lazy::Interval(1, 0))])),
                vec![217, 1, 2, 128],
                set(&[]),
            ),
        ];
        for (v, bytes, back) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::TLC32_TEST).as_ref(),
                Ok(&bytes),
                "{v}"
            );
            assert_eq!(t.dec(&bytes), Ok(back), "{v}");
        }
    }

    #[test]
    fn empty_record_and_function_encode_as_empty_tuple() {
        assert_eq!(
            encode(
                &Value::Rec(Items::empty(), warpspec_tlc_value::RecordForm::Record),
                "ToCBOR",
                Budget::TLC32_TEST
            ),
            Ok(vec![128])
        );
        assert_eq!(
            encode(
                &Value::Fun(Items::empty(), Dom::Listed),
                "ToCBOR",
                Budget::TLC32_TEST
            ),
            Ok(vec![128])
        );
    }

    #[test]
    fn refuses_what_tlc_cannot_encode() {
        let nat = || lazy(Lazy::Nat);
        let t = T::new();
        let cases = [
            (nat(), "ToCBOR cannot encode a special set constant:\nNat"),
            (
                lazy(Lazy::Int),
                "ToCBOR cannot encode a special set constant:\nInt",
            ),
            (
                lazy(Lazy::Strings),
                "ToCBOR cannot encode a special set constant:\nSTRING",
            ),
            (
                lazy(Lazy::Seq(set(&[]))),
                "ToCBOR cannot encode a special set constant:\nSeq({})",
            ),
            (
                lazy(Lazy::Seq(set(&[i(1)]))),
                "ToCBOR cannot encode a special set constant:\nSeq({1})",
            ),
            (
                lazy(Lazy::Subset(nat())),
                "ToCBOR cannot encode an infinite set:\nSUBSET Nat",
            ),
            (
                lazy(Lazy::RecSet(vec![(t.a("a"), nat())])),
                "ToCBOR cannot encode an infinite set:\n[a : Nat]",
            ),
            (
                lazy(Lazy::Product(vec![nat(), set(&[i(1)])])),
                "ToCBOR cannot encode an infinite set:\nNat \\X {1}",
            ),
            (
                lazy(Lazy::Diff(nat(), set(&[i(0)]))),
                "ToCBOR cannot encode an infinite set:\nNat \\ {0}",
            ),
            (
                lazy(Lazy::cup(set(&[i(1)]), nat())),
                "ToCBOR cannot encode an infinite set:\n{1} \\cup Nat",
            ),
            (
                lazy(Lazy::FunSet(nat(), set(&[i(1)]))),
                "Attempted to enumerate a set of the form [D -> R],but the domain D:\nNat\n\
                 cannot be enumerated.",
            ),
            (
                i(1 << 31),
                "ToCBOR cannot encode the integer 2147483648, outside TLC's range \
                 -2147483648..2147483647",
            ),
            (
                seq(&[i(-(1 << 31) - 1)]),
                "ToCBOR cannot encode the integer -2147483649, outside TLC's range \
                 -2147483648..2147483647",
            ),
        ];
        for (v, msg) in cases {
            assert_eq!(
                encode(&v, "ToCBOR", Budget::TLC32_TEST),
                Err(Fault::eval(msg)),
                "{v}"
            );
        }
    }

    // TLC fails to tell whether Nat \ Nat is finite, and whether ToCBOR reports that or its
    // own refusal is not known
    #[test]
    fn refuses_a_set_tlc_cannot_tell_finite() {
        let v = lazy(Lazy::Diff(lazy(Lazy::Nat), lazy(Lazy::Nat)));
        assert!(
            matches!(encode(&v, "ToCBOR", Budget::TLC32_TEST), Err(Fault::Unsupported(m)) if m.starts_with("ToCBOR on the set Nat \\ Nat"))
        );
    }

    // arrays nested past the limit fail without recursing further, where the limit itself
    // decodes
    #[test]
    fn bounds_the_nesting_it_decodes() {
        // on a stack like the interpreter thread's, which this depth needs in a debug build
        std::thread::Builder::new()
            .stack_size(crate::eval::STACK)
            .spawn(|| {
                let nested = |depth: usize| {
                    let mut b = vec![0x81; depth - 1];
                    b.push(0);
                    b
                };
                let it = Interner::default();
                let mut v = i(0);
                for _ in 1..MAX_DEPTH {
                    v = seq(&[v]);
                }
                assert!(
                    decode(
                        &nested(MAX_DEPTH),
                        "FromCBOR",
                        &it,
                        &|_| false,
                        Budget::TLC32_TEST
                    ) == Ok(v)
                );
                let e = decode(
                    &nested(MAX_DEPTH + 1),
                    "FromCBOR",
                    &it,
                    &|_| false,
                    Budget::TLC32_TEST,
                )
                .unwrap_err();
                assert_eq!(
                    e,
                    Fault::unsupported(format!(
                        "FromCBOR: CBOR nested more than {MAX_DEPTH} items deep at byte \
                         {MAX_DEPTH}, which the interpreter does not decode"
                    ))
                );
                // a million levels, which would overflow the stack without the bound
                assert!(
                    decode(
                        &vec![0x81; 1_000_000],
                        "FromCBOR",
                        &it,
                        &|_| false,
                        Budget::TLC32_TEST
                    )
                    .is_err()
                );
            })
            .expect("spawn the decoding thread")
            .join()
            .expect("decode without overflowing");
    }

    // each pair is the bytes and the value TLC's FromCBOR gave for them, the value built
    // after decoding so the decoder interns each string first
    #[test]
    fn decodes_as_tlc() {
        type Want = fn(&T) -> Value;
        let cases: Vec<(&[u8], Want)> = vec![
            (&[0], |_| i(0)),
            (&[24, 5], |_| i(5)),
            (&[25, 0, 5], |_| i(5)),
            (&[26, 0, 0, 0, 5], |_| i(5)),
            (&[27, 0, 0, 0, 0, 0, 0, 0, 5], |_| i(5)),
            (&[58, 127, 255, 255, 255], |_| i(-2147483648)),
            (&[26, 127, 255, 255, 255], |_| i(2147483647)),
            (&[59, 0, 0, 0, 0, 127, 255, 255, 255], |_| i(-2147483648)),
            (&[245], |_| Value::TRUE),
            (&[244], |_| Value::FALSE),
            (&[96], |t| t.s("")),
            (&[98, 195, 169], |t| t.s("é")),
            (&[120, 1, 97], |t| t.s("a")),
            (&[128], |_| seq(&[])),
            (&[152, 2, 1, 2], |_| seq(&[i(1), i(2)])),
            (&[160], |_| seq(&[])),
            (&[162, 1, 10, 2, 20], |_| seq(&[i(10), i(20)])),
            (&[162, 2, 20, 1, 10], |_| seq(&[i(10), i(20)])),
            (&[162, 97, 98, 1, 97, 97, 2], |t| {
                t.rec(&[("a", i(2)), ("b", i(1))])
            }),
            (&[162, 2, 3, 5, 7], |_| fun(&[(i(2), i(3)), (i(5), i(7))])),
            (&[217, 1, 2, 131, 3, 1, 2], |_| set(&[i(1), i(2), i(3)])),
            (&[217, 1, 2, 128], |_| set(&[])),
            (&[218, 0, 0, 1, 2, 128], |_| set(&[])),
            (&[217, 128, 232, 130, 130, 5, 7, 130, 2, 3], |_| {
                fun(&[(i(2), i(3)), (i(5), i(7))])
            }),
            (&[217, 128, 232, 128], |_| seq(&[])),
            (&[217, 128, 232, 129, 130, 1, 9], |_| seq(&[i(9)])),
            (&[217, 128, 232, 129, 130, 97, 97, 9], |t| {
                t.rec(&[("a", i(9))])
            }),
            (&[216, 39, 97, 109], |t| t.m("m")),
            (&[216, 39, 99, 65, 95, 120], |t| t.m("A_x")),
            (&[217, 1, 2, 130, 216, 39, 97, 109, 1], |t| {
                set(&[t.m("m"), i(1)])
            }),
            (&[161, 129, 1, 2], |_| fun(&[(seq(&[i(1)]), i(2))])),
            (&[161, 216, 39, 97, 109, 1], |t| fun(&[(t.m("m"), i(1))])),
            (&[217, 1, 2, 130, 130, 1, 1, 130, 2, 97, 97], |t| {
                set(&[seq(&[i(1), i(1)]), seq(&[i(2), t.s("a")])])
            }),
            (&[162, 97, 97, 1, 216, 39, 97, 109, 2], |t| {
                fun(&[(t.s("a"), i(1)), (t.m("m"), i(2))])
            }),
            (
                &[217, 1, 2, 130, 216, 39, 99, 65, 95, 120, 216, 39, 97, 109],
                |t| set(&[t.m("m"), t.m("A_x")]),
            ),
            (
                &[
                    217, 1, 2, 130, 216, 39, 99, 65, 95, 121, 216, 39, 99, 65, 95, 120,
                ],
                |t| set(&[t.m("A_x"), t.m("A_y")]),
            ),
            (
                &[
                    217, 1, 2, 131, 217, 1, 2, 129, 1, 217, 1, 2, 128, 217, 1, 2, 130, 1, 2,
                ],
                |_| set(&[set(&[]), set(&[i(1)]), set(&[i(1), i(2)])]),
            ),
        ];
        for (bytes, want) in cases {
            let t = T::new();
            let got = t.dec(bytes);
            assert_eq!(got, Ok(want(&t)), "{bytes:?}");
        }
    }

    // strings rank as the decoder reads them, after every string interned before
    #[test]
    fn interns_strings_in_reading_order() {
        let t = T::new();
        t.s("z");
        let v = t.dec(&[217, 1, 2, 131, 97, 98, 97, 122, 97, 97]).unwrap();
        assert_eq!(v.to_string(), "{\"z\", \"b\", \"a\"}");
    }

    // the incoming tuple or function compares sizes before inspecting record keys
    #[test]
    fn sorts_shorter_functions_before_records() {
        let cases: [(&[u8], Value); 2] = [
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 129, 1],
                seq(&[i(1)]),
            ),
            (
                &[217, 1, 2, 130, 162, 97, 97, 1, 97, 98, 2, 161, 5, 7],
                fun(&[(i(5), i(7))]),
            ),
        ];
        for (bytes, first) in cases {
            let t = T::new();
            let decoded = t.dec(bytes).unwrap();
            let record = t.rec(&[("a", i(1)), ("b", i(2))]);
            assert_eq!(&**decoded.listed().unwrap(), &[first, record], "{bytes:?}");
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
                T::new().dec(bytes),
                Err(Fault::eval(format!("FromCBOR: {msg}"))),
                "{bytes:?}"
            );
        }
    }

    // a shorter record sorts before a tuple, and the Java's duplicate scan then compares the
    // record with the tuple outside its catch, so TLC reports its own comparison failure
    #[test]
    fn reports_tlc_failure_from_duplicate_scan() {
        assert_eq!(
            T::new().dec(&[217, 1, 2, 130, 161, 97, 97, 1, 130, 1, 2]),
            Err(Fault::eval(
                "Attempted to compare record:\n[a |-> 1]\nwith non-record\n<<1, 2>>"
            ))
        );
    }

    #[test]
    fn names_the_operator_in_errors() {
        let it = Interner::default();
        let e = decode(
            &[246],
            "CBORDeserialize could not read /tmp/x.cbor",
            &it,
            &known,
            Budget::TLC32_TEST,
        );
        assert_eq!(
            e,
            Err(Fault::eval(
                "CBORDeserialize could not read /tmp/x.cbor: null has no TLA+ counterpart at \
                 byte 0."
            ))
        );
    }

    // TimSort starts a new run only after comparing adjacent elements
    #[test]
    fn long_sets_sort_and_reject() {
        let t = T::new();
        let mut bytes = vec![217, 1, 2, 152, 40];
        bytes.extend(
            (0..40u8)
                .rev()
                .flat_map(|n| if n < 24 { vec![n] } else { vec![24, n] }),
        );
        assert_eq!(t.dec(&bytes), Ok(set(&(0..40).map(i).collect::<Vec<_>>())));
        let mut dup = vec![217, 1, 2, 152, 33];
        dup.extend(0..23u8);
        dup.extend([
            24, 30, 24, 31, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 24, 0,
        ]);
        let e = t.dec(&dup).unwrap_err();
        assert!(
            matches!(&e, Fault::Eval(m) if m.ends_with("occurs twice at byte 0.")),
            "{e}"
        );
        let mut mixed = vec![217, 1, 2, 152, 33];
        mixed.extend(0..23u8);
        mixed.extend([
            24, 23, 24, 24, 24, 25, 24, 26, 24, 27, 24, 28, 24, 29, 24, 30, 24, 31, 97, 97,
        ]);
        let e = t.dec(&mixed).unwrap_err();
        assert!(
            matches!(&e, Fault::Eval(m) if m.starts_with("FromCBOR: TLC cannot compare the elements")),
            "{e}"
        );
        // a pairwise merge would compare TRUE with 3 before reaching 1
        let mut mixed = vec![217, 1, 2, 152, 32, 0, 1, 245];
        mixed.extend(3..24);
        mixed.extend(32..40);
        assert_eq!(
            t.dec(&mixed),
            Err(Fault::Eval(
                "FromCBOR: TLC cannot compare the elements 1 and TRUE at byte 0.".into()
            ))
        );
    }
}
