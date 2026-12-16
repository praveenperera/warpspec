//! The canonical-value boundary: what converts, what converts back, and what TLC's heap
//! history keeps out

use std::cmp::Ordering;

use warpspec_value::canon::{self, Build, OpFault, Tree};
use warpspec_value::{
    Budget, CanonError, CanonValue, Dom, DomainOrder, IdentitySensitive, Interner, Items, Lazy,
    LazySet, NoAnswer, Refusal, RuntimeClass, Value, cmp, eq,
};

const B: Budget<'static> = Budget::OUTSIDE_EVAL;

fn tuple(xs: Vec<Value>) -> Value {
    Value::tuple(Items::small(xs))
}

fn set(xs: Vec<Value>) -> Value {
    Value::set(xs, B, true).unwrap()
}

/// Values the evaluator builds in their canonical classes, nested several ways
fn canonical(i: &Interner) -> Vec<Value> {
    let (a, b, z) = (i.atom("a"), i.atom("b"), i.atom("z"));
    let scalars = vec![
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(-3),
        Value::Int(0),
        Value::Int(7),
        Value::Str(a.clone()),
        Value::Str(z.clone()),
        Value::Model(i.atom("m1")),
        Value::Model(i.atom("p_1")),
    ];
    let mut xs = scalars.clone();
    xs.push(set(vec![]));
    xs.push(set(vec![Value::Int(2), Value::Int(1), Value::Int(2)]));
    xs.push(set(vec![Value::Str(z.clone()), Value::Str(a.clone())]));
    xs.push(set(vec![
        Value::Model(i.atom("p_2")),
        Value::Model(i.atom("p_1")),
    ]));
    xs.push(tuple(vec![]));
    xs.push(tuple(vec![Value::Int(1), Value::Str(b.clone())]));
    xs.push(tuple(vec![set(vec![Value::Int(1)]), tuple(vec![])]));
    xs.push(
        Value::rec(
            vec![
                (z.clone(), Value::Int(1)),
                (a.clone(), set(vec![Value::Bool(true)])),
            ],
            B,
        )
        .unwrap(),
    );
    xs.push(
        Value::fun(
            vec![
                (Value::Int(5), Value::Bool(true)),
                (Value::Int(2), Value::Bool(false)),
            ],
            Dom::Listed,
            B,
        )
        .unwrap(),
    );
    xs.push(
        Value::fun(
            vec![
                (set(vec![Value::Int(1)]), Value::Int(0)),
                (set(vec![]), Value::Int(1)),
            ],
            Dom::Listed,
            B,
        )
        .unwrap(),
    );
    xs.push(set(vec![
        tuple(vec![Value::Int(1), Value::Int(2)]),
        tuple(vec![Value::Int(1)]),
        tuple(vec![]),
    ]));
    xs
}

#[test]
fn canonical_values_convert_back_to_the_same_runtime_identity() {
    let i = Interner::default();
    for v in canonical(&i) {
        let c = v
            .to_canon(B)
            .unwrap_or_else(|e| panic!("{v} has no canonical value: {e}"));
        let back = c.to_value();
        let unchecked = v
            .fcn_spec()
            .is_some_and(|s| s.order == DomainOrder::Unchecked);
        if unchecked {
            // the walk compared the keys in TLC's order, so the layout comes back checked
            assert_eq!(back.fcn_spec().unwrap().order, DomainOrder::Normalized);
            assert_eq!(back.fcn_spec().unwrap().kind, v.fcn_spec().unwrap().kind);
            assert_eq!(back.runtime_class(), v.runtime_class());
            assert_eq!(back.domain_form(), v.domain_form());
            assert_eq!(back.normalization(), v.normalization());
        } else {
            assert!(back.same_runtime_identity(&v), "{v} came back as {back}");
        }
        assert_eq!(c.to_string(), v.to_string());
        assert_eq!(back.to_canon(B).unwrap(), c);
        assert!(
            back.to_canon(B)
                .unwrap()
                .to_value()
                .same_runtime_identity(&back)
        );
    }
}

#[test]
fn a_function_built_in_key_order_keeps_its_identity_through_canon() {
    let v = Value::insertion_function(
        vec![
            (Value::Int(2), Value::Int(10)),
            (Value::Int(5), Value::Int(20)),
        ],
        B,
    )
    .unwrap();
    assert_eq!(v.fcn_spec().unwrap().order, DomainOrder::Normalized);
    let back = v.to_canon(B).unwrap().to_value();
    assert!(back.same_runtime_identity(&v), "{v} came back as {back}");
    assert_eq!(back.to_string(), "(2 :> 10 @@ 5 :> 20)");
}

#[test]
fn canonical_order_and_equality_agree_with_the_object_model() {
    let i = Interner::default();
    let vs = canonical(&i);
    let cs: Vec<CanonValue> = vs.iter().map(|v| v.to_canon(B).unwrap()).collect();
    let mut compared = 0;
    for (x, cx) in vs.iter().zip(&cs) {
        for (y, cy) in vs.iter().zip(&cs) {
            match (cmp(x, y, B), cx.tlc_cmp(cy)) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a, b, "{x} vs {y}");
                    compared += 1;
                }
                (Err(_), Err(_)) => {}
                (a, b) => panic!("{x} vs {y}: object model {a:?}, canonical {b:?}"),
            }
            match (eq(x, y, B), cx.tlc_eq(cy)) {
                (Ok(a), Ok(b)) => assert_eq!(a, b, "{x} = {y}"),
                (Err(_), Err(_)) => {}
                (a, b) => panic!("{x} = {y}: object model {a:?}, canonical {b:?}"),
            }
        }
    }
    assert!(compared > vs.len() * 4, "only {compared} pairs compared");
    // a string never compares with an integer
    assert!(matches!(
        CanonValue::Int(1).tlc_cmp(&CanonValue::Str(i.atom("a"))),
        Err(OpFault::Incomparable { .. })
    ));
}

#[test]
fn a_set_built_in_storage_order_converts_in_tlc_order() {
    let i = Interner::with_order(["z", "a"].map(String::from));
    let (a, z) = (i.atom("a"), i.atom("z"));
    let v = set(vec![Value::Str(a.clone()), Value::Str(z.clone())]);
    let c = v.to_canon(B).unwrap();
    // TLC orders strings by when they were first interned, so "z" comes first
    assert_eq!(
        c,
        CanonValue::Set(vec![CanonValue::Str(z), CanonValue::Str(a)].into())
    );
    assert_eq!(c.to_string(), "{\"z\", \"a\"}");
}

#[test]
fn identity_sensitive_values_are_refused() {
    let i = Interner::default();
    let (a, z) = (i.atom("a"), i.atom("z"));
    let lazy = |l| Value::Lazy(LazySet::new(l));
    let refused = |v: &Value| match v.to_canon(B) {
        Err(CanonError::IdentitySensitive(why)) => why,
        other => panic!("{v} converted: {other:?}"),
    };

    // lazy sets, intervals included, stay TLC's to enumerate
    assert_eq!(
        refused(&lazy(Lazy::Interval(1, 3))),
        IdentitySensitive::Lazy(RuntimeClass::Interval)
    );
    assert_eq!(
        refused(&lazy(Lazy::Nat)),
        IdentitySensitive::Lazy(RuntimeClass::Nat)
    );
    // and so is anything holding one
    assert_eq!(
        refused(&tuple(vec![lazy(Lazy::Strings)])),
        IdentitySensitive::Lazy(RuntimeClass::Strings)
    );

    // a record whose fields TLC has yet to sort
    let unsorted =
        Value::insertion_record(vec![(z.clone(), Value::Int(1)), (a, Value::Int(2))], B).unwrap();
    assert_eq!(refused(&unsorted), IdentitySensitive::InsertionOrder);
    // and a set literal TLC keeps in written order, though TLC holds it listed
    let literal = Value::enumeration(vec![Value::Model(i.atom("m1")), Value::Int(1)], B).unwrap();
    assert_eq!(literal.runtime_class(), RuntimeClass::SetEnum);
    assert_eq!(refused(&literal), IdentitySensitive::InsertionOrder);

    // a set whose members TLC's order cannot compare pairwise, held in storage order
    let stored = |xs: Vec<Value>| Value::Set(Items::small(xs));
    let mixed = stored(vec![Value::Int(1), Value::Str(z.clone())]);
    assert_eq!(refused(&mixed), IdentitySensitive::MixedKinds);
    // model values of two types compare with neither each other
    let typed = stored(vec![
        Value::Model(i.atom("p_1")),
        Value::Model(i.atom("q_1")),
    ]);
    assert_eq!(refused(&typed), IdentitySensitive::MixedKinds);
    // an untyped model value compares with everything
    let untyped = stored(vec![Value::Model(i.atom("m1")), Value::Int(1)]);
    assert!(untyped.to_canon(B).is_ok());
    // two sets that compare only while TLC never reaches the members that cannot
    let nested = stored(vec![
        stored(vec![Value::Int(1)]),
        stored(vec![Value::Str(z)]),
    ]);
    assert_eq!(refused(&nested), IdentitySensitive::MixedKinds);

    // a function on 1..n is a FcnRcdValue to TLC, not the tuple it would become
    let on_1_to_2 = Value::fun(
        vec![
            (Value::Int(1), Value::Int(5)),
            (Value::Int(2), Value::Int(6)),
        ],
        Dom::Listed,
        B,
    )
    .unwrap();
    assert_eq!(
        refused(&on_1_to_2),
        IdentitySensitive::Class(RuntimeClass::FcnRcd)
    );
}

#[test]
fn integers_outside_tlc_range_are_refused_not_faulted() {
    let err = Value::Int(i64::from(i32::MAX) + 1).to_canon(B).unwrap_err();
    assert!(
        matches!(
            err,
            CanonError::NoAnswer(NoAnswer::Refusal(Refusal::Unsupported(_)))
        ),
        "{err:?}"
    );
}

#[test]
fn canonical_operators_build_what_the_object_model_builds() {
    let i = Interner::default();
    let t = Tree(&i);
    let s12 = set(vec![Value::Int(1), Value::Int(2)]).to_canon(B).unwrap();
    let s23 = set(vec![Value::Int(2), Value::Int(3)]).to_canon(B).unwrap();
    let union: CanonValue = canon::ops::union::<_, canon::OpError>(&t, &s12, &s23).unwrap();
    assert_eq!(union.to_string(), "{1, 2, 3}");
    let diff: CanonValue = canon::ops::diff::<_, canon::OpError>(&t, &s12, &s23).unwrap();
    assert_eq!(diff.to_string(), "{1}");
    let powerset: CanonValue = canon::ops::subset::<_, canon::OpError>(&t, &s12).unwrap();
    assert_eq!(powerset.to_string(), "{{}, {1}, {2}, {1, 2}}");

    // a function on {1, 2} built from its graph is the sequence TLC makes of it
    let one = t.make_int(1).unwrap();
    let two = t.make_int(2).unwrap();
    let seq: CanonValue = canon::ops::function::<_, canon::OpError>(
        &t,
        vec![(two.clone(), one.clone()), (one.clone(), two.clone())],
    )
    .unwrap();
    assert_eq!(seq, CanonValue::Seq(vec![two.clone(), one.clone()].into()));
    assert_eq!(seq.to_string(), "<<2, 1>>");

    let tail: CanonValue = canon::ops::tail::<_, canon::OpError>(&t, &seq).unwrap();
    assert_eq!(tail.to_string(), "<<1>>");
    let empty = CanonValue::Seq(Vec::new().into());
    assert_eq!(
        canon::ops::head::<_, canon::OpError>(&t, &empty)
            .unwrap_err()
            .to_string(),
        "attempted to apply Head to the empty sequence"
    );
    assert_eq!(
        canon::ops::index::<_, canon::OpError>(&t, &seq, 3)
            .unwrap_err()
            .to_string(),
        OpFault::IndexOutOfBounds { index: 3, len: 2 }.to_string()
    );
    assert_eq!(s12.tlc_cmp(&s23).unwrap(), Ordering::Less);
}
