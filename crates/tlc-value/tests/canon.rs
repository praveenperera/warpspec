//! The boundary from TLC's object model into canonical values: what is admitted, that what is
//! admitted answers as the object model does for both operand orders, and what is declined

use std::cmp::Ordering;

use warpspec_sema::TlcNameOrder;
use warpspec_tlc_value::{
    Atom, Budget, Dom, Interner, Items, Lazy, LazySet, RuntimeClass, Value, cmp, eq,
};
use warpspec_value::canon::{
    self, AdmissionError, Build, CanonValue, CheckError, Decline, NameTable, OpError, OpFault, Tree,
};

const B: Budget<'static> = Budget::TLC32_TEST;

fn tuple(xs: Vec<Value>) -> Value {
    Value::tuple(Items::small(xs))
}

fn set(xs: Vec<Value>) -> Value {
    Value::set(xs, B, true).unwrap()
}

fn fun(kv: Vec<(Value, Value)>) -> Value {
    Value::fun(kv, Dom::Listed, B).unwrap()
}

fn tree() -> Tree {
    Tree::new(NameTable::new([]))
}

/// Values the evaluator builds in the classes the canonical form stands for, nested several
/// ways
fn admissible(i: &Interner) -> Vec<Value> {
    let (a, b, z) = (i.atom("a"), i.atom("b"), i.atom("z"));
    vec![
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(-3),
        Value::Int(0),
        Value::Int(7),
        Value::Str(a.clone()),
        Value::Str(z.clone()),
        Value::Model(i.atom("m1")),
        Value::Model(i.atom("p_1")),
        set(vec![]),
        set(vec![Value::Int(2), Value::Int(1), Value::Int(2)]),
        set(vec![Value::Str(z.clone()), Value::Str(a.clone())]),
        set(vec![
            Value::Model(i.atom("p_2")),
            Value::Model(i.atom("p_1")),
            Value::Model(i.atom("m1")),
        ]),
        tuple(vec![]),
        tuple(vec![Value::Int(1), Value::Str(b.clone())]),
        tuple(vec![set(vec![Value::Int(1)]), tuple(vec![])]),
        Value::rec(
            vec![
                (z.clone(), Value::Int(1)),
                (a.clone(), set(vec![Value::Bool(true)])),
            ],
            B,
        )
        .unwrap(),
        Value::rec(vec![(b.clone(), Value::Str(a.clone()))], B).unwrap(),
        fun(vec![
            (Value::Int(5), Value::Bool(true)),
            (Value::Int(2), Value::Bool(false)),
        ]),
        fun(vec![
            (Value::Int(0), Value::Int(1)),
            (Value::Int(2), Value::Int(3)),
        ]),
        fun(vec![
            (set(vec![Value::Int(1)]), Value::Int(0)),
            (set(vec![]), Value::Int(1)),
        ]),
        fun(vec![
            (Value::Model(i.atom("m1")), Value::Int(1)),
            (Value::Int(0), Value::Int(2)),
        ]),
        // tuples of three lengths join, as TLC compares tuples by length first
        set(vec![
            tuple(vec![Value::Int(1), Value::Int(2)]),
            tuple(vec![Value::Int(1)]),
            tuple(vec![]),
        ]),
        // records on different fields join, as TLC compares their fields first
        set(vec![
            Value::rec(vec![(a.clone(), Value::Int(1))], B).unwrap(),
            Value::rec(vec![(b.clone(), Value::Str(z.clone()))], B).unwrap(),
        ]),
    ]
}

/// How the core met a comparison the reference made
#[derive(Debug, PartialEq, Eq)]
enum Met {
    Answered,
    Raised,
    Declined,
}

/// The reference's answer must be the core's wherever the core answers, the reference must
/// raise TLC's error wherever the core does, and the core may decline anything else
fn agree<T: PartialEq + std::fmt::Debug>(
    what: &str,
    reference: Result<T, warpspec_value::Fault>,
    core: Result<T, CheckError>,
) -> Met {
    match (reference, core) {
        (Ok(r), Ok(c)) => {
            assert_eq!(r, c, "{what}");
            Met::Answered
        }
        (Err(_), Err(CheckError::Tlc(_))) => Met::Raised,
        (Ok(r), Err(CheckError::Tlc(e))) => {
            panic!("{what}: TLC answers {r:?}, the core raises {e}")
        }
        (_, Err(CheckError::Decline(_))) => Met::Declined,
        (Err(r), Ok(c)) => panic!("{what}: TLC raises {r}, the core answers {c:?}"),
    }
}

#[test]
fn admitted_values_print_as_the_object_model_prints_them() {
    let i = Interner::default();
    let t = tree();
    for v in admissible(&i) {
        let c = v
            .to_canon(&i, &t, B)
            .unwrap_or_else(|e| panic!("{v} was not admitted: {e}"));
        assert_eq!(c.to_string(), v.to_string());
        // admitting a value twice gives one value
        assert_eq!(v.to_canon(&i, &t, B).unwrap(), c);
    }
}

#[test]
fn decoded_string_functions_quote_keys_that_are_not_names() {
    let i = Interner::default();
    let t = tree();
    let field = |name, value| (t.names().name(name), t.int(value));
    let record = t.record(vec![field("a", 1)]).unwrap();
    let graph = t.record(vec![field("a", 1), field("$x", 2)]).unwrap();
    let decode = |v| Value::from_canon(v, &i, B).unwrap();
    assert_eq!(decode(&record).to_string(), "[a |-> 1]");
    let f = decode(&graph);
    assert_eq!(f.runtime_class(), RuntimeClass::FcnRcd);
    assert_eq!(f.to_string(), r#"("a" :> 1 @@ "$x" :> 2)"#);
}

#[test]
fn admitted_values_order_as_the_object_model_does_for_both_receivers() {
    let i = Interner::default();
    let t = tree();
    let vs = admissible(&i);
    let cs: Vec<CanonValue> = vs.iter().map(|v| v.to_canon(&i, &t, B).unwrap()).collect();
    let (mut answered, mut raised, mut declined, mut apart) = (0, 0, 0, 0);
    for (x, cx) in vs.iter().zip(&cs) {
        for (y, cy) in vs.iter().zip(&cs) {
            let c = agree(&format!("{x} vs {y}"), cmp(x, y, B), t.cmp(cx, cy));
            let e = agree(&format!("{x} = {y}"), eq(x, y, B), t.eq(cx, cy));
            let alone = agree(
                &format!("{x} against {y}"),
                cmp(x, y, B),
                canon::compare_to(&t, cx, cy),
            );
            if c == Met::Declined && e == Met::Answered {
                // two sets differ where TLC's comparison ends, at the first members they do not
                // share. Their order among other sets stays open for the members after those
                let sets = |v: &CanonValue| matches!(v.node(), canon::Node::Set(_));
                assert!(sets(cx) && sets(cy), "{x} vs {y}");
                assert_eq!(t.eq(cx, cy), Ok(false), "{x} vs {y}");
                assert_eq!(alone, Met::Answered, "{x} vs {y}");
                apart += 1;
            } else {
                // one proof decides both
                assert_eq!(c, e, "{x} vs {y}");
            }
            match c {
                Met::Answered => answered += 1,
                Met::Raised => raised += 1,
                Met::Declined => declined += 1,
            }
        }
    }
    assert!(answered > vs.len() * 4, "only {answered} pairs answered");
    assert!(raised > vs.len(), "only {raised} pairs raised TLC's error");
    assert!(declined > 0, "no pair declined");
    assert!(
        apart > 0,
        "no two sets told apart at their first unshared members"
    );
    // a string and an integer are TLC's error whichever is the receiver
    let one = Value::Int(1).to_canon(&i, &t, B).unwrap();
    let a = Value::Str(i.atom("a")).to_canon(&i, &t, B).unwrap();
    for (x, y) in [(&one, &a), (&a, &one)] {
        assert!(matches!(
            t.cmp(x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
    }
}

#[test]
fn strings_order_by_the_interner_whatever_the_storage_order() {
    let i = Interner::with_order(["z", "a"].map(String::from));
    let (a, z) = (i.atom("a"), i.atom("z"));
    let t = tree();
    let c = set(vec![Value::Str(a), Value::Str(z)])
        .to_canon(&i, &t, B)
        .unwrap();
    // TLC orders strings by when they were first interned, so "z" comes first
    assert_eq!(c.to_string(), "{\"z\", \"a\"}");
    assert_eq!(t.names().get("z").map(|n| n.rank()), Some(0));
    assert_eq!(t.names().get("a").map(|n| n.rank()), Some(1));
}

/// The decline `v` is admitted with, which it must be
fn declined(i: &Interner, t: &Tree, v: &Value) -> Decline {
    match v.to_canon(i, t, B) {
        Err(AdmissionError::Decline(d)) => d,
        other => panic!("{v} was not declined: {other:?}"),
    }
}

#[test]
fn values_whose_heap_form_matters_are_declined() {
    let i = Interner::default();
    let t = tree();
    let (a, z) = (i.atom("a"), i.atom("z"));
    let lazy = |l| Value::Lazy(LazySet::new(l));

    // other lazy sets stay TLC's to enumerate, and so does anything holding one, as does an
    // interval too long to list
    for v in [
        lazy(Lazy::Nat),
        tuple(vec![lazy(Lazy::Strings)]),
        lazy(Lazy::Interval(1, 4097)),
        tuple(vec![lazy(Lazy::Interval(0, i64::from(i32::MAX)))]),
    ] {
        assert!(matches!(declined(&i, &t, &v), Decline::Identity(_)), "{v}");
    }
    assert!(lazy(Lazy::Interval(1, 4096)).to_canon(&i, &t, B).is_ok());
    // a record whose fields TLC has yet to sort
    let unsorted = Value::insertion_record(
        vec![(z.clone(), Value::Int(1)), (a.clone(), Value::Int(2))],
        B,
    )
    .unwrap();
    assert!(matches!(declined(&i, &t, &unsorted), Decline::Identity(_)));
    // a set literal TLC keeps in written order, though TLC holds it listed
    let literal = Value::enumeration(vec![Value::Model(i.atom("m1")), Value::Int(1)], B).unwrap();
    assert_eq!(literal.runtime_class(), RuntimeClass::SetEnum);
    assert!(matches!(declined(&i, &t, &literal), Decline::Identity(_)));

    // a FcnRcdValue on 1..n or on strings is not the tuple or record its canonical form is
    let on_1_to_2 = fun(vec![
        (Value::Int(1), Value::Int(5)),
        (Value::Int(2), Value::Int(6)),
    ]);
    assert_eq!(on_1_to_2.runtime_class(), RuntimeClass::FcnRcd);
    assert!(matches!(declined(&i, &t, &on_1_to_2), Decline::Identity(_)));
    let on_strings = fun(vec![(Value::Str(a.clone()), Value::Int(5))]);
    assert!(matches!(
        declined(&i, &t, &on_strings),
        Decline::Identity(_)
    ));
    // a RecordValue prints a field that is no name verbatim, where its canonical form, a
    // function on strings, prints it quoted
    let node = Value::rec(vec![(i.atom("node-1"), Value::Int(1))], B).unwrap();
    assert_eq!(node.to_string(), "[node-1 |-> 1]");
    assert!(matches!(declined(&i, &t, &node), Decline::Identity(_)));
    // an integer past TLC's 32 bits
    let big = i64::from(i32::MAX) + 1;
    assert_eq!(
        Value::Int(big).to_canon(&i, &t, B),
        Err(AdmissionError::IntegerWidth(big))
    );
}

/// An interval has the canonical value of the enumeration of its members, and compares with
/// every admitted value as that enumeration does, whichever is the receiver
#[test]
fn an_interval_is_admitted_as_the_set_of_its_members() {
    let i = Interner::default();
    let t = tree();
    let interval = |lo, hi| Value::Lazy(LazySet::new(Lazy::Interval(lo, hi)));
    let listed = |lo, hi| set((lo..=hi).map(Value::Int).collect());
    let canon = |v: &Value| v.to_canon(&i, &t, B).unwrap();
    assert_eq!(canon(&interval(1, 3)).to_string(), "{1, 2, 3}");
    for (lo, hi) in [(1, 3), (-2, 0), (5, 5), (3, 1)] {
        let (v, l) = (interval(lo, hi), listed(lo, hi));
        assert_eq!(canon(&v), canon(&l), "{v}");
        assert_eq!(
            canon(&tuple(vec![v.clone(), l.clone()])),
            canon(&tuple(vec![l.clone(), v.clone()])),
            "{v} in a tuple"
        );
        for x in admissible(&i) {
            let cx = canon(&x);
            for (a, b, ca, cb) in [(&v, &x, canon(&v), cx.clone()), (&x, &v, cx, canon(&v))] {
                agree(&format!("{a} vs {b}"), cmp(a, b, B), t.cmp(&ca, &cb));
                agree(&format!("{a} = {b}"), eq(a, b, B), t.eq(&ca, &cb));
            }
        }
    }
}

#[test]
fn collections_whose_members_do_not_all_compare_are_declined() {
    let i = Interner::default();
    let t = tree();
    let z = i.atom("z");
    let stored = |xs: Vec<Value>| Value::Set(Items::small(xs));
    for v in [
        stored(vec![Value::Int(1), Value::Str(z.clone())]),
        // model values of two types compare with neither each other
        stored(vec![
            Value::Model(i.atom("p_1")),
            Value::Model(i.atom("q_1")),
        ]),
        // an untyped model value compares with every member, but does not erase the
        // constraint the others put on each other
        stored(vec![
            Value::Model(i.atom("y")),
            Value::Int(1),
            Value::Model(i.atom("p_1")),
        ]),
        // two sets of members that do not compare
        stored(vec![
            stored(vec![Value::Int(1)]),
            stored(vec![Value::Str(z.clone())]),
        ]),
        // tuples of one length that differ in the sort of a later element: TLC compares
        // that element only where the earlier ones are equal, which no sort proves
        stored(vec![
            tuple(vec![Value::Int(0), Value::Str(z.clone())]),
            tuple(vec![Value::Int(1), Value::Bool(true)]),
        ]),
        // a function whose keys do not compare
        Value::Fun(
            Items::small(vec![
                (Value::Int(0), Value::Int(1)),
                (Value::Str(z.clone()), Value::Int(2)),
            ]),
            Dom::Listed,
        ),
    ] {
        assert!(matches!(declined(&i, &t, &v), Decline::Mixed { .. }), "{v}");
    }
    // an untyped model value beside an integer compares with it
    let untyped = stored(vec![Value::Model(i.atom("m1")), Value::Int(1)]);
    assert!(untyped.to_canon(&i, &t, B).is_ok());
}

#[test]
fn names_whose_rank_is_not_the_interners_are_declined() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    // a name of another interner
    let other = Interner::with_order(["b", "a"].map(String::from));
    let t = tree();
    let foreign = Value::Str(other.atom("a"));
    assert!(matches!(declined(&i, &t, &foreign), Decline::NameOrder(_)));
    // a staged name, outside every interner
    let staged = Value::Str(Atom::staged("a", None, TlcNameOrder::new(["a".into()])));
    assert!(matches!(declined(&i, &t, &staged), Decline::NameOrder(_)));
    // a tree that already ranks the name otherwise
    let ranked_otherwise = Tree::new(NameTable::new(["b", "a"]));
    let a = Value::Str(i.atom("a"));
    assert!(matches!(
        declined(&i, &ranked_otherwise, &a),
        Decline::NameOrder(_)
    ));
    // a tree that made a name of its own: the interner ranks every name it held before it
    let made = tree();
    made.names().name("fresh");
    assert!(matches!(declined(&i, &made, &a), Decline::NameOrder(_)));
    // names interned past an environment whose order TLC's runtime decides
    let env = Interner::with_order(["a".to_string()]);
    env.unknown_order("the environment's order".into());
    let late = Value::Str(env.atom("late"));
    assert!(matches!(
        declined(&env, &tree(), &late),
        Decline::NameOrder(_)
    ));
    assert!(Value::Str(env.atom("a")).to_canon(&env, &tree(), B).is_ok());
}

#[test]
fn canonical_operators_build_what_the_object_model_builds() {
    let i = Interner::default();
    let t = tree();
    let canon = |v: Value| v.to_canon(&i, &t, B).unwrap();
    let s12 = canon(set(vec![Value::Int(1), Value::Int(2)]));
    let s23 = canon(set(vec![Value::Int(2), Value::Int(3)]));
    let union: CanonValue = canon::ops::union::<_, OpError>(&t, &s12, &s23).unwrap();
    assert_eq!(union.to_string(), "{1, 2, 3}");
    let diff: CanonValue = canon::ops::diff::<_, OpError>(&t, &s12, &s23).unwrap();
    assert_eq!(diff.to_string(), "{1}");
    let powerset: CanonValue = canon::ops::subset::<_, OpError>(&t, &s12).unwrap();
    assert_eq!(powerset.to_string(), "{{}, {1}, {2}, {1, 2}}");
    assert_eq!(t.cmp(&s12, &s23), Ok(Ordering::Less));

    // a function on {1, 2} built from its graph is the sequence TLC makes of it
    let one = t.make_int(1).unwrap();
    let two = t.make_int(2).unwrap();
    let seq: CanonValue = canon::ops::function::<_, OpError>(
        &t,
        vec![(two.clone(), one.clone()), (one.clone(), two.clone())],
    )
    .unwrap();
    assert_eq!(seq, t.seq(vec![two.clone(), one.clone()]).unwrap());
    assert_eq!(seq.to_string(), "<<2, 1>>");
    let tail: CanonValue = canon::ops::tail::<_, OpError>(&t, &seq).unwrap();
    assert_eq!(tail.to_string(), "<<1>>");
    let empty = t.seq(Vec::new()).unwrap();
    assert_eq!(
        canon::ops::head::<_, OpError>(&t, &empty),
        Err(OpError::Tlc(OpFault::EmptySeq { op: "Head" }))
    );
    assert_eq!(
        canon::ops::index::<_, OpError>(&t, &seq, 3),
        Err(OpError::Tlc(OpFault::IndexOutOfBounds {
            class: canon::OpErrorClass::Core,
            index: 3,
            len: 2,
        }))
    );
    // a string the operators make takes the next rank, after every name the tree holds
    let a = canon(Value::Str(i.atom("a")));
    let made: CanonValue = canon::ops::concat::<_, OpError>(&t, &a, &a).unwrap();
    assert_eq!(made.to_string(), "\"aa\"");
    assert_eq!(t.cmp(&a, &made), Ok(Ordering::Less));
}
