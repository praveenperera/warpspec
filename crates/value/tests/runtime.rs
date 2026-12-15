//! Operator results that depend on the TLC class, order or forcing boundary
use warpspec_value::{
    Budget, Dom, Fault, Interner, Items, Lazy, Normalization, Origin, RuntimeClass as Class,
    SetSource, Value, Value::Int, bags, cmp, eq, formats, member, module_argument, stdlib, tlc_ext,
};
const B: Budget<'static> = Budget::OUTSIDE_EVAL;
fn lazy(l: Lazy) -> Value {
    Value::Lazy(l.into())
}
fn set(xs: Vec<Value>) -> Value {
    Value::enumeration(xs, B).unwrap()
}
fn tuple(xs: Vec<Value>) -> Value {
    Value::tuple(Items::small(xs))
}
fn graph(pairs: &[(i64, i64)]) -> Value {
    Value::insertion_function(pairs.iter().map(|&(k, v)| (Int(k), Int(v))).collect(), B).unwrap()
}
fn keys(v: &Value) -> Vec<Value> {
    v.snapshot(B)
        .unwrap()
        .unwrap()
        .into_iter()
        .map(|(k, _)| k)
        .collect()
}

#[test]
fn runtime_classes_survive_canonical_storage() {
    let i = Interner::default();
    let record = formats::json_file_value(r#"{"0":1}"#, "input", &i, B).unwrap();
    let f = Value::fun(vec![(Value::Str(i.atom("0")), Int(1))], Dom::Listed, B).unwrap();
    assert_eq!(record.runtime_class(), Class::Record);
    assert_eq!(f.runtime_class(), Class::FcnRcd);
    assert_eq!(record.to_tla_string(B).unwrap(), "[0 |-> 1]");
    assert_eq!(f.to_tla_string(B).unwrap(), r#"("0" :> 1)"#);
    assert!(eq(&record, &f, B).unwrap());
    assert_eq!(record.hash64(), f.hash64());
    assert!(!record.identical(&f));
    assert!(matches!(
        formats::to_json_array(&record, B),
        Err(Fault::Eval(_))
    ));
    assert_eq!(formats::to_json_array(&f, B).unwrap(), r#"{"0":1}"#);
    let empty = formats::json_file_value("{}", "input", &i, B).unwrap();
    assert_eq!(empty.to_tla_string(B).unwrap(), "[]");
    assert_eq!(empty.hash64(), Value::empty_seq().hash64());
    assert_eq!(formats::to_json(&empty, B).unwrap(), "{}");
    for d in [Dom::Tuple, Dom::Interval, Dom::Listed, Dom::Unbuilt] {
        let v = Value::fun(Vec::new(), d, B).unwrap();
        assert_eq!(v.domain_form(), Some(d));
        assert_eq!(v.hash64(), empty.hash64());
    }
    let seq = tuple(vec![Int(9)]);
    assert_eq!(formats::to_json_object(&seq, B).unwrap(), r#"{"0":9}"#);
    assert_eq!(
        formats::to_json_object(&graph(&[(1, 9)]), B).unwrap(),
        "[9]"
    );
}

#[test]
fn singleton_union_remains_enumerable_and_fails_when_printed() {
    for (l, class) in [
        (Lazy::Nat, Class::Nat),
        (Lazy::Int, Class::Integers),
        (Lazy::Seq(set(vec![Int(1)])), Class::Sequences),
    ] {
        let s = lazy(l);
        assert_eq!(s.runtime_class(), class);
        assert!(matches!(stdlib::cardinality(&s, B), Err(Fault::Module(_))));
        let union = stdlib::union(set(vec![s.clone()]), B).unwrap();
        assert_eq!(union.runtime_class(), Class::Union);
        assert!(matches!(
            module_argument("test", "bag", &union, B),
            Fault::Eval(_)
        ));
        assert!(matches!(
            bags::bag_cardinality(&tuple(vec![union.clone()]), B),
            Err(Fault::Eval(_))
        ));
        assert!(matches!(
            stdlib::cardinality(&union, B),
            Err(Fault::Eval(_) | Fault::Sourced(_))
        ));
        let result = stdlib::cup(Value::empty_set(), union.clone(), B).unwrap();
        assert!(result.identical(&union));
        let cup = stdlib::cup(s, set(vec![Int(1)]), B).unwrap();
        assert_eq!(cup.runtime_class(), Class::SetCup);
        assert!(member(&Int(1), &cup, B).unwrap());
    }
    let nat = lazy(Lazy::Nat);
    let Value::Lazy(l) = &nat else { unreachable!() };
    assert_eq!(l.source(), SetSource::None);
    let Value::Lazy(with) = nat.clone().at_source() else {
        unreachable!()
    };
    assert_eq!(with.source(), SetSource::Expression);
    assert_eq!(l.source(), SetSource::None);
    assert!(matches!(
        member(&Value::TRUE, &nat, B),
        Err(Fault::Module(_))
    ));
    let union = stdlib::union(set(vec![nat.clone()]), B).unwrap();
    assert!(matches!(member(&union, &nat, B), Err(Fault::Eval(_))));
}

#[test]
fn max_set_size_is_checked_when_forced() {
    let mut b = B;
    b.max_set_size = 5;
    let xs = Items::small((1..=11).map(Int).collect());
    let base = Value::set_sorted(xs.clone());
    let s = Value::unreduced_walk(xs, true, Origin::Diff(base, Value::empty_set()));
    assert!(member(&Int(11), &s, b).unwrap());
    assert_eq!(s.members_for_enum(b).unwrap().len(), 11);
    assert!(matches!(s.force(b), Err(Fault::Eval(_))));
    assert!(matches!(s.force(b.speculative()), Err(Fault::MaybeEval(_))));
    assert!(matches!(s.clone().normalized(b), Err(Fault::MaybeEval(_))));
    let held = s.normalized(B).unwrap();
    assert_eq!(held.runtime_class(), Class::SetDiff);
    assert_eq!(held.normalization(), Normalization::Normalized);
}

#[test]
fn snapshots_and_normalized_identity_are_distinct() {
    let a = graph(&[(2, 1), (1, 2)]);
    let c = graph(&[(1, 2), (2, 1)]);
    assert_eq!(a, c);
    assert_eq!(a.hash64(), c.hash64());
    assert!(!a.identical(&c));
    assert_eq!(a.to_tla_string(B).unwrap(), "<<2, 1>>");
    assert_eq!(keys(&a), [Int(2), Int(1)]);
    let alias = a.clone();
    assert_eq!(a.normalization(), Normalization::Insertion);
    assert!(cmp(&a, &c, B).unwrap().is_eq());
    assert_eq!(alias.normalization(), Normalization::Normalized);
    assert_eq!(keys(&alias), [Int(1), Int(2)]);
    let i = Interner::with_order(["a", "b"].map(String::from));
    let rec = Value::insertion_function(
        vec![
            (Value::Str(i.atom("b")), Int(1)),
            (Value::Str(i.atom("a")), Int(2)),
        ],
        B,
    )
    .unwrap();
    assert_eq!(rec.to_tla_string(B).unwrap(), "[b |-> 1, a |-> 2]");
    assert_eq!(formats::to_json(&rec, B).unwrap(), r#"{"b":1,"a":2}"#);
    assert_eq!(rec.domain(B).unwrap().to_string(), r#"{"a", "b"}"#);
    assert_eq!(rec.to_string(), "[a |-> 2, b |-> 1]");
}

#[test]
fn java_bags_snapshot_each_operand_and_fold_in_creation_order() {
    let a = graph(&[(2, 1)]);
    let c = graph(&[(1, 1), (2, 2)]);
    let merged = stdlib::override_function(&a, &c, B).unwrap();
    assert_eq!(keys(&merged), [Int(2), Int(1)]);
    assert_eq!(bags::copies_in(&Int(2), &merged, B).unwrap(), Int(1));
    let sum = bags::bag_cup(&a, &c, B).unwrap();
    assert_eq!(keys(&sum), [Int(2), Int(1)]);
    assert_eq!(bags::bag_cardinality(&sum, B).unwrap(), Int(4));
    assert_eq!(
        bags::fold_bag(&sum, Int(0), B, |acc, k| Ok(Int(
            10 * acc.as_int()? + k.as_int()?
        )))
        .unwrap(),
        Int(2221)
    );
    let union = bags::bag_union(&set(vec![a, c]), B).unwrap();
    assert_eq!(keys(&union), [Int(2), Int(1)]);
    let mut calls = Vec::new();
    let image = bags::bag_of_all(&union, B, |k| {
        calls.push(k.clone());
        Ok(Int(0))
    })
    .unwrap();
    assert_eq!(calls, [Int(2), Int(1)]);
    assert_eq!(image, graph(&[(0, 4)]));
    assert_eq!(bags::bag_union(&set(vec![Int(99)]), B).unwrap(), Int(99));
    assert_eq!(
        bags::bag_union(&Value::empty_set(), B)
            .unwrap()
            .domain_form(),
        Some(Dom::Listed)
    );
    assert_eq!(
        bags::bag_to_set(&sum, B).unwrap(),
        set(vec![Int(1), Int(2)])
    );
    let ones = bags::set_to_bag(&lazy(Lazy::Interval(2, 3)), B).unwrap();
    assert_eq!(ones, graph(&[(2, 1), (3, 1)]));
    assert!(bags::is_a_bag(&ones, B).unwrap());
    assert!(bags::bag_in(&Int(2), &ones, B).unwrap());
}

#[test]
fn java_bag_subtraction_wraps_and_missing_counts_are_zero() {
    let empty = bags::empty_bag();
    assert!(matches!(
        bags::bag_cup(&Int(1), &empty, B),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(
        bags::bag_cup(&tuple(vec![Int(0)]), &empty, B),
        Err(Fault::Module(_))
    ));
    for n in [-1, 0, 1] {
        let a = graph(&[(2, n)]);
        assert_eq!(bags::sq_subseteq(&a, &empty, B).unwrap(), n <= 0);
        assert_eq!(bags::copies_in(&Int(2), &a, B).unwrap(), Int(n));
        assert_eq!(bags::bag_in(&Int(2), &a, B).unwrap(), n > 0);
        assert_eq!(bags::is_a_bag(&a, B).unwrap(), n > 0);
    }
    let max = graph(&[(1, i32::MAX.into())]);
    let neg = graph(&[(1, -1)]);
    assert!(bags::sq_subseteq(&max, &neg, B).unwrap());
    assert_eq!(bags::bag_diff(&max, &neg, B).unwrap(), empty);
    let min = graph(&[(1, i32::MIN.into())]);
    let one = graph(&[(1, 1)]);
    assert!(!bags::sq_subseteq(&min, &one, B).unwrap());
    assert_eq!(bags::bag_diff(&min, &one, B).unwrap(), max);
    assert!(matches!(
        bags::bag_cup(&max, &one, B),
        Err(Fault::Module(_))
    ));
    assert!(matches!(
        bags::bag_cardinality(&neg, B),
        Err(Fault::Module(_))
    ));
    let invalid = tuple(vec![Int(1), Value::FALSE]);
    assert_eq!(bags::copies_in(&Int(1), &invalid, B).unwrap(), Int(1));
    assert!(matches!(
        bags::copies_in(&Int(2), &invalid, B),
        Err(Fault::Module(_))
    ));
    assert!(matches!(
        bags::bag_diff(&invalid, &empty, B),
        Err(Fault::Eval(_))
    ));
}

#[test]
fn java_finiteness_and_enumerability_are_separate() {
    let i = Interner::default();
    for f in [
        tuple(vec![Int(1)]),
        Value::rec(vec![(i.atom("a"), Int(1))], B).unwrap(),
        graph(&[(3, 2)]),
    ] {
        assert!(stdlib::is_finite_set(&f, B).unwrap());
        assert!(matches!(stdlib::cardinality(&f, B), Err(Fault::Module(_))));
    }
    let set = lazy(Lazy::Interval(1, 3));
    assert_eq!(stdlib::cardinality(&set, B).unwrap(), Int(3));
    assert_eq!(
        stdlib::quantify(&set, B, |x| Ok(x.as_int()? > 1)).unwrap(),
        Int(2)
    );
    assert!(!stdlib::is_finite_set(&lazy(Lazy::Nat), B).unwrap());
    assert!(matches!(
        stdlib::is_finite_set(&Int(5), B),
        Err(Fault::Eval(_))
    ));
    assert_eq!(
        stdlib::set_to_seqs(&set, B)
            .unwrap()
            .members(B)
            .unwrap()
            .len(),
        6
    );
}

#[test]
fn sequence_callbacks_use_tlc_argument_and_comparison_order() {
    let s = tuple(vec![Int(3), Int(1), Int(2)]);
    let mut calls = Vec::new();
    let result = stdlib::sort_seq(&s, B, |a, c| {
        calls.push((a.as_int()?, c.as_int()?));
        Ok(a < c)
    })
    .unwrap();
    assert_eq!(calls, [(1, 3), (2, 3), (2, 1)]);
    assert_eq!(result, tuple(vec![Int(1), Int(2), Int(3)]));
    assert_eq!(
        stdlib::select_in_seq(&s, Some((1, 3)), true, B, |x| Ok(*x != Int(1))).unwrap(),
        Int(3)
    );
    assert_eq!(
        stdlib::remove_first_match(&s, B, |x| Ok(*x == Int(1))).unwrap(),
        tuple(vec![Int(3), Int(2)])
    );
    assert_eq!(
        stdlib::fold_seq(stdlib::Fold::Right, &s, Int(0), B, |x, a| Ok(Int(x
            .as_int()?
            + 10 * a.as_int()?)))
        .unwrap(),
        Int(213)
    );
    assert_eq!(
        stdlib::fold_function(&s, None, Int(0), B, |x, a| Ok(Int(
            x.as_int()? + 10 * a.as_int()?
        )))
        .unwrap(),
        Int(312)
    );
    assert!(stdlib::is_injective(&s, B).unwrap());
    assert_eq!(
        stdlib::longest_common_prefix(&set(vec![s, tuple(vec![Int(3)])]), B).unwrap(),
        tuple(vec![Int(3)])
    );
}

#[test]
fn pure_java_conversions() {
    use stdlib::Bitwise;
    assert_eq!(Bitwise::Not(9).eval(), Int(6));
    assert_eq!(Bitwise::ShiftRight(-1, 33).eval(), Int(i32::MAX.into()));
    assert_eq!(Bitwise::And(3, 6).eval(), Int(2));
    assert_eq!(Bitwise::Or(3, 6).eval(), Int(7));
    assert_eq!(Bitwise::Xor(3, 6).eval(), Int(5));
    let i = Interner::default();
    let name = Value::Str(i.atom("a"));
    assert_eq!(
        tlc_ext::model_value(&name).unwrap(),
        Value::Model(i.atom("a"))
    );
    assert!(tlc_ext::assert_error("expected", Err(Fault::eval("expected"))).unwrap());
    assert!(tlc_ext::ValueFp64::new(usize::MAX).is_err());
    let columns = tuple(vec![name]);
    assert_eq!(
        formats::csv_read(&columns, ",", None, &i, B).unwrap(),
        Value::empty_seq()
    );
    let rows = formats::csv_read(&columns, ",", Some("test\r\n"), &i, B).unwrap();
    assert_eq!(
        formats::csv_write_record(&rows.apply(&Int(1), B).unwrap().unwrap(), ",", true, B).unwrap(),
        "a\n\"test\"\n"
    );
    assert_eq!(
        formats::csv_write("%s", &tuple(vec![Int(3)]), B).unwrap(),
        "3\n"
    );
}

#[test]
fn vector_clocks_order_receives_after_sends() {
    let log = tuple(vec![Int(2), Int(1)]);
    let ordered = stdlib::causal_order(&log, Some(0), B, |op, v| match op {
        stdlib::ClockOp::Node => Ok(v.clone()),
        stdlib::ClockOp::Clock => Ok(tuple(vec![Int(1), Int(i64::from(*v == Int(2)))])),
        stdlib::ClockOp::Domain => v.domain(B),
    })
    .unwrap();
    assert_eq!(ordered, tuple(vec![Int(1), Int(2)]));
}

#[cfg(feature = "symbolic")]
#[test]
fn any_and_permutations_do_not_require_enumeration() {
    let any = lazy(Lazy::Any);
    assert!(member(&any, &any, B).unwrap());
    assert!(eq(&any, &any, B).is_err());
    assert_eq!(any.to_tla_string(B).unwrap(), "ANY");
    assert!(matches!(any.force(B), Err(Fault::Eval(_))));
    let p = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 10))));
    assert_eq!(stdlib::cardinality(&p, B).unwrap(), Int(3628800));
    assert!(member(&tuple((1..=10).rev().map(Int).collect()), &p, B).unwrap());
    assert!(!member(&tuple(vec![Int(1); 10]), &p, B).unwrap());
    let small = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 2))));
    assert_eq!(
        small.force(B).unwrap(),
        set(vec![graph(&[(1, 1), (2, 2)]), graph(&[(1, 2), (2, 1)])])
    );
}

#[test]
fn range_inspection_does_not_force_an_incomparable_domain() {
    let f = Value::insertion_function(vec![(Int(1), Int(2)), (Value::TRUE, Int(4))], B).unwrap();
    assert!(bags::is_a_bag(&f, B).unwrap());
    assert_eq!(bags::bag_cardinality(&f, B).unwrap(), Int(6));
    assert_eq!(f.apply(&Int(1), B).unwrap(), Some(Int(2)));
    assert!(matches!(f.domain(B), Err(Fault::Eval(_))));
    assert!(matches!(
        tlc_ext::ValueFp64::new(0).unwrap().fingerprint(&f, B),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(eq(&f, &f, B), Err(Fault::Eval(_))));
}

#[test]
fn unbuilt_string_functions_keep_their_domain() {
    let i = Interner::default();
    let entries = vec![(Value::Str(i.atom("key")), Int(1))];
    let built = Value::fun(entries.clone(), Dom::Listed, B).unwrap();
    let f = Value::fun(entries, Dom::Unbuilt, B).unwrap();
    assert_eq!(f.domain_form(), Some(Dom::Unbuilt));
    assert_eq!(f.runtime_class(), Class::FcnLambda);
    assert_eq!(f, built);
    assert!(!f.identical(&built));
    assert!(matches!(stdlib::is_finite_set(&f, B), Err(Fault::Eval(_))));
}

#[test]
fn subset_and_sequence_listings_preserve_order_and_remove_duplicates() {
    let xs = tuple(vec![Int(1), Int(1)]);
    assert_eq!(
        stdlib::all_sub_seqs(&xs, B).unwrap(),
        set(vec![Value::empty_seq(), tuple(vec![Int(1)]), xs.clone()])
    );
    assert_eq!(
        stdlib::suffixes(&xs, B).unwrap(),
        stdlib::all_sub_seqs(&xs, B).unwrap()
    );
    assert!(stdlib::contains_in_seq(&xs, &Int(1), B).unwrap());
    let short = stdlib::remove_first(&xs, &Int(1), B).unwrap();
    assert!(stdlib::is_prefix(&short, &xs, B).unwrap());
    assert_eq!(stdlib::range(&xs, B).unwrap(), set(vec![Int(1)]));
    assert_eq!(stdlib::anti_function(&xs, B).unwrap(), graph(&[(1, 1)]));
    let s = lazy(Lazy::Interval(1, 3));
    let subsets = stdlib::k_subset_members(2, &s, B).unwrap();
    assert_eq!(
        &subsets[..],
        &[
            set(vec![Int(1), Int(2)]),
            set(vec![Int(1), Int(3)]),
            set(vec![Int(2), Int(3)])
        ]
    );
    assert_eq!(
        stdlib::k_subset_members(0, &s, B).unwrap()[0],
        Value::empty_set()
    );
    assert_eq!(stdlib::k_subset_members(4, &s, B).unwrap().len(), 0);
    let states = set(vec![
        tuple(vec![Int(2), Int(11)]),
        tuple(vec![Int(1), Int(12)]),
    ]);
    assert_eq!(
        tlc_ext::to_trace(&states, B).unwrap(),
        tuple(vec![Int(12), Int(11)])
    );
    assert!(warpspec_value::flat_comparable(&xs, &short));
    assert!(!warpspec_value::flat_comparable(&Int(1), &Value::TRUE));
}

#[test]
fn union_size_caches_a_listing_but_keeps_the_outer_class() {
    let u = stdlib::union(set(vec![lazy(Lazy::Interval(2, 3))]), B).unwrap();
    let Value::Lazy(l) = &u else { unreachable!() };
    l.clear_source();
    let alias = u.clone().at_source();
    assert_eq!(u.normalization(), Normalization::Lazy);
    assert_eq!(stdlib::cardinality(&alias, B).unwrap(), Int(2));
    assert_eq!(u.normalization(), Normalization::Normalized);
    assert_eq!(u.runtime_class(), Class::Union);
    assert_eq!(l.source(), SetSource::None);
}
