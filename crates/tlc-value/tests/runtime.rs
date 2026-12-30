//! Operator results that depend on the TLC class, order or forcing boundary
use warpspec_tlc_value::order::settle_listed;
use warpspec_tlc_value::{
    Budget, Dom, FilterFailure, Interner, Items, Lazy, Normalization, Origin,
    RuntimeClass as Class, SetSource, Value, Value::Int, Walk, bags, cmp, eq, formats, member,
    module_argument, stdlib, tlc_ext,
};
use warpspec_value::{Fault, FaultClass};
const NEWLINE: &str = if cfg!(windows) { "\r\n" } else { "\n" };
const B: Budget<'static> = Budget::TLC32_TEST;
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
    let empty = Value::insertion_record(Vec::new(), B).unwrap();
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
            Fault::Sourced(_)
        ));
        assert!(matches!(
            bags::bag_cardinality(&tuple(vec![union.clone()]), B),
            Err(Fault::Sourced(_))
        ));
        assert!(matches!(
            stdlib::cardinality(&union, B),
            Err(Fault::Eval(_) | Fault::Method(_))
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
    assert!(matches!(member(&union, &nat, B), Err(Fault::Sourced(_))));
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
    let kept = s.clone().normalized(b).unwrap();
    assert!(kept.listed().is_none());
    assert!(matches!(kept.force(b), Err(Fault::Eval(_))));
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

    // a record as the first probe would fail to compare to a tuple. Below
    // 32 keys TLC scans from the start, then it probes the lower midpoint
    for tuples in [15, 16] {
        let mut entries: Vec<_> = (0..tuples).map(|j| (tuple(vec![Int(j)]), Int(j))).collect();
        for j in 0..16 {
            let rec =
                Value::insertion_record(vec![(i.atom("a"), Int(j)), (i.atom("b"), Int(0))], B)
                    .unwrap();
            entries.push((rec, Int(99)));
        }
        let f = Value::Fun(Items::normalized_graph(entries, B).unwrap(), Dom::Listed);
        let last = Int(tuples - 1);
        assert_eq!(f.apply(&tuple(vec![last.clone()]), B).unwrap(), Some(last));
    }
}

#[test]
fn bag_cup_checks_the_limit_only_for_new_keys() {
    let mut b = B;
    b.max_set_size = warpspec_value::VALUE_VEC_INITIAL;
    let bag = graph(&(1..=10).map(|i| (i, 1)).collect::<Vec<_>>());
    let merged = bags::bag_cup(&bag, &graph(&[(5, 1)]), b).unwrap();
    assert_eq!(bags::copies_in(&Int(5), &merged, b).unwrap(), Int(2));
    assert!(matches!(
        bags::bag_cup(&bag, &graph(&[(11, 1)]), b),
        Err(Fault::Eval(_))
    ));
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
        Err(Fault::Module(_))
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
        Err(Fault::Overflow(_))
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
        stdlib::longest_common_prefix(&set(vec![s, tuple(vec![Int(3)])]), &Interner::default(), B)
            .unwrap(),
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
        tlc_ext::model_value(&name, B).unwrap(),
        Value::Model(i.atom("a"))
    );
    assert!(
        tlc_ext::assert_error("expected", Err(Fault::eval("expected")))
            .unwrap_err()
            .is_refusal()
    );
    assert!(tlc_ext::ValueFp64::new(usize::MAX).is_err());
    let columns = tuple(vec![name]);
    assert_eq!(
        formats::csv_read(&columns, ",", None, &i, B).unwrap(),
        Value::empty_seq()
    );
    let rows = formats::csv_read(&columns, ",", Some("test\r\n"), &i, B).unwrap();
    assert_eq!(
        formats::csv_write_record(&rows.apply(&Int(1), B).unwrap().unwrap(), ",", true, B).unwrap(),
        format!("a{NEWLINE}\"test\"{NEWLINE}")
    );
    assert_eq!(
        formats::csv_write("%s", &tuple(vec![Int(3)]), B).unwrap(),
        format!("3{NEWLINE}")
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
            .force(B)
            .unwrap()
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
    assert!(f.to_fcn_rcd(B).unwrap().unwrap().identical(&built));
    assert_eq!(f.domain_form(), Some(Dom::Unbuilt));
    let empty = Value::Seq(Items::empty(), Dom::Unbuilt);
    assert_eq!(bags::bag_to_set(&empty, B).unwrap(), Value::empty_set());
    assert!(
        matches!(stdlib::is_finite_set(&f, B), Err(Fault::Eval(m)) if m.ends_with("[key |-> 1]\nis a finite set."))
    );
}

#[test]
fn subset_and_sequence_listings_preserve_order_and_remove_duplicates() {
    let xs = tuple(vec![Int(1), Int(1)]);
    let expected = [Value::empty_seq(), tuple(vec![Int(1)]), xs.clone()];
    for result in [stdlib::all_sub_seqs(&xs, B), stdlib::suffixes(&xs, B)] {
        assert_eq!(&result.unwrap().members(B).unwrap()[..], &expected);
    }
    assert!(stdlib::contains_in_seq(&xs, &Int(1), B).unwrap());
    let short = stdlib::remove_first(&xs, &Int(1), B).unwrap();
    assert!(stdlib::is_prefix(&short, &xs, B).unwrap());
    // the comprehension keeps its repeat until something normalizes it
    let range = stdlib::range(&xs, B).unwrap();
    assert!(eq(&range, &set(vec![Int(1)]), B).unwrap());
    assert_eq!(&range.members(B).unwrap()[..], &[Int(1)]);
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

#[test]
fn printing_sorts_integer_snapshots_and_equality_normalizes_aliases() {
    let f = graph(&[(3, 5), (1, 7)]);
    assert_eq!(f.to_tla_string(B).unwrap(), "(1 :> 7 @@ 3 :> 5)");
    assert_eq!(formats::to_json(&f, B).unwrap(), r#"{"1":7,"3":5}"#);
    assert_eq!(keys(&f), [Int(3), Int(1)]);
    assert_eq!(
        formats::to_json(&graph(&[(2, 20), (0, 10)]), B).unwrap(),
        r#"{"0":10,"2":20}"#
    );
    for xs in [vec![Int(2), Int(1)], vec![Int(2)]] {
        let f = graph(&[(2, 1), (1, 2)]);
        let t = tuple(xs);
        assert_eq!(eq(&f, &t, B).unwrap(), f == t);
        assert_eq!(keys(&f), [Int(1), Int(2)]);
    }
    let i = Interner::default();
    let a = Value::Str(i.atom("a"));
    for key in [a, Int(1)] {
        let fault =
            Value::insertion_function(vec![(key.clone(), Int(1)), (key, Int(2))], B).unwrap_err();
        assert!(fault.is_refusal());
    }
}

#[test]
fn module_errors_preserve_printing_faults_and_overflow() {
    use warpspec_value::TlcError;
    let filter = lazy(Lazy::FailedFilter(
        lazy(Lazy::Interval(1, 3)),
        Items::empty(),
        FilterFailure::new(TlcError::Module("division".into())),
    ));
    assert_eq!(
        bags::bag_cardinality(&filter, B),
        Err(Fault::module("division"))
    );
    let union = stdlib::union(set(vec![lazy(Lazy::Nat)]), B).unwrap();
    assert!(matches!(
        bags::bag_cup(&tuple(vec![union.clone()]), &bags::empty_bag(), B),
        Err(Fault::Eval(_) | Fault::Sourced(_))
    ));
    let invalid = Value::insertion_function(vec![(union.clone(), Int(0))], B).unwrap();
    assert!(matches!(
        bags::fold_bag(&invalid, Int(0), B, |a, _| Ok(a)),
        Err(Fault::Sourced(_))
    ));
    let i = Interner::default();
    for v in [&Int(1), &union] {
        for f in [
            bags::bag_in(&Int(1), v, B).unwrap_err(),
            bags::copies_in(&Int(1), v, B).unwrap_err(),
            bags::bag_cup(v, &bags::empty_bag(), B).unwrap_err(),
            formats::chi_square(v, &tuple(vec![Int(10), Int(10)]), "0.05", B).unwrap_err(),
        ] {
            assert!(matches!(f, Fault::Module(_)), "{f:?}");
        }
        let faults = [
            bags::bag_cardinality(v, B).unwrap_err(),
            formats::json_file_text(v, B).unwrap_err(),
            formats::nd_json_file_text(v, B).unwrap_err(),
            formats::csv_write("%s", v, B).unwrap_err(),
            formats::csv_write_record(v, ",", true, B).unwrap_err(),
            formats::csv_read(v, ",", None, &i, B).unwrap_err(),
            tlc_ext::model_value(v, B).unwrap_err(),
            tlc_ext::to_trace(v, B).unwrap_err(),
        ];
        for f in faults {
            if v == &Int(1) {
                assert!(matches!(f, Fault::Module(_)), "{f:?}");
            } else {
                assert!(matches!(f, Fault::Eval(_) | Fault::Sourced(_)), "{f:?}");
            }
        }
    }
    let max = Int(i32::MAX.into());
    for f in [
        bags::bag_cardinality(&tuple(vec![max.clone(), Int(1)]), B).unwrap_err(),
        bags::bag_cup(&tuple(vec![max]), &tuple(vec![Int(1)]), B).unwrap_err(),
    ] {
        assert!(matches!(f, Fault::Overflow(_)));
        assert_eq!(f.class(), FaultClass::Overflow);
        assert!(f.message().starts_with("Overflow when computing "));
    }
}

#[test]
fn symbolic_membership_and_fingerprint_listing() {
    let i = Interner::default();
    for s in [Value::empty_set(), lazy(Lazy::Interval(1, 2))] {
        let p = lazy(Lazy::Perms(s));
        for x in [Int(1), Value::Model(i.atom("T_x"))] {
            assert!(matches!(member(&x, &p, B), Err(Fault::Eval(_))));
        }
        assert!(!member(&Value::Model(i.atom("x")), &p, B).unwrap());
    }
    let small = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 2))));
    assert_eq!(
        small.normalized(B).unwrap(),
        Value::set_sorted(Items::small(vec![
            tuple(vec![Int(1), Int(2)]),
            tuple(vec![Int(2), Int(1)])
        ]))
    );
    assert!(
        warpspec_tlc_value::subseteq(
            &lazy(Lazy::Interval(-100000000, 100000000)),
            &lazy(Lazy::Any),
            B
        )
        .unwrap()
    );
    let union = lazy(Lazy::Union(set(vec![lazy(Lazy::Interval(1, 2))])));
    assert_eq!(union.normalization(), Normalization::Lazy);
    assert_eq!(
        settle_listed(union.clone(), B).unwrap().into_value(),
        set(vec![Int(1), Int(2)])
    );
    assert_eq!(union.normalization(), Normalization::Normalized);
}

#[test]
fn prefix_and_function_conversions_follow_java_order() {
    let i = Interner::default();
    let s = |text: &str| Value::Str(i.atom(text));
    assert!(stdlib::is_prefix(&s("ab"), &s("abc"), B).unwrap());
    assert!(!stdlib::is_prefix(&s("ac"), &s("abc"), B).unwrap());
    assert_eq!(
        stdlib::longest_common_prefix(&set(vec![s("abc"), s("abd")]), &i, B).unwrap(),
        s("ab")
    );
    assert!(matches!(
        stdlib::longest_common_prefix(&set(vec![s("long"), s("lo")]), &i, B),
        Err(Fault::Unsupported(_))
    ));
    for x in [Value::empty_set(), Int(1)] {
        assert!(matches!(
            stdlib::longest_common_prefix(&x, &i, B),
            Err(Fault::Module(_))
        ));
    }
    for x in [lazy(Lazy::Nat), Int(1)] {
        assert!(matches!(stdlib::set_to_seqs(&x, B), Err(Fault::Module(_))));
        assert!(matches!(
            stdlib::quantify(&x, B, |_| Ok(true)),
            Err(Fault::Module(_))
        ));
        assert!(matches!(
            stdlib::fold_function(&Value::empty_seq(), Some(&x), Int(0), B, |_, a| Ok(a)),
            Err(Fault::Module(_))
        ));
    }
    let empty = stdlib::set_to_seqs(&Value::empty_set(), B)
        .unwrap()
        .members(B)
        .unwrap();
    assert_eq!(empty.len(), 1);
    assert_eq!(formats::to_json_object(&empty[0], B).unwrap(), "[]");
    assert!(matches!(stdlib::range(&Int(1), B), Err(Fault::Eval(_))));
    let f = graph(&[(2, 4), (1, 4)]);
    assert_eq!(
        stdlib::anti_function(&f, B)
            .unwrap()
            .apply(&Int(4), B)
            .unwrap(),
        Some(Int(1))
    );
    assert_eq!(keys(&f), [Int(1), Int(2)]);
    let a = graph(&[(2, 5), (1, 10)]);
    let b = graph(&[(2, 5), (1, 10)]);
    assert_eq!(formats::chi_square(&a, &b, "0.05", B).unwrap(), Value::TRUE);
    for v in [a, b] {
        assert_eq!(keys(&v), [Int(1), Int(2)]);
    }
}

#[test]
fn preallocated_results_and_enumerators_bypass_set_growth_limits() {
    let mut b = B;
    b.max_set_size = 5;
    let four = lazy(Lazy::Interval(1, 4));
    for v in [
        stdlib::set_to_seqs(&four, b).unwrap(),
        lazy(Lazy::Perms(four)),
    ] {
        assert_eq!(v.members(b).unwrap().len(), 24);
    }
    let xs = tuple((1..=11).map(Int).collect());
    assert_eq!(
        stdlib::suffixes(&xs, b).unwrap().members(b).unwrap().len(),
        12
    );
    assert_eq!(
        stdlib::all_sub_seqs(&tuple((1..=4).map(Int).collect()), b)
            .unwrap()
            .members(b)
            .unwrap()
            .len(),
        16
    );
    assert_eq!(
        stdlib::k_subset_members(2, &lazy(Lazy::Interval(1, 6)), b)
            .unwrap()
            .len(),
        15
    );
    let keys = Value::unreduced_walk(
        Items::small((1..=11).map(Int).collect()),
        true,
        Origin::Diff(lazy(Lazy::Interval(1, 11)), Value::empty_set()),
    );
    let sum = |k: &Value, a: Value| Ok(Int(k.as_int()? + a.as_int()?));
    assert_eq!(stdlib::fold_set(&keys, Int(0), b, sum).unwrap(), Int(66));
    assert_eq!(
        stdlib::fold_function(&xs, Some(&keys), Int(0), b, sum).unwrap(),
        Int(66)
    );
}

use warpspec_tlc_value::{LazyEval, LazyFilterId, LazyFunId};
use warpspec_value::R;
struct Functions(Vec<Value>);
impl LazyEval for Functions {
    fn fun_materialize(&self, id: LazyFunId) -> R<Value> {
        if id.0 == 5 {
            return Err(Fault::Arithmetic(
                warpspec_value::ArithmeticFault::DivisionByZero,
                "division by zero".into(),
            ));
        }
        if id.0 == 4 {
            warpspec_tlc_value::tlc_size(&self.fun_domain(id)?, B)?;
        }
        self.0
            .get(id.0 as usize)
            .cloned()
            .ok_or_else(|| Fault::eval("infinite domain"))
    }
    fn fun_graph_copy(&self, id: LazyFunId) -> R<Value> {
        self.fun_materialize(id)
    }
    fn fun_source(&self, id: LazyFunId) -> R<Option<String>> {
        Ok((id.0 == 4).then(|| {
            r"[n \in Nat |-> <expression line 5, col 52 to line 5, col 52 of module Probe>]"
                .to_owned()
        }))
    }
    fn fun_domain(&self, id: LazyFunId) -> R<Value> {
        if id.0 == 4 {
            return Ok(lazy(Lazy::Nat));
        }
        self.fun_materialize(id)?.domain(B)
    }
    fn fun_select(&self, id: LazyFunId, k: &Value) -> R<Option<Value>> {
        self.fun_materialize(id)?.apply(k, B)
    }
    fn filter_base(&self, _: LazyFilterId) -> R<Value> {
        unreachable!()
    }
    fn filter_member(&self, _: LazyFilterId, _: &Value) -> R<bool> {
        unreachable!()
    }
    fn filter_is_empty(&self, _: LazyFilterId) -> R<bool> {
        unreachable!()
    }
    fn filter_materialize(&self, _: LazyFilterId) -> R<Value> {
        unreachable!()
    }
    fn filter_elements(&self, _: LazyFilterId) -> R<Items<Value>> {
        unreachable!()
    }
}

#[test]
fn graph_copy_converts_the_functions_a_lazy_set_shows() {
    let functions = Functions(vec![graph(&[(1, 5)]), graph(&[(2, 6)])]);
    let b = B.with_eval(&functions);
    let f = |id| Value::LazyFun(LazyFunId(id));
    let literal = |xs| {
        lazy(Lazy::Unreduced(
            Items::small(xs),
            Walk::Elements,
            Origin::Enum,
        ))
    };
    let shown = |v: &Value| {
        let copy = v.graph_copy(b).unwrap();
        assert!(v.has_opaque_lazy() && !copy.has_opaque_lazy(), "{copy}");
        copy.to_string()
    };
    let one = literal(vec![tuple(vec![f(0)])]);
    assert_eq!(shown(&one), "{<<<<5>>>>}");
    assert_eq!(shown(&tuple(vec![one.clone()])), "<<{<<<<5>>>>}>>");
    let single = || literal(vec![f(0)]);
    assert_eq!(shown(&lazy(Lazy::Subset(single()))), "{{}, {<<5>>}}");
    assert_eq!(
        shown(&lazy(Lazy::cup(single(), literal(vec![f(1)])))),
        "{<<5>>, (2 :> 6)}"
    );
    assert_eq!(
        shown(&lazy(Lazy::Product(vec![single(), set(vec![Int(1)])]))),
        "{<<<<5>>, 1>>}"
    );

    // a literal TLC has not sorted keeps its functions, and a failed conversion is an error
    let unsorted = literal(vec![f(1), f(0)]);
    assert!(unsorted.graph_copy(b).unwrap().has_opaque_lazy());
    assert!(literal(vec![f(9)]).graph_copy(b).is_err());
}

#[test]
fn cardinality_sorts_with_the_incoming_member_as_receiver() {
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let names = Interner::with_order((1..=22).map(|i| format!("m{i}")));
    let count = |xs| stdlib::cardinality(&Value::enumeration(xs, b).unwrap(), b);
    for n in [1, 2, 22] {
        let mut xs: Vec<_> = (1..=n)
            .rev()
            .map(|i| Value::Model(names.atom(&format!("m{i}"))))
            .collect();
        xs.push(Value::LazyFun(LazyFunId(4)));
        let fault = count(xs).unwrap_err();
        assert!(matches!(fault, Fault::Method(_)));
        assert_eq!(
            fault.message(),
            "Attempted to compute the number of elements in the overridden value Nat."
        );
    }
    for mut xs in [
        vec![Int(2), Int(1)],
        vec![Int(1), Int(2), Int(3)],
        vec![Int(2), Int(2), Int(1), Int(3)],
    ] {
        xs.push(Value::Str(names.atom("a")));
        let fault = count(xs).unwrap_err();
        assert_eq!(
            fault.message(),
            "Attempted to compare string \"a\" with non-string:\n2"
        );
    }
    assert_eq!(
        count(vec![Int(2), Int(2), Int(1), Int(3), Int(2)]).unwrap(),
        Int(3)
    );
}

#[test]
fn svg_requires_record_elements_but_file_operators_convert_functions() {
    let i = Interner::default();
    let s = |name: &str| Value::Str(i.atom(name));
    let f = Value::insertion_function(vec![(s("a"), Int(1))], B).unwrap();
    let elem = |name: &str, children: Value| {
        Value::insertion_record(
            vec![
                (i.atom("name"), s(name)),
                (
                    i.atom("attrs"),
                    Value::insertion_function(vec![(s("id"), s(name))], B).unwrap(),
                ),
                (i.atom("innerText"), s("")),
                (i.atom("children"), children),
            ],
            B,
        )
        .unwrap()
    };
    let children = Value::insertion_function(
        vec![
            (Int(2), elem("y", Value::empty_seq())),
            (Int(1), elem("x", Value::empty_seq())),
        ],
        B,
    )
    .unwrap();
    let root = elem("g", children.clone());
    let functions = Functions(vec![
        f.clone(),
        tuple(vec![f.clone()]),
        root.clone(),
        Value::Seq(Items::small(vec![Int(1), Int(2)]), Dom::Interval),
    ]);
    let b = B.with_eval(&functions);
    let handle = |id| Value::LazyFun(LazyFunId(id));
    assert_eq!(formats::to_json_object(&handle(3), b).unwrap(), "[1,2]");
    for id in [0, 3] {
        assert!(
            matches!(stdlib::is_finite_set(&handle(id), b), Err(Fault::Eval(m)) if m.ends_with("is a finite set."))
        );
    }
    assert!(
        matches!(stdlib::is_finite_set(&handle(4), b), Err(Fault::Eval(m)) if m.contains("FiniteSets.IsFiniteSet") && m.contains("Attempted to check if the function:\n[n \\in Nat") && m.ends_with("is a finite set."))
    );
    assert!(matches!(
        stdlib::is_prefix(&Int(1), &handle(4), b),
        Err(Fault::Eval(m)) if m.contains("SequencesExt.isPrefix") && m.ends_with("the set S must be enumerable.")
    ));
    assert!(matches!(
        stdlib::override_function(&Int(1), &handle(4), b),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(
        bags::bag_to_set(&handle(4), b),
        Err(Fault::Eval(_))
    ));
    for v in [f, handle(0)] {
        assert_eq!(
            formats::csv_write_record(&v, ",", true, b).unwrap(),
            format!("a{NEWLINE}1{NEWLINE}")
        );
        assert_eq!(formats::json_file_text(&v, b).unwrap(), r#"{"a":1}"#);
    }
    assert_eq!(
        formats::nd_json_file_text(&handle(1), b).unwrap(),
        "{\"a\":1}\n"
    );
    assert_eq!(
        formats::json_file_text(&handle(1), b).unwrap(),
        r#"[{"a":1}]"#
    );
    assert_eq!(
        formats::svg_elem(&root, b).unwrap(),
        "<g id='g'><y id='y'></y><x id='x'></x></g>"
    );
    assert_eq!(keys(&children), [Int(2), Int(1)]);
    let function = Value::insertion_function(root.snapshot(b).unwrap().unwrap(), b).unwrap();
    for v in [function, handle(2)] {
        assert!(matches!(formats::svg_elem(&v, b), Err(Fault::Eval(_))));
    }
}

#[test]
fn empty_records_convert_without_losing_their_class() {
    let i = Interner::default();
    let e = Value::insertion_record(Vec::new(), B).unwrap();
    assert_eq!(formats::json_file_text(&e, B).unwrap(), "{}");
    assert_eq!(formats::nd_json_file_text(&e, B).unwrap(), "");
    assert_eq!(
        formats::csv_write("empty", &e, B).unwrap(),
        format!("empty{NEWLINE}")
    );
    assert_eq!(
        formats::csv_read(&e, ",", None, &i, B).unwrap(),
        Value::empty_seq()
    );
    assert!(!stdlib::contains_in_seq(&e, &Int(1), B).unwrap());
    let sorted = stdlib::sort_seq(&e, B, |_, _| unreachable!()).unwrap();
    assert_eq!(sorted.runtime_class(), Class::Tuple);
    assert_eq!(sorted, Value::empty_seq());
    let one = set(vec![Int(1)]);
    assert!(member(&e, &lazy(Lazy::Seq(one.clone())), B).unwrap());
    assert!(!member(&e, &lazy(Lazy::Product(vec![one, set(vec![Int(2)])])), B).unwrap());
    assert_eq!(e.runtime_class(), Class::Record);
    assert_eq!(e.to_tla_string(B).unwrap(), "[]");
}

#[test]
fn file_records_preserve_order_until_csv_deep_normalizes_nested_values() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let s = |n: &str| Value::Str(i.atom(n));
    let json = || formats::json_file_value(r#"{"b":1,"a":2}"#, "input", &i, B).unwrap();
    let record = json();
    assert_eq!(formats::to_json(&record, B).unwrap(), r#"{"b":1,"a":2}"#);
    assert_eq!(record.to_tla_string(B).unwrap(), "[b |-> 1, a |-> 2]");
    assert_eq!(record.apply(&s("a"), B).unwrap(), Some(Int(2)));
    assert_eq!(record.normalization(), Normalization::Insertion);
    let line = formats::csv_write("%s", &tuple(vec![record.clone()]), B).unwrap();
    assert_eq!(line, format!("[a |-> 2, b |-> 1]{NEWLINE}"));
    assert_eq!(record.normalization(), Normalization::Normalized);
    let outer =
        Value::insertion_record(vec![(i.atom("b"), json()), (i.atom("a"), Int(0))], B).unwrap();
    assert_eq!(
        formats::csv_write_record(&outer, ";", true, B).unwrap(),
        format!("a;b{NEWLINE}0;[a |-> 2, b |-> 1]{NEWLINE}")
    );
    let read = |cols| formats::csv_read(&tuple(cols), ",", Some("1,2"), &i, B);
    let rows = read(vec![s("b"), s("a")]).unwrap();
    assert_eq!(
        formats::to_json(&rows, B).unwrap(),
        r#"[{"b":"1","a":"2"}]"#
    );
    assert!(matches!(
        read(vec![s("a"), s("a")]),
        Err(Fault::Unsupported(_))
    ));
    // TLC's rows share one array of names, so normalizing the first sorts the second's
    // names under its values: TLC reads `Rows[2].a` as the file's `b` column
    let two = |cols| formats::csv_read(&tuple(cols), ",", Some("x,y\nu,v"), &i, B);
    assert!(matches!(
        two(vec![s("b"), s("a")]),
        Err(Fault::Unsupported(m)) if m.contains("sharing one array of names")
    ));
    assert_eq!(
        formats::to_json(&two(vec![s("a"), s("b")]).unwrap(), B).unwrap(),
        r#"[{"a":"x","b":"y"},{"a":"u","b":"v"}]"#
    );
    let attrs = formats::json_file_value(r#"{"b":"1","a":"2"}"#, "attrs", &i, B).unwrap();
    let root = Value::rec(
        vec![
            (i.atom("name"), s("g")),
            (i.atom("attrs"), attrs.clone()),
            (i.atom("innerText"), s("")),
            (i.atom("children"), Value::empty_seq()),
        ],
        B,
    )
    .unwrap();
    assert_eq!(formats::svg_elem(&root, B).unwrap(), "<g b='1' a='2'></g>");
    assert_eq!(attrs.normalization(), Normalization::Insertion);
}

#[test]
fn permutations_compare_domains_first_and_union_grows_a_bounded_listing() {
    let p = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 2))));
    let f = Value::insertion_function(vec![(Int(1), Value::TRUE), (Int(3), Int(1))], B).unwrap();
    assert!(!member(&f, &p, B).unwrap());
    let bad = Value::insertion_function(vec![(Int(1), Value::TRUE), (Int(2), Int(1))], B).unwrap();
    assert!(matches!(member(&bad, &p, B), Err(Fault::Eval(_))));
    let mut b = B;
    b.max_set_size = 5;
    let perms = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 4))));
    for outer in [
        set(vec![perms.clone()]),
        Value::set_sorted(Items::small(vec![perms])),
    ] {
        assert!(matches!(stdlib::union(outer, b), Err(Fault::Eval(_))));
    }
    let union = stdlib::union(set(vec![p.clone()]), b).unwrap();
    let expected = [tuple(vec![Int(1), Int(2)]), tuple(vec![Int(2), Int(1)])];
    for result in [union, p.force(b).unwrap()] {
        assert_eq!(&result.members(b).unwrap()[..], &expected);
    }
    let xs = Items::small((1..=11).map(Int).collect());
    let diff = Value::unreduced_walk(
        xs,
        true,
        Origin::Diff(lazy(Lazy::Interval(1, 11)), Value::empty_set()),
    );
    assert!(matches!(
        stdlib::quantify(&diff, b, |_| unreachable!()),
        Err(Fault::Eval(_))
    ));
}

#[test]
fn sequence_overrides_preserve_fault_order_and_return_tuples() {
    let i = Interner::default();
    let non_tuple = graph(&[(1, 1), (3, 2)]);
    let s = set(vec![
        tuple(vec![Int(1)]),
        tuple(vec![Int(2)]),
        non_tuple.clone(),
    ]);
    assert_eq!(
        stdlib::longest_common_prefix(&s, &i, B).unwrap(),
        Value::empty_seq()
    );
    let s = set(vec![Value::empty_seq(), tuple(vec![Int(2)]), non_tuple]);
    assert!(matches!(
        stdlib::longest_common_prefix(&s, &i, B),
        Err(Fault::Module(_))
    ));
    let f = graph(&[(1, 5)]);
    for result in [
        stdlib::remove_first(&f, &Int(6), B),
        stdlib::remove_first_match(&f, B, |_| Ok(false)),
    ] {
        let v = result.unwrap();
        assert_eq!(v.domain_form(), Some(Dom::Tuple));
        assert_eq!(formats::to_json_object(&v, B).unwrap(), r#"{"0":5}"#);
    }
    assert!(matches!(
        stdlib::set_to_seq(&lazy(Lazy::Nat), B),
        Err(Fault::Module(_))
    ));
    let f = graph(&[(4, 2), (2, 1), (1, 2), (3, 1)]);
    assert_eq!(
        stdlib::anti_function(&f, B).unwrap(),
        tuple(vec![Int(2), Int(1)])
    );
}

#[test]
fn canonical_storage_never_publishes_comparison_side_effects() {
    let union = |n| lazy(Lazy::Union(set(vec![lazy(Lazy::Interval(n, n))])));
    let lhs = union(1);
    let rhs = union(2);
    let singleton = |key| Value::insertion_function(vec![(key, Int(1))], B).unwrap();
    let result =
        stdlib::override_function(&singleton(lhs.clone()), &singleton(rhs.clone()), B).unwrap();
    assert_eq!(result.snapshot(B).unwrap().unwrap().len(), 2);
    assert_eq!(lhs.normalization(), Normalization::Lazy);
    assert_eq!(rhs.normalization(), Normalization::Normalized);
    let a = graph(&[(2, 3), (1, 4)]);
    let b = graph(&[(2, 1), (1, 2)]);
    let outer =
        Value::insertion_function(vec![(a.clone(), Int(1)), (b.clone(), Int(2))], B).unwrap();
    assert_eq!(outer.snapshot(B).unwrap().unwrap().len(), 2);
    assert_eq!(keys(&a), [Int(2), Int(1)]);
    assert_eq!(keys(&b), [Int(2), Int(1)]);
    let u = union(3);
    let model = Value::Model(Interner::default().atom("m"));
    assert!(!eq(&u, &model, B).unwrap());
    assert_eq!(u.normalization(), Normalization::Normalized);
    let held = Value::Lazy(Lazy::Held(Items::small(vec![Int(1)]), lhs.clone()).into());
    warpspec_tlc_value::fingerprinted(&held);
    assert_eq!(lhs.normalization(), Normalization::Normalized);
    let invalid = lazy(Lazy::Union(set(vec![lazy(Lazy::Nat)])));
    assert!(matches!(invalid.to_tla_string(B), Err(Fault::Sourced(_))));
    let Value::Lazy(l) = &invalid else {
        unreachable!()
    };
    l.clear_source();
    assert!(matches!(invalid.to_tla_string(B), Err(Fault::Eval(_))));
}

#[test]
fn json_obeys_the_value_memory_budget() {
    use warpspec_tlc_value::{Gate, MemoryLimit};
    let i = Interner::default();
    let gate = Gate::with_byte_cap(MemoryLimit::default(), 32);
    let v = Value::Str(i.atom(&"x".repeat(128)));
    assert!(matches!(
        formats::to_json(&v, Budget::TLC32_TEST.with_memory(&gate)),
        Err(Fault::Unsupported(_))
    ));
    let gate = Gate::with_byte_cap(MemoryLimit::default(), 32);
    assert!(matches!(
        formats::json_file_value(
            "[1,2,3,4,5]",
            "input",
            &i,
            Budget::TLC32_TEST.with_memory(&gate)
        ),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn module_errors_use_tlc_argument_and_membership_messages() {
    let i = Interner::default();
    let r = Value::rec(vec![(i.atom("a"), Int(1))], B).unwrap();
    assert!(matches!(member(&r, &lazy(Lazy::Seq(lazy(Lazy::Nat))), B),
        Err(Fault::Module(m)) if m == "Attempted to check if the value:\n[a |-> 1]\nis an element of Seq(Nat)."));
    assert!(matches!(bags::bag_cardinality(&Int(1), B),
        Err(Fault::Module(m)) if m == "Applying BagCardinality to the following value,\nwhich is not a function with a finite domain:\n1"));
}

#[test]
fn function_conversion_normalizes_records_before_module_iteration() {
    let i = Interner::default();
    let a = Value::Str(i.atom("a"));
    let b = Value::Str(i.atom("b"));
    let record = || formats::json_file_value(r#"{"b":1,"a":2}"#, "input", &i, B).unwrap();
    let empty = bags::empty_bag();
    let r = record();
    assert_eq!(keys(&r), [b.clone(), a.clone()]);
    assert_eq!(
        r.to_fcn_rcd(B).unwrap().unwrap().runtime_class(),
        Class::FcnRcd
    );
    assert_eq!(keys(&r), [a.clone(), b.clone()]);
    let r = record();
    let first = bags::fold_bag(&r, Int(0), B, |acc, k| {
        Ok(if acc == Int(0) { k.clone() } else { acc })
    })
    .unwrap();
    assert_eq!(first, a);
    let r = record();
    assert_eq!(
        keys(&stdlib::override_function(&empty, &r, B).unwrap()),
        [a.clone(), b.clone()]
    );
    assert_eq!(r.normalization(), Normalization::Normalized);
    let r = record();
    assert!(stdlib::is_injective(&r, B).unwrap());
    assert_eq!(r.normalization(), Normalization::Normalized);
    let r = record();
    assert!(bags::is_a_bag(&r, B).unwrap());
    assert_eq!(keys(&r), [a.clone(), b.clone()]);
    let r = record();
    let mut seen = vec![];
    bags::bag_of_all(&r, B, |k| {
        seen.push(k.clone());
        Ok(k.clone())
    })
    .unwrap();
    assert_eq!(seen, [a, b]);
}

#[test]
fn override_checks_only_entries_added_to_the_result() {
    let mut b = B;
    b.max_set_size = 5;
    let ten = tuple((1..=10).map(Int).collect());
    assert_eq!(stdlib::override_function(&ten, &ten, b).unwrap(), ten);
    assert!(matches!(
        stdlib::override_function(&ten, &graph(&[(11, 11)]), b),
        Err(Fault::Eval(_))
    ));
}

#[test]
fn svg_points_preserve_field_order_and_children_fail_before_text() {
    let i = Interner::default();
    let y = Value::Str(i.atom("y"));
    let x = Value::Str(i.atom("x"));
    let p = formats::ring_node([&Int(0), &Int(0), &Int(1), &Int(0), &Int(2)], &i, B).unwrap();
    let q = formats::point_on_line(&p, &p, &Int(2), &i, B).unwrap();
    for v in [p, q] {
        assert_eq!(keys(&v), [x.clone(), y.clone()]);
        assert_eq!(formats::to_json(&v, B).unwrap(), r#"{"x":1,"y":0}"#);
    }
    let interval = Value::Seq(Items::empty(), Dom::Interval);
    assert!(matches!(
        formats::csv_write_record(&interval, ",", true, B),
        Err(Fault::Module(_))
    ));
    let elem = |attrs, children| {
        Value::insertion_record(
            vec![
                (i.atom("name"), Value::Str(i.atom("g"))),
                (i.atom("attrs"), attrs),
                (i.atom("children"), children),
                (i.atom("innerText"), Int(2)),
            ],
            B,
        )
        .unwrap()
    };
    assert!(
        matches!(formats::svg_elem(&elem(interval, Value::empty_seq()), B),Err(Fault::Eval(m)) if m.contains("attributes"))
    );
    assert!(
        matches!(formats::svg_elem(&elem(Value::empty_seq(), tuple(vec![Int(1)])), B),Err(Fault::Eval(m)) if m.contains("element must be a record"))
    );
}

#[test]
fn symbolic_comparisons_stop_at_the_first_deciding_entry() {
    let perms = lazy(Lazy::Perms(lazy(Lazy::Interval(1, 3))));
    assert!(!member(&tuple(vec![Int(1), Int(1), Value::Bool(true)]), &perms, B).unwrap());
    let any = lazy(Lazy::Any);
    for rhs in [&any, &lazy(Lazy::Nat)] {
        assert!(matches!(cmp(&any, rhs, B), Err(Fault::Module(_))));
    }
    let model = Value::Model(Interner::default().atom("a_1"));
    assert_eq!(cmp(&any, &model, B).unwrap(), std::cmp::Ordering::Greater);
    let f = graph(&[(2, 1), (1, 2)]);
    assert_eq!(
        f.cmp(&tuple(vec![Int(2), Int(1)])),
        std::cmp::Ordering::Equal
    );
    assert_eq!(keys(&f), [Int(2), Int(1)]);
    let r = Value::insertion_record(vec![], B).unwrap();
    let e = Value::Seq(Items::empty(), Dom::Interval);
    assert_eq!(r.cmp(&e), std::cmp::Ordering::Equal);
    assert_eq!(e.cmp(&r), std::cmp::Ordering::Equal);
}

#[test]
fn storage_order_places_all_empty_functions_before_nonempty_tuples() {
    use std::collections::BTreeSet;
    let r = Value::insertion_record(vec![], B).unwrap();
    let t = Value::empty_seq();
    let one = tuple(vec![Int(1)]);
    assert_eq!(r, t);
    assert_eq!(r.hash64(), t.hash64());
    assert!(r <= t && t < one && r < one);
    assert!(cmp(&r, &one, B).is_err());
    let mut values = [one.clone(), t.clone(), r.clone()];
    values.sort();
    assert_eq!(values, [r.clone(), t, one.clone()]);
    assert_eq!(
        BTreeSet::from(values).into_iter().collect::<Vec<_>>(),
        [r, one]
    );
}

#[test]
fn csv_uses_tuple_order_without_normalizing_the_function_but_range_does() {
    let f = graph(&[(2, 2), (1, 1)]);
    for v in [&f, &tuple(vec![Int(1), Int(2)])] {
        assert_eq!(
            formats::csv_write("%s,%s", v, B).unwrap(),
            format!("1,2{NEWLINE}")
        );
    }
    assert_eq!(keys(&f), [Int(2), Int(1)]);
    assert_eq!(stdlib::range(&f, B).unwrap(), set(vec![Int(1), Int(2)]));
    assert_eq!(keys(&f), [Int(1), Int(2)]);
    let mut b = B;
    b.max_set_size = 5;
    for xs in [vec![Int(1); 11], (1..=11).map(Int).collect()] {
        assert!(matches!(stdlib::range(&tuple(xs),b), Err(Fault::Eval(m)) if m.contains("(>5)")));
    }
}

#[test]
fn java_argument_errors_name_the_operand_and_print_the_entire_argument() {
    let i = Interner::default();
    let one = tuple(vec![Int(1)]);
    let bad = tuple(vec![Value::Str(i.atom("a"))]);
    for (fault, expected) in [
        (
            bags::bag_cup(&tuple(vec![Int(1), Int(0)]), &one, B).unwrap_err(),
            "The first argument of (+) should be a bag, but instead it is:\n<<1, 0>>",
        ),
        (
            bags::bag_cup(&one, &bad, B).unwrap_err(),
            "The second argument of (+) should be a bag, but instead it is:\n<<\"a\">>",
        ),
        (
            bags::bag_diff(&one, &Int(3), B).unwrap_err(),
            "The second argument of (-) should be a bag, but instead it is:\n3",
        ),
        (
            bags::copies_in(&Int(1), &bad, B).unwrap_err(),
            "The second argument of CopiesIn should be a bag, but instead it is:\n<<\"a\">>",
        ),
        (
            bags::bag_in(&Int(1), &bad, B).unwrap_err(),
            "The second argument of BagIn should be a bag, but instead it is:\n<<\"a\">>",
        ),
        (
            bags::bag_cardinality(&bad, B).unwrap_err(),
            "Applying BagCardinality to the following value,\nwhich is not a bag:\n<<\"a\">>",
        ),
        (
            stdlib::override_function(&Int(3), &one, B).unwrap_err(),
            "The first argument of @@ should be a function, but instead it is:\n3",
        ),
        (
            stdlib::override_function(&one, &Int(3), B).unwrap_err(),
            "The second argument of @@ should be a function, but instead it is:\n3",
        ),
        (
            stdlib::cardinality(&Int(3), B).unwrap_err(),
            "Attempted to compute cardinality of the value\n3",
        ),
        (
            stdlib::cardinality(&lazy(Lazy::Nat), B).unwrap_err(),
            "Attempted to compute cardinality of the value\nNat",
        ),
        (
            stdlib::longest_common_prefix(&set(vec![Int(1)]), &i, B).unwrap_err(),
            "The argument of LongestCommonPrefix should be a sequence, but instead it is:\n{1}",
        ),
    ] {
        assert!(matches!(fault, Fault::Module(_)));
        assert_eq!(fault.message(), expected);
    }
    let other = tuple(vec![Value::Str(i.atom("b"))]);
    for (fault, op) in [
        (bags::bag_diff(&bad, &one, B).unwrap_err(), "BagDiff"),
        (
            bags::bag_union(&set(vec![bad, other]), B).unwrap_err(),
            "BagUnion",
        ),
    ] {
        assert!(matches!(fault, Fault::Eval(_)));
        assert!(fault.message().contains(&format!("tlc2.module.Bags.{op}(")));
        assert!(
            fault
                .message()
                .contains("StringValue cannot be cast to class tlc2.value.impl.IntValue")
        );
    }
}

#[test]
fn java_override_failures_distinguish_casts_from_null_dereferences() {
    let i = Interner::default();
    let one = tuple(vec![Int(1)]);
    let union = stdlib::union(set(vec![lazy(Lazy::Nat)]), B).unwrap();
    for (f, method, detail) in [
        (
            bags::bag_cup(&one, &Int(3), B).unwrap_err(),
            "Bags.BagCup",
            "because \"b\" is null",
        ),
        (
            bags::copies_in(&Int(1), &Int(3), B).unwrap_err(),
            "Bags.CopiesIn",
            "because \"fcn\" is null",
        ),
        (
            stdlib::is_prefix(&one, &Int(3), B).unwrap_err(),
            "SequencesExt.isPrefix",
            "because \"<local3>\" is null",
        ),
        (
            stdlib::is_prefix(&union, &one, B).unwrap_err(),
            "SequencesExt.isPrefix",
            "because \"<local2>\" is null",
        ),
        (
            stdlib::set_to_seq(&lazy(Lazy::Seq(union.clone())), B).unwrap_err(),
            "SequencesExt.SetToSeq",
            "Value.toSetEnum()\" is null",
        ),
    ] {
        assert!(matches!(f, Fault::Module(_)));
        assert!(f.message().starts_with(
            "Attempted to apply the operator overridden by the Java method\npublic static "
        ));
        assert!(f.message().contains(method) && f.message().ends_with(detail));
    }
    let values = set(vec![tuple(vec![Int(1), union]), graph(&[(1, 1), (3, 2)])]);
    assert!(matches!(
        stdlib::longest_common_prefix(&values, &i, B),
        Err(Fault::Eval(m) | Fault::Sourced(m)) if m.contains("SequencesExt.longestCommonPrefix") && m.ends_with("Attempted to enumerate UNION(s), but some element of s is nonenumerable.")
    ));
    for (v, class) in [(Int(1), "IntValue"), (lazy(Lazy::Nat), "UserValue")] {
        assert!(
            matches!(stdlib::fold_set(&v,Int(0),B,|_,a| Ok(a)),Err(Fault::Eval(m)) if m.ends_with(&format!("{class} to tlc2.value.impl.Enumerable")))
        );
    }
    assert!(
        matches!(formats::csv_read(&one,",",Some("1\n"),&i,B),Err(Fault::Eval(m)) if m.contains("IntValue cannot be cast to class tlc2.value.impl.StringValue"))
    );
    assert_eq!(
        formats::csv_read(&one, ",", None, &i, B).unwrap(),
        Value::empty_seq()
    );
    assert!(
        matches!(cmp(&lazy(Lazy::Nat),&lazy(Lazy::Any),B), Err(Fault::Module(m)) if m == "Attempted to compare Nat with the value\nANY")
    );
}

#[test]
fn cached_function_lambdas_still_reject_finiteness() {
    let i = Interner::default();
    let empty = Value::empty_set();
    let one = set(vec![Int(1)]);
    for (entries, printed) in [
        (
            vec![(empty.clone(), empty), (one.clone(), one)],
            "({} :> {} @@ {1} :> {1})",
        ),
        (vec![(Value::Str(i.atom("a")), Int(1))], "[a |-> 1]"),
        (vec![(Int(1), Int(1))], "<<1>>"),
        (vec![], "<<>>"),
    ] {
        let lambda = Value::fun(entries.clone(), Dom::Unbuilt, B).unwrap();
        let listed = Value::fun(entries, Dom::Listed, B).unwrap();
        assert!(stdlib::is_finite_set(&listed, B).unwrap());
        for after_equality in [false, true] {
            if after_equality {
                assert!(eq(&lambda, &listed, B).unwrap());
            }
            let error = stdlib::is_finite_set(&lambda, B).unwrap_err();
            assert!(matches!(error, Fault::Eval(_)));
            assert!(
                error.message().ends_with(&format!(
                    "Attempted to check if the function:\n{printed}\nis a finite set."
                )),
                "{error}"
            );
        }
    }
}

#[test]
fn record_domain_reads_preserve_file_order_but_function_membership_sorts() {
    let i = Interner::with_order(["a", "b", "c"].map(String::from));
    let a = Value::Str(i.atom("a"));
    let b = Value::Str(i.atom("b"));
    let input = r#"{"b":1,"a":2}"#;
    let record = || formats::json_file_value(input, "input", &i, B).unwrap();
    let r = record();
    let both = set(vec![a.clone(), b.clone()]);
    assert_eq!(r.domain(B).unwrap(), both);
    assert_eq!(formats::to_json(&r, B).unwrap(), input);
    assert_eq!(stdlib::range(&r, B).unwrap(), set(vec![Int(1), Int(2)]));
    assert_eq!(formats::to_json(&r, B).unwrap(), input);
    let sum = stdlib::fold_function(&r, None, Int(0), B, |v, acc| {
        Ok(Int(v.as_int()? + acc.as_int()?))
    })
    .unwrap();
    assert_eq!(sum, Int(3));
    assert_eq!(formats::to_json(&r, B).unwrap(), input);
    for (domain, expected) in [(both.clone(), true), (set(vec![a.clone()]), false)] {
        let r = record();
        assert_eq!(
            member(&r, &lazy(Lazy::FunSet(domain, lazy(Lazy::Nat))), B).unwrap(),
            expected
        );
        assert_eq!(formats::to_json(&r, B).unwrap(), r#"{"a":2,"b":1}"#);
    }
    for (domain, expected) in [
        (both, true),
        (set(vec![a, b, Value::Str(i.atom("c"))]), false),
    ] {
        let swap = formats::json_file_value(r#"{"b":"a","a":"b"}"#, "input", &i, B).unwrap();
        assert_eq!(
            member(&swap, &lazy(Lazy::Perms(domain)), B).unwrap(),
            expected
        );
        assert_eq!(formats::to_json(&swap, B).unwrap(), r#"{"a":"b","b":"a"}"#);
    }
    for (n, expected) in [(2, true), (3, false)] {
        let f = graph(&[(2, 1), (1, 2)]);
        assert_eq!(
            member(&f, &lazy(Lazy::Perms(lazy(Lazy::Interval(1, n)))), B).unwrap(),
            expected
        );
        assert_eq!(
            bags::fold_bag(&f, Int(0), B, |a, k| Ok(
                Int(10 * a.as_int()? + k.as_int()?)
            ))
            .unwrap(),
            Int(112)
        );
    }
}

#[test]
fn structural_order_ignores_record_class_and_mutable_iteration_order() {
    let i = Interner::with_order(["a", "b", "0"].map(String::from));
    let json = |s| formats::json_file_value(s, "input", &i, B).unwrap();
    let r1 = json(r#"{"b":1,"a":2}"#);
    let r2 = json(r#"{"a":2,"b":1}"#);
    let s1 = tuple(vec![r1.clone(), Int(1)]);
    let s2 = tuple(vec![r2.clone(), Int(1)]);
    let t = tuple(vec![r2, Value::TRUE]);
    assert_eq!(s1, s2);
    let order = s2.cmp(&t);
    assert!(!order.is_eq());
    assert_eq!(s1.cmp(&t), order);
    assert_eq!(r1.normalization(), Normalization::Insertion);
    r1.normalize_order_in(Budget::TLC32_TEST).unwrap();
    assert_eq!(s1.cmp(&t), order);
    let f = Value::fun(vec![(Value::Str(i.atom("0")), Int(1))], Dom::Listed, B).unwrap();
    let r = json(r#"{"0":1}"#);
    let seq = tuple(vec![Int(1)]);
    assert_eq!(r, f);
    assert_eq!(r.cmp(&f), std::cmp::Ordering::Equal);
    assert_eq!(r.cmp(&seq), f.cmp(&seq));
    let listed = set(vec![Int(1), Int(2)]);
    let interval = lazy(Lazy::Interval(1, 2));
    let held = lazy(Lazy::Held(
        listed.listed().unwrap().clone(),
        lazy(Lazy::Nat),
    ));
    for x in [&interval, &held] {
        assert_eq!(x, &listed);
        assert_eq!(x.cmp(&listed), std::cmp::Ordering::Equal);
    }
    let values = [
        s1,
        s2,
        t,
        r,
        f,
        seq,
        listed,
        interval,
        held,
        lazy(Lazy::Any),
        lazy(Lazy::Nat),
        lazy(Lazy::Interval(2, 1)),
        Value::empty_set(),
    ];
    for a in &values {
        for b in &values {
            assert_eq!(a.cmp(b).is_eq(), a == b);
            assert_eq!(a.cmp(b), b.cmp(a).reverse());
            for c in &values {
                if a <= b && b <= c {
                    assert!(a <= c);
                }
            }
        }
    }
}

#[test]
fn duplicate_keys_cannot_hide_behind_incomparable_keys() {
    for keys in [[Value::TRUE, Int(1), Int(1)], [Int(1), Value::TRUE, Int(1)]] {
        let entries = keys.into_iter().map(|k| (k, Int(1))).collect();
        assert!(
            Value::insertion_function(entries, B)
                .unwrap_err()
                .is_refusal()
        );
    }
}

#[test]
fn assert_error_requires_verified_operation_text() {
    use warpspec_value::integer::{Division, power};
    let division = Division::Quotient.eval(1, 0).unwrap_err();
    let text = r"The second argument of \div is 0.";
    assert!(tlc_ext::assert_error(text, Err(division.clone())).unwrap());
    assert!(!tlc_ext::assert_error("Division by zero", Err(division)).unwrap());
    assert!(tlc_ext::assert_error("0^0 is undefined.", power(0, 0).map(Int)).unwrap());
    assert!(!tlc_ext::assert_error("expected", Ok(Int(1))).unwrap());
    for f in [
        Fault::module(text),
        Fault::eval("expected"),
        stdlib::range(&Int(1), B).unwrap_err(),
        formats::svg_elem(&Int(1), B).unwrap_err(),
        Fault::unsupported("no result"),
    ] {
        assert!(
            tlc_ext::assert_error(f.message(), Err(f.clone()))
                .unwrap_err()
                .is_refusal()
        );
    }
}

#[test]
fn module_argument_diagnostics_retain_tlc_operator_names() {
    let three = Int(3);
    let invalid = || bags::fold_bag(&three, Int(0), B, |a, _| Ok(a));
    for (error, expected) in [
        (
            invalid().unwrap_err(),
            "The third argument of FoldBag should be a bag, but instead it is:\n3",
        ),
        (
            bags::fold_bag(&tuple(vec![Int(0)]), Int(0), B, |a, _| Ok(a)).unwrap_err(),
            "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n0 (in: 1:>0)",
        ),
        (
            bags::bag_of_all(&three, B, |v| Ok(v.clone())).unwrap_err(),
            "The second argument of BagOfAll should be a function with a finite domain, but instead it is:\n3",
        ),
        (
            bags::set_to_bag(&three, B).unwrap_err(),
            "Applying BagToSet to the following value,\nwhich is not a function with a finite domain:\n3",
        ),
        (
            bags::bag_to_set(&three, B).unwrap_err(),
            "Applying BagToSet to the following value,\nwhich is not a function with a finite domain:\n3",
        ),
        (
            formats::csv_write("%s", &three, B).unwrap_err(),
            "The argument of CSVWrite should be a sequence, but instead it is:\n3",
        ),
        (
            formats::json_file_text(&three, B).unwrap_err(),
            "The second argument of JsonSerialize should be a sequence or record, but instead it is:\n3",
        ),
        (
            stdlib::quantify(&three, B, |_| Ok(true)).unwrap_err(),
            "The first argument of Quantify should be a set, but instead it is:\n3",
        ),
        (
            stdlib::set_to_seqs(&three, B).unwrap_err(),
            "Applying SetToSeqs to the following value,\nwhich is not a finite set:\n3",
        ),
    ] {
        assert!(matches!(error, Fault::Module(_)));
        assert_eq!(error.message(), expected);
    }
}

#[test]
fn permutation_membership_requires_integer_keys_for_interval_domains() {
    let i = Interner::default();
    let m = Value::Model(i.atom("m1"));
    let perms = lazy(Lazy::Perms(set(vec![m.clone()])));
    for dom in [Dom::Tuple, Dom::Interval] {
        let f = Value::Seq(Items::small(vec![m.clone()]), dom);
        assert!(
            matches!(member(&f,&perms,B),Err(Fault::Eval(msg)) if msg == "Attempted to compare an integer with non-integer:\nm1.")
        );
    }
    let shifted = Value::fun(vec![(Int(3), m.clone())], Dom::Interval, B).unwrap();
    assert!(matches!(member(&shifted, &perms, B), Err(Fault::Eval(_))));
    assert!(!member(&tuple(vec![m.clone(), m.clone()]), &perms, B).unwrap());
    let f = Value::fun(vec![(m.clone(), m)], Dom::Listed, B).unwrap();
    assert!(!member(&f, &lazy(Lazy::Perms(set(vec![Int(1)]))), B).unwrap());
    let rec = Value::rec(vec![(i.atom("a"), Int(1))], B).unwrap();
    assert!(!member(&rec, &perms, B).unwrap());
}

#[test]
fn chi_square_converts_both_functions_before_casting_counts() {
    let text = Value::Str(Interner::default().atom("a"));
    let invalid = tuple(vec![text.clone(), Int(1)]);
    let valid = tuple(vec![Int(1), Int(1)]);
    let mixed = set(vec![Int(1), text]);
    let chi = |a, c| formats::chi_square(a, c, "0.05", B);
    assert!(matches!(chi(&invalid,&Int(1)), Err(Fault::Module(m)) if m.contains("<local1>")));
    for (a, c) in [(&mixed, &valid), (&valid, &mixed)] {
        assert!(matches!(chi(a,c), Err(Fault::Eval(m)) if m.contains("compare")));
    }
    let actual = graph(&[(2, 1), (1, 1)]);
    assert!(
        matches!(chi(&invalid,&actual), Err(Fault::Eval(m)) if m.contains("StringValue cannot be cast"))
    );
    assert_eq!(keys(&actual), [Int(1), Int(2)]);
}

#[test]
fn csv_deep_normalizes_lambda_domains_and_permutation_bases() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let input = r#"{"b":2,"a":1}"#;
    let record = || formats::json_file_value(input, "input", &i, B).unwrap();
    let r = record();
    let subset = set(vec![r.clone()]);
    let graph = warpspec_tlc_value::fun_sorted(
        vec![(Value::empty_set(), Int(1)), (subset, Int(1))],
        Dom::Listed,
        B,
    )
    .unwrap();
    let functions = Functions(vec![graph]);
    let b = B.with_eval(&functions);
    let args = tuple(vec![Value::LazyFun(LazyFunId(0))]);
    assert_eq!(formats::to_json(&r, B).unwrap(), input);
    assert_eq!(
        formats::csv_write("%s", &args, b).unwrap(),
        format!("({{}} :> 1 @@ {{[a |-> 1, b |-> 2]}} :> 1){NEWLINE}")
    );
    assert_eq!(formats::to_json(&r, B).unwrap(), r#"{"a":1,"b":2}"#);
    let r = record();
    let args = tuple(vec![lazy(Lazy::Perms(set(vec![r.clone()])))]);
    assert_eq!(formats::to_json(&r, B).unwrap(), input);
    assert_eq!(
        formats::csv_write("%s", &args, B).unwrap(),
        format!("{{([a |-> 1, b |-> 2] :> [a |-> 1, b |-> 2])}}{NEWLINE}")
    );
    assert_eq!(formats::to_json(&r, B).unwrap(), r#"{"a":1,"b":2}"#);
}

#[test]
fn fingerprint_checks_interval_size_before_iteration() {
    let fp = tlc_ext::ValueFp64::new(0).unwrap();
    let interval = lazy(Lazy::Interval(0, i32::MAX.into()));
    assert!(
        matches!(fp.tlc_fp(&interval,B), Err(Fault::Eval(m)) if m == "Size of interval value exceeds the maximum representable size (32bits): 0..2147483647.")
    );
}

#[test]
fn symbolic_permutation_finiteness_follows_the_base() {
    let finite = |base| stdlib::is_finite_set(&lazy(Lazy::Perms(base)), B);
    assert!(finite(set(vec![Int(1), Int(2)])).unwrap());
    assert!(!finite(lazy(Lazy::Nat)).unwrap());
    assert!(matches!(finite(Int(1)), Err(Fault::Eval(_))));
}

#[test]
fn point_on_line_casts_parameters_before_selecting_fields() {
    let i = Interner::default();
    let point = |x| Value::rec(vec![(i.atom("x"), x), (i.atom("y"), Int(1))], B).unwrap();
    let missing = Value::rec(vec![(i.atom("y"), Int(1))], B).unwrap();
    let valid = point(Int(2));
    let line = |a, b, k| formats::point_on_line(a, b, k, &i, B).unwrap_err();
    let two = Int(2);
    let bad = point(Value::TRUE);
    let text = Value::Str(i.atom("x"));
    let function = Value::fun(vec![(text.clone(), Int(1))], Dom::Listed, B).unwrap();
    for (fault, detail) in [
        (
            line(&missing, &two, &two),
            "Cannot cast tlc2.value.impl.IntValue to tlc2.value.impl.RecordValue",
        ),
        (
            line(&function, &valid, &two),
            "Cannot cast tlc2.value.impl.FcnRcdValue to tlc2.value.impl.RecordValue",
        ),
        (
            line(&missing, &valid, &Value::FALSE),
            "Cannot cast tlc2.value.impl.BoolValue to tlc2.value.impl.IntValue",
        ),
        (
            line(&two, &Value::TRUE, &text),
            "Cannot cast tlc2.value.impl.StringValue to tlc2.value.impl.IntValue",
        ),
        (
            line(&bad, &missing, &two),
            "class tlc2.value.impl.BoolValue cannot be cast to class tlc2.value.impl.IntValue (tlc2.value.impl.BoolValue and tlc2.value.impl.IntValue are in unnamed module of loader 'app')",
        ),
    ] {
        assert!(matches!(fault, Fault::Eval(_)));
        assert!(fault.message().ends_with(detail), "{fault:?}");
    }
    for (a, b) in [(&missing, &bad), (&valid, &missing)] {
        let fault = line(a, b, &two);
        assert!(matches!(fault, Fault::Module(_)));
        assert!(fault.message().ends_with(r#"Cannot read field "val" because the return value of "tlc2.value.impl.RecordValue.select(tlc2.value.impl.Value)" is null"#));
    }
}

#[test]
fn java_signs_and_subnormal_significance() {
    let chi = |s| {
        formats::chi_square(
            &tuple(vec![Int(10), Int(10)]),
            &tuple(vec![Int(1), Int(19)]),
            s,
            B,
        )
    };
    for s in ["--0.05", "++0.05", "+-0.05", "-+0.05", "0x1p+-2"] {
        assert!(formats::java_parse_double(s).is_none());
        assert!(
            matches!(chi(s), Err(Fault::Eval(msg)) if msg.ends_with(&format!("For input string: \"{s}\"")))
        );
    }
    for (s, bits) in [
        ("0x1.0p-1074", 1),
        ("0x1p-1075", 0),
        ("0x3p-1075", 2),
        ("0x0p1024", 0),
    ] {
        assert_eq!(
            formats::java_parse_double(s).unwrap().unwrap().to_bits(),
            bits
        );
    }
    assert_eq!(chi("0x1.0p-1074").unwrap(), Value::TRUE);
}

#[test]
fn interval_comparison_diagnostics_depend_on_operation_and_side() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let t = tuple(vec![Int(1), Int(2)]);
    let f = Value::insertion_function(
        vec![
            (Value::Str(i.atom("a")), Int(1)),
            (Value::Str(i.atom("b")), Int(2)),
        ],
        B,
    )
    .unwrap();
    let fault = stdlib::cup(set(vec![t.clone()]), set(vec![f.clone()]), B).unwrap_err();
    assert_eq!(
        fault.message(),
        "Attempted to compare an integer with non-integer:\n\"a\"."
    );
    for (a, b, detail) in [
        (&t, &f, "integer with non-integer:"),
        (&f, &t, "integer with non-integer"),
    ] {
        assert_eq!(
            eq(a, b, B).unwrap_err().message(),
            "Attempted to compare an integer with non-integer:\n\"a\"."
        );
        let expected = format!("Attempted to compare {detail}\n\"a\".");
        assert_eq!(cmp(a, b, B).unwrap_err().message(), expected);
        let values = set(vec![b.clone(), a.clone()]);
        assert!(
            stdlib::cardinality(&values, B)
                .unwrap_err()
                .message()
                .ends_with(&expected)
        );
    }
}

#[test]
fn bag_difference_preserves_materialized_function_order() {
    let functions = Functions(vec![tuple(vec![Int(1), Int(2)]), graph(&[(2, 2), (1, 1)])]);
    for (id, order) in [
        (0, Normalization::Normalized),
        (1, Normalization::Insertion),
    ] {
        let diff = bags::bag_diff(
            &Value::LazyFun(LazyFunId(id)),
            &bags::empty_bag(),
            B.with_eval(&functions),
        )
        .unwrap();
        assert_eq!(diff.normalization(), order);
        assert_eq!(keys(&diff), keys(&functions.0[id as usize]));
    }
}

#[test]
fn clock_host_keys_fit_tlc_integers() {
    let order = |n| {
        stdlib::causal_order(&tuple(vec![Int(n)]), Some(0), B, |op, v| match op {
            stdlib::ClockOp::Node => Ok(v.clone()),
            stdlib::ClockOp::Clock => Value::fun(vec![(v.clone(), Int(1))], Dom::Listed, B),
            stdlib::ClockOp::Domain => v.domain(B),
        })
    };
    let max = i64::from(i32::MAX);
    assert_eq!(order(max).unwrap(), tuple(vec![Int(max)]));
    assert!(
        matches!(order(max+1), Err(Fault::Module(msg)) if msg == "TLC can't handle a number this big.\n2147483648")
    );
}

#[test]
fn binary_union_copies_the_left_enumeration_before_listing_the_right() {
    let mixed = set(vec![Int(1), Value::TRUE]);
    let one = set(vec![Int(1)]);
    for right in [
        Value::empty_set(),
        one.clone(),
        lazy(Lazy::Interval(1, 1)),
        lazy(Lazy::Interval(1, 0)),
    ] {
        let result = stdlib::cup(mixed.clone(), right, B).unwrap();
        assert!(member(&Int(1), &result, B).unwrap());
        assert_eq!(
            warpspec_tlc_value::unsorted_enum(&result).unwrap().as_ref(),
            &[Int(1), Value::TRUE]
        );
    }
    assert!(matches!(
        stdlib::cup(one, mixed.clone(), B),
        Err(Fault::Sourced(_))
    ));
    assert!(matches!(
        stdlib::cup(mixed, set(vec![Int(2)]), B),
        Err(Fault::Sourced(_))
    ));
    let text = Value::Str(Interner::default().atom("a"));
    let mixed = set(vec![Int(1), text.clone()]);
    let one = set(vec![Int(1)]);
    for right in [one.clone(), Value::empty_set()] {
        let result = stdlib::cup(mixed.clone(), right, B).unwrap();
        assert!(member(&Int(1), &result, B).unwrap());
        assert!(stdlib::is_finite_set(&result, B).unwrap());
    }
    assert!(matches!(
        stdlib::cup(one, mixed.clone(), B),
        Err(Fault::Sourced(_))
    ));
    assert!(matches!(
        stdlib::cup(mixed.clone(), set(vec![Int(2)]), B),
        Err(Fault::Sourced(_))
    ));
    let result = stdlib::cup(Value::empty_set(), mixed.clone(), B).unwrap();
    assert!(member(&Int(1), &result, B).unwrap());
    assert!(matches!(
        stdlib::cup(mixed, set(vec![text]), B),
        Err(Fault::Sourced(_))
    ));
}

#[test]
fn binary_union_bounds_the_number_of_copied_elements() {
    let mut b = B;
    b.max_set_size = 5;
    let singleton = set(vec![lazy(Lazy::Interval(1, 15))]);
    let result = stdlib::cup(singleton, Value::empty_set(), b).unwrap();
    assert_eq!(stdlib::cardinality(&result, b).unwrap(), Int(1));
    let mut xs = vec![Int(1), Value::TRUE];
    xs.extend((2..=10).map(Int));
    for left in [set(xs), set((1..=15).map(Int).collect())] {
        let fault = stdlib::cup(left, Value::empty_set(), b).unwrap_err();
        assert!(matches!(fault, Fault::Eval(_)));
        assert_eq!(
            fault.message(),
            "Attempted to construct a set with too many elements (>5)."
        );
    }
}

#[test]
fn literal_membership_keeps_written_order_until_an_alias_forces_it() {
    let i = Interner::with_order(["m1", "m2"].map(String::from));
    let m1 = Value::Model(i.atom("m1"));
    let m2 = Value::Model(i.atom("m2"));
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    for first in [
        Value::LazyFun(LazyFunId(4)),
        lazy(Lazy::Union(set(vec![lazy(Lazy::Nat)]))),
        lazy(Lazy::Subset(lazy(Lazy::Nat))),
    ] {
        let literal = |xs| Value::enumeration(xs, b).unwrap();
        let s = literal(vec![first.clone(), m1.clone(), m2.clone()]);
        let alias = s.clone();
        assert_eq!(s.normalization(), Normalization::Insertion);
        assert!(s.needs_fingerprint_norm());
        assert!(matches!(member(&m2, &s, b), Err(Fault::Sourced(_))));
        let failure = stdlib::union(literal(vec![s.clone()]), b).unwrap_err();
        assert!(
            matches!(failure, Fault::Eval(_) | Fault::Sourced(_)),
            "{failure:?}"
        );
        assert_eq!(stdlib::cardinality(&s, b).unwrap(), Int(3));
        assert_eq!(alias.normalization(), Normalization::Normalized);
        assert_eq!(warpspec_tlc_value::set_enum_items(&alias).unwrap()[0], m1);
        assert!(member(&m2, &alias, b).unwrap());
        assert!(member(&m1, &alias, b).unwrap());
        assert!(matches!(
            settle_listed(alias, b),
            Err(Fault::Eval(_) | Fault::Sourced(_))
        ));
        let reverse = literal(vec![m1.clone(), m2.clone(), first]);
        assert!(matches!(
            stdlib::cardinality(&reverse, b),
            Err(Fault::Method(_))
        ));
    }
}

#[test]
fn probing_a_set_does_not_publish_function_normalization() {
    let f = graph(&[(2, 2), (1, 1)]);
    // a small graph built in its sorted order is normalized from the start
    let g = graph(&[(1, 1), (2, 2)]);
    assert_eq!(f.normalization(), Normalization::Insertion);
    assert_eq!(g.normalization(), Normalization::Normalized);
    let s = set(vec![f.clone(), g.clone()]);
    assert_eq!(stdlib::cardinality(&s, B).unwrap(), Int(1));
}

#[test]
fn bag_to_set_checks_deferred_domain_faults_without_sorting_the_bag() {
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let i = Interner::with_order(["m1", "alpha", "zeta"].map(String::from));
    let combine = |x, y| {
        let single = |key| Value::insertion_function(vec![(key, Int(1))], b).unwrap();
        stdlib::override_function(&single(x), &single(y), b).unwrap()
    };
    let bad = combine(Value::LazyFun(LazyFunId(4)), Value::Model(i.atom("m1")));
    assert!(
        matches!(bags::bag_to_set(&bad,b),Err(Fault::Eval(msg)) if msg == "Attempted to compute the number of elements in the overridden value Nat.")
    );
    let alpha = Value::Str(i.atom("alpha"));
    let zeta = Value::Str(i.atom("zeta"));
    // keys built in their sorted order are normalized from the start, and the bag's
    // conversion leaves keys built out of order as they were
    for (x, y, built) in [
        (alpha.clone(), zeta.clone(), Normalization::Normalized),
        (zeta.clone(), alpha.clone(), Normalization::Insertion),
    ] {
        let bag = combine(x.clone(), y.clone());
        assert_eq!(
            bags::bag_to_set(&bag, b).unwrap(),
            set(vec![alpha.clone(), zeta.clone()])
        );
        assert_eq!(bag.normalization(), built);
        assert_eq!(keys(&bag), [x, y]);
    }
}

#[test]
fn file_operators_check_tuple_domains_before_materialization() {
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let f = Value::LazyFun(LazyFunId(4));
    for fault in [
        formats::csv_write("%s", &f, b).unwrap_err(),
        formats::csv_read(&f, ",", None, &Interner::default(), b).unwrap_err(),
        formats::json_file_text(&f, b).unwrap_err(),
        formats::nd_json_file_text(&f, b).unwrap_err(),
    ] {
        assert!(matches!(fault, Fault::Eval(_)));
        assert_eq!(
            fault.message(),
            r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable."
        );
    }
}

#[test]
fn membership_stops_before_normalizing_a_later_record() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let r1 = formats::json_file_value(r#"{"b":1,"a":2}"#, "r1", &i, B).unwrap();
    let r2 = formats::json_file_value(r#"{"b":9,"a":8}"#, "r2", &i, B).unwrap();
    let s = set(vec![r1.clone(), r2.clone()]);
    assert!(warpspec_tlc_value::unsorted_error(&s, B).is_none());
    assert_eq!(s.normalization(), Normalization::Insertion);
    assert_eq!(r1.normalization(), Normalization::Insertion);
    for _ in 0..2 {
        assert!(member(&r1, &s, B).unwrap());
        assert_eq!(r1.to_tla_string(B).unwrap(), "[a |-> 2, b |-> 1]");
        assert_eq!(r2.to_tla_string(B).unwrap(), "[b |-> 9, a |-> 8]");
    }
    assert_eq!(stdlib::cardinality(&s, B).unwrap(), Int(2));
    assert_eq!(r2.normalization(), Normalization::Normalized);
}

#[test]
fn domain_comparison_normalizes_record_keys_only_when_they_are_compared() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    for many in [false, true] {
        for op in ["CSVWrite", "DOMAIN", "BagToSet"] {
            let r = formats::json_file_value(r#"{"b":1,"a":2}"#, "r1", &i, B).unwrap();
            let mut entries = vec![(r.clone(), Int(0))];
            if many {
                entries.push((
                    formats::json_file_value(r#"{"a":9,"b":9}"#, "r2", &i, B).unwrap(),
                    Int(1),
                ));
            }
            let f = Value::insertion_function(entries, B).unwrap();
            assert_eq!(r.normalization(), Normalization::Insertion);
            match op {
                "CSVWrite" => {
                    let csv = formats::csv_write("%s", &tuple(vec![f.clone()]), B).unwrap();
                    let expected = if many {
                        "([a |-> 2, b |-> 1] :> 0 @@ [a |-> 9, b |-> 9] :> 1)"
                    } else {
                        "([b |-> 1, a |-> 2] :> 0)"
                    };
                    assert_eq!(csv, format!("{expected}{NEWLINE}"));
                }
                "DOMAIN" => {
                    f.domain(B).unwrap();
                }
                _ => {
                    bags::bag_to_set(&f, B).unwrap();
                    if many {
                        assert_eq!(f.normalization(), Normalization::Insertion);
                    }
                }
            }
            let expected = if many {
                "[a |-> 2, b |-> 1]"
            } else {
                "[b |-> 1, a |-> 2]"
            };
            assert_eq!(r.to_tla_string(B).unwrap(), expected, "{op}");
        }
    }
}

#[test]
fn injectivity_stops_at_the_first_duplicate_before_an_arithmetic_fault() {
    let functions = Functions(vec![tuple(vec![Int(0)])]);
    let b = B.with_eval(&functions);
    let good = Value::LazyFun(LazyFunId(0));
    let bad = Value::LazyFun(LazyFunId(5));
    for dom in [Dom::Tuple, Dom::Interval] {
        let v = Value::Seq(
            Items::small(vec![good.clone(), good.clone(), bad.clone()]),
            dom,
        );
        assert!(!stdlib::is_injective(&v, b).unwrap());
        let v = Value::Seq(
            Items::small(vec![good.clone(), bad.clone(), good.clone()]),
            dom,
        );
        assert!(matches!(
            stdlib::is_injective(&v, b),
            Err(Fault::Arithmetic(..))
        ));
    }
}

#[test]
fn reverse_integer_sets_sort_and_deduplicate_at_scale() {
    let n = 100_000;
    let descending = || {
        (0..n)
            .rev()
            .flat_map(|x| [Int(x), Int(x)])
            .collect::<Vec<_>>()
    };
    let mut forced = descending();
    warpspec_tlc_value::sort_dedup_with(&mut forced, B).unwrap();
    assert!(forced.iter().cloned().eq((0..n).map(Int)));
    let literal = Value::enumeration(descending(), B).unwrap();
    assert_eq!(literal.members(B).unwrap().as_ref(), forced.as_slice());
}

#[test]
fn scalar_sort_respects_atom_order_and_model_types() {
    let i = Interner::with_order(["z", "a", "X_z", "X_a", "Y_a"].map(String::from));
    for (a, b) in [
        (Value::FALSE, Value::TRUE),
        (Value::Str(i.atom("z")), Value::Str(i.atom("a"))),
        (Value::Model(i.atom("z")), Value::Model(i.atom("a"))),
        (Value::Model(i.atom("X_z")), Value::Model(i.atom("X_a"))),
    ] {
        let s = set(vec![b.clone(), a.clone(), b.clone()]);
        assert_eq!(s.members(B).unwrap().as_ref(), &[a, b]);
    }
    for other in [Value::Model(i.atom("Y_a")), lazy(Lazy::Any)] {
        let x = Value::Model(i.atom("X_z"));
        let mut xs = vec![x.clone(), other.clone()];
        let result = warpspec_tlc_value::sort_dedup_with(&mut xs, B);
        if matches!(other, Value::Model(_)) {
            assert!(matches!(result, Err(Fault::Eval(_))));
        } else {
            result.unwrap();
            assert_eq!(xs, [x, other]);
        }
    }
}

#[test]
fn sorted_search_forces_the_incoming_function_before_a_model_value() {
    let i = Interner::with_order(["m1", "m2"].map(String::from));
    let m1 = Value::Model(i.atom("m1"));
    let x = set(vec![m1.clone(), Value::Model(i.atom("m2"))]);
    stdlib::cardinality(&x, B).unwrap();
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let f = Value::LazyFun(LazyFunId(4));
    for fault in [
        member(&f, &x, b).unwrap_err(),
        stdlib::cup(x.clone(), set(vec![f]), b)
            .and_then(|union| member(&m1, &union, b))
            .unwrap_err(),
    ] {
        assert!(
            matches!(fault, Fault::Eval(_) | Fault::Sourced(_)),
            "{fault:?}"
        );
        assert_eq!(
            fault.message(),
            "Attempted to compute the number of elements in the overridden value Nat."
        );
    }
}

#[test]
fn membership_uses_the_stored_function_as_receiver_until_listing() {
    let i = Interner::default();
    let record = |n| Value::rec(vec![(i.atom("a"), Int(n))], B).unwrap();
    let pair = |n| tuple(vec![Int(n), Int(n + 1)]);
    let union = |a, b| stdlib::cup(set(vec![a]), set(vec![b]), B).unwrap();
    let records = union(record(1), record(2));
    let tuples = union(pair(1), pair(2));
    assert!(member(&pair(1), &records, B).unwrap_err().is_tlc_error());
    assert!(!member(&record(1), &tuples, B).unwrap());
    assert!(!member(&record(1), &tuples, B).unwrap());
    let nested = union(records.clone(), union(record(1), record(3)));
    assert!(member(&tuples, &nested, B).unwrap_err().is_tlc_error());
}

#[test]
fn concrete_set_sort_keeps_the_first_domain_and_orders_compound_members() {
    let i = Interner::with_order(["a".to_owned()]);
    let elem = |n| {
        let record = Value::rec(vec![(i.atom("a"), Int(n))], B).unwrap();
        let f = Value::fun(vec![(Int(3), record)], Dom::Listed, B).unwrap();
        tuple(vec![set(vec![f]).force(B).unwrap()])
    };
    let mut xs = (0..20000).rev().map(elem).collect::<Vec<_>>();
    warpspec_tlc_value::sort_dedup_with(&mut xs, B).unwrap();
    assert!(xs.into_iter().eq((0..20000).map(elem)));
    let first = Value::Seq(Items::small(vec![Int(2)]), Dom::Listed);
    let s = set(vec![first, tuple(vec![Int(1)]), tuple(vec![Int(2)])]);
    let members = s.members(B).unwrap();
    assert_eq!(members.len(), 2);
    assert_eq!(members[0].domain_form(), Some(Dom::Tuple));
    assert_eq!(members[1].domain_form(), Some(Dom::Listed));
}

#[test]
fn nested_model_types_and_unlisted_functions_keep_tlc_comparisons() {
    let i = Interner::with_order(["m", "X_1", "Y_1"].map(String::from));
    let model = |name| tuple(vec![Value::Model(i.atom(name))]);
    let s = set(vec![model("m"), model("X_1"), model("Y_1")]);
    assert!(stdlib::cardinality(&s, B).is_err());
    let later = graph(&[(2, 20), (1, 10)]);
    let s = set(vec![
        tuple(vec![tuple(vec![Int(10), Int(20)])]),
        tuple(vec![later.clone()]),
    ]);
    assert_eq!(later.normalization(), Normalization::Insertion);
    assert_eq!(stdlib::cardinality(&s, B).unwrap(), Int(1));
    assert_eq!(later.normalization(), Normalization::Normalized);
}

#[test]
fn model_membership_changes_only_after_listing() {
    let i = Interner::with_order(["m1", "m2"].map(String::from));
    let models = [Value::Model(i.atom("m1")), Value::Model(i.atom("m2"))];
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let f = Value::LazyFun(LazyFunId(4));
    let singles = models.clone().map(|m| set(vec![m]));
    for s in [
        set(models.to_vec()),
        stdlib::range(&tuple(models.to_vec()), b).unwrap(),
        stdlib::cup(singles[0].clone(), singles[1].clone(), b).unwrap(),
        stdlib::union(set(singles.to_vec()), b).unwrap(),
    ] {
        assert!(!member(&f, &s, b).unwrap());
        assert_eq!(stdlib::cardinality(&s, b).unwrap(), Int(2));
        assert!(member(&f, &s, b).is_err());
    }
    let subseqs = stdlib::all_sub_seqs(&tuple(vec![models[0].clone()]), b).unwrap();
    assert!(!member(&tuple(vec![f]), &subseqs, b).unwrap());
}

#[test]
fn permutation_aliases_switch_to_search_on_cardinality() {
    let i = Interner::with_order(["m1", "m2"].map(String::from));
    let m = Value::Model(i.atom("m1"));
    let n = Value::Model(i.atom("m2"));
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let f = Value::LazyFun(LazyFunId(4));
    for (base, entries, count) in [
        (set(vec![m.clone()]), vec![(f.clone(), m.clone())], 1),
        (
            set(vec![m.clone(), n.clone()]),
            vec![(m.clone(), f.clone()), (n, m.clone())],
            2,
        ),
    ] {
        let candidate = Value::insertion_function(entries, b).unwrap();
        let perms = lazy(Lazy::Perms(base));
        let held = set(vec![perms.clone()]).members(b).unwrap()[0].clone();
        assert!(!member(&candidate, &held, b).unwrap());
        assert_eq!(stdlib::cardinality(&held, b).unwrap(), Int(count));
        for alias in [&perms, &held] {
            assert_eq!(alias.normalization(), Normalization::Normalized);
            assert!(matches!(member(&candidate, alias, b), Err(Fault::Eval(_))));
        }
    }
}

#[test]
fn java_image_sort_compares_the_incoming_lambda_first() {
    let functions = Functions(Vec::new());
    let b = B.with_eval(&functions);
    let m = Value::Model(Interner::default().atom("m1"));
    let f = Value::LazyFun(LazyFunId(4));
    let images = Items::small(vec![m.clone(), f.clone()]);
    let t = Value::tuple(images.clone());
    assert!(stdlib::is_injective(&t, b).unwrap());
    assert!(matches!(stdlib::anti_function(&t, b), Err(Fault::Eval(_))));
    assert!(matches!(
        stdlib::is_injective(&Value::Seq(images, Dom::Listed), b),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(
        Value::fun(vec![(m, Int(1)), (f, Int(2))], Dom::Listed, b),
        Err(Fault::MaybeEval(_))
    ));
}

#[test]
fn fingerprint_rebuild_preserves_known_record_order() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let record = Value::insertion_record(
        vec![
            (i.atom("b"), Int(2)),
            (i.atom("a"), lazy(Lazy::Perms(set(vec![Int(1)])))),
        ],
        B,
    )
    .unwrap();
    let record = settle_listed(record, B).unwrap().into_value();
    let functions = Functions(vec![record]);
    assert_eq!(
        Value::LazyFun(LazyFunId(0))
            .to_tla_string(B.with_eval(&functions))
            .unwrap(),
        "[a |-> {<<1>>}, b |-> 2]"
    );
}

#[test]
fn varying_shapes_sort_without_losing_clash_order() {
    let i = Interner::with_order(["a", "b"].map(String::from));
    let one = Value::rec(vec![(i.atom("a"), Int(1))], B).unwrap();
    let two = Value::rec(vec![(i.atom("a"), Int(2)), (i.atom("b"), Int(0))], B).unwrap();
    let other = Value::rec(vec![(i.atom("b"), Int(3))], B).unwrap();
    let records = set(vec![two.clone(), other.clone(), one.clone(), two.clone()]);
    assert_eq!(
        records.members(B).unwrap().as_ref(),
        &[one.clone(), other, two]
    );
    let bad = Value::rec(vec![(i.atom("a"), Value::Str(i.atom("a")))], B).unwrap();
    let clash = set(vec![one.clone(), bad.clone()]);
    assert_eq!(
        warpspec_tlc_value::unsorted_enum(&clash).unwrap().as_ref(),
        &[one.clone(), bad.clone()]
    );
    assert_eq!(
        clash.members(B).err().unwrap().message(),
        cmp(&bad, &one, B).unwrap_err().message()
    );
}

#[test]
fn singleton_model_updates_keep_written_order_until_fingerprinting() {
    use stdlib::ModelUpdate;
    let i = Interner::with_order(["m1", "m2", "m3"].map(String::from));
    let [a, b, c] = ["m1", "m2", "m3"].map(|name| Value::Model(i.atom(name)));
    let functions = Functions(Vec::new());
    let budget = B.with_eval(&functions);
    let f = Value::LazyFun(LazyFunId(4));
    let s = Value::Set(Items::small(vec![a.clone(), c.clone()]));
    for x in [&a, &b] {
        let union = stdlib::cup(s.clone(), set(vec![x.clone()]), budget).unwrap();
        let mut written = vec![a.clone(), c.clone()];
        if x == &b {
            written.push(b.clone());
        }
        assert_eq!(
            warpspec_tlc_value::unsorted_enum(&union).unwrap().as_ref(),
            written
        );
        assert!(!member(&f, &union, budget).unwrap());
        let stored = settle_listed(union.clone(), budget).unwrap().into_value();
        written.sort();
        assert_eq!(stored.listed().unwrap().as_ref(), written);
        assert!(matches!(member(&f, &union, budget), Err(Fault::Sourced(_))));
        let diff = ModelUpdate::Remove.apply(&s, x, budget).unwrap().unwrap();
        assert_eq!(diff.listed().unwrap().len(), if x == &a { 1 } else { 2 });
        assert!(!member(x, &diff, budget).unwrap());
        assert!(matches!(member(&f, &diff, budget), Err(Fault::Eval(_))));
    }
    assert!(
        ModelUpdate::Add
            .apply(&s, &Int(1), budget)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        set(vec![c.clone(), a.clone(), c]).to_tla_string(B).unwrap(),
        "{m1, m3}"
    );
}

#[test]
fn anti_function_sorts_multiple_runs_of_untyped_models() {
    let i = Interner::with_order((1..=35).map(|n| format!("m{n}")));
    let seq = tuple(
        (1..=35)
            .map(|n| Value::Model(i.atom(&format!("m{}", n * 11 % 35 + 1))))
            .collect(),
    );
    let inverse = stdlib::anti_function(&seq, B).unwrap();
    assert_eq!(
        inverse.apply(&Value::Model(i.atom("m1")), B).unwrap(),
        Some(Int(35))
    );
    assert_eq!(
        inverse.apply(&Value::Model(i.atom("m12")), B).unwrap(),
        Some(Int(1))
    );
}

#[test]
fn all_sub_seqs_reports_the_offending_record() {
    let a = Interner::default().atom("a");
    let record = Value::rec(vec![(a, Int(1))], B).unwrap();
    let error = stdlib::all_sub_seqs(&record, B).unwrap_err();
    assert!(matches!(error, Fault::Module(_)));
    assert_eq!(
        error.message(),
        "The argument of AllSubSeqs should be a sequence, but instead it is:\n[a |-> 1]"
    );
}
