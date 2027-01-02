use super::budget::Budget;
use super::classify::is_reducible;
use super::closure::{FilterFailure, LazyFilterId, LazyFunId};
use super::compare::{cmp, eq};
use super::convert::materialize;
use super::first::first_element_of;
use super::items::Items;
use super::iterate::walk;
use super::lazy::{Lazy, LazySet, Listed, Origin};
use super::member::{member, subseteq};
use super::report::{check_diagnostic, may_print_described, tlc_prints};
use super::size::{lazy_len, tlc_is_empty, tlc_size};
use super::{Dom, Value};
use crate::list::List;
use crate::memory::Gate;
use serde_json::json;
use std::cell::Cell;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::error::TlcError;

use crate::function::{DomainOrder, LINEAR_SEARCH_THRESHOLD};
use crate::order::{fingerprinted, kept_form};
use warpspec_sema::Interner;

const B: Budget<'static> = Budget::TLC32_TEST;

/// [`B`] under the memory limit `gate` keeps
fn limited(gate: &Gate) -> Budget<'_> {
    let mut budget = B;
    budget.memory = Some(gate);
    budget
}

/// Immutable-order budgets allow normalizing canonical small containers and refuse observable
/// insertion-order mutations without modifying any container in place
#[test]
fn immutable_order_refuses_observable_normalization() {
    let mut imm = B;
    imm.immutable_order = true;
    let i = Interner::default();
    let rec = Value::rec(vec![(i.atom("a"), Value::Int(1))], B).unwrap();
    let empty_tup = Value::tuple(Items::small(vec![]));
    let empty_int = Value::fun(vec![], Dom::Interval, B).unwrap();

    // small functions and records already in canonical order stay normalized from construction
    let canonical_fun = Value::insertion_function(
        vec![
            (Value::Int(1), Value::Int(10)),
            (Value::Int(2), Value::Int(20)),
        ],
        B,
    )
    .unwrap();
    assert_eq!(
        canonical_fun.fcn_spec().unwrap().order,
        DomainOrder::Normalized
    );
    canonical_fun.domain(imm).unwrap();
    let canonical_rec = Value::insertion_record(
        vec![(i.atom("a"), Value::Int(1)), (i.atom("b"), Value::Int(2))],
        B,
    )
    .unwrap();
    canonical_rec.force(imm).unwrap();

    // an out-of-order function can still be applied in insertion order, but refuses normalization
    let f = Value::insertion_function(
        vec![(rec, Value::Int(1)), (empty_tup.clone(), Value::Int(2))],
        B,
    )
    .unwrap();
    assert_eq!(f.fcn_spec().unwrap().order, DomainOrder::Insertion);
    assert_eq!(f.select_slot(&empty_tup, imm).unwrap(), Some(0));
    assert!(f.select_slot(&empty_int, imm).unwrap_err().is_tlc_error());
    assert!(f.domain(imm).unwrap_err().is_refusal());
    assert!(f.force(imm).unwrap_err().is_refusal());
    // refusing normalization leaves the function unnormalized for later reads
    assert_eq!(f.fcn_spec().unwrap().order, DomainOrder::Insertion);
    assert!(f.select_slot(&empty_int, imm).unwrap_err().is_tlc_error());

    // printing a plain copy deep-copies the function without mutating the original, whereas
    // printing a set containing it refuses because SetEnumValue.deepCopy shares the set
    f.with_print_copy(imm, |copy, _| {
        assert_eq!(copy.fcn_spec().unwrap().order, DomainOrder::Normalized);
        Ok(())
    })
    .unwrap();
    assert_eq!(f.fcn_spec().unwrap().order, DomainOrder::Insertion);
    let wrapped = Value::Set(Items::small(vec![f.clone()]));
    assert!(
        wrapped
            .with_print_copy(imm, |_, _| Ok(()))
            .unwrap_err()
            .is_refusal()
    );

    // a canonical-order function at the binary-search threshold still changes lookup strategy
    // on normalization, so immutable_order refuses it too
    let wide = Value::insertion_function(
        (0..LINEAR_SEARCH_THRESHOLD as i64)
            .map(|k| (Value::Int(k), Value::Int(k)))
            .collect(),
        B,
    )
    .unwrap();
    assert_eq!(wide.fcn_spec().unwrap().order, DomainOrder::Insertion);
    assert!(wide.domain(imm).unwrap_err().is_refusal());

    // an out-of-order record refuses normalization under immutable_order without mutating
    let r = Value::insertion_record(
        vec![(i.atom("b"), Value::Int(1)), (i.atom("a"), Value::Int(2))],
        B,
    )
    .unwrap();
    assert!(r.force(imm).unwrap_err().is_refusal());
    assert_eq!(r.to_tla_string(imm).unwrap(), "[b |-> 1, a |-> 2]");

    // the copy of a tuple copies the record, while a set is the same object in the copy, so
    // printing it sorts the record for good. A comparison TLC does not make sorts nothing
    let text = |v: &Value| v.to_tla_string(B).unwrap();
    let held = |r: &Value| Value::Set(Items::small(vec![r.clone()]));
    let tuple = Value::Seq(Items::small(vec![r.clone()]), Dom::Tuple);
    tuple.with_print_copy(B, |_, _| Ok(())).unwrap();
    held(&r).with_isolated_copy(B, |_, _| Ok(())).unwrap();
    assert_eq!(text(&r), "[b |-> 1, a |-> 2]");
    held(&r).with_print_copy(B, |_, _| Ok(())).unwrap();
    assert_eq!(text(&r), "[a |-> 2, b |-> 1]");
}

#[test]
fn json_obeys_the_value_memory_budget() {
    let i = Interner::default();
    let gate = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 32);
    let v = Value::Str(i.atom(&"x".repeat(128)));
    assert!(matches!(
        crate::formats::to_json(&v, limited(&gate)),
        Err(Fault::Unsupported(_))
    ));
    let gate = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 32);
    assert!(matches!(
        crate::formats::json_file_value("[1,2,3,4,5]", "input", &i, limited(&gate)),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn diagnostics_distinguish_set_operators_and_opaque_values() {
    let lazy = |l| Value::Lazy(LazySet::new(l));
    let singleton = |x| Value::enumeration(vec![x], B).unwrap();
    let a = singleton(Value::Int(1));
    let b = singleton(Value::Bool(true));
    let cup = lazy(Lazy::cup(lazy(Lazy::Subset(a.clone())), b.clone()));
    assert!(check_diagnostic(&cup).is_ok());
    let outer = lazy(Lazy::cup(lazy(Lazy::Subset(a.clone())), singleton(b)));
    let union = lazy(Lazy::Union(outer));
    assert!(matches!(
        Value::module_fault(&union, "set"),
        Fault::Eval(_) | Fault::Method(_) | Fault::Sourced(_)
    ));
    let bad = Value::enumeration(vec![Value::Int(1), Value::Bool(true)], B).unwrap();
    let filtered = Value::unreduced_walk(
        B.items(vec![]).unwrap(),
        true,
        Origin::Filter(bad, Listed::default()),
    );
    assert!(matches!(
        Value::module_fault(&filtered, "filter"),
        Fault::Eval(_)
    ));
    for value in [
        Value::LazyFun(LazyFunId(0)),
        lazy(Lazy::Filter(LazyFilterId(0))),
    ] {
        let tuple = Value::tuple(B.items(vec![value]).unwrap());
        assert!(Value::module_fault(&tuple, "sequence").is_refusal());
    }
}

#[test]
fn tlc_prints_normalizes_without_fingerprinting() {
    let lazy = |l| Value::Lazy(LazySet::new(l));
    let set_enum = |xs| Value::enumeration(xs, B).unwrap();
    let nat = lazy(Lazy::Nat);
    let int = lazy(Lazy::Int);
    let strings = lazy(Lazy::Strings);
    let bad_pair = set_enum(vec![Value::Int(1), Value::Bool(true)]);

    assert!(tlc_prints(&set_enum(vec![nat.clone()]), B));
    assert!(tlc_prints(&set_enum(vec![nat.clone(), int.clone()]), B));
    assert!(tlc_prints(
        &set_enum(vec![
            set_enum(vec![nat.clone()]),
            set_enum(vec![int.clone()])
        ]),
        B
    ));
    assert!(tlc_prints(
        &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![nat.clone()]))))),
        B
    ));
    assert!(tlc_prints(
        &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![
            nat.clone(),
            int.clone(),
        ]))))),
        B
    ));

    // normalizing compares incomparable members or fails printing nested members
    assert!(!tlc_prints(&set_enum(vec![nat.clone(), Value::Int(1)]), B));
    assert!(!tlc_prints(&set_enum(vec![nat.clone(), strings]), B));
    assert!(!tlc_prints(&set_enum(vec![bad_pair.clone()]), B));
    assert!(!tlc_prints(
        &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![bad_pair]))))),
        B
    ));
    assert!(!tlc_prints(
        &lazy(Lazy::Union(set_enum(vec![nat.clone()]))),
        B
    ));

    // TLC sizes the base of a `SUBSET` by a function's length and then fails to list it
    let base = |v| lazy(Lazy::Subset(v));
    let pair = Value::tuple(B.items(vec![Value::Int(1), Value::Int(2)]).unwrap());
    assert!(!tlc_prints(&base(pair.clone()), B));
    assert!(!tlc_prints(
        &Value::tuple(B.items(vec![base(pair)]).unwrap()),
        B
    ));
    assert!(tlc_prints(&base(Value::Int(1)), B));

    // checking `tlc_prints` must not mutate the set enumeration's cached sort state
    let nat_int = set_enum(vec![int, nat]);
    let Value::Lazy(l) = &nat_int else {
        panic!("non-concrete enumeration stays unreduced");
    };
    assert!(l.sorted_literal().is_none());
    assert!(tlc_prints(&nat_int, B));
    assert!(l.sorted_literal().is_none());
}

#[test]
fn only_module_arguments_show_a_union_whose_expansion_fails() {
    let one = Value::enumeration(vec![Value::Int(1)], B).unwrap();
    let sets = Value::Lazy(LazySet::new(Lazy::Subset(one)));
    let flags = Value::enumeration(vec![Value::TRUE], B).unwrap();
    let cup = Value::Lazy(LazySet::new(Lazy::cup(flags, sets)));
    let tuple = Value::tuple(B.items(vec![cup]).unwrap());
    assert_eq!(
        tuple.argument_text(B).unwrap(),
        r"<<({TRUE}) \cup ({{}, {1}})>>"
    );
    assert!(tuple.to_tla_string(B).unwrap_err().is_tlc_error());
}

#[test]
fn module_diagnostics_force_the_nested_set_they_print() {
    let bad = Value::enumeration(vec![Value::Int(1), Value::Bool(true)], B).unwrap();
    let good = Value::enumeration(vec![Value::Int(1)], B).unwrap();
    let name = Interner::default().atom("a");
    for set in [
        Lazy::Subset(bad.clone()),
        Lazy::Seq(bad.clone()),
        Lazy::FunSet(bad.clone(), good.clone()),
        Lazy::RecSet(vec![(name, bad.clone())]),
        Lazy::Product(vec![bad.clone(), good.clone()]),
        Lazy::cup(Value::Lazy(LazySet::new(Lazy::Nat)), bad.clone()),
        Lazy::Cap(bad.clone(), good.clone()),
        Lazy::Diff(bad, good.clone()),
        Lazy::FailedFilter(
            good.clone(),
            B.items(vec![]).unwrap(),
            FilterFailure::new(TlcError::Eval("index".into())),
        ),
    ] {
        let tuple = Value::tuple(B.items(vec![Value::Lazy(LazySet::new(set))]).unwrap());
        assert!(
            matches!(Value::module_fault(&tuple, "range"), Fault::Eval(_)),
            "{tuple}"
        );
    }
    let filter = Value::Lazy(LazySet::new(Lazy::FailedFilter(
        good,
        B.items(vec![]).unwrap(),
        FilterFailure::new(TlcError::Module("division".into())),
    )));
    assert!(matches!(
        Value::module_fault(&filter, "range"),
        Fault::Module(_)
    ));
}

#[test]
fn module_diagnostics_sort_the_literals_they_print() {
    let pair = |xs| Value::tuple(B.items(xs).unwrap());
    let fault = |xs| {
        let set = Value::enumeration(xs, B).unwrap();
        assert!(
            matches!(&set, Value::Lazy(l) if matches!(**l, Lazy::Unreduced(_, _, Origin::Enum))),
            "{set}"
        );
        Value::module_fault(&pair(vec![set]), "sequence")
    };
    let short = pair(vec![Value::Int(1)]);
    assert!(matches!(
        fault(vec![short.clone(), pair(vec![Value::TRUE, Value::Int(1)])]),
        Fault::Module(_)
    ));
    assert!(matches!(
        fault(vec![short, pair(vec![Value::TRUE])]),
        Fault::Eval(_)
    ));
}

#[test]
fn one_non_name_quotes_the_entire_function_domain() {
    let names = Interner::default();
    let function = |key: &str| {
        Value::fun(
            vec![
                (Value::Str(names.atom("a")), Value::Int(1)),
                (Value::Str(names.atom(key)), Value::Int(2)),
            ],
            Dom::Listed,
            B,
        )
        .unwrap()
    };
    for key in ["2a", "_a", "WF_", "SF_", "é", "a٣"] {
        assert_eq!(function(key).to_string(), format!("[a |-> 1, {key} |-> 2]"));
    }
    for key in ["", "$x", "___", "123", "WF_x", "SF_1", "a²", "𐐀", "a\n\""] {
        let f = function(key);
        let want = format!(
            "(\"a\" :> 1 @@ {} :> 2)",
            warpspec_value::text::str_lit(key)
        );
        assert_eq!(f.to_string(), want);
        assert_eq!(f.to_tla_string(B).unwrap(), want);
    }
}

#[test]
fn a_new_source_shares_listing_but_leaves_the_cached_operand_unsourced() {
    let cached = LazySet::new(Lazy::cup(Value::empty_set(), Value::Lazy(Lazy::Nat.into())));
    cached.clear_source();
    let operand = Value::Lazy(cached.clone());
    let result = operand.clone().at_source();
    assert!(matches!(&result, Value::Lazy(set) if cached.shares_listing(set)));
    assert!(matches!(
        member(&Value::TRUE, &result, B),
        Err(Fault::Sourced(_))
    ));
    assert!(matches!(
        member(&Value::TRUE, &operand, B),
        Err(Fault::Module(_))
    ));
}

#[test]
fn union_operations_wrap_faults_but_enumeration_preserves_them() {
    let lazy = |l| Value::Lazy(LazySet::new(l));
    let fault = TlcError::Arithmetic(
        warpspec_value::ArithmeticFault::DivisionByZero,
        "division".into(),
    );
    let filter = lazy(Lazy::FailedFilter(
        interval(0, 1),
        Items::small(vec![]),
        FilterFailure::new(fault.clone()),
    ));
    let cup = lazy(Lazy::cup(Value::empty_set(), filter.clone()));
    let nested = lazy(Lazy::cup(cup.clone(), Value::empty_set()));
    let union = lazy(Lazy::Union(Value::set_sorted(Items::small(vec![filter]))));
    for set in [cup, nested, union] {
        assert_eq!(set.members(B).err(), Some(fault.to_fault()));
        assert_eq!(set.members_for_enum(B).err(), Some(fault.to_fault()));
        assert_eq!(tlc_size(&set, B), Err(Fault::Sourced("division".into())));
    }
}

#[test]
fn a_comparison_wraps_either_operands_fault_by_its_left_source() {
    let lazy = |l| Value::Lazy(LazySet::new(l));
    let fault = TlcError::Arithmetic(
        warpspec_value::ArithmeticFault::DivisionByZero,
        "division".into(),
    );
    let filter = || {
        lazy(Lazy::FailedFilter(
            interval(0, 1),
            Items::small(vec![Value::Int(0)]),
            FilterFailure::new(fault.clone()),
        ))
    };
    let ones = || Value::set_sorted(Items::small(vec![Value::Int(1)]));
    let field = Interner::default().atom("a");
    let raised = Some(fault.to_fault());
    let wrapped = Some(Fault::Sourced("division".into()));
    for set in [
        Lazy::Product(vec![ones(), filter()]),
        Lazy::RecSet(vec![(field, filter())]),
        Lazy::FunSet(ones(), filter()),
        Lazy::Subset(filter()),
        Lazy::cup(ones(), filter()),
        Lazy::Union(Value::set_sorted(Items::small(vec![filter()]))),
    ] {
        let sourced = lazy(set.clone());
        let unsourced = LazySet::new(set);
        unsourced.clear_source();
        let unsourced = Value::Lazy(unsourced);
        for (left, right, want) in [
            (&sourced, &ones(), &wrapped),
            (&sourced, &interval(1, 2), &wrapped),
            (&unsourced, &ones(), &raised),
            (&interval(1, 2), &sourced, &raised),
            (&filter(), &sourced, &raised),
        ] {
            assert_eq!(&eq(left, right, B).err(), want, "{left} = {right}");
            assert_eq!(&cmp(left, right, B).err(), want, "{left} against {right}");
        }
        assert_eq!(tlc_size(&sourced, B).err(), wrapped);
        assert_eq!(sourced.members(B).err(), raised);
    }
    let passing = lazy(Lazy::Product(vec![ones(), ones()]));
    assert_eq!(eq(&passing, &filter(), B).err(), wrapped);
    let pair = Value::seq(vec![Value::Int(1), Value::Int(1)], B).unwrap();
    let pairs = Value::set_sorted(Items::small(vec![pair]));
    assert_eq!(eq(&passing, &pairs, B), Ok(true));
}

/// TLC's `Seq(S)` answers `isEmpty()` with FALSE, so a function set over it has one member
/// for a singleton codomain and none for an empty one (TLC 2026.11.28)
#[test]
fn seq_is_never_empty() {
    let lazy = |l: Lazy| Value::Lazy(LazySet::new(l));
    let set = |xs: Vec<Value>| Value::set_sorted(Items::small(xs));
    let seq = |xs: Vec<Value>| lazy(Lazy::Seq(set(xs)));
    assert_eq!(tlc_is_empty(&seq(vec![]), B), Ok(false));
    let onto = |d: Value, r: Vec<Value>| lazy(Lazy::FunSet(d, set(r)));
    assert_eq!(tlc_size(&onto(seq(vec![]), vec![Value::Int(0)]), B), Ok(1));
    assert_eq!(tlc_size(&onto(seq(vec![Value::Int(1)]), vec![]), B), Ok(0));
    assert_eq!(
        tlc_is_empty(&onto(seq(vec![Value::Int(1)]), vec![]), B),
        Ok(true)
    );
}

#[test]
fn functions_take_their_canonical_form() {
    let i = Interner::default();
    let a = i.atom("a");
    let seq = Value::fun(
        vec![
            (Value::Int(2), Value::Int(20)),
            (Value::Int(1), Value::Int(10)),
        ],
        Dom::Listed,
        B,
    )
    .unwrap();
    assert!(matches!(seq, Value::Seq(_, Dom::Listed)));
    assert_eq!(seq.to_string(), "<<10, 20>>");
    let rec = Value::fun(vec![(Value::Str(a.clone()), Value::Int(1))], Dom::Listed, B).unwrap();
    assert_eq!(rec, Value::rec(vec![(a, Value::Int(1))], B).unwrap());
    assert_eq!(rec.to_string(), "[a |-> 1]");
    let empty = Value::fun(vec![], Dom::Listed, B).unwrap();
    assert_eq!(empty, Value::empty_seq());
}

#[test]
fn a_function_keeps_its_domain_form_outside_its_identity() {
    let graph = |lo: i64| {
        vec![
            (Value::Int(lo), Value::Int(0)),
            (Value::Int(lo + 1), Value::Int(0)),
        ]
    };
    let listed = Value::fun(graph(1), Dom::Listed, B).unwrap();
    let tuple = Value::seq(vec![Value::Int(0), Value::Int(0)], B).unwrap();
    assert_eq!(listed, tuple);
    assert_eq!(cmp(&listed, &tuple, B).unwrap(), Ordering::Equal);
    let hash = |v: &Value| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    };
    assert_eq!(hash(&listed), hash(&tuple));
    let show = |v: &Value| v.domain(B).unwrap().to_tla_string(B).unwrap();
    assert_eq!(show(&listed), "{1, 2}");
    assert_eq!(show(&tuple), "1..2");
    let shifted = Value::fun(graph(2), Dom::Interval, B).unwrap();
    assert_eq!(show(&shifted), "2..3");
    assert_eq!(shifted, Value::fun(graph(2), Dom::Listed, B).unwrap());
    // an interval form on keys with a gap cannot hold, so the keys are listed
    let gap = vec![
        (Value::Int(2), Value::Int(0)),
        (Value::Int(4), Value::Int(0)),
    ];
    assert_eq!(show(&Value::fun(gap, Dom::Interval, B).unwrap()), "{2, 4}");
}

#[test]
fn strings_sort_by_interning_and_clashes_are_errors() {
    let i = Interner::with_order(["b".to_string(), "a".to_string()]);
    let (a, b) = (Value::Str(i.atom("a")), Value::Str(i.atom("b")));
    let s = Value::set(vec![a.clone(), b.clone(), a.clone()], B, false).unwrap();
    assert_eq!(s.to_string(), "{\"b\", \"a\"}");
    assert!(eq(&Value::Int(1), &a, B).is_err());
    let nil = Value::Model(i.atom("Nil"));
    assert!(!eq(&nil, &Value::Int(1), B).unwrap());
    let mixed = Value::set(vec![Value::Int(2), nil.clone(), Value::Int(1)], B, false).unwrap();
    assert_eq!(mixed.to_string(), "{Nil, 1, 2}");
}

#[test]
fn lazy_sets_list_in_tlc_order() {
    let base = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
    let subsets = materialize(&Lazy::Subset(base.clone()), B).unwrap();
    assert_eq!(subsets.to_string(), "{{}, {1}, {2}, {1, 2}}");
    let fs = materialize(&Lazy::FunSet(base.clone(), base.clone()), B).unwrap();
    assert_eq!(fs.to_string(), "{<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}");
    let f = Value::seq(vec![Value::Int(2), Value::Int(1)], B).unwrap();
    assert!(
        member(
            &f,
            &Value::Lazy(LazySet::new(Lazy::FunSet(base.clone(), base))),
            B
        )
        .unwrap()
    );
    let nat = Value::Lazy(LazySet::new(Lazy::Nat));
    assert!(member(&Value::Int(3), &nat, B).unwrap());
    assert!(matches!(materialize(&Lazy::Nat, B), Err(Fault::Eval(_))));
    assert!(matches!(
        materialize(&Lazy::Subset(nat), B),
        Err(Fault::Sourced(_))
    ));
    // A finite set whose cardinality overflows u64 remains Unsupported rather than a TLC eval error
    assert!(matches!(
        materialize(&Lazy::Subset(interval(1, 65)), B),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn full_interval_does_not_wrap_to_an_empty_set() {
    let full = Lazy::Interval(i64::MIN, i64::MAX);
    assert_eq!(lazy_len(&full, B).unwrap(), None);
    assert_eq!(
        lazy_len(&Lazy::Interval(i64::MIN, i64::MAX - 1), B).unwrap(),
        Some(u64::MAX)
    );
}

#[test]
fn a_fingerprinted_powerset_keeps_tlcs_display_threshold() {
    for n in [6, 7] {
        let v = Value::Lazy(LazySet::new(Lazy::Subset(interval(1, n))));
        let v = crate::order::settle_listed(v, B).unwrap().into_value();
        if n == 6 {
            assert_eq!(v.to_json().as_array().unwrap().len(), 64);
        } else {
            assert_eq!(v.to_string(), "SUBSET (1..7)");
            assert_eq!(v.to_json(), json!("SUBSET (1..7)"));
        }
    }
}

fn interval(a: i64, b: i64) -> Value {
    Value::Lazy(LazySet::new(Lazy::Interval(a, b)))
}

/// `(1..2) \X (1..2)`
fn square() -> Value {
    Value::Lazy(LazySet::new(Lazy::Product(vec![
        interval(1, 2),
        interval(1, 2),
    ])))
}

#[test]
fn a_held_set_equals_its_listing_but_is_no_set_enumeration() {
    let kept = Value::seq(vec![square()], B).unwrap();
    let Value::Seq(xs, _) = &kept else {
        panic!("a tuple: {kept}")
    };
    assert!(matches!(&xs[0], Value::Lazy(l) if matches!(**l, Lazy::Held(..))));
    assert!(!is_reducible(&xs[0]));
    let listed = materialize(&Lazy::Product(vec![interval(1, 2), interval(1, 2)]), B).unwrap();
    assert!(matches!(listed, Value::Set(_)));
    assert_eq!(
        listed.to_string(),
        "{<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}"
    );
    let plain = Value::tuple(Items::small(vec![listed.clone()]));
    assert_eq!(kept, plain);
    let hash = |v: &Value| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    };
    assert_eq!(hash(&kept), hash(&plain));
    assert_eq!(cmp(&xs[0], &listed, B).unwrap(), Ordering::Equal);
    assert_eq!(kept.to_string(), plain.to_string());
}

#[test]
fn membership_in_a_lazy_set_tests_the_sets_tlc_built_it_from() {
    let i = Interner::default();
    let odd = Value::tuple(Items::small(vec![Value::Int(1), Value::Str(i.atom("a"))]));
    let two_one = Value::tuple(Items::small(vec![Value::Int(2), Value::Int(1)]));
    let two_two = Value::tuple(Items::small(vec![Value::Int(2), Value::Int(2)]));
    let firsts_two = vec![two_one.clone(), two_two.clone()];
    let unreduced =
        |origin: Origin| Value::unreduced_walk(Items::small(firsts_two.clone()), true, origin);
    // TLC tests the second component against 1..2, which raises, where the listing
    // compares only the first
    assert!(
        !member(
            &odd,
            &Value::set_sorted(Items::small(firsts_two.clone())),
            B
        )
        .unwrap()
    );
    let tail = Value::Lazy(LazySet::new(Lazy::Product(vec![
        interval(2, 2),
        interval(1, 2),
    ])));
    let cap = unreduced(Origin::Cap(square(), tail.clone()));
    assert!(matches!(member(&odd, &cap, B), Err(Fault::Sourced(_))));
    assert!(member(&two_two, &cap, B).unwrap());
    let head = Value::Lazy(LazySet::new(Lazy::Product(vec![
        interval(1, 1),
        interval(1, 2),
    ])));
    let diff = unreduced(Origin::Diff(square(), head));
    assert!(matches!(member(&odd, &diff, B), Err(Fault::Sourced(_))));
    // UNION {(1..2) \X (1..2)} tests the product TLC holds in the enumeration
    let union = Value::Lazy(LazySet::new(Lazy::Union(
        Value::set(vec![square()], B, false).unwrap(),
    )));
    assert!(matches!(member(&odd, &union, B), Err(Fault::Sourced(_))));
    // a filter answers as the listing does once TLC lists it, which it does to
    // fingerprint a state holding it, and declines before then where the two differ
    let filter = unreduced(Origin::Filter(square(), Listed::default()));
    assert!(member(&two_one, &filter, B).unwrap());
    let three = Value::tuple(Items::small(vec![Value::Int(3), Value::Str(i.atom("a"))]));
    assert!(!member(&three, &filter, B).unwrap());
    assert!(matches!(
        member(&odd, &filter, B),
        Err(Fault::Unsupported(_))
    ));
    let state = Value::seq(vec![filter], B).unwrap();
    let Value::Seq(xs, _) = &state else {
        panic!("a tuple: {state}")
    };
    assert!(matches!(
        member(&odd, &xs[0], B),
        Err(Fault::Unsupported(_))
    ));
    fingerprinted(&state).unwrap();
    assert!(!member(&odd, &xs[0], B).unwrap());
    // a product held inside a value still tests each component
    let held = Value::seq(vec![square()], B).unwrap();
    let Value::Seq(hs, _) = &held else {
        panic!("a tuple: {held}")
    };
    fingerprinted(&held).unwrap();
    assert!(matches!(member(&odd, &hs[0], B), Err(Fault::Sourced(_))));
}

#[test]
fn budget_with_memory_charges_aggregate_value_allocations() {
    let gate = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 100);
    let budget = limited(&gate);
    let v1 = budget.vec::<u8>(64).expect("first 64-byte vec fits in 100");
    assert!(v1.capacity() >= 64);
    assert!(
        budget.vec::<u8>(64).is_err(),
        "second 64-byte vec must exceed 100-byte aggregate budget"
    );
    assert!(gate.stopped().is_some());

    // `List` builders charge their header bytes too, even when empty, and reject
    // overflowing layouts without panicking.
    let header = List::<u8>::allocation_bytes(0).unwrap();
    let gate2 = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), header + 16);
    let budget2 = limited(&gate2);
    let _empty = budget2.items::<u8>(Vec::new()).expect("one header fits");
    assert!(
        budget2.items::<u8>(Vec::new()).is_err(),
        "second List header must exceed cap"
    );
    let gate3 = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 128);
    let budget3 = limited(&gate3);
    assert!(
        budget3
            .items_from(usize::MAX, std::iter::repeat_n(0u64, usize::MAX))
            .is_err(),
        "overflowing layout must return Fault, not panic"
    );
}

#[test]
fn a_replayed_record_and_its_string_graph_have_the_same_identity() {
    let i = Interner::default();
    let name = i.atom("a b");
    let record = Value::rec(vec![(name.clone(), Value::Int(7))], B).unwrap();
    let graph = |n| {
        Value::Fun(
            Items::small(vec![(Value::Str(name.clone()), Value::Int(n))]),
            Dom::Listed,
        )
    };
    assert_eq!(record, graph(7));
    assert_eq!(record.hash64(), graph(7).hash64());
    assert_eq!(record.cmp(&graph(7)), Ordering::Equal);
    assert_eq!(graph(6).cmp(&record), Ordering::Less);
}

#[test]
fn fcn_compare_and_eq_follow_tlc_cardinality_before_domain_order() {
    let i = Interner::default();
    let u = Value::Model(i.atom("u"));
    let b1 = Value::Model(i.atom("b_1"));

    let f_bool = Value::fun(vec![(Value::Bool(false), Value::Int(1))], Dom::Listed, B).unwrap();
    let f_int1_listed = Value::fun(vec![(Value::Int(0), Value::Int(1))], Dom::Listed, B).unwrap();
    let f_int1_intv = Value::fun(vec![(Value::Int(0), Value::Int(1))], Dom::Interval, B).unwrap();
    let f_int2_listed = Value::fun(
        vec![
            (Value::Int(0), Value::Int(1)),
            (Value::Int(1), Value::Int(1)),
        ],
        Dom::Listed,
        B,
    )
    .unwrap();
    let f_int2_intv = Value::fun(
        vec![
            (Value::Int(0), Value::Int(1)),
            (Value::Int(1), Value::Int(1)),
        ],
        Dom::Interval,
        B,
    )
    .unwrap();
    let f_u = Value::fun(vec![(u.clone(), Value::Int(1))], Dom::Listed, B).unwrap();
    let f_b1 = Value::fun(vec![(b1, Value::Int(1))], Dom::Listed, B).unwrap();
    let tup1 = Value::seq(vec![Value::Int(1)], B).unwrap();

    // Different cardinalities compare by size first without inspecting domains
    assert_eq!(cmp(&f_bool, &f_int2_listed, B).unwrap(), Ordering::Less);
    assert_eq!(cmp(&f_int2_listed, &f_bool, B).unwrap(), Ordering::Greater);
    assert_eq!(cmp(&f_bool, &f_int2_intv, B).unwrap(), Ordering::Less);
    assert_eq!(cmp(&tup1, &f_int2_listed, B).unwrap(), Ordering::Less);
    assert!(!eq(&f_bool, &f_int2_listed, B).unwrap());
    assert!(!eq(&f_bool, &f_int2_intv, B).unwrap());
    assert!(!eq(&tup1, &f_int2_listed, B).unwrap());

    // Equal cardinalities with incomparable domains fail with TLC's eval error
    assert!(matches!(
        cmp(&f_bool, &f_int1_listed, B),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(cmp(&f_bool, &f_int1_intv, B), Err(Fault::Eval(_))));
    assert!(matches!(cmp(&f_bool, &tup1, B), Err(Fault::Eval(_))));
    assert!(matches!(cmp(&f_bool, &f_b1, B), Err(Fault::Eval(_))));
    assert!(matches!(
        eq(&f_bool, &f_int1_listed, B),
        Err(Fault::Eval(_))
    ));
    assert!(matches!(eq(&f_bool, &f_int1_intv, B), Err(Fault::Eval(_))));

    // Untyped model key vs interval-domain function fails (`instanceof IntValue`),
    // while vs listed-domain integer function succeeds (`u < 0`)
    assert!(matches!(cmp(&f_u, &f_int1_intv, B), Err(Fault::Eval(_))));
    assert!(matches!(cmp(&f_int1_intv, &f_u, B), Err(Fault::Eval(_))));
    assert!(matches!(eq(&f_u, &f_int1_intv, B), Err(Fault::Eval(_))));
    assert_eq!(cmp(&f_u, &f_int1_listed, B).unwrap(), Ordering::Less);
    assert_eq!(cmp(&f_int1_listed, &f_u, B).unwrap(), Ordering::Greater);
    assert!(!eq(&f_u, &f_int1_listed, B).unwrap());
}

#[test]
fn lazy_cup_eq_and_cmp_only_cache_left_operand() {
    let tup = Value::tuple(Items::small(vec![Value::Int(1), Value::Int(0)]));
    let single = Value::set(vec![tup], B, false).unwrap();
    let prod = Value::Lazy(LazySet::new(Lazy::Product(vec![
        Value::set(vec![Value::Int(1)], B, false).unwrap(),
        Value::set(vec![Value::Int(0)], B, false).unwrap(),
    ])));
    let is_listed = |v: &Value| match v {
        Value::Lazy(l) => match &**l {
            Lazy::Cup(_, _, listed) => listed.known(),
            _ => false,
        },
        _ => false,
    };

    // Right-hand union stays uncached (`SetEnumValue.equals` / `compareTo` calls `toSetEnum`)
    let cup_eq_right = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
    assert!(eq(&single, &cup_eq_right, B).unwrap());
    assert!(!is_listed(&cup_eq_right));

    let cup_cmp_right = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
    assert_eq!(cmp(&single, &cup_cmp_right, B).unwrap(), Ordering::Equal);
    assert!(!is_listed(&cup_cmp_right));

    // Left-hand union is cached (`SetCupValue.equals` / `compareTo` calls `convertAndCache`)
    let cup_eq_left = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
    assert!(eq(&cup_eq_left, &single, B).unwrap());
    assert!(is_listed(&cup_eq_left));

    let cup_cmp_left = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod)));
    assert_eq!(cmp(&cup_cmp_left, &single, B).unwrap(), Ordering::Equal);
    assert!(is_listed(&cup_cmp_left));
}

#[test]
fn enumerated_vs_unlisted_set_eq_errors_match_tlc_wording() {
    let empty = Value::set(vec![], B, false).unwrap();
    let one = Value::set(vec![Value::Int(1)], B, false).unwrap();
    let any = Value::Lazy(LazySet::new(Lazy::Any));
    let nat = Value::Lazy(LazySet::new(Lazy::Nat));
    let seq_one = Value::Lazy(LazySet::new(Lazy::Seq(one.clone())));

    assert_eq!(
        eq(&any, &any, B).unwrap_err().message(),
        "Attempted to compare ANY with the value\nANY"
    );
    assert_eq!(
        eq(&empty, &any, B).unwrap_err().message(),
        "Attempted to check equality of the set {} with the value:\nANY"
    );
    assert_eq!(
        eq(&any, &empty, B).unwrap_err().message(),
        "Attempted to compare overridden value ANY with non-overridden value:\n{}"
    );
    assert_eq!(
        eq(&empty, &nat, B).unwrap_err().message(),
        "Attempted to check equality of the set {} with the value:\nNat"
    );
    assert_eq!(
        eq(&nat, &one, B).unwrap_err().message(),
        "Attempted to compare overridden value Nat with non-overridden value:\n{1}"
    );
    assert_eq!(
        eq(&empty, &seq_one, B).unwrap_err().message(),
        "Attempted to check equality of the set {} with the value:\nSeq({1})"
    );
    assert_eq!(
        eq(&seq_one, &empty, B).unwrap_err().message(),
        "Attempted to compare overridden value Seq({1}) with non-overridden value:\n{}"
    );
}

#[test]
fn interval_hash64_is_o1_and_agrees_with_listed_and_held_sets() {
    let interner = Interner::default();
    let interval = |a: i64, b: i64| Value::Lazy(LazySet::new(Lazy::Interval(a, b)));
    let set_of = |xs: Vec<Value>| Value::set(xs, B, true).unwrap();
    let held_of = |a: i64, b: i64| {
        let mut v = interval(a, b);
        let listed = materialize(&Lazy::Interval(a, b), B).unwrap();
        let Value::Set(xs) = listed else {
            unreachable!()
        };
        v = Value::Lazy(LazySet::new(Lazy::Held(xs, v)));
        v
    };

    // small interval matches listed and held sets top-level and inside containers
    let i13 = interval(1, 3);
    let s13 = set_of(vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
    let h13 = held_of(1, 3);
    assert_eq!(i13, s13);
    assert_eq!(i13, h13);
    assert_eq!(i13.hash64(), s13.hash64());
    assert_eq!(i13.hash64(), h13.hash64());

    // nested inside set, sequence, function, and record
    let wrap_set_i = set_of(vec![i13.clone()]);
    let wrap_set_s = set_of(vec![s13.clone()]);
    assert_eq!(wrap_set_i, wrap_set_s);
    assert_eq!(wrap_set_i.hash64(), wrap_set_s.hash64());

    let wrap_seq_i = Value::seq(vec![i13.clone()], B).unwrap();
    let wrap_seq_s = Value::seq(vec![s13.clone()], B).unwrap();
    assert_eq!(wrap_seq_i, wrap_seq_s);
    assert_eq!(wrap_seq_i.hash64(), wrap_seq_s.hash64());

    let wrap_fun_i = Value::fun(vec![(i13.clone(), Value::Int(9))], Dom::Listed, B).unwrap();
    let wrap_fun_s = Value::fun(vec![(s13.clone(), Value::Int(9))], Dom::Listed, B).unwrap();
    assert_eq!(wrap_fun_i, wrap_fun_s);
    assert_eq!(wrap_fun_i.hash64(), wrap_fun_s.hash64());

    let wrap_rec_i = Value::rec(vec![(interner.atom("k"), i13.clone())], B).unwrap();
    let wrap_rec_s = Value::rec(vec![(interner.atom("k"), s13.clone())], B).unwrap();
    assert_eq!(wrap_rec_i, wrap_rec_s);
    assert_eq!(wrap_rec_i.hash64(), wrap_rec_s.hash64());

    // empty intervals match `{}` and empty held set
    let empty = Value::empty_set();
    let empty_held = held_of(5, 1);
    for (a, b) in [(5, 1), (0, -1), (i64::MAX, i64::MIN)] {
        let e = interval(a, b);
        assert_eq!(e, empty);
        assert_eq!(e.hash64(), empty.hash64());
        assert_eq!(e.hash64(), empty_held.hash64());
    }

    // singleton interval matches singleton listed and held sets
    let i7 = interval(7, 7);
    let s7 = set_of(vec![Value::Int(7)]);
    let h7 = held_of(7, 7);
    assert_eq!(i7, s7);
    assert_eq!(i7.hash64(), s7.hash64());
    assert_eq!(i7.hash64(), h7.hash64());

    // non-contiguous sets do not match intervals
    let gappy = set_of(vec![Value::Int(1), Value::Int(3)]);
    assert_ne!(gappy, i13);
    assert_ne!(gappy.hash64(), i13.hash64());

    let mixed = Value::enumeration(
        vec![Value::Int(1), Value::Str(interner.atom("a")), Value::Int(3)],
        B,
    )
    .unwrap();
    assert_ne!(mixed, i13);
    assert_ne!(mixed.hash64(), i13.hash64());

    // huge intervals hash in O(1) without hanging and stay distinct
    let huge_i32 = interval(0, i64::from(i32::MAX));
    let full_i64 = interval(i64::MIN, i64::MAX);
    let almost_full = interval(i64::MIN + 1, i64::MAX);
    assert_ne!(huge_i32.hash64(), full_i64.hash64());
    assert_ne!(full_i64.hash64(), almost_full.hash64());
    assert_ne!(full_i64, empty);
    assert_ne!(full_i64, s13);
}

#[test]
fn a_set_operation_cannot_skip_its_inputs_read_ahead() {
    let lazy = |set| Value::Lazy(LazySet::new(set));
    let one = Value::enumeration(vec![Value::Int(1)], B).unwrap();
    let fails_second = lazy(Lazy::FailedFilter(
        Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap(),
        B.items(vec![Value::Int(1)]).unwrap(),
        FilterFailure::new(TlcError::Eval("second member".into())),
    ));
    let product = lazy(Lazy::Product(vec![one.clone(), fails_second.clone()]));
    for set in [
        Lazy::Cap(product.clone(), Value::empty_set()),
        Lazy::Diff(product.clone(), Value::empty_set()),
        Lazy::Union(product),
    ] {
        let set = lazy(set);
        assert!(matches!(tlc_is_empty(&set, B), Err(Fault::MaybeEval(_))));
        assert!(matches!(
            first_element_of(&set, B),
            Err(Fault::MaybeEval(_))
        ));
    }

    let repeats = lazy(Lazy::cup(one.clone(), one.clone()));
    let settled = lazy(Lazy::Product(vec![one, repeats]));
    let pair = Value::seq(vec![Value::Int(1), Value::Int(1)], B).unwrap();
    let cap = lazy(Lazy::Cap(settled.clone(), Value::empty_set()));
    assert_eq!(tlc_is_empty(&cap, B), Ok(true));
    assert_eq!(first_element_of(&cap, B), Ok(None));
    let diff = lazy(Lazy::Diff(settled, Value::empty_set()));
    assert_eq!(tlc_is_empty(&diff, B), Ok(false));
    assert_eq!(first_element_of(&diff, B), Ok(Some(pair)));

    // a last factor with a second member keeps the read-ahead off the first factor, but
    // only a walk that stops at the first member stays clear of it
    let two = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
    let shielded = lazy(Lazy::Product(vec![fails_second.clone(), two.clone()]));
    let reached = lazy(Lazy::Product(vec![two, fails_second]));
    let cup = |set: &Value| lazy(Lazy::cup(set.clone(), Value::empty_set()));
    let diff = |set: Value| lazy(Lazy::Diff(set, Value::empty_set()));
    assert_eq!(tlc_is_empty(&cup(&shielded), B), Ok(false));
    for unsettled in [
        cup(&reached),
        diff(shielded.clone()),
        diff(reached),
        diff(cup(&shielded)),
    ] {
        assert!(matches!(
            tlc_is_empty(&unsettled, B),
            Err(Fault::MaybeEval(_))
        ));
    }

    // TLC steps the last factor to a member no sort can place beside the first, and sorts none
    let interner = Interner::default();
    let mixed = lazy(Lazy::cup(
        Value::enumeration(vec![Value::Int(1)], B).unwrap(),
        Value::enumeration(vec![Value::Str(interner.atom("a"))], B).unwrap(),
    ));
    assert_eq!(
        tlc_is_empty(&diff(lazy(Lazy::Product(vec![mixed]))), B),
        Ok(false)
    );

    // the constructor of an empty product already normalizes a powerset's mixed base
    let mixed_base =
        Value::enumeration(vec![Value::Int(0), Value::Str(interner.atom("a"))], B).unwrap();
    let fails_to_open = lazy(Lazy::Product(vec![
        lazy(Lazy::cup(
            lazy(Lazy::Subset(mixed_base)),
            Value::empty_set(),
        )),
        Value::empty_set(),
    ]));
    let raised = subseteq(&fails_to_open, &Value::empty_set(), B).unwrap_err();
    assert!(TlcError::of(&raised).is_some(), "{raised:?}");
}

#[test]
fn subset_membership_caches_the_union_in_the_compared_tuple() {
    let zero = Value::Int(0);
    let pair = Value::enumeration(vec![zero.clone(), Value::Int(1)], B).unwrap();
    let singleton = |x| Value::enumeration(vec![x], B).unwrap();
    let lazy = |set| Value::Lazy(LazySet::new(set));
    let union = lazy(Lazy::Union(lazy(Lazy::Subset(pair.clone()))));
    let product = lazy(Lazy::Product(vec![
        singleton(pair),
        singleton(zero.clone()),
    ]));
    let rhs = singleton(Value::seq(vec![union.clone(), zero], B).unwrap());

    // the unsorted literal asks its own tuple for equality. UnionValue.equals
    // converts the receiver, so subsequent walks see two distinct members
    assert_eq!(walk(&union, B).unwrap().len(), 4);
    assert_eq!(subseteq(&product, &rhs, B), Ok(true));
    assert_eq!(walk(&union, B).unwrap().len(), 2);
}

#[test]
fn tlc_is_empty_opens_both_cup_enumerators_and_short_circuits_left() {
    let interner = Interner::default();
    let a = Value::Str(interner.atom("a"));
    let mixed = Value::enumeration(vec![Value::Int(0), a.clone()], B).unwrap();
    let sub_mixed = Value::Lazy(LazySet::new(Lazy::Subset(mixed)));
    let sub_zero = Value::Lazy(LazySet::new(Lazy::Subset(
        Value::set(vec![Value::Int(0)], B, false).unwrap(),
    )));
    let sub_a = Value::Lazy(LazySet::new(Lazy::Subset(
        Value::set(vec![a], B, false).unwrap(),
    )));
    let sub_empty = Value::Lazy(LazySet::new(Lazy::Subset(Value::empty_set())));
    let single = Value::set(
        vec![Value::set(vec![Value::Int(1)], B, false).unwrap()],
        B,
        false,
    )
    .unwrap();
    let nat = Value::Lazy(LazySet::new(Lazy::Nat));

    let is_eval_fault = |r: R<bool>| matches!(r, Err(Fault::Eval(_) | Fault::Sourced(_)));

    // opening both sides of `SetCupValue$Enumerator` forces `SubsetValue$Enumerator.<init>`
    // on `SUBSET {0, "a"}` regardless of which side it sits on
    let cup_left_bad = Value::Lazy(LazySet::new(Lazy::cup(sub_mixed.clone(), single.clone())));
    assert!(is_eval_fault(tlc_is_empty(&cup_left_bad, B)));
    let cup_right_bad = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), sub_mixed.clone())));
    assert!(is_eval_fault(tlc_is_empty(&cup_right_bad, B)));

    // right-hand `SetDiffValue` initializes only its left operand (`SUBSET {0}`), then
    // `nextElement()` short-circuits on `{{1}}` without stepping the diff
    let bad_diff = Value::Lazy(LazySet::new(Lazy::Diff(sub_zero.clone(), sub_a.clone())));
    let cup_ok = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), bad_diff.clone())));
    assert!(!tlc_is_empty(&cup_ok, B).unwrap());

    // when the diff sits on the left, `nextElement()` advances it and compares `0` with `"a"`
    let cup_diff_left = Value::Lazy(LazySet::new(Lazy::cup(bad_diff, sub_zero)));
    assert!(is_eval_fault(tlc_is_empty(&cup_diff_left, B)));

    // empty `SetOfFcnsValue` returns `EMPTY_ENUMERATION` before touching `Nat`
    let empty_funset = Value::Lazy(LazySet::new(Lazy::FunSet(nat.clone(), Value::empty_set())));
    let cup_empty_funset = Value::Lazy(LazySet::new(Lazy::cup(single, empty_funset)));
    assert!(!tlc_is_empty(&cup_empty_funset, B).unwrap());

    // `SetCapValue.isEmpty()` walks the left enumerable operand; `{}` is a subset of `{0, "a"}`
    let cap_ok = Value::Lazy(LazySet::new(Lazy::Cap(
        sub_empty.clone(),
        sub_mixed.clone(),
    )));
    assert!(!tlc_is_empty(&cap_ok, B).unwrap());
    let cap_bad = Value::Lazy(LazySet::new(Lazy::Cap(sub_mixed.clone(), sub_empty)));
    assert!(is_eval_fault(tlc_is_empty(&cap_bad, B)));

    // `UnionValue.isEmpty()` opens its member's enumerator
    let union_bad = Value::Lazy(LazySet::new(Lazy::Union(
        Value::enumeration(vec![sub_mixed], B).unwrap(),
    )));
    assert!(is_eval_fault(tlc_is_empty(&union_bad, B)));
}

/// `SUBSET S \cup SUBSET S` holds each subset twice, and TLC's walks meet both until something
/// converts the union in place
fn twice_the_subsets() -> Value {
    let powerset = || Value::Lazy(LazySet::new(Lazy::Subset(interval(1, 2))));
    Value::Lazy(LazySet::new(Lazy::cup(powerset(), powerset())))
}

#[test]
fn a_set_built_from_a_union_walks_every_repeat_the_union_walks() {
    let lazy = |set| Value::Lazy(LazySet::new(set));
    let union = twice_the_subsets();
    let one = interval(1, 1);
    let others = Value::enumeration(vec![interval(5, 5), interval(6, 6), interval(7, 7)], B);
    let others = others.unwrap();
    for (set, walked) in [
        (union.clone(), 8),
        (lazy(Lazy::Cap(union.clone(), union.clone())), 8),
        (lazy(Lazy::Diff(union.clone(), Value::empty_set())), 8),
        (lazy(Lazy::Product(vec![one.clone(), union.clone()])), 8),
        (lazy(Lazy::FunSet(one, union.clone())), 8),
        (lazy(Lazy::cup(union.clone(), others.clone())), 11),
        (
            lazy(Lazy::Union(
                Value::enumeration(vec![union.clone(), others.clone()], B).unwrap(),
            )),
            11,
        ),
    ] {
        assert_eq!(walk(&set, B).unwrap().len(), walked, "{set}");
    }
}

#[test]
fn a_union_too_long_to_list_stops_at_the_set_size_limit_until_it_is_sized() {
    let mut ten = B;
    ten.max_set_size = 10;
    let others = Value::enumeration(vec![interval(5, 5), interval(6, 6), interval(7, 7)], ten);
    let others = others.unwrap();
    let flattened = |union: &Value| {
        let sets = Value::enumeration(vec![union.clone(), others.clone()], ten).unwrap();
        tlc_size(&Value::Lazy(LazySet::new(Lazy::Union(sets))), ten)
    };
    // eight walked entries and three more pass ten, though the set has seven members
    let union = Value::Lazy(LazySet::new(Lazy::cup(
        twice_the_subsets(),
        Value::empty_set(),
    )));
    let error = flattened(&union).unwrap_err();
    assert!(
        error.to_string().contains("too many elements (>10)"),
        "{error:?}"
    );
    // sizing the union converts it, and every walk after meets its four members once
    assert_eq!(tlc_size(&union, ten), Ok(4));
    assert_eq!(walk(&union, ten).unwrap().len(), 4);
    assert_eq!(flattened(&union), Ok(7));
}

#[test]
fn a_kept_literal_is_its_sorted_set_and_shares_its_parts() {
    let sorted = B.items(vec![Value::Int(1), Value::Int(2)]).unwrap();
    let literal = |written: Vec<i64>| {
        let written = B
            .items(written.into_iter().map(Value::Int).collect())
            .unwrap();
        Value::Lazy(LazySet::listed_literal(written, sorted.clone()))
    };
    let mut shared = Vec::new();
    let mut keep = |v: &Value| {
        kept_form(v, B, &mut |part| {
            shared.push(part.clone());
            Ok(part)
        })
        .unwrap()
    };
    let kept = keep(&literal(vec![2, 1])).unwrap();
    assert!(matches!(&kept, Value::Set(xs) if Items::ptr_eq(xs, &sorted)));
    assert!(kept.identical(&keep(&literal(vec![1, 2, 1])).unwrap()));
    let pair = Value::seq(vec![literal(vec![2, 1]), Value::Int(3)], B).unwrap();
    let Some(Value::Seq(xs, _)) = keep(&pair) else {
        panic!("a tuple holding a literal changes");
    };
    assert!(matches!(&xs[0], Value::Set(_)));
    assert_eq!(xs[1], Value::Int(3));
    // a set TLC still holds lazily, and a value built sorted, stay as they are
    assert!(keep(&twice_the_subsets()).is_none());
    assert!(keep(&Value::Set(sorted.clone())).is_none());
    assert_eq!(shared.len(), 4);
}

#[test]
fn sets_of_functions_of_different_sizes_are_ordered_without_listing_either() {
    let functions = |domain: i64, range: i64| {
        Value::Lazy(LazySet::new(Lazy::FunSet(
            interval(1, domain),
            interval(1, range),
        )))
    };
    let listed = |v: &Value| Value::set_sorted(v.members(B).unwrap());
    for (d, r) in (0..4).flat_map(|d| (0..4).map(move |r| (d, r))) {
        for (e, s) in (0..4).flat_map(|e| (0..4).map(move |s| (e, s))) {
            let expected = cmp(&listed(&functions(d, r)), &listed(&functions(e, s)), B);
            let order = cmp(&functions(d, r), &functions(e, s), B);
            assert_eq!(order, expected, "[1..{d} -> 1..{r}] and [1..{e} -> 1..{s}]");
        }
    }

    let (ticks, expired) = (Cell::new(0), Cell::new(false));
    let (cutoff, gate) = (
        super::budget::Cutoff::default(),
        Gate::new(crate::memory::MemoryLimit::default()),
    );
    let counted = Budget::new(
        warpspec_sema::IntegerPolicy::Tlc32,
        &cutoff,
        &ticks,
        &expired,
        1_000_000,
        &gate,
    );
    let (small, large) = (functions(9, 3), functions(8, 4));
    assert_eq!(cmp(&small, &large, counted), Ok(Ordering::Less));
    assert_eq!(cmp(&large, &small, counted), Ok(Ordering::Greater));
    assert!(ticks.get() < 100, "{} steps", ticks.get());

    // a listing TLC stops is still its error, whatever the other set's size
    let mut ten = B;
    ten.max_set_size = 10;
    for (a, b) in [(2, 4), (4, 2)] {
        let error = cmp(&functions(a, 2), &functions(b, 2), ten).unwrap_err();
        assert!(
            error.to_string().contains("too many elements (>10)"),
            "{error:?}"
        );
    }
    let mixed = Value::Lazy(LazySet::new(Lazy::FunSet(
        interval(1, 2),
        Value::enumeration(vec![Value::TRUE, Value::Int(1)], B).unwrap(),
    )));
    assert!(cmp(&mixed, &functions(1, 2), B).is_err());
}

/// Every listing of an interval, a power set or a set of permutations counts, wherever it is,
/// and a set of the same kind of members that none of them has does not
#[test]
fn a_listing_of_a_described_set_is_told_from_another() {
    let ints =
        |xs: &[i64]| Value::set(xs.iter().map(|&i| Value::Int(i)).collect(), B, true).unwrap();
    let sets = |xs: &[&[i64]]| Value::set(xs.iter().map(|x| ints(x)).collect(), B, true).unwrap();
    let tuple =
        |xs: &[i64]| Value::tuple(Items::small(xs.iter().map(|&i| Value::Int(i)).collect()));
    let tuples =
        |xs: &[&[i64]]| Value::set(xs.iter().map(|x| tuple(x)).collect(), B, true).unwrap();
    for described in [
        ints(&[5]),
        ints(&[-1, 0, 1]),
        sets(&[&[]]),
        sets(&[&[], &[1], &[9], &[1, 9]]),
        tuples(&[&[1, 2], &[2, 1]]),
        Value::tuple(Items::small(vec![Value::Int(0), ints(&[1, 2])])),
        Value::fun(vec![(ints(&[3, 4]), Value::Int(0))], Dom::Listed, B).unwrap(),
    ] {
        assert!(may_print_described(&described), "{described}");
    }
    for listed in [
        Value::Int(1),
        ints(&[]),
        ints(&[1, 3]),
        sets(&[&[], &[1, 9]]),
        tuples(&[&[1, 2]]),
        tuples(&[&[1, 3], &[3, 1]]),
        tuple(&[1, 2, 3]),
    ] {
        assert!(!may_print_described(&listed), "{listed}");
    }
}

#[test]
fn listing_sets_larger_than_u64_raises_max_set_size_when_tlc_grows_a_vector() {
    use super::size::{SetCount, lazy_count};

    let bools = Value::set_sorted(Items::small(vec![Value::FALSE, Value::TRUE]));
    let huge_fun = Lazy::FunSet(interval(1, 80), bools.clone());
    assert_eq!(lazy_count(&huge_fun, B).unwrap(), SetCount::OverU64);
    let err = materialize(&huge_fun, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let interner = Interner::default();
    let huge_rec = Lazy::RecSet(
        ["a", "b", "c", "d", "e"]
            .into_iter()
            .map(|k| (interner.atom(k), interval(1, 10_000)))
            .collect(),
    );
    assert_eq!(lazy_count(&huge_rec, B).unwrap(), SetCount::OverU64);
    let err = materialize(&huge_rec, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let huge_prod = Lazy::Product(vec![interval(1, 10_000); 10]);
    assert_eq!(lazy_count(&huge_prod, B).unwrap(), SetCount::OverU64);
    let err = materialize(&huge_prod, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let sub30 = Value::Lazy(LazySet::new(Lazy::Subset(interval(1, 30))));
    let cup_sub = Lazy::Cup(
        sub30.clone(),
        Value::set_sorted(Items::small(vec![Value::empty_set()])),
        Listed::default(),
    );
    let err = materialize(&cup_sub, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let cup_fun = Lazy::Cup(
        Value::Lazy(LazySet::new(huge_fun.clone())),
        Value::set_sorted(Items::small(vec![Value::Int(1)])),
        Listed::default(),
    );
    let err = materialize(&cup_fun, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let union_fun = Lazy::Union(Value::set_sorted(Items::small(vec![Value::Lazy(
        LazySet::new(huge_fun.clone()),
    )])));
    let err = materialize(&union_fun, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    let union_sub = Lazy::Union(Value::Lazy(LazySet::new(Lazy::Subset(interval(1, 25)))));
    let err = materialize(&union_sub, B).unwrap_err();
    assert!(
        err.to_string().contains("too many elements (>1000000)"),
        "{err:?}"
    );

    // Non-enumerable or incomparable parts fail before `-maxSetSize`
    let cup_nat = Lazy::Cup(
        Value::Lazy(LazySet::new(huge_fun)),
        Value::Lazy(LazySet::new(Lazy::Nat)),
        Listed::default(),
    );
    let err = materialize(&cup_nat, B).unwrap_err();
    assert!(
        err.to_string().contains("non-enumerable"),
        "expected non-enumerable before maxSetSize, got {err:?}"
    );

    let huge_bad_range = Lazy::FunSet(
        interval(1, 80),
        Value::enumeration(vec![Value::Int(1), Value::Str(interner.atom("a"))], B).unwrap(),
    );
    let err = materialize(&huge_bad_range, B).unwrap_err();
    assert!(
        !err.to_string().contains("too many elements"),
        "expected comparison error before maxSetSize, got {err:?}"
    );

    // Under --tlc-ints, [0..2147483647 -> BOOLEAN] hits TLC's 32-bit interval size limit first
    let huge_dom = Lazy::FunSet(interval(0, i32::MAX as i64), bools);
    let err_tlc = materialize(&huge_dom, Budget::TLC32_TEST).unwrap_err();
    assert!(
        err_tlc.to_string().contains("32bits"),
        "expected 32-bit interval error under Tlc32, got {err_tlc:?}"
    );
    let math = Budget::outside_eval(warpspec_sema::IntegerPolicy::Math);
    let err_math = materialize(&huge_dom, math).unwrap_err();
    assert!(
        err_math
            .to_string()
            .contains("too many elements (>1000000)"),
        "expected maxSetSize under Math, got {err_math:?}"
    );
}

/// TLC stores no state holding a set whose size it cannot count in 32 bits, or an infinite one,
/// under either integer policy and wherever the value holds it
#[test]
fn a_value_holding_a_set_tlc_cannot_size_is_never_stored() {
    use super::size::holds_unsized;

    let lazy = |l| Value::Lazy(LazySet::new(l));
    let subset = |n| lazy(Lazy::Subset(interval(1, n)));
    let in_a_tuple = |v: Value| Value::tuple(Items::small(vec![Value::Int(0), v]));
    let in_a_record = |v: Value| {
        let names = Interner::default();
        Value::rec(vec![(names.atom("a"), v)], B).unwrap()
    };
    let max = i64::from(i32::MAX);
    let math = Budget::outside_eval(warpspec_sema::IntegerPolicy::Math);
    for budget in [B, math] {
        for unsized_set in [
            subset(31),
            subset(32),
            subset(64),
            lazy(Lazy::Subset(subset(31))),
            interval(0, max),
            lazy(Lazy::Nat),
            lazy(Lazy::Int),
            lazy(Lazy::Strings),
            lazy(Lazy::Seq(interval(1, 2))),
        ] {
            assert!(holds_unsized(&unsized_set, budget), "{unsized_set:?}");
            assert!(holds_unsized(&in_a_tuple(unsized_set.clone()), budget));
            assert!(holds_unsized(&in_a_record(unsized_set), budget));
        }
        for listed in [subset(30), interval(1, max), square(), Value::Int(7)] {
            assert!(!holds_unsized(&listed, budget), "{listed:?}");
            assert!(!holds_unsized(&in_a_tuple(listed), budget));
        }
    }
}
