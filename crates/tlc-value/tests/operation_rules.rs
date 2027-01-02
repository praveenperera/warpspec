//! The operation rules of `warpspec_value::operation` against both evaluators: the object
//! model, which holds a function in the class TLC does, and the canonical operators, which see
//! only the value. Each case is one value in every class TLC may hold it in

use warpspec_sema::Interner;
use warpspec_tlc_value::{
    Budget, Dom, DomainOrder, FcnKind, Items, KeyRefusal, Lazy, LazySet, LookupStrategy,
    Normalization, Value, cmp, eq, member, order::settle, set_enum_items, stdlib, tlc_size,
};
use warpspec_value::canon::{CanonValue, NameTable, OpError, OpFault, Tree, ops};
use warpspec_value::entries::Allocation;
use warpspec_value::operation::{Access, DomainRead, GraphDomain, Outside, SetUse};

const B: Budget<'static> = Budget::TLC32_TEST;

fn int(i: i64) -> Value {
    Value::Int(i)
}

fn tuple(xs: &[i64]) -> Value {
    Value::tuple(Items::small(xs.iter().copied().map(int).collect()))
}

/// The functions `k :> 10, k + 1 :> 11, ...` on `keys`
fn graph(keys: &[Value], dom: Dom) -> Value {
    let entries = keys.iter().cloned().zip((10..).map(int)).collect();
    Value::fun(entries, dom, B).unwrap()
}

/// One function value, in every class TLC may hold it in
struct Forms {
    domain: GraphDomain,
    forms: Vec<Value>,
}

fn families(i: &Interner) -> Vec<Forms> {
    let ints = |xs: &[i64]| xs.iter().copied().map(int).collect::<Vec<_>>();
    let (a, b) = (i.atom("a"), i.atom("b"));
    let fields = vec![(a.clone(), int(10)), (b.clone(), int(11))];
    vec![
        Forms {
            domain: GraphDomain::Empty,
            forms: vec![
                tuple(&[]),
                graph(&[], Dom::Interval),
                graph(&[], Dom::Listed),
            ],
        },
        Forms {
            domain: GraphDomain::Sequence,
            forms: vec![
                tuple(&[10, 11]),
                graph(&ints(&[1, 2]), Dom::Interval),
                graph(&ints(&[1, 2]), Dom::Listed),
            ],
        },
        Forms {
            domain: GraphDomain::Fields,
            forms: vec![
                Value::rec(fields, B).unwrap(),
                graph(&[Value::Str(a), Value::Str(b)], Dom::Listed),
            ],
        },
        Forms {
            domain: GraphDomain::Integers,
            forms: vec![
                graph(&ints(&[0, 1]), Dom::Interval),
                graph(&ints(&[0, 1]), Dom::Listed),
            ],
        },
        Forms {
            domain: GraphDomain::Listed,
            forms: vec![graph(&ints(&[3, 7]), Dom::Listed)],
        },
        Forms {
            domain: GraphDomain::Listed,
            forms: vec![graph(&[tuple(&[1, 2]), tuple(&[3, 4])], Dom::Listed)],
        },
    ]
}

/// A key of every kind, in and out of the domains above
fn keys(i: &Interner) -> Vec<Value> {
    vec![
        int(0),
        int(1),
        int(3),
        int(9),
        Value::Str(i.atom("a")),
        Value::Str(i.atom("c")),
        Value::TRUE,
        Value::Model(i.atom("m")),
        Value::Model(i.atom("p_1")),
        Value::set(vec![int(1)], B, true).unwrap(),
        tuple(&[1, 2]),
        tuple(&[]),
    ]
}

/// What a lookup comes to, leaving out the words of an error
#[derive(Debug, PartialEq)]
enum Lookup {
    Found(Value),
    Outside,
    Fault,
}

/// The lookup as TLC's object of this class makes it
fn look(f: &Value, k: &Value) -> Lookup {
    if f.key_refusal(k).is_some() {
        return Lookup::Fault;
    }
    match f.apply(k, B) {
        Ok(Some(v)) => Lookup::Found(v),
        Ok(None) => Lookup::Outside,
        Err(e) => {
            assert!(e.is_tlc_error(), "{f} at {k}: {e}");
            Lookup::Fault
        }
    }
}

/// The value's canonical form, read from whichever class admits it
fn canonical(forms: &[Value], i: &Interner, tree: &Tree) -> CanonValue {
    forms
        .iter()
        .find_map(|f| f.to_canon(i, tree, B).ok())
        .expect("one class stands for the canonical value")
}

fn names() -> (Interner, Tree) {
    let order = ["a", "b", "c", "m", "p_1"];
    (
        Interner::with_order(order.iter().map(|s| (*s).to_string())),
        Tree::new(NameTable::new([])),
    )
}

#[test]
fn every_class_of_a_graph_is_in_the_grid() {
    let (i, _) = names();
    for Forms { domain, forms } in families(&i) {
        let kinds: Vec<FcnKind> = forms.iter().map(|f| f.fcn_kind().unwrap()).collect();
        assert_eq!(kinds, domain.kinds(), "{domain:?}");
    }
}

/// Canonical equality may answer a lookup only where every class TLC may hold the function in
/// gives one outcome, and [`GraphDomain::agree_at`] says exactly where that is
#[test]
fn a_lookup_is_decided_by_value_only_where_every_class_agrees() {
    let (i, tree) = names();
    let (mut agreed, mut parted, mut declined) = (0, 0, 0);
    for Forms { domain, forms } in families(&i) {
        let f = canonical(&forms, &i, &tree);
        for key in keys(&i) {
            let outcomes: Vec<Lookup> = forms.iter().map(|f| look(f, &key)).collect();
            let agree = outcomes.iter().all(|o| *o == outcomes[0]);
            let what = format!("{f} at {key}: {outcomes:?}");
            assert_eq!(domain.agree_at(key.top()), agree, "{what}");
            if agree {
                agreed += 1
            } else {
                parted += 1
            }

            // a function on an interval other than `1..n` has no canonical form, so the canonical
            // one answers only for the listed keys
            let stands = |f: &&Value| {
                domain != GraphDomain::Integers || f.fcn_kind() == Some(FcnKind::DomainFcn)
            };
            let outcomes: Vec<Lookup> =
                forms.iter().filter(stands).map(|f| look(f, &key)).collect();
            let k = key.to_canon(&i, &tree, B).unwrap();
            let value = |v: &Value| v.to_canon(&i, &tree, B).unwrap().to_string();
            match ops::except_value::<_, OpError>(&tree, &f, &k) {
                Ok(Some(v)) => assert!(
                    outcomes
                        .iter()
                        .all(|o| matches!(o, Lookup::Found(r) if value(r) == v.to_string())),
                    "{what}, canonically {v}"
                ),
                Ok(None) => assert!(
                    outcomes.iter().all(|o| *o == Lookup::Outside)
                        && Access::Except.outside() == Outside::Unchanged,
                    "{what}, canonically unchanged"
                ),
                Err(OpError::Tlc(e)) => assert!(
                    outcomes.iter().all(|o| *o == Lookup::Fault),
                    "{what}, canonically {e:?}"
                ),
                Err(OpError::Decline(_)) => declined += 1,
                Err(OpError::Stop(e)) => panic!("{what}: {e:?}"),
            }
            match ops::apply::<_, OpError>(&tree, &f, &k) {
                Ok(v) => assert!(
                    outcomes
                        .iter()
                        .all(|o| matches!(o, Lookup::Found(r) if value(r) == v.to_string())),
                    "{what}, canonically {v}"
                ),
                // outside the domain and refused are both TLC's error under application
                Err(OpError::Tlc(e)) => assert!(
                    outcomes.iter().all(|o| !matches!(o, Lookup::Found(_)))
                        && Access::Apply.outside() == Outside::Fault,
                    "{what}, canonically {e:?}"
                ),
                Err(OpError::Decline(_)) => {}
                Err(OpError::Stop(e)) => panic!("{what}: {e:?}"),
            }
        }
    }
    assert!(agreed > 50, "only {agreed} lookups agreed");
    assert!(parted > 10, "only {parted} lookups parted");
    assert!(declined >= parted - 4, "only {declined} updates declined");
}

/// `[<<0, 0>> EXCEPT ![m] = 1]` fails and `[[i \in {1, 2} |-> 0] EXCEPT ![m] = 1]` keeps the
/// function, so the canonical update answers neither. A typed model value fails on both
#[test]
fn a_canonical_update_declines_only_an_untyped_model_key() {
    let (i, tree) = names();
    for Forms { domain, forms } in families(&i) {
        if !matches!(domain, GraphDomain::Sequence | GraphDomain::Fields) {
            continue;
        }
        let f = canonical(&forms, &i, &tree);
        let at = |name: &str| {
            let k = Value::Model(i.atom(name)).to_canon(&i, &tree, B).unwrap();
            ops::except_value::<_, OpError>(&tree, &f, &k)
        };
        assert!(matches!(at("m"), Err(OpError::Decline(_))), "{f}");
        assert!(
            matches!(at("p_1"), Err(OpError::Tlc(OpFault::TypeMismatch { .. }))),
            "{f}"
        );
    }
}

#[test]
fn receivers_refuse_by_class_what_equality_cannot_tell() {
    let (i, _) = names();
    let m = Value::Model(i.atom("m"));
    let [tuple, interval, listed] = [
        tuple(&[10, 11]),
        graph(&[int(1), int(2)], Dom::Interval),
        graph(&[int(1), int(2)], Dom::Listed),
    ];
    assert!(eq(&tuple, &interval, B).unwrap() && eq(&interval, &listed, B).unwrap());
    assert_eq!(tuple.key_refusal(&m), Some(KeyRefusal::TupleIndex));
    assert_eq!(interval.key_refusal(&m), Some(KeyRefusal::IntervalArgument));
    assert_eq!(listed.key_refusal(&m), None);
    assert_eq!(listed.select_slot(&m, B).unwrap(), None);
    // a value that is no built function refuses nothing of itself
    assert_eq!(int(1).key_refusal(&m), None);
}

#[test]
fn domain_lists_the_keys_and_sorts_only_a_function_of_listed_keys() {
    let (i, tree) = names();
    for Forms { forms, .. } in families(&i) {
        let f = canonical(&forms, &i, &tree);
        let domain = ops::domain::<_, OpError>(&tree, &f).unwrap().to_string();
        for form in &forms {
            let listed = Value::set(
                form.domain(B).unwrap().members(B).unwrap().to_vec(),
                B,
                true,
            );
            let listed = listed.unwrap().to_canon(&i, &tree, B).unwrap();
            assert_eq!(listed.to_string(), domain, "{form}");
        }
    }

    let written = [(int(7), int(0)), (int(3), int(1))];
    let f = Value::insertion_function(written.to_vec(), B).unwrap();
    let alias = f.clone();
    assert_eq!(f.fcn_kind().unwrap().domain_read(), DomainRead::Sorted);
    assert_eq!(alias.fcn_spec().unwrap().order, DomainOrder::Insertion);
    assert_eq!(f.domain(B).unwrap().to_string(), "{3, 7}");
    assert_eq!(alias.fcn_spec().unwrap().order, DomainOrder::Normalized);

    let fields = vec![(i.atom("b"), int(0)), (i.atom("a"), int(1))];
    let r = Value::insertion_record(fields, B).unwrap();
    assert_eq!(r.fcn_kind().unwrap().domain_read(), DomainRead::Copied);
    r.domain(B).unwrap();
    assert!(matches!(r.normalization(), Normalization::Insertion));
    assert_eq!(r.to_string(), "[b |-> 0, a |-> 1]");
}

fn literal(xs: Vec<Value>) -> (Value, LazySet) {
    let set = Value::enumeration(xs, B).unwrap();
    let Value::Lazy(l) = &set else {
        panic!("{set} is listed already");
    };
    let l = l.clone();
    (set, l)
}

/// What the evaluator does for each use of a set enumeration
fn use_set(v: &Value, how: SetUse) -> Result<(), warpspec_value::Fault> {
    match how {
        SetUse::Member => member(&int(3), v, B).map(drop),
        SetUse::Operand => {
            let diff = Value::Lazy(LazySet::new(Lazy::Diff(v.clone(), Value::empty_set())));
            member(&int(3), &diff, B).map(drop)
        }
        SetUse::Walk => v.members(B).map(drop),
        SetUse::Size => tlc_size(v, B).map(drop),
        SetUse::Compare => eq(v, &tuple_set(), B).map(drop),
        SetUse::Publish => v.to_tla_string(B).map(drop),
    }
}

fn tuple_set() -> Value {
    Value::set(vec![int(1), int(2), int(3)], B, true).unwrap()
}

/// `{3, 1, 3, 2}` keeps its repeat until something sorts it, for every alias at once
#[test]
fn a_set_literal_is_sorted_by_the_uses_that_sort_it() {
    for how in SetUse::ALL {
        let (set, literal) = literal(vec![int(3), int(1), int(3), int(2)]);
        let alias = set.clone();
        use_set(&set, how).unwrap();
        let sorted = literal.sorted_literal().map(|xs| xs.to_vec());
        assert_eq!(
            sorted,
            how.sorts().then(|| vec![int(1), int(2), int(3)]),
            "{how:?}"
        );
        // the members are one set before and after
        for x in 0..=4 {
            assert_eq!(member(&int(x), &alias, B).unwrap(), (1..=3).contains(&x));
        }
        assert!(eq(&alias, &tuple_set(), B).unwrap());
    }
    let (set, listed) = literal(vec![int(2), int(2)]);
    settle(set, B).unwrap();
    assert_eq!(listed.sorted_literal().map(|xs| xs.len()), Some(1));
}

/// TLC finds 3 in `{3, "a"}` and fails to size, walk, compare or print it
#[test]
fn a_set_of_two_kinds_fails_only_where_it_is_sorted() {
    let (i, _) = names();
    for how in SetUse::ALL {
        let (set, literal) = literal(vec![int(3), Value::Str(i.atom("a"))]);
        let met = use_set(&set, how);
        assert_eq!(met.is_err(), how.sorts(), "{how:?}: {met:?}");
        assert!(literal.sorted_literal().is_none(), "{how:?}");
    }
    let (set, _) = literal(vec![int(3), Value::Str(i.atom("a"))]);
    assert!(member(&int(4), &set, B).unwrap_err().is_tlc_error());
}

#[test]
fn a_lookup_changes_strategy_and_not_its_answer_at_thirty_two_keys() {
    let (i, _) = names();
    for n in [31, 32, 33] {
        let entries: Vec<_> = (1..=n).rev().map(|k| (int(k * 2), int(k))).collect();
        let f = Value::insertion_function(entries, B).unwrap();
        let answers = || -> Vec<Option<Value>> {
            (0..=2 * n + 2)
                .map(|k| f.apply(&int(k), B).unwrap())
                .collect()
        };
        let strategy = || {
            let spec = f.fcn_spec().unwrap();
            LookupStrategy::of(n as usize, spec.order)
        };
        assert_eq!(strategy(), LookupStrategy::Linear);
        let before = answers();
        assert_eq!(before[2], Some(int(1)));
        assert_eq!(before[3], None);
        f.domain(B).unwrap();
        let binary = n >= 32;
        assert_eq!(strategy() == LookupStrategy::Binary, binary, "{n} keys");
        assert_eq!(answers(), before, "{n} keys");
        let clash = f.apply(&Value::Str(i.atom("a")), B).unwrap_err();
        assert!(clash.is_tlc_error(), "{n} keys");
    }
}

#[test]
fn a_growing_set_is_charged_every_entry_up_to_the_limit() {
    const LIMIT: i64 = 12;
    let mut budget = B;
    budget.max_set_size = LIMIT as u64;
    let mut vector = Allocation::Growing.start();
    for n in 1..=LIMIT + 1 {
        let fits = n <= LIMIT;
        let distinct = Value::set((0..n).map(int).collect(), budget, true);
        // one member written n times takes n entries until it is sorted
        let repeated = Value::set(vec![int(0); n as usize], budget, true);
        assert_eq!(distinct.is_ok(), fits, "{n} members");
        assert_eq!(repeated.is_ok(), fits, "one member {n} times");
        match vector.append(LIMIT as u64) {
            Some(next) => {
                assert!(fits, "the vector took {n} entries");
                vector = next;
            }
            None => assert!(!fits, "the vector refused entry {n}"),
        }
        if let Err(e) = distinct {
            assert!(e.is_tlc_error());
            assert_eq!(
                e.to_string(),
                "Attempted to construct a set with too many elements (>12)."
            );
        }
        if let Ok(one) = repeated {
            assert_eq!(tlc_size(&one, budget).unwrap(), 1);
        }
    }
}

/// A filter keeps the members its predicate holds of, in TLC's order, and a comparison before
/// or after it gives one answer whether or not an alias was sorted first
#[test]
fn filtering_and_comparing_do_not_depend_on_an_alias_being_sorted() {
    let (i, tree) = names();
    let nested = |k: i64| {
        let fields = vec![(i.atom("b"), int(k)), (i.atom("a"), int(-k))];
        Value::insertion_record(fields, B).unwrap()
    };
    let (x, y) = (nested(1), nested(2));
    let (fresh, settled) = (nested(1), nested(1));
    settled.normalize_order_in(B).unwrap();
    assert!(matches!(fresh.normalization(), Normalization::Insertion));
    for r in [&fresh, &settled] {
        assert!(eq(&x, r, B).unwrap());
        assert_eq!(cmp(r, &y, B).unwrap(), cmp(&x, &y, B).unwrap());
    }
    assert!(matches!(fresh.normalization(), Normalization::Normalized));

    let members: Vec<Value> = [5, 2, 4, 1, 3].map(int).to_vec();
    let all = Value::set(members.clone(), B, true).unwrap();
    let canon = all.to_canon(&i, &tree, B).unwrap();
    let odd =
        ops::filter::<_, OpError>(&tree, &canon, |x| Ok(ops::as_int(&tree, x)? % 2 == 1)).unwrap();
    let kept = members.into_iter().filter(|v| v.as_int().unwrap() % 2 == 1);
    let kept = Value::set(kept.collect(), B, true).unwrap();
    assert_eq!(
        odd.to_string(),
        kept.to_canon(&i, &tree, B).unwrap().to_string()
    );
    assert_eq!(odd.to_string(), "{1, 3, 5}");
}

/// A Java module can build a record of no fields, which refuses every key but a string while an
/// empty function takes any, so no canonical value stands for it
#[test]
fn an_empty_record_is_not_admitted_as_an_empty_function() {
    let (i, tree) = names();
    let record = Value::insertion_record(vec![], B).unwrap();
    assert_eq!(record.fcn_kind(), Some(FcnKind::Record));
    assert_eq!(record.key_refusal(&int(1)), Some(KeyRefusal::RecordField));
    assert!(record.to_canon(&i, &tree, B).is_err());
    assert!(tuple(&[]).to_canon(&i, &tree, B).is_ok());
}

/// `[[i \in 0..1 |-> 0] EXCEPT ![m] = 1]` fails where the same function on `{0, 1}` is left as
/// it is, and a canonical graph on 0 and 1 answers as the second
#[test]
fn a_function_on_an_interval_past_one_is_not_admitted_as_its_graph() {
    let (i, tree) = names();
    let keys = [int(0), int(1)];
    let m = Value::Model(i.atom("m"));
    let interval = graph(&keys, Dom::Interval);
    let listed = graph(&keys, Dom::Listed);
    assert_eq!(look(&interval, &m), Lookup::Fault);
    assert!(interval.to_canon(&i, &tree, B).is_err());
    assert_eq!(look(&listed, &m), Lookup::Outside);
    let (f, k) = (
        listed.to_canon(&i, &tree, B).unwrap(),
        m.to_canon(&i, &tree, B).unwrap(),
    );
    assert_eq!(
        ops::except_value::<_, OpError>(&tree, &f, &k),
        Ok(None),
        "the function is left as it is"
    );
}

/// A union of many functions between model values looks each up by what it maps, and holds what
/// comparing it with every member gives, in the same order
#[test]
fn a_union_of_many_permutations_keeps_what_comparing_each_does() {
    let i = Interner::default();
    let atoms: Vec<Value> = (0..7)
        .map(|k| Value::Model(i.atom(&format!("m{k}"))))
        .collect();
    let permutations = |set: &[Value]| {
        let mut orders = vec![Vec::new()];
        for _ in set {
            let next = |o: &Vec<usize>| {
                let left = (0..set.len())
                    .filter(|k| !o.contains(k))
                    .collect::<Vec<_>>();
                let longer = left.into_iter().map(|k| [o.as_slice(), &[k]].concat());
                longer.collect::<Vec<_>>()
            };
            orders = orders.iter().flat_map(next).collect();
        }
        let function = |order: &Vec<usize>| {
            let entries = set
                .iter()
                .cloned()
                .zip(order.iter().map(|&k| set[k].clone()));
            Value::fun(entries.collect(), Dom::Listed, B).unwrap()
        };
        orders.iter().map(function).collect::<Vec<_>>()
    };
    let left = permutations(&atoms[..6]);
    let mut right = permutations(&atoms[1..]);
    right.extend(left.iter().step_by(3).cloned());
    let mut want = left.clone();
    for x in &right {
        if !left.iter().any(|y| eq(x, y, B).unwrap()) {
            want.push(x.clone());
        }
    }
    assert_eq!(want.len(), 2 * 720);
    let set = |xs: Vec<Value>| Value::enumeration(xs, B).unwrap();
    let union = stdlib::cup(set(left), set(right), B).unwrap();
    assert_eq!(set_enum_items(&union).unwrap()[..], want);
}
