//! TLC's order, not storage order, lays out the graphs TLC searches
use std::cmp::Ordering;
use warpspec_tlc_value::{Budget, Dom, Interner, Items, LookupStrategy, Value, cmp, tlc_order};

const B: Budget<'static> = Budget::OUTSIDE_EVAL;

fn corpus(i: &Interner) -> Vec<Value> {
    let (a, b) = (i.atom("a"), i.atom("b"));
    let mut xs = vec![
        Value::Int(0),
        Value::Int(1),
        Value::Int(2),
        Value::Bool(false),
        Value::Bool(true),
        Value::Str(a.clone()),
        Value::Str(b.clone()),
    ];
    let scalars = xs.clone();
    let tuple = |v: Vec<Value>| Value::tuple(Items::small(v));
    xs.push(tuple(vec![]));
    for x in &scalars {
        xs.push(tuple(vec![x.clone()]));
        for y in &scalars[..3] {
            xs.push(tuple(vec![x.clone(), y.clone()]));
        }
    }
    for x in &scalars[..3] {
        xs.push(Value::rec(vec![(a.clone(), x.clone())], B).unwrap());
        xs.push(Value::rec(vec![(b.clone(), x.clone())], B).unwrap());
        xs.push(Value::rec(vec![(a.clone(), x.clone()), (b.clone(), Value::Int(0))], B).unwrap());
    }
    let keys = [
        Value::Int(0),
        Value::Int(2),
        Value::Int(3),
        tuple(vec![Value::Int(1)]),
    ];
    for (n, k) in keys.iter().enumerate() {
        for l in &keys[n + 1..] {
            for v in 0..2 {
                let kv = vec![(k.clone(), Value::Int(v)), (l.clone(), Value::Int(1))];
                if let Ok(f) = Value::fun(kv, Dom::Listed, B) {
                    xs.push(f);
                }
            }
        }
        xs.push(Value::fun(vec![(k.clone(), Value::Int(0))], Dom::Listed, B).unwrap());
        xs.push(Value::fun(vec![(k.clone(), Value::Int(0))], Dom::Interval, B).unwrap());
    }
    for s in [
        vec![],
        vec![Value::Int(1)],
        vec![Value::Int(0), Value::Int(1)],
    ] {
        xs.push(Value::enumeration(s, B).unwrap());
    }
    xs.push(Value::Model(i.atom("m")));
    xs.push(Value::Model(i.atom("p_1")));
    xs.push(Value::Model(i.atom("p_2")));
    let compound = xs[7..].to_vec();
    for (n, x) in compound.iter().enumerate().step_by(5) {
        xs.push(tuple(vec![x.clone()]));
        xs.push(Value::rec(vec![(a.clone(), x.clone())], B).unwrap());
        if let Some(y) = compound.get(n + 3)
            && let Ok(s) = Value::enumeration(vec![x.clone(), y.clone()], B)
        {
            xs.push(s);
        }
    }
    xs
}

/// `tlc_order` follows TLC's comparison on every pair TLC can compare in either direction,
/// and refuses the pairs it compares in neither, even where storage order disagrees with TLC
#[test]
fn tlc_order_follows_every_comparison_tlc_makes() {
    let i = Interner::default();
    let xs = corpus(&i);
    assert!(xs.len() > 60);
    let mut storage_differs = 0;
    for x in &xs {
        for y in &xs {
            let (there, back) = (cmp(x, y, B), cmp(y, x, B));
            let tlc = match (&there, &back) {
                (Ok(o), Ok(r)) if *o == r.reverse() => Some(*o),
                (Ok(_), Ok(_)) => None,
                (Ok(o), Err(_)) => Some(*o),
                (Err(_), Ok(r)) => Some(r.reverse()),
                (Err(_), Err(_)) => None,
            };
            let order = tlc_order(&[x, y], B);
            match tlc {
                Some(Ordering::Less) => assert_eq!(order.unwrap(), [0, 1], "{x} vs {y}"),
                Some(Ordering::Greater) => assert_eq!(order.unwrap(), [1, 0], "{x} vs {y}"),
                Some(Ordering::Equal) | None => {
                    assert!(order.unwrap_err().is_refusal(), "{x} vs {y}")
                }
            }
            if let Some(o) = tlc
                && o != x.cmp(y)
            {
                storage_differs += 1;
            }
        }
    }
    // sets of mixed elements, which TLC compares in its own sorted order: a graph laid out
    // in storage order would misplace them for TLC's binary search
    assert_eq!(storage_differs, 8);
}

/// A graph of 32 or more mixed keys is laid out in TLC's order whatever order its entries
/// come in, so TLC's binary search finds every key
#[test]
fn normalized_graph_finds_each_key_where_tlc_does() {
    let i = Interner::default();
    let (a, b) = (i.atom("a"), i.atom("b"));
    let tuple = |v: Vec<Value>| Value::tuple(Items::small(v));
    let mut keys = Vec::new();
    for j in 0..16 {
        keys.push(tuple(vec![Value::Int(j)]));
        keys.push(
            Value::rec(
                vec![(a.clone(), Value::Int(j)), (b.clone(), Value::Int(0))],
                B,
            )
            .unwrap(),
        );
    }
    let entries: Vec<(Value, Value)> = keys
        .iter()
        .rev()
        .enumerate()
        .map(|(n, k)| (k.clone(), Value::Int(n as i64)))
        .collect();
    let graph = Items::normalized_graph(entries.clone(), B).unwrap();
    assert_eq!(graph.lookup_strategy(), LookupStrategy::Binary);
    // TLC orders a tuple before a longer record
    let sizes: Vec<usize> = graph
        .iter()
        .map(|(k, _)| match k {
            Value::Seq(xs, _) => xs.len(),
            Value::Rec(fs, _) => fs.len(),
            k => panic!("unexpected key {k}"),
        })
        .collect();
    assert!(sizes.is_sorted(), "{sizes:?}");
    for (k, v) in &entries {
        assert_eq!(graph.apply_const(k, B).unwrap(), Some(v), "{k}");
    }
    // a missing tuple below every key meets only tuples, one above them meets a record,
    // which cannot compare itself with a tuple
    let missing = |j| graph.apply_const(&tuple(vec![Value::Int(j)]), B);
    assert_eq!(missing(-1).unwrap(), None);
    assert!(missing(16).unwrap_err().is_tlc_error());
    // the search probes a record past the tuples, and a record cannot compare itself with a
    // function, so TLC fails looking one up although a tuple compares with it
    let fun = Value::fun(
        [0, 2, 3].map(|k| (Value::Int(k), Value::Int(0))).to_vec(),
        Dom::Listed,
        B,
    )
    .unwrap();
    assert!(graph.apply_const(&fun, B).unwrap_err().is_tlc_error());
}

#[test]
fn runtime_hash_distinguishes_equal_receivers_and_snapshots() {
    use std::hash::{DefaultHasher, Hasher};
    use warpspec_tlc_value::{DomainOrder, RecordForm};
    fn digest(x: &Value) -> u64 {
        let mut h = DefaultHasher::new();
        x.hash_runtime_identity(&mut h);
        h.finish()
    }
    let apart = |x: &Value, y: &Value| {
        assert_eq!(x, y);
        assert!(!x.same_runtime_identity(y));
        assert_ne!(digest(x), digest(y));
        assert_ne!(
            digest(&Value::tuple(Items::small(vec![x.clone()]))),
            digest(&Value::tuple(Items::small(vec![y.clone()])))
        );
    };
    let zero = Value::Int(0);
    let fields = Items::small(vec![(Interner::default().atom("a"), zero.clone())]);
    let record = Value::Rec(fields.clone(), RecordForm::Record);
    apart(&record, &Value::Rec(fields, RecordForm::Function));
    let seq = |d| Value::Seq(Items::small(vec![zero.clone(), zero.clone()]), d);
    let tuple = seq(Dom::Tuple);
    apart(&tuple, &seq(Dom::Interval));
    apart(&tuple, &seq(Dom::Listed));
    apart(&seq(Dom::Interval), &seq(Dom::Listed));
    let entries = vec![(record, zero.clone()), (tuple, zero)];
    let good = Value::Fun(
        Items::normalized_graph(entries.clone(), B).unwrap(),
        Dom::Listed,
    );
    let bad = Value::Fun(
        Items::insertion_graph(entries.clone(), B).unwrap(),
        Dom::Listed,
    );
    assert_eq!(bad.fcn_spec().unwrap().order, DomainOrder::Failed);
    apart(&good, &bad);
    let again = Value::Fun(Items::normalized_graph(entries, B).unwrap(), Dom::Listed);
    assert!(good.same_runtime_identity(&again));
    assert_eq!(digest(&good), digest(&again));
    let snapshot = |keys: [i64; 2]| {
        Value::Fun(
            Items::insertion_graph(keys.map(|i| (Value::Int(i), Value::Bool(true))).to_vec(), B)
                .unwrap(),
            Dom::Listed,
        )
    };
    apart(&snapshot([3, 4]), &snapshot([4, 3]));
}

/// Immutable-order budgets allow normalizing canonical small containers and refuse observable
/// insertion-order mutations without modifying any container in place
#[test]
fn immutable_order_refuses_observable_normalization() {
    use warpspec_tlc_value::{DomainOrder, LINEAR_SEARCH_THRESHOLD};
    let imm = B.immutable_order();
    let i = Interner::default();
    let rec = Value::rec(vec![(i.atom("a"), Value::Int(1))], B).unwrap();
    let empty_tup = Value::tuple(Items::small(vec![]));
    let empty_int = Value::fun(vec![], Dom::Interval, B).unwrap();

    // small functions and records already in canonical order stay normalized from construction
    let canonical_fun = Value::Fun(
        Items::insertion_graph(
            vec![
                (Value::Int(1), Value::Int(10)),
                (Value::Int(2), Value::Int(20)),
            ],
            B,
        )
        .unwrap(),
        Dom::Listed,
    );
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
    let f = Value::Fun(
        Items::insertion_graph(
            vec![(rec, Value::Int(1)), (empty_tup.clone(), Value::Int(2))],
            B,
        )
        .unwrap(),
        Dom::Listed,
    );
    assert_eq!(f.fcn_spec().unwrap().order, DomainOrder::Insertion);
    assert_eq!(f.select_slot(&empty_tup, imm).unwrap(), Some(0));
    assert!(f.select_slot(&empty_int, imm).unwrap_err().is_tlc_error());
    assert!(f.domain(imm).unwrap_err().is_refusal());
    assert!(f.force(imm).unwrap_err().is_refusal());
    assert!(
        f.fcn_spec()
            .unwrap()
            .sort_stops(&[], imm)
            .unwrap_err()
            .is_refusal()
    );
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
    let wide = Value::Fun(
        Items::insertion_graph(
            (0..LINEAR_SEARCH_THRESHOLD as i64)
                .map(|k| (Value::Int(k), Value::Int(k)))
                .collect(),
            B,
        )
        .unwrap(),
        Dom::Listed,
    );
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
}
