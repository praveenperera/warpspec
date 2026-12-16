//! Canonical values over owned trees: every compound value comes from a checked collection,
//! comparison answers only for proven-comparable pairs, and the two agree for every pair of a
//! matrix of values of sizes 0 to 3 in every representation

use std::cmp::Ordering;

use warpspec_value::canon::{
    CanonValue, CheckError, CheckedFields, CheckedGraph, CheckedSet, Decline, NameTable, OpError,
    OpFault, Tree, ops,
};

/// A tree whose names rank as TLC first meets them in this order
fn tree() -> Tree {
    Tree::new(NameTable::new([
        "z", "a", "b", "node-1", "m", "n", "a_1", "a_2", "a_3", "b_1", "y",
    ]))
}

struct V<'t>(&'t Tree);

impl V<'_> {
    fn int(&self, i: i32) -> CanonValue {
        self.0.int(i)
    }
    fn str(&self, s: &str) -> CanonValue {
        self.0.str(self.0.names().name(s)).unwrap()
    }
    fn model(&self, s: &str) -> CanonValue {
        self.0.model(self.0.names().name(s)).unwrap()
    }
    fn set(&self, xs: Vec<CanonValue>) -> CanonValue {
        self.0.set(xs).unwrap()
    }
    fn seq(&self, xs: Vec<CanonValue>) -> CanonValue {
        self.0.seq(xs).unwrap()
    }
    fn rec(&self, fs: Vec<(&str, CanonValue)>) -> CanonValue {
        let fs = fs
            .into_iter()
            .map(|(n, x)| (self.0.names().name(n), x))
            .collect();
        self.0.record(fs).unwrap()
    }
    fn fun(&self, kv: Vec<(CanonValue, CanonValue)>) -> CanonValue {
        self.0.function(kv).unwrap()
    }
}

/// Values of sizes 0 to 3 in every representation: sets, tuples, records on names and on
/// strings that are no names, and functions keyed by integers off `1..n`, by untyped and
/// typed model values, and nested
fn matrix(v: &V<'_>) -> Vec<CanonValue> {
    let mut xs = vec![
        v.0.bool(false),
        v.0.bool(true),
        v.int(-1),
        v.int(0),
        v.int(2),
        v.str("a"),
        v.str("node-1"),
        v.model("m"),
        v.model("n"),
        v.model("a_1"),
        v.model("a_2"),
        v.model("b_1"),
    ];
    for n in 0..=3 {
        let ints: Vec<CanonValue> = (0..n).map(|i| v.int(i)).collect();
        xs.push(v.set(ints.clone()));
        xs.push(v.seq(ints.clone()));
        xs.push(v.set((0..n).map(|i| v.str(["z", "a", "b"][i as usize])).collect()));
        xs.push(v.seq((0..n).map(|i| v.str(["z", "a", "b"][i as usize])).collect()));
        // functions off 1..n: keyed from 0, or by every other integer
        xs.push(v.fun((0..n).map(|i| (v.int(i), v.int(i * 10))).collect()));
        xs.push(v.fun((0..n).map(|i| (v.int(2 * i + 3), v.int(i))).collect()));
        // keyed by untyped and by typed model values
        xs.push(
            v.fun(
                (0..n)
                    .map(|i| (v.model(["m", "n", "y"][i as usize]), v.int(i)))
                    .collect(),
            ),
        );
        xs.push(
            v.fun(
                (0..n)
                    .map(|i| (v.model(["a_1", "a_2", "a_3"][i as usize]), v.int(i)))
                    .collect(),
            ),
        );
        // records on names and on strings that are not
        xs.push(
            v.fun(
                (0..n)
                    .map(|i| (v.str(["z", "a", "b"][i as usize]), v.int(i)))
                    .collect(),
            ),
        );
        xs.push(
            v.fun(
                (0..n)
                    .map(|i| (v.str(["node-1", "a", "z"][i as usize]), v.int(i)))
                    .collect(),
            ),
        );
        // nested
        xs.push(v.set((0..n).map(|i| v.seq(vec![v.int(i)])).collect()));
        xs.push(v.seq((0..n).map(|i| v.set(vec![v.int(i)])).collect()));
    }
    xs.dedup();
    xs
}

/// Every order of `xs`
fn permutations<T: Clone>(xs: &[T]) -> Vec<Vec<T>> {
    if xs.len() <= 1 {
        return vec![xs.to_vec()];
    }
    let mut out = Vec::new();
    for i in 0..xs.len() {
        let mut rest = xs.to_vec();
        let x = rest.remove(i);
        for mut p in permutations(&rest) {
            p.insert(0, x.clone());
            out.push(p);
        }
    }
    out
}

#[test]
fn order_is_total_and_consistent_on_every_proven_pair() {
    let t = tree();
    let v = V(&t);
    let xs = matrix(&v);
    let (mut answered, mut declined) = (0, 0);
    for x in &xs {
        for y in &xs {
            match (t.cmp(x, y), t.cmp(y, x)) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a, b.reverse(), "{x} vs {y}");
                    // equality under the proof is identity of the values
                    assert_eq!(t.eq(x, y), Ok(x == y), "{x} = {y}");
                    assert_eq!(a == Ordering::Equal, x == y, "{x} vs {y}");
                    answered += 1;
                }
                (Err(_), Err(_)) => {
                    assert!(t.eq(x, y).is_err() && t.eq(y, x).is_err(), "{x} = {y}");
                    declined += 1;
                }
                (a, b) => panic!("{x} vs {y}: {a:?}, but {y} vs {x}: {b:?}"),
            }
        }
    }
    // transitivity over every proven triple
    for x in &xs {
        for y in &xs {
            for z in &xs {
                if let (Ok(Ordering::Less), Ok(Ordering::Less)) = (t.cmp(x, y), t.cmp(y, z)) {
                    assert_eq!(t.cmp(x, z), Ok(Ordering::Less), "{x} < {y} < {z}");
                }
            }
        }
    }
    assert!(answered > xs.len() * 10, "only {answered} pairs answered");
    assert!(declined > xs.len() * 10, "only {declined} pairs declined");
}

#[test]
fn a_set_of_two_values_is_built_exactly_when_they_compare() {
    let t = tree();
    let v = V(&t);
    let xs = matrix(&v);
    for x in &xs {
        for y in &xs {
            match (t.cmp(x, y), t.set(vec![x.clone(), y.clone()])) {
                (Ok(o), Ok(s)) => {
                    let (lo, hi) = match o {
                        Ordering::Greater => (y, x),
                        _ => (x, y),
                    };
                    let want: Vec<&CanonValue> = match o {
                        Ordering::Equal => vec![x],
                        _ => vec![lo, hi],
                    };
                    let members = ops::set_members(&t, &s, "").unwrap();
                    assert_eq!(members.iter().collect::<Vec<_>>(), want, "{{{x}, {y}}}");
                }
                (Err(_), Err(OpError::Decline(Decline::Mixed { .. }))) => {}
                (c, s) => panic!("{x} vs {y}: {c:?}, but the set {s:?}"),
            }
        }
    }
}

#[test]
fn every_order_of_the_parts_builds_one_value() {
    let t = tree();
    let v = V(&t);
    let sets = [
        vec![v.int(3), v.int(1), v.int(2)],
        vec![v.str("b"), v.str("z"), v.str("a")],
        vec![v.model("a_2"), v.model("m"), v.model("a_1")],
        vec![
            v.seq(vec![]),
            v.seq(vec![v.int(1)]),
            v.seq(vec![v.int(0), v.int(0)]),
        ],
        vec![v.int(1), v.int(1), v.int(2)],
    ];
    for members in sets {
        let built: Vec<CanonValue> = permutations(&members)
            .into_iter()
            .map(|p| t.set(p).unwrap())
            .collect();
        assert!(built.windows(2).all(|w| w[0] == w[1]), "{built:?}");
        assert!(built.windows(2).all(|w| w[0].sort() == w[1].sort()));
    }
    let graph = vec![
        (v.model("n"), v.int(0)),
        (v.model("m"), v.str("a")),
        (v.model("y"), v.0.bool(true)),
    ];
    let built: Vec<CanonValue> = permutations(&graph)
        .into_iter()
        .map(|p| t.function(p).unwrap())
        .collect();
    assert!(built.windows(2).all(|w| w[0] == w[1]), "{built:?}");
    let fields = vec![("b", v.int(1)), ("z", v.int(2)), ("a", v.int(3))];
    let built: Vec<CanonValue> = permutations(&fields)
        .into_iter()
        .map(|p| v.rec(p))
        .collect();
    assert!(built.windows(2).all(|w| w[0] == w[1]));
    // fields sort by when each name was first met, so "z" comes first
    assert_eq!(built[0].to_string(), "[z |-> 2, a |-> 3, b |-> 1]");
}

#[test]
fn functions_take_their_one_canonical_form_and_print_as_tlc_does() {
    let t = tree();
    let v = V(&t);
    // on 1..n a sequence, on nothing the empty sequence
    let on_1_to_2 = v.fun(vec![(v.int(2), v.str("b")), (v.int(1), v.str("a"))]);
    assert_eq!(on_1_to_2, v.seq(vec![v.str("a"), v.str("b")]));
    assert_eq!(on_1_to_2.to_string(), "<<\"a\", \"b\">>");
    assert_eq!(v.fun(vec![]).to_string(), "<<>>");
    assert_eq!(v.rec(vec![]), v.seq(vec![]));
    // on names a record, printed with fields
    let on_names = v.fun(vec![(v.str("a"), v.int(1))]);
    assert_eq!(on_names, v.rec(vec![("a", v.int(1))]));
    assert_eq!(on_names.to_string(), "[a |-> 1]");
    // on a string that is no name, the function TLC prints
    let on_node = v.rec(vec![("node-1", v.int(1))]);
    assert_eq!(on_node.to_string(), "(\"node-1\" :> 1)");
    assert_eq!(
        v.rec(vec![("node-1", v.int(1)), ("a", v.int(2))])
            .to_string(),
        "(\"a\" :> 2 @@ \"node-1\" :> 1)"
    );
    // any other function, sorted by key
    let off = v.fun(vec![(v.int(5), v.int(1)), (v.int(0), v.int(2))]);
    assert_eq!(off.to_string(), "(0 :> 2 @@ 5 :> 1)");
    let typed = v.fun(vec![(v.model("a_2"), v.int(1)), (v.model("a_1"), v.int(2))]);
    assert_eq!(typed.to_string(), "(a_1 :> 2 @@ a_2 :> 1)");
}

#[test]
fn duplicate_keys_are_tlc_errors_and_repeats_count_once() {
    let t = tree();
    let v = V(&t);
    let one = v.int(1);
    assert!(matches!(
        t.function(vec![(v.int(5), one.clone()), (v.int(5), v.int(2))]),
        Err(OpError::Tlc(OpFault::DuplicateKey { .. }))
    ));
    assert_eq!(
        t.function(vec![(v.int(5), one.clone()), (v.int(5), one.clone())]),
        Ok(v.fun(vec![(v.int(5), one.clone())]))
    );
    let a = t.names().name("a");
    assert!(matches!(
        CheckedFields::new(&t, vec![(a.clone(), one.clone()), (a, v.int(2))]),
        Err(CheckError::Tlc(OpFault::DuplicateKey { .. }))
    ));
}

#[test]
fn an_untyped_model_value_never_erases_a_constraint() {
    let t = tree();
    let v = V(&t);
    // {Z, Y, 1, A, B, C, D, E, Ff} with Z, Y untyped and A .. Ff typed: Y compares with every
    // member, but 1 and the typed model values do not compare with each other
    let mut members = vec![v.model("z"), v.model("y"), v.int(1)];
    members.extend(["a_1", "a_2", "a_3", "a_4", "a_5", "a_6"].map(|n| v.model(n)));
    for p in [members.clone(), members.iter().rev().cloned().collect()] {
        assert!(matches!(
            t.set(p),
            Err(OpError::Decline(Decline::Mixed { .. }))
        ));
    }
    // without the integer they join
    members.remove(2);
    assert_eq!(t.set(members).unwrap().to_string().matches(", ").count(), 7);
    // and an untyped value as a key of a function keyed by typed ones
    let f = v.fun(vec![(v.model("m"), v.int(0)), (v.model("a_1"), v.int(1))]);
    assert!(matches!(
        t.function(vec![
            (v.model("m"), v.int(0)),
            (v.int(3), v.int(1)),
            (v.model("a_1"), v.int(2))
        ]),
        Err(OpError::Decline(Decline::Mixed { .. }))
    ));
    assert_eq!(
        ops::apply::<_, OpError>(&t, &f, &v.model("a_1")),
        Ok(v.int(1))
    );
    // applying an untyped value outside the domain is TLC's error, applying an integer is
    // declined
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &f, &v.model("n")),
        Err(OpError::Tlc(OpFault::NotInDomain { .. }))
    ));
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &f, &v.int(3)),
        Err(OpError::Decline(Decline::Incomparable { .. }))
    ));
}

#[test]
fn tuples_records_and_other_functions_stay_apart_but_join_the_empty_function() {
    let t = tree();
    let v = V(&t);
    let tup = v.seq(vec![v.int(1), v.int(2)]);
    let rec = v.rec(vec![("a", v.int(1))]);
    let fun = v.fun(vec![(v.int(0), v.int(1)), (v.int(1), v.int(2))]);
    let empty = v.seq(vec![]);
    for (x, y) in [(&tup, &rec), (&tup, &fun), (&rec, &fun)] {
        assert!(
            matches!(t.eq(x, y), Err(Decline::Incomparable { .. })),
            "{x} = {y}"
        );
        assert!(
            matches!(t.eq(y, x), Err(Decline::Incomparable { .. })),
            "{y} = {x}"
        );
    }
    for x in [&tup, &rec, &fun] {
        assert_eq!(t.eq(x, &empty), Ok(false));
        assert_eq!(t.eq(&empty, x), Ok(false));
        assert!(t.set(vec![x.clone(), empty.clone()]).is_ok());
    }
    // tuples of other lengths, and records on other fields, compare
    assert_eq!(t.cmp(&tup, &v.seq(vec![v.int(9)])), Ok(Ordering::Greater));
    assert_eq!(t.eq(&rec, &v.rec(vec![("b", v.str("a"))])), Ok(false));
    // but tuples of one length whose later elements do not compare do not
    assert!(
        t.set(vec![
            v.seq(vec![v.int(0), v.str("a")]),
            v.seq(vec![v.int(1), v.0.bool(true)]),
        ])
        .is_err()
    );
}

#[test]
fn stored_layouts_are_checked_not_trusted() {
    let t = tree();
    let v = V(&t);
    let (one, two) = (v.int(1), v.int(2));
    // a set as a store lists it must be strictly in TLC's order
    assert!(CheckedSet::sorted(&t, vec![one.clone(), two.clone()]).is_ok());
    for members in [
        vec![two.clone(), one.clone()],
        vec![one.clone(), one.clone()],
    ] {
        assert!(matches!(
            CheckedSet::sorted(&t, members),
            Err(Decline::Layout(_))
        ));
    }
    // and of one sort, whatever the order
    assert!(matches!(
        CheckedSet::sorted(&t, vec![one.clone(), v.str("a")]),
        Err(Decline::Mixed { .. })
    ));
    // a graph on 1..n is a sequence, on strings a record, and empty is <<>>
    for graph in [
        vec![(one.clone(), two.clone())],
        vec![(v.str("a"), one.clone())],
        vec![],
    ] {
        assert!(matches!(
            CheckedGraph::sorted(&t, graph),
            Err(Decline::Layout(_))
        ));
    }
    assert!(matches!(
        CheckedGraph::sorted(
            &t,
            vec![(two.clone(), one.clone()), (v.int(0), one.clone())]
        ),
        Err(Decline::Layout(_))
    ));
    // fields strictly by name, and at least one
    let (a, z) = (t.names().name("a"), t.names().name("z"));
    assert!(
        CheckedFields::sorted(&t, vec![(z.clone(), one.clone()), (a.clone(), one.clone())]).is_ok()
    );
    assert!(matches!(
        CheckedFields::sorted(&t, vec![(a, one.clone()), (z, one.clone())]),
        Err(Decline::Layout(_))
    ));
    assert!(matches!(
        CheckedFields::sorted(&t, vec![]),
        Err(Decline::Layout(_))
    ));
}

#[test]
fn parts_and_names_of_another_store_are_declined() {
    let t = tree();
    let other = tree();
    let v = V(&t);
    let w = V(&other);
    // a name of another table, even with the same text and rank
    assert!(matches!(
        t.str(other.names().name("a")),
        Err(Decline::NameOrder(_))
    ));
    assert!(matches!(
        t.record(vec![(other.names().name("a"), v.int(1))]),
        Err(OpError::Decline(Decline::NameOrder(_)))
    ));
    // a value of another tree
    let foreign = w.set(vec![w.int(1)]);
    assert!(matches!(
        t.set(vec![foreign.clone()]),
        Err(OpError::Decline(Decline::Layout(_)))
    ));
    assert!(t.cmp(&v.set(vec![v.int(1)]), &foreign).is_err());
    // values of two trees are not one value, though they print alike
    assert_ne!(v.set(vec![v.int(1)]), foreign);
    assert_eq!(v.set(vec![v.int(1)]).to_string(), foreign.to_string());
}

#[test]
fn a_name_table_keeps_ranks_fixed() {
    let names = NameTable::new(["b", "a"]);
    assert_eq!(names.name("a").rank(), 1);
    // a name another order ranks may take a free rank, but not one held or past a made one
    assert!(names.ranked("c", 5).is_ok());
    assert!(matches!(names.ranked("d", 1), Err(Decline::NameOrder(_))));
    assert!(matches!(names.ranked("a", 0), Err(Decline::NameOrder(_))));
    assert_eq!(names.ranked("a", 1).map(|n| n.rank()), Ok(1));
    let made = names.name("e");
    assert_eq!(made.rank(), 6);
    assert!(names.ranked("f", 3).is_ok());
    assert!(matches!(names.ranked("g", 7), Err(Decline::NameOrder(_))));
}
