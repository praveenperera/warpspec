//! Canonical values over owned trees: every compound value comes from a checked collection,
//! comparison answers only for proven-comparable pairs, and the two agree for every pair of a
//! matrix of values of sizes 0 to 3 in every representation

use std::cmp::Ordering;

use warpspec_value::canon::{
    CanonValue, CheckError, CheckedFields, CheckedGraph, CheckedSet, Decline, Held, NameTable,
    OpError, OpFault, Told, Tree, cmp, eq, ops,
};

/// What holds where TLC has listed every set, whatever class it keeps a function in
const LISTED: Held = Held {
    unlisted: false,
    disordered: false,
    intervals: false,
    ..Held::ANY
};

/// What holds where every function on `1..n` is also a tuple and every other one on strings
/// a record
const WRITTEN: Held = Held {
    functions_on_strings: false,
    functions_on_indices: false,
    ..LISTED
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
                // one receiver converts the other value first and may fail to
                (Ok(o), Err(_)) | (Err(_), Ok(o)) => {
                    assert_ne!(o, Ordering::Equal, "{x} vs {y}");
                }
            }
        }
    }
    // one order agrees with every comparison TLC answers, which makes each sort end in it
    let listed = t.listed(&xs);
    for (i, x) in listed.iter().enumerate() {
        for y in &listed[i + 1..] {
            assert!(
                matches!(t.cmp(x, y), Ok(Ordering::Less) | Err(_)),
                "{x} vs {y}"
            );
            assert!(
                matches!(t.cmp(y, x), Ok(Ordering::Greater) | Err(_)),
                "{y} vs {x}"
            );
        }
    }
    // transitivity over every triple TLC compares
    for x in &xs {
        for y in &xs {
            for z in &xs {
                if let (Ok(Ordering::Less), Ok(Ordering::Less)) = (t.cmp(x, y), t.cmp(y, z)) {
                    assert!(
                        matches!(t.cmp(x, z), Ok(Ordering::Less) | Err(_)),
                        "{x} < {y} < {z}"
                    );
                }
            }
        }
    }
    assert!(answered > xs.len() * 10, "only {answered} pairs answered");
    assert!(declined > xs.len() * 10, "only {declined} pairs declined");
}

#[test]
fn a_set_of_two_values_is_sorted_exactly_when_they_compare() {
    let t = tree();
    let v = V(&t);
    let xs = matrix(&v);
    for x in &xs {
        for y in &xs {
            // a sort lists every set it compares
            let listed = Told::new(&t, LISTED);
            // and inserts the second member written by comparing it with the first
            match (cmp(&listed, y, x), t.set(vec![x.clone(), y.clone()])) {
                (Ok(o), Ok(s)) => {
                    let want: Vec<&CanonValue> = match o {
                        Ordering::Equal => vec![x],
                        Ordering::Greater => vec![x, y],
                        Ordering::Less => vec![y, x],
                    };
                    let members = ops::set_members(&t, &s, "").unwrap();
                    assert_eq!(members.iter().collect::<Vec<_>>(), want, "{{{x}, {y}}}");
                }
                // a set TLC fails to sort is a value, and no error before it is sorted
                (Err(CheckError::Tlc(_)), Ok(s)) => assert!(
                    matches!(ops::cardinality(&t, &s), Err(OpFault::Unsorted { .. })),
                    "{{{x}, {y}}}"
                ),
                (Err(CheckError::Decline(_)), Err(OpError::Decline(Decline::Mixed { .. }))) => {}
                (c, s) => panic!("{y} vs {x}: {c:?}, but the set {s:?}"),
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
fn a_function_is_not_equal_to_itself_where_a_key_cannot_be_sorted() {
    let t = tree();
    let v = V(&t);
    let mixed = v.set(vec![v.int(1), v.0.bool(true)]);
    for key in [mixed.clone(), v.seq(vec![mixed.clone()])] {
        let f = v.fun(vec![(key, v.int(1))]);
        assert!(matches!(eq(&t, &f, &f), Err(CheckError::Tlc(_))));
    }
    let sorted = v.set(vec![v.int(1), v.int(2)]);
    let f = v.fun(vec![(sorted, v.int(1))]);
    assert!(eq(&t, &f, &f).unwrap());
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
        let set = t.set(p).unwrap();
        assert!(matches!(
            ops::cardinality(&t, &set),
            Err(OpFault::Unsorted { .. })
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
    // applying an untyped value outside the domain is TLC's error. Applying an integer passes
    // `m`, which differs from it, and fails at `a_1` wherever TLC holds that key
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &f, &v.model("n")),
        Err(OpError::Tlc(OpFault::NotInDomain { .. }))
    ));
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &f, &v.int(3)),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
    // the same without TLC's message
    assert_eq!(
        ops::applied::<_, OpError>(&t, &f, &v.model("a_1")),
        Ok(Some(v.int(1)))
    );
    assert_eq!(ops::applied::<_, OpError>(&t, &f, &v.model("n")), Ok(None));
    assert!(matches!(
        ops::applied::<_, OpError>(&t, &f, &v.int(3)),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
}

#[test]
fn tuples_records_and_other_functions_stay_apart_and_only_records_from_the_empty_function() {
    let t = tree();
    let v = V(&t);
    let tup = v.seq(vec![v.int(1), v.int(2)]);
    let rec = v.rec(vec![("a", v.int(1))]);
    let fun = v.fun(vec![(v.int(0), v.int(1)), (v.int(1), v.int(2))]);
    let empty = v.seq(vec![]);
    // TLC converts the other value to a record where a record is the receiver, and to a tuple
    // or to a listed function otherwise. Only the first can fail on these sizes
    let written = Told::new(&t, WRITTEN);
    for (x, y) in [(&tup, &rec), (&tup, &fun), (&fun, &rec), (&fun, &tup)] {
        assert_eq!(eq(&written, x, y), Ok(false), "{x} = {y}");
    }
    for y in [&tup, &fun] {
        assert!(
            matches!(
                eq(&written, &rec, y),
                Err(CheckError::Tlc(OpFault::KindClash { .. }))
            ),
            "{rec} = {y}"
        );
        // as a function on strings it is no record, and answers
        assert!(
            matches!(
                t.eq(&rec, y),
                Err(CheckError::Decline(Decline::Incomparable { .. }))
            ),
            "{rec} = {y}"
        );
    }
    for x in [&tup, &fun] {
        assert_eq!(t.eq(x, &empty), Ok(false));
        assert_eq!(t.eq(&empty, x), Ok(false));
        assert!(t.set(vec![x.clone(), empty.clone()]).is_ok());
    }
    // TLC finds a record unequal to `<<>>` but raises an error against `[i \in 1..0 |-> e]`,
    // which is the same canonical value. With the empty one the receiver it is FALSE
    assert!(matches!(
        t.eq(&rec, &empty),
        Err(CheckError::Decline(Decline::Incomparable { .. }))
    ));
    assert_eq!(t.eq(&empty, &rec), Ok(false));
    let tuple = Told::new(
        &t,
        Held {
            tuples: true,
            records: true,
            ..Held::NONE
        },
    );
    assert_eq!(eq(&tuple, &rec, &empty), Ok(false));
    assert!(t.set(vec![empty.clone(), rec.clone()]).is_err());
    // tuples of other lengths, and records on other fields, compare
    assert_eq!(t.cmp(&tup, &v.seq(vec![v.int(9)])), Ok(Ordering::Greater));
    assert_eq!(t.eq(&rec, &v.rec(vec![("b", v.str("a"))])), Ok(false));
    // and tuples of one length up to the first element that differs
    let apart = [
        v.seq(vec![v.int(0), v.str("a")]),
        v.seq(vec![v.int(1), v.0.bool(true)]),
    ];
    assert_eq!(t.cmp(&apart[0], &apart[1]), Ok(Ordering::Less));
    let set = t.set(apart.to_vec()).unwrap();
    assert_eq!(ops::cardinality(&t, &set), Ok(2));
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
    // and one TLC fails to sort is not held as one it does
    assert!(CheckedSet::unsorted(&t, vec![v.str("a"), one.clone()]).is_ok());
    assert!(CheckedSet::unsorted(&t, vec![one.clone(), two.clone()]).is_err());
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

/// Booleans, integers, strings, sets and functions compare only within their kind, so a
/// comparison across two kinds is TLC's error whichever is the receiver (checked against
/// tla2tools.jar: `1 = "a"`, `"a" = 1`, `FALSE = 0`, `<<>> = 0`, `0 = {}`, `[a |-> 1] = 1`,
/// `"ab" = <<"a", "b">>`, `{} = <<>>`, `<<1>> = {1}`, `{1} = [a |-> 1]`)
#[test]
fn kinds_tlc_never_compares_are_its_error_whichever_is_the_receiver() {
    let t = tree();
    let v = V(&t);
    let clash = |x: &CanonValue, y: &CanonValue| {
        for (a, b) in [(x, y), (y, x)] {
            for got in [t.eq(a, b).map(|_| ()), t.cmp(a, b).map(|_| ())] {
                assert!(
                    matches!(got, Err(CheckError::Tlc(OpFault::KindClash { .. }))),
                    "{a} vs {b}: {got:?}"
                );
            }
        }
    };
    let (one, a, fls) = (v.int(1), v.str("a"), t.bool(false));
    let empty_seq = v.seq(vec![]);
    let empty_set = v.set(vec![]);
    for (x, y) in [
        (&one, &a),
        (&fls, &v.int(0)),
        (&empty_seq, &v.int(0)),
        (&v.int(0), &empty_set),
        (&v.rec(vec![("a", v.int(1))]), &one),
        (&v.str("ab"), &v.seq(vec![v.str("a"), v.str("b")])),
        (&fls, &empty_set),
        (&empty_set, &empty_seq),
        (&v.set(vec![v.int(1)]), &v.seq(vec![v.int(1)])),
        (&v.set(vec![v.int(1)]), &v.rec(vec![("a", v.int(1))])),
    ] {
        clash(x, y);
    }
    // an untyped model value compares with every value, a typed one only with model values
    assert_eq!(t.eq(&v.model("n"), &one), Ok(false));
    clash(&v.model("a_1"), &one);
    clash(&v.model("a_1"), &v.model("b_1"));
    // a set and a function never compare
    clash(&v.set(vec![one.clone()]), &v.seq(vec![one.clone()]));
    // a nested clash is no error: `<<1, 2>> = <<2, "a">>` is FALSE at the first element
    assert_eq!(
        t.eq(
            &v.seq(vec![v.int(1), v.int(2)]),
            &v.seq(vec![v.int(2), v.str("a")])
        ),
        Ok(false)
    );
    // TLC searches a set it has not sorted in the order written, so `1 \in {1, "a"}` is TRUE
    // while `1 \in {"a", 1}` fails
    for (members, found) in [
        (vec![one.clone(), a.clone()], true),
        (vec![a.clone(), one.clone()], false),
    ] {
        let got = ops::mem::<_, OpError>(&t, &one, &v.set(members));
        match found {
            true => assert_eq!(got, Ok(true)),
            false => assert!(matches!(got, Err(OpError::Tlc(OpFault::KindClash { .. })))),
        }
    }
    // a member of another kind is compared with one of the set's: `"a" \in {1}` fails
    assert!(matches!(
        ops::mem::<_, OpError>(&t, &a, &v.set(vec![one.clone()])),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
    // and so is a key of another kind looked up in a function: `(2 :> 1 @@ 5 :> 1)["a"]`
    let f = v.fun(vec![(v.int(2), one.clone()), (v.int(5), one.clone())]);
    for op in [
        ops::apply::<_, OpError>(&t, &f, &a),
        ops::except::<_, OpError>(&t, &f, &a, &one),
    ] {
        assert!(
            matches!(op, Err(OpError::Tlc(OpFault::KindClash { .. }))),
            "{op:?}"
        );
    }
}

/// TLC's EXCEPT fails on a tuple or record given a key of another kind, but on a function
/// with the same graph compares the key with its own: an untyped model value, which compares
/// with every key, and any key of the empty function leave that function as it is (checked
/// against tla2tools.jar: `[(1 :> 1) EXCEPT ![mv] = 2]` passes, `[<<1>> EXCEPT ![mv] = 2]`
/// fails), so those keys are declined on the canonical tuple and record
#[test]
fn except_declines_keys_whose_answer_depends_on_how_tlc_holds_the_function() {
    let t = tree();
    let v = V(&t);
    let (one, two) = (v.int(1), v.int(2));
    let tup = v.seq(vec![one.clone()]);
    let rec = v.rec(vec![("a", one.clone())]);
    let empty = v.seq(vec![]);
    for (f, x) in [
        (&tup, v.model("n")),
        (&rec, v.model("n")),
        (&empty, v.str("a")),
        (&empty, v.model("n")),
    ] {
        let got = ops::except::<_, OpError>(&t, f, &x, &two);
        assert!(
            matches!(got, Err(OpError::Decline(Decline::Identity(_)))),
            "[{f} EXCEPT ![{x}] = 2]: {got:?}"
        );
    }
    // a typed model value compares with no key, so it fails on a function with those keys too
    for f in [&tup, &rec] {
        assert!(matches!(
            ops::except::<_, OpError>(&t, f, &v.model("p_1"), &two),
            Err(OpError::Tlc(OpFault::TypeMismatch { .. }))
        ));
    }
    // every form fails on a string key of a tuple, and none on an integer outside it
    assert!(matches!(
        ops::except::<_, OpError>(&t, &tup, &v.str("a"), &two),
        Err(OpError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert_eq!(
        ops::except::<_, OpError>(&t, &empty, &one, &two),
        Ok(empty.clone())
    );
    assert_eq!(
        ops::except::<_, OpError>(&t, &tup, &one, &two),
        Ok(v.seq(vec![two.clone()]))
    );
}

/// A value, field name or collection of another store is declined before this store reads
/// its sort or rank
#[test]
fn operands_of_another_store_are_declined() {
    let (t, u) = (tree(), tree());
    let (v, w) = (V(&t), V(&u));
    let theirs = w.set(vec![w.int(1)]);
    assert!(matches!(
        ops::mem::<_, OpError>(&t, &v.int(1), &theirs),
        Err(OpError::Decline(Decline::Layout(_)))
    ));
    let their_rec = w.rec(vec![("a", w.int(1))]);
    let mine = v.rec(vec![("a", v.int(1))]);
    let their_name = u.names().name("a");
    assert!(matches!(
        ops::field::<_, OpError>(&t, &mine, &their_name),
        Err(OpError::Decline(Decline::Layout(_)))
    ));
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &their_rec, &v.str("a")),
        Err(OpError::Decline(_))
    ));
    assert!(matches!(
        CheckedFields::new(&t, vec![(their_name, v.int(1))]),
        Err(CheckError::Decline(Decline::Layout(_)))
    ));
}

/// The ranks a table takes from TLC's order stop at `i32::MAX`, leaving the ones above for the
/// names the table makes itself
#[test]
fn given_ranks_leave_room_for_made_names() {
    let names = NameTable::new(std::iter::empty());
    assert!(matches!(
        names.ranked("late", u32::MAX - 1),
        Err(Decline::NameOrder(_))
    ));
    let top = names
        .ranked("top", i32::MAX as u32)
        .expect("TLC's highest rank");
    let made = names.name("fresh");
    assert!(made.rank() > top.rank());
}

/// TLC measures and slices strings in Java's UTF-16 code units: a supplementary character
/// outside the BMP has length 2, slicing along a surrogate boundary returns the valid string,
/// and cutting inside a surrogate pair is declined rather than losing TLC's lone surrogate
#[test]
fn string_ops_follow_tlc_utf16_units() {
    let t = tree();
    let v = V(&t);
    let emoji = v.str("😀");
    let wrapped = v.str("a😀b");
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &emoji, &v.int(1)),
        Err(OpError::Tlc(OpFault::TypeMismatch {
            expected: "a function",
            ..
        }))
    ));

    assert_eq!(ops::len(&t, &emoji), Ok(2));
    assert_eq!(ops::len(&t, &wrapped), Ok(4));

    assert_eq!(ops::tail::<_, OpError>(&t, &wrapped), Ok(v.str("😀b")));
    assert!(matches!(
        ops::tail::<_, OpError>(&t, &emoji),
        Err(OpError::Decline(Decline::Refused(_)))
    ));

    assert_eq!(
        ops::subseq::<_, OpError>(&t, &emoji, 1, 2),
        Ok(emoji.clone())
    );
    assert_eq!(
        ops::subseq::<_, OpError>(&t, &wrapped, 2, 3),
        Ok(emoji.clone())
    );
    assert_eq!(ops::subseq::<_, OpError>(&t, &emoji, 2, 1), Ok(v.str("")));
    assert!(matches!(
        ops::subseq::<_, OpError>(&t, &emoji, 1, 1),
        Err(OpError::Decline(Decline::Refused(_)))
    ));
    assert!(matches!(
        ops::subseq::<_, OpError>(&t, &wrapped, 1, 2),
        Err(OpError::Decline(Decline::Refused(_)))
    ));
    assert!(matches!(
        ops::subseq::<_, OpError>(&t, &emoji, 1, 3),
        Err(OpError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Module,
            index: 3,
            len: 2,
        }))
    ));
}

/// Same-class collections of equal size whose first differing element, key, or value clashes
/// raise TLC's KindClash in either receiver order; collections of different sizes or whose
/// first differing position does not clash are unequal
#[test]
fn structural_kind_clashes_raise_only_where_tlc_always_faults() {
    let t = tree();
    let v = V(&t);

    let s_int = v.set(vec![v.int(1)]);
    let s_str = v.set(vec![v.str("a")]);
    let s_two = v.set(vec![v.int(1), v.int(2)]);
    let listed = Told::new(&t, LISTED);
    for (x, y) in [(&s_int, &s_str), (&s_str, &s_int)] {
        assert!(matches!(
            eq(&listed, x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
        assert!(matches!(
            cmp(&listed, x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
        // TLC lists either one it has yet to list, as no set it compares by parts holds 1 or "a"
        assert!(matches!(
            t.eq(x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
    }
    for (x, y, order) in [
        (&s_two, &s_str, Ordering::Greater),
        (&s_str, &s_two, Ordering::Less),
    ] {
        assert_eq!(eq(&listed, x, y), Ok(false));
        assert_eq!(cmp(&listed, x, y), Ok(order));
    }

    let f_a = v.fun(vec![
        (v.model("m1"), v.int(0)),
        (v.model("m2"), t.bool(false)),
    ]);
    let f_b = v.fun(vec![
        (v.model("m1"), t.bool(false)),
        (v.model("m2"), v.int(0)),
    ]);
    let seq_a = v.seq(vec![f_a]);
    let seq_b = v.seq(vec![f_b]);
    for (x, y) in [(&seq_a, &seq_b), (&seq_b, &seq_a)] {
        assert!(matches!(
            t.eq(x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
        assert!(matches!(
            t.cmp(x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
    }

    // TLC stops at index 0 (1 != 2) and never compares index 1 ("a" vs 0)
    let t_a = v.seq(vec![v.int(1), v.str("a")]);
    let t_b = v.seq(vec![v.int(2), v.int(0)]);
    for (x, y) in [(&t_a, &t_b), (&t_b, &t_a)] {
        assert_eq!(t.eq(x, y), Ok(false));
    }
}

/// TLC compares two sets of one size member by member and ends at the first two that differ. An
/// untyped model value differs from any other value, and two scalars of one kind never fail
#[test]
fn sets_of_one_size_differ_at_their_first_unshared_member() {
    let t = tree();
    let v = V(&t);
    let one = |x: CanonValue| v.seq(vec![x]);
    let mixed = [
        v.set(vec![v.model("m"), one(v.int(1))]),
        v.set(vec![v.model("n"), v.int(2)]),
    ];
    let tuples = v.set(vec![one(v.model("m")), one(v.int(1))]);
    let scalars = v.set(vec![v.model("m"), v.int(1)]);
    for (x, y) in [(&mixed[0], &mixed[1]), (&tuples, &scalars)] {
        assert_eq!(t.eq(x, y), Ok(false));
        assert_eq!(t.eq(y, x), Ok(false));
    }
    // the shared model value settles nothing, and the next two members are of two kinds
    let shared = v.set(vec![v.model("m"), v.int(2)]);
    assert!(matches!(
        t.eq(&mixed[0], &shared),
        Err(CheckError::Tlc(OpFault::KindClash { .. }))
    ));
    // TLC lists a set that holds 1 or a model value, and two listed sets of two sizes differ
    let larger = v.set(vec![v.int(1), v.int(2), v.model("m")]);
    let typed = v.set(vec![v.model("a_1"), v.model("a_2")]);
    for (x, y) in [(&tuples, &larger), (&larger, &tuples)] {
        assert_eq!(t.eq(x, y), Ok(false));
    }
    // a typed model value fails against a tuple
    for (x, y) in [(&tuples, &typed), (&typed, &tuples)] {
        assert!(matches!(
            t.eq(x, y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
    }
}

#[test]
fn interval_keyed_functions_decline_against_untyped_model_keys() {
    let t = tree();
    let v = V(&t);

    // [j \in 2..2 |-> 0] vs [j \in {m} |-> 0]
    let f_int_1 = v.fun(vec![(v.int(2), v.int(0))]);
    let f_model_1 = v.fun(vec![(v.model("m"), v.int(0))]);
    for (x, y) in [(&f_int_1, &f_model_1), (&f_model_1, &f_int_1)] {
        assert!(matches!(
            t.eq(x, y),
            Err(CheckError::Decline(Decline::Incomparable { .. }))
        ));
    }
    assert!(matches!(
        t.set(vec![f_int_1.clone(), f_model_1.clone()]),
        Err(OpError::Decline(Decline::Mixed { .. }))
    ));

    // {[j \in 2..3 |-> 0]} \cup {[j \in {2, m} |-> 0]}
    let f_int_2 = v.fun(vec![(v.int(2), v.int(0)), (v.int(3), v.int(0))]);
    let f_mixed_2 = v.fun(vec![(v.int(2), v.int(0)), (v.model("m"), v.int(0))]);
    let s_int_2 = t.set(vec![f_int_2.clone()]).unwrap();
    let s_mixed_2 = t.set(vec![f_mixed_2.clone()]).unwrap();
    assert!(matches!(
        ops::union::<_, OpError>(&t, &s_int_2, &s_mixed_2),
        Err(OpError::Decline(Decline::Incomparable { .. }))
    ));
    assert!(matches!(
        ops::union::<_, OpError>(&t, &s_mixed_2, &s_int_2),
        Err(OpError::Decline(Decline::Incomparable { .. }))
    ));

    // mixed domains with non-integer keys cannot be interval-backed, so they compare cleanly
    let f_mixed_other = v.fun(vec![(v.int(3), v.int(0)), (v.model("n"), v.int(0))]);
    assert_eq!(t.eq(&f_mixed_2, &f_mixed_other), Ok(false));

    // different sizes compare by size alone
    assert_eq!(t.eq(&f_int_1, &f_mixed_2), Ok(false));

    // set keys ({}, {m}, {2}) remain distinct from integer keys and join with each other
    let f_empty_set = v.fun(vec![(t.set(vec![]).unwrap(), v.int(0))]);
    let f_model_set = v.fun(vec![(t.set(vec![v.model("m")]).unwrap(), v.int(0))]);
    let f_int_set = v.fun(vec![(t.set(vec![v.int(2)]).unwrap(), v.int(0))]);
    assert!(matches!(
        t.eq(&f_int_1, &f_empty_set),
        Err(CheckError::Tlc(OpFault::KindClash { .. }))
    ));
    assert!(matches!(
        t.eq(&f_int_1, &f_model_set),
        Err(CheckError::Tlc(OpFault::KindClash { .. }))
    ));
    assert_eq!(t.eq(&f_empty_set, &f_int_set), Ok(false));
    assert_eq!(t.eq(&f_model_set, &f_int_set), Ok(false));
}

/// Probing a set or function whose members or keys have the same outer kind as the probe
/// must never inspect the container as if it were a member: non-clashing nested probes
/// answer instead of reporting a spurious `KindClash`, while true top-level kind clashes
/// still raise `OpFault::KindClash`
#[test]
fn probe_checks_member_sort_without_misreading_container_as_member() {
    let t = tree();
    let v = V(&t);

    // `{1, 2} \in {{"a"}, {"b"}}` (TLC: FALSE), `{{1}, {2}} \in {{{"a"}}}` (TLC: FALSE),
    // and `{1, 2} \in {{}, {"a"}}` (TLC: FALSE)
    let set_12 = v.set(vec![v.int(1), v.int(2)]);
    let set_a_b = v.set(vec![v.set(vec![v.str("a")]), v.set(vec![v.str("b")])]);
    let set_empty_a = v.set(vec![v.set(vec![]), v.set(vec![v.str("a")])]);
    let nested_12 = v.set(vec![v.set(vec![v.int(1)]), v.set(vec![v.int(2)])]);
    let nested_a = v.set(vec![v.set(vec![v.set(vec![v.str("a")])])]);
    for (x, s) in [
        (&set_12, &set_a_b),
        (&nested_12, &nested_a),
        (&set_12, &set_empty_a),
    ] {
        assert_eq!(
            ops::mem::<_, OpError>(&Told::new(&t, LISTED), x, s),
            Ok(false),
            "{x} \\in {s}"
        );
    }

    // `[((0 :> 10) :> "ok") EXCEPT ![(2 :> "bad")] = "z"]` (TLC: unchanged),
    // `((0 :> 10) :> "ok")[(2 :> "bad")]` (TLC: NotInDomain),
    // and `(0 :> "a") \in {(1 :> 2)}` (TLC: FALSE)
    let ok = v.str("ok");
    let z = v.str("z");
    let f_key = v.fun(vec![(v.int(0), v.int(10))]);
    let outer = v.fun(vec![(f_key, ok)]);
    let probe_key = v.fun(vec![(v.int(2), v.str("bad"))]);
    assert_eq!(
        ops::except::<_, OpError>(&t, &outer, &probe_key, &z),
        Ok(outer.clone())
    );
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &outer, &probe_key),
        Err(OpError::Tlc(OpFault::NotInDomain { .. }))
    ));
    let fun_0a = v.fun(vec![(v.int(0), v.str("a"))]);
    let set_fun_12 = v.set(vec![v.fun(vec![(v.int(1), v.int(2))])]);
    assert_eq!(ops::mem::<_, OpError>(&t, &fun_0a, &set_fun_12), Ok(false));

    // true top-level kind clashes still raise `OpFault::KindClash`
    assert!(matches!(
        ops::mem::<_, OpError>(&t, &v.int(1), &v.set(vec![v.str("a")])),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
    assert!(matches!(
        ops::mem::<_, OpError>(&t, &v.set(vec![v.int(1)]), &v.set(vec![v.int(1)])),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
    assert!(matches!(
        ops::except::<_, OpError>(&t, &outer, &v.int(1), &z),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
    assert!(matches!(
        ops::apply::<_, OpError>(&t, &outer, &v.int(1)),
        Err(OpError::Tlc(OpFault::KindClash { .. }))
    ));
}

/// TLC tests every member of one operand of `\cup`, `\cap` and `\` in the other, so a member
/// of another kind than one of the other's fails whatever order TLC holds the sets in, a model
/// value beside it or not. `\subseteq` ends at the first member outside, which may come before
/// the one that fails (checked against tla2tools.jar: `{a, 1} \cup {{}}`, `{{}} \cap {a, 1}`,
/// `{a, 1} \ {"s"}`, `{a, 1} \subseteq {a, "s"}` and `"s" \in {a, 1}` fail, and
/// `{a, 1} \subseteq {"s"}` is FALSE as TLC tests `a` first)
#[test]
fn a_member_of_another_kind_fails_every_walk_that_reaches_it() {
    let t = tree();
    let v = V(&t);
    let (a, one, text, empty) = (v.model("a"), v.int(1), v.str("s"), v.set(vec![]));
    let mixed = v.set(vec![a.clone(), one.clone()]);
    let (sets, texts) = (v.set(vec![empty.clone()]), v.set(vec![text.clone()]));
    let fails = |r: Result<CanonValue, OpError>, what: &str| {
        assert!(
            matches!(r, Err(OpError::Tlc(OpFault::KindClash { .. }))),
            "{what}: {r:?}"
        );
    };
    for (x, y) in [(&mixed, &sets), (&sets, &mixed), (&mixed, &texts)] {
        fails(ops::union(&t, x, y), "union");
        fails(ops::intersect(&t, x, y), "intersection");
        fails(ops::diff(&t, x, y), "difference");
    }
    let test = |r: Result<bool, OpError>| r.map(|b| t.bool(b));
    fails(test(ops::mem(&t, &text, &mixed)), "membership");
    assert_eq!(ops::mem::<_, OpError>(&t, &a, &mixed), Ok(true));
    let beside = v.set(vec![a.clone(), text.clone()]);
    fails(test(ops::is_subseteq(&t, &mixed, &beside)), "inclusion");
    assert_eq!(
        ops::is_subseteq::<_, OpError>(&t, &mixed, &texts),
        Ok(false)
    );
}

/// TLC's `compareTo` ends at the first difference, so two values are in order where parts of two
/// kinds come only after it, and clash where those are the first difference
#[test]
fn the_order_of_two_values_ends_at_their_first_difference() {
    let t = tree();
    let v = V(&t);
    let none = || v.set(Vec::new());
    let pair = |x: CanonValue, y: CanonValue| v.seq(vec![x, y]);
    for (x, y) in [
        (pair(v.int(1), v.int(2)), pair(v.int(2), none())),
        (pair(v.model("m"), none()), pair(v.int(1), v.int(2))),
        (v.seq(vec![none()]), pair(v.int(1), v.int(2))),
        (v.set(vec![none()]), v.set(vec![v.int(1), v.int(2)])),
        (
            v.set(vec![v.int(1), v.model("m")]),
            v.set(vec![v.seq(Vec::new()), v.model("n")]),
        ),
        (v.model("m"), none()),
    ] {
        assert_eq!(cmp(&t, &x, &y), Ok(Ordering::Less), "{x} {y}");
        assert_eq!(cmp(&t, &y, &x), Ok(Ordering::Greater), "{y} {x}");
    }
    for (x, y) in [
        (pair(v.int(1), v.int(2)), pair(v.int(1), none())),
        (v.set(vec![v.int(1)]), v.set(vec![none()])),
        (v.seq(vec![none()]), v.rec(vec![("a", v.int(1))])),
        (
            v.seq(vec![v.rec(vec![("a", v.int(1))])]),
            v.seq(vec![v.seq(vec![none()])]),
        ),
    ] {
        assert!(matches!(
            cmp(&t, &x, &y),
            Err(CheckError::Tlc(OpFault::KindClash { .. }))
        ));
    }
    // a powerset may compare by its base, which differs here as the members do (checked against
    // tla2tools.jar: `{SUBSET {1}, SUBSET {<<>>, n}}` has two members, and so has the set of the
    // two written out)
    let (x, y) = (v.set(vec![none(), v.set(vec![v.int(1)])]), none());
    let z = v.set(vec![none(), v.set(vec![v.seq(Vec::new()), v.model("n")])]);
    assert_eq!(cmp(&t, &y, &x), Ok(Ordering::Less));
    assert_eq!(cmp(&t, &x, &z), Ok(Ordering::Less));
    // `{1, 2} \X {1}` and `{1, 3} \X {"z"}` differ in the first factor, and their members clash
    let product =
        |m: i32, last: CanonValue| v.set(vec![pair(v.int(1), last.clone()), pair(v.int(m), last)]);
    assert!(matches!(
        cmp(&t, &product(2, v.int(1)), &product(3, v.str("z"))),
        Err(CheckError::Decline(Decline::Incomparable { .. }))
    ));
}

/// TLC compares two powersets, sets of functions, products or sets of records it has not listed by
/// the sets they are made of. Where those fail with the listed members, TLC fails whatever it has
/// listed. A product that differs in an earlier factor does not (checked against tla2tools.jar:
/// `({1} \X {2}) = ({1} \X {"a"})` fails, and `({1, 2} \X {1}) = ({1, 3} \X {"z"})` is FALSE,
/// where its listed members fail)
#[test]
fn sets_that_fail_by_members_and_by_parts_are_tlcs_error() {
    let t = tree();
    let v = V(&t);
    let none = || v.set(Vec::new());
    let one = |x: CanonValue| v.set(vec![x]);
    let pair = |x: CanonValue, y: CanonValue| v.seq(vec![x, y]);
    let rec = |x: CanonValue, y: CanonValue| v.rec(vec![("a", x), ("b", y)]);
    let (int, a, z) = (|i| v.int(i), || v.str("a"), || v.str("z"));
    let to = |key: CanonValue, x: CanonValue| v.fun(vec![(key, x)]);
    let powerset = |x: CanonValue| v.set(vec![none(), one(x)]);
    for (x, y) in [
        (powerset(int(1)), powerset(a())),
        (
            v.set(vec![
                none(),
                one(none()),
                one(one(int(1))),
                powerset(int(1)),
            ]),
            v.set(vec![none(), one(none()), one(one(a())), powerset(a())]),
        ),
        (one(pair(int(1), int(2))), one(pair(a(), int(2)))),
        (one(pair(int(1), int(2))), one(pair(int(1), a()))),
        (one(rec(int(1), int(2))), one(rec(int(1), a()))),
        (
            one(to(pair(int(1), int(2)), int(0))),
            one(to(pair(a(), int(2)), int(0))),
        ),
        (
            one(to(pair(int(1), int(2)), powerset(int(1)))),
            one(to(pair(int(1), int(2)), powerset(a()))),
        ),
    ] {
        for got in [cmp(&t, &x, &y).map(|_| ()), eq(&t, &x, &y).map(|_| ())] {
            assert!(
                matches!(got, Err(CheckError::Tlc(OpFault::KindClash { .. }))),
                "{x} vs {y}: {got:?}"
            );
        }
    }
    let product =
        |m: i32, last: fn(&V) -> CanonValue| vec![pair(int(1), last(&v)), pair(int(m), last(&v))];
    let (ints, strings) = (product(2, |v| v.int(1)), product(3, |v| v.str("z")));
    let keyed = |keys: &[CanonValue]| v.fun(keys.iter().map(|k| (k.clone(), int(1))).collect());
    for (x, y) in [
        (v.set(ints.clone()), v.set(strings.clone())),
        (
            v.set(vec![rec(int(1), int(1)), rec(int(2), int(1))]),
            v.set(vec![rec(int(1), z()), rec(int(3), z())]),
        ),
        (one(keyed(&ints)), one(keyed(&strings))),
        (
            v.set(vec![
                none(),
                one(ints[0].clone()),
                one(ints[1].clone()),
                v.set(ints),
            ]),
            v.set(vec![
                none(),
                one(strings[0].clone()),
                one(strings[1].clone()),
                v.set(strings),
            ]),
        ),
    ] {
        assert!(
            matches!(
                eq(&t, &x, &y),
                Err(CheckError::Decline(Decline::Incomparable { .. }))
            ),
            "{x} = {y}"
        );
        let listed = Told::new(&t, LISTED);
        assert!(
            matches!(
                eq(&listed, &x, &y),
                Err(CheckError::Tlc(OpFault::KindClash { .. }))
            ),
            "{x} = {y}"
        );
    }
}

/// TLC compares two sets of records it has not listed field by field in the order of the names, so
/// it fails on a field both have whose kinds differ before it meets one only the first has. Their
/// listed members only differ (checked against tla2tools.jar, with `b` interned first:
/// `{[b : {"bad"}, a : {1}]} # {[b : {0}, c : {1}]}` and a function on each of the two fail,
/// where `{[b |-> "bad", a |-> 1]} # {[b |-> 0, c |-> 1]}` is TRUE)
#[test]
fn sets_of_records_with_other_fields_may_fail_by_parts() {
    let t = Tree::new(NameTable::new(["b", "a", "c", "bad"]));
    let v = V(&t);
    let one = |x: CanonValue| v.set(vec![x]);
    let (bad, ok) = (
        one(v.rec(vec![("b", v.str("bad")), ("a", v.int(1))])),
        one(v.rec(vec![("b", v.int(0)), ("c", v.int(1))])),
    );
    let listed = Told::new(&t, LISTED);
    let keyed = |key: &CanonValue| v.fun(vec![(key.clone(), v.int(1))]);
    for (x, y) in [
        (bad.clone(), ok.clone()),
        (one(bad.clone()), one(ok.clone())),
        (v.seq(vec![bad.clone()]), v.seq(vec![ok.clone()])),
        (keyed(&bad), keyed(&ok)),
    ] {
        assert!(
            matches!(
                eq(&t, &x, &y),
                Err(CheckError::Decline(Decline::Incomparable { .. }))
            ),
            "{x} = {y}"
        );
        assert_eq!(eq(&listed, &x, &y), Ok(false), "{x} = {y}");
    }
    assert!(matches!(
        ops::mem::<_, OpError>(&t, &ok, &one(bad.clone())),
        Err(OpError::Decline(Decline::Incomparable { .. }))
    ));
    // `@@` asks whether a key of the right function equals one of the left
    assert!(matches!(
        ops::merge_fcn::<_, OpError>(&t, &keyed(&bad), &keyed(&ok)),
        Err(OpError::Decline(Decline::Incomparable { .. }))
    ));
    assert!(ops::merge_fcn::<_, OpError>(&listed, &keyed(&bad), &keyed(&ok)).is_ok());
    assert_eq!(ops::mem::<_, OpError>(&listed, &ok, &one(bad)), Ok(false));
    // a field of another name comes first here, so neither way reaches the kinds that differ
    let (x, y) = (
        one(v.rec(vec![("a", v.int(1)), ("bad", v.str("bad"))])),
        one(v.rec(vec![("c", v.int(1)), ("bad", v.int(0))])),
    );
    for got in [eq(&t, &x, &y), eq(&listed, &x, &y)] {
        assert_eq!(got, Ok(false), "{x} = {y}");
    }
}
