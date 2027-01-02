//! Canonical forms, TLC's order and equality, the operators and their errors, and TLC's
//! printed syntax

// each test binary uses part of the shared helpers
#[allow(dead_code)]
#[path = "support/values.rs"]
mod values;

use std::cmp::Ordering;

use values::*;
use warpspec_intern::gm::{self, Lazy};
use warpspec_intern::{
    ArenaVal, Decline, DynVal, Handle, InternArena, NameOrder, OpFault, ResourceStop, RtError,
    Snapshot,
};

fn h(a: &InternArena, v: DynVal) -> Handle {
    a.intern(&v).unwrap()
}

fn tla(a: &InternArena, v: DynVal) -> String {
    a.rt_fmt_tlc(h(a, v))
}

#[test]
fn equal_values_share_a_handle_whatever_their_construction() {
    let a = InternArena::new();
    // nested sequences
    let x = seq(vec![seq(ints(&[1, 2])), seq(vec![]), seq(ints(&[3]))]);
    assert_eq!(h(&a, x.clone()), h(&a, x.clone()));
    let inner = h(&a, seq(ints(&[1, 2])));
    let built = a
        .intern_seq(&[inner, a.empty_seq(), h(&a, seq(ints(&[3])))])
        .unwrap();
    assert_eq!(built, h(&a, x));

    // sets are sorted and deduplicated, in any input order
    assert_eq!(
        h(&a, set(ints(&[3, 1, 2, 1]))),
        h(&a, set(ints(&[1, 2, 3])))
    );
    // a set of sequences over nodes, as a member of SUBSET Seq(Node)
    let p = set(vec![
        seq(vec![m("n2"), m("n1")]),
        seq(vec![m("n1")]),
        seq(vec![]),
    ]);
    let q = set(vec![
        seq(vec![]),
        seq(vec![m("n1")]),
        seq(vec![m("n2"), m("n1")]),
        seq(vec![m("n1")]),
    ]);
    assert_eq!(h(&a, p), h(&a, q));

    // a record is the function on its field names
    let r = rec(vec![("b", int(2)), ("a", int(1))]);
    let f = func(vec![(s("a"), int(1)), (s("b"), int(2))]);
    assert_eq!(h(&a, r.clone()), h(&a, f));
    assert!(matches!(a.get(h(&a, r)), ArenaVal::Record(_)));

    // a tuple is the function on 1..n
    let t = seq(vec![s("x"), b(true)]);
    let g = func(vec![(int(2), b(true)), (int(1), s("x"))]);
    assert_eq!(h(&a, t), h(&a, g));

    // the empty record and the empty function are <<>>
    assert_eq!(h(&a, rec(vec![])), a.empty_seq());
    assert_eq!(h(&a, func(vec![])), a.empty_seq());
    assert_ne!(a.empty_seq(), a.empty_set());

    // a function on {0, 1} or {2} stays a function
    let f01 = h(&a, func(vec![(int(0), b(true)), (int(1), b(false))]));
    assert!(matches!(a.get(f01), ArenaVal::Func(_)));
    let f2 = h(&a, func(vec![(int(2), int(0))]));
    assert!(matches!(a.get(f2), ArenaVal::Func(_)));

    // a key given twice with one value counts once, with two is refused
    assert_eq!(
        h(&a, func(vec![(int(1), int(5)), (int(1), int(5))])),
        h(&a, seq(ints(&[5])))
    );
    assert!(matches!(
        a.intern(&func(vec![(int(1), int(5)), (int(1), int(6))])),
        Err(RtError::Tlc(OpFault::DuplicateKey { .. }))
    ));
    assert!(matches!(
        a.intern(&rec(vec![("a", int(1)), ("a", int(2))])),
        Err(RtError::Tlc(OpFault::DuplicateKey { .. }))
    ));

    // decoding gives the canonical form back
    let deep = seq(vec![
        set(vec![seq(vec![seq(ints(&[1]))])]),
        rec(vec![("k", func(vec![(int(7), s("v"))]))]),
    ]);
    let hd = h(&a, deep.clone());
    assert_eq!(a.decode(hd), deep);
    assert_eq!(h(&a, a.decode(hd)), hd);
}

#[test]
fn deeply_nested_values_intern_canonically() {
    let a = InternArena::new();
    // Seq(Seq(...)) 200 deep, built inside out twice
    let mut x = int(0);
    for i in 0..200 {
        x = seq(vec![x, int(i)]);
    }
    let hx = h(&a, x.clone());
    let mut y = a.intern_int(0).unwrap();
    for i in 0..200 {
        y = a.intern_seq(&[y, a.intern_int(i).unwrap()]).unwrap();
    }
    assert_eq!(hx, y);
    assert_eq!(a.decode(y), x);
    // one value per depth for the sequences, plus the integers 0..199, the Booleans and
    // the empty sequence and set
    assert_eq!(a.len(), 200 + 200 + 4);
}

#[test]
fn values_order_as_tlc_orders_them() {
    let a = InternArena::new();
    let cmp = |x: DynVal, y: DynVal| a.rt_cmp(h(&a, x), h(&a, y));
    // sets by size first, then member by member
    assert_eq!(cmp(set(ints(&[2])), set(ints(&[1, 2]))), Ok(Ordering::Less));
    assert_eq!(
        cmp(set(ints(&[1, 3])), set(ints(&[2, 3]))),
        Ok(Ordering::Less)
    );
    // sequences by length first
    assert_eq!(cmp(seq(ints(&[3])), seq(ints(&[1, 1]))), Ok(Ordering::Less));
    // records by names before values
    assert_eq!(
        cmp(rec(vec![("a", int(2))]), rec(vec![("b", int(1))])),
        Ok(Ordering::Less)
    );
    // a tuple and another function on integers compare in TLC only by converting one to the
    // other's class, which the receiver decides, so the core declines the pair
    assert!(matches!(
        cmp(seq(ints(&[5])), func(vec![(int(2), int(0))])),
        Err(RtError::Decline(Decline::Incomparable { .. }))
    ));
    // functions on other integers compare by domain size first
    assert_eq!(
        cmp(
            func(vec![(int(2), int(0))]),
            func(vec![(int(0), int(9)), (int(2), int(0))])
        ),
        Ok(Ordering::Less)
    );
    assert_eq!(cmp(b(false), b(true)), Ok(Ordering::Less));
    // strings by when each was first interned, not by content
    assert_eq!(cmp(s("zz"), s("ab")), Ok(Ordering::Less));
    assert_eq!(cmp(s("ab"), s("zz")), Ok(Ordering::Greater));
    // an untyped model value comes before anything else
    assert_eq!(cmp(m("n1"), int(-5)), Ok(Ordering::Less));
    assert_eq!(cmp(set(vec![]), m("n1")), Ok(Ordering::Greater));
    assert_eq!(cmp(m("n1"), m("n2")), Ok(Ordering::Less));

    // CHOOSE E \in SUBSET {1, 2} : 2 \in E is {2}, as in TLC
    let sub = a.rt_subset(h(&a, set(ints(&[1, 2])))).unwrap();
    let two = a.intern_int(2).unwrap();
    let chosen = a.rt_choose(sub, |e| a.rt_mem(two, e)).unwrap();
    assert_eq!(chosen, h(&a, set(ints(&[2]))));
    assert_eq!(a.rt_fmt_tlc(sub), "{{}, {1}, {2}, {1, 2}}");

    // values of two kinds are TLC's error whichever is the receiver
    for (x, y) in [
        (int(1), s("a")),
        (b(true), int(1)),
        (s("a"), set(vec![])),
        (set(vec![]), seq(vec![])),
        (set(ints(&[1])), rec(vec![("a", int(1))])),
        (set(ints(&[3])), func(vec![(int(3), int(1))])),
    ] {
        for (p, q) in [(x.clone(), y.clone()), (y, x)] {
            assert!(
                matches!(
                    cmp(p.clone(), q.clone()),
                    Err(RtError::Tlc(OpFault::KindClash { .. }))
                ),
                "{p:?} {q:?}"
            );
        }
    }
    // other values whose sorts do not join are declined: a sequence and a record, and typed
    // model values of different types or with other values
    for (x, y) in [
        (seq(ints(&[1])), rec(vec![("a", int(1))])),
        (m("a_1"), int(1)),
        (m("a_1"), m("b_1")),
    ] {
        assert!(
            matches!(cmp(x.clone(), y.clone()), Err(RtError::Decline(_))),
            "{x:?} {y:?}"
        );
    }
    assert_eq!(cmp(m("a_1"), m("a_2")), Ok(Ordering::Less));
    // a typed model value and an untyped one compare by when each name was first met
    assert_eq!(cmp(m("a_1"), m("n1")), Ok(Ordering::Greater));
    assert_eq!(cmp(m("a_1"), m("n9")), Ok(Ordering::Less));
    // and a set of members whose sorts do not join is declined as a whole
    assert!(matches!(
        a.intern(&set(vec![int(1), s("a")])),
        Err(RtError::Decline(_))
    ));
}

/// TLC orders strings, model values and record fields by when it first met each name,
/// which an arena follows when it is given that order, sorting sets, records and a
/// checkpoint's restore by it
#[test]
fn names_order_as_the_arena_is_told() {
    let a = InternArena::new().with_order(NameOrder::new(["zz", "p2", "b", "aa", "p1"]));
    // CHOOSE x \in {"aa", "zz"} : TRUE is "zz", which TLC met first
    let pair = h(&a, set(vec![s("aa"), s("zz")]));
    assert_eq!(a.rt_fmt_tlc(pair), "{\"zz\", \"aa\"}");
    assert_eq!(a.rt_choose(pair, |_| Ok(true)), Ok(h(&a, s("zz"))));
    assert_eq!(a.rt_fmt_tlc(h(&a, set(vec![m("p1"), m("p2")]))), "{p2, p1}");
    // a record's fields too, and a name the order does not list comes after the rest
    let r = h(&a, rec(vec![("aa", int(1)), ("b", int(2)), ("c", int(3))]));
    assert_eq!(a.rt_fmt_tlc(r), "[b |-> 2, aa |-> 1, c |-> 3]");
    assert_eq!(a.rt_field(r, a.str_id("aa").unwrap()), Ok(h(&a, int(1))));

    // a snapshot restores under the order it was taken in, and fails one that ranks a
    // name elsewhere
    let snap = a.export_arena();
    let order = || NameOrder::new(["zz", "p2", "b", "aa", "p1"]);
    let back = InternArena::import_arena(&snap, order()).unwrap();
    assert_eq!(back.rt_fmt_tlc(pair), "{\"zz\", \"aa\"}");
    assert!(InternArena::import_arena(&snap, NameOrder::new(["aa", "zz"])).is_err());
}

/// A name the order does not list ranks by when the arena first interns it, as TLC ranks
/// a string it builds while checking, and keeps that rank through a checkpoint
#[test]
fn new_names_order_as_first_interned() {
    let order = || NameOrder::new(["b"]);
    let a = InternArena::new().with_order(order());
    let (zz, aa) = (h(&a, s("zz9")), h(&a, s("aa9")));
    let pair = h(&a, set(vec![s("aa9"), s("zz9")]));
    assert_eq!(a.rt_choose(pair, |_| Ok(true)), Ok(zz));
    // a listed name still comes first
    let r = h(&a, rec(vec![("aa9", int(1)), ("b", int(2))]));
    assert_eq!(a.rt_fmt_tlc(r), "[b |-> 2, aa9 |-> 1]");

    let bytes = a.export_arena().to_bytes();
    let back = InternArena::import_arena(&Snapshot::from_bytes(&bytes).unwrap(), order()).unwrap();
    assert_eq!(back.rt_choose(pair, |_| Ok(true)), Ok(zz));
    assert_eq!(back.rt_cmp(zz, aa), Ok(Ordering::Less));
    // a name new after the restore comes after every name before it
    let late = back.intern(&s("a0")).unwrap();
    assert_eq!(back.rt_cmp(aa, late), Ok(Ordering::Less));
    // two names of one rank are refused
    let mut snap = a.export_arena();
    let rank = snap
        .strs
        .iter()
        .flatten()
        .find(|n| n.text == "zz9")
        .unwrap()
        .rank;
    let other = snap
        .strs
        .iter_mut()
        .flatten()
        .find(|n| n.text == "aa9")
        .unwrap();
    other.rank = rank;
    assert!(InternArena::import_arena(&snap, order()).is_err());
}

/// A function set's domain described as a product or a `SUBSET` is listed to compare it
/// with a function's domain, and a tuple bound checks the member's length
#[test]
fn function_sets_over_described_domains() {
    let a = InternArena::new();
    let fin = |v: DynVal| Lazy::Fin(h(&a, v).raw());
    let nat_seqs = || Box::new(Lazy::Seq(Box::new(Lazy::Nat)));
    // [s \in {1, 2} \X {2} |-> <<0>>] \in [({1, 2} \X {2}) -> Seq(Nat)]
    let prod = Lazy::Product(vec![fin(set(ints(&[1, 2]))), fin(set(ints(&[2])))]);
    let f = |keys: Vec<DynVal>| {
        h(
            &a,
            func(keys.into_iter().map(|k| (k, seq(ints(&[0])))).collect()),
        )
    };
    let on_prod = f(vec![seq(ints(&[1, 2])), seq(ints(&[2, 2]))]);
    let fs = Lazy::FuncSet(Box::new(prod.clone()), nat_seqs());
    assert_eq!(gm::mem_lazy(&a, on_prod.raw(), &fs), (true, true));
    // one key short of the product is not in it
    let short = f(vec![seq(ints(&[1, 2]))]);
    assert_eq!(gm::mem_lazy(&a, short.raw(), &fs), (false, true));
    // [SUBSET {1} -> Seq(Nat)]
    let sub = Lazy::FuncSet(
        Box::new(Lazy::Subset(Box::new(fin(set(ints(&[1])))))),
        nat_seqs(),
    );
    let on_sub = f(vec![set(vec![]), set(ints(&[1]))]);
    assert_eq!(gm::mem_lazy(&a, on_sub.raw(), &sub), (true, true));
    // an infinite domain is still TLC's error here
    let on_nat = Lazy::FuncSet(Box::new(Lazy::Nat), nat_seqs());
    assert_eq!(gm::mem_lazy(&a, on_sub.raw(), &on_nat), (false, false));

    // [[{1} -> {2}] -> Nat] holds [k \in [{1} -> {2}] |-> 0], and a domain of functions
    // into a two-member range is listed whole
    let one_to_two = Lazy::FuncSet(
        Box::new(fin(set(ints(&[1])))),
        Box::new(fin(set(ints(&[2])))),
    );
    let over_fns = Lazy::FuncSet(Box::new(one_to_two), Box::new(Lazy::Nat));
    let g = h(&a, func(vec![(seq(ints(&[2])), int(0))]));
    assert_eq!(gm::mem_lazy(&a, g.raw(), &over_fns), (true, true));
    let two_ranges = Lazy::FuncSet(
        Box::new(Lazy::FuncSet(
            Box::new(fin(set(ints(&[1, 2])))),
            Box::new(fin(set(ints(&[0, 1])))),
        )),
        Box::new(Lazy::Nat),
    );
    let all_four = h(
        &a,
        func(
            [[0, 0], [0, 1], [1, 0], [1, 1]]
                .iter()
                .map(|p| (seq(ints(p)), int(0)))
                .collect(),
        ),
    );
    assert_eq!(gm::mem_lazy(&a, all_four.raw(), &two_ranges), (true, true));
    assert_eq!(gm::mem_lazy(&a, g.raw(), &two_ranges), (false, true));
    // every function on {} is the one in [{} -> Nat]
    let empty_dom = Lazy::FuncSet(Box::new(fin(set(vec![]))), Box::new(Lazy::Nat));
    let on_empty = Lazy::FuncSet(Box::new(empty_dom), Box::new(Lazy::Nat));
    let g0 = h(&a, func(vec![(seq(vec![]), int(3))]));
    assert_eq!(gm::mem_lazy(&a, g0.raw(), &on_empty), (true, true));

    let triple = h(&a, seq(ints(&[1, 2, 3]))).raw();
    assert!(gm::is_tuple(&a, triple, 3));
    assert!(!gm::is_tuple(&a, triple, 2));
    assert!(!gm::is_tuple(&a, h(&a, set(ints(&[1, 2]))).raw(), 2));
}

#[test]
fn equality_follows_tlc() {
    let a = InternArena::new();
    let eq = |x: DynVal, y: DynVal| a.rt_eq(h(&a, x), h(&a, y));
    assert_eq!(eq(set(ints(&[1, 2])), set(ints(&[2, 1]))), Ok(true));
    assert_eq!(eq(int(1), int(2)), Ok(false));
    // an untyped model value differs from everything else
    assert_eq!(eq(m("n1"), int(1)), Ok(false));
    assert_eq!(eq(m("a_1"), m("n1")), Ok(false));
    // records on different fields are unequal before any value is compared
    assert_eq!(
        eq(rec(vec![("a", int(1))]), rec(vec![("b", s("x"))])),
        Ok(false)
    );
    // a scalar and a value of another kind, or same-class equal-size collections whose first
    // differing position clashes, are TLC's error whichever is the receiver
    for (x, y) in [
        (int(1), s("a")),
        (set(vec![]), int(0)),
        (set(ints(&[1])), set(vec![s("a")])),
        (seq(ints(&[1])), seq(vec![s("a")])),
    ] {
        assert!(
            matches!(
                eq(x.clone(), y.clone()),
                Err(RtError::Tlc(OpFault::KindClash { .. }))
            ),
            "{x:?} {y:?}"
        );
    }
    // any other pair whose sorts do not join is declined, even where TLC answers FALSE
    // without comparing members, as for sets of different sizes: the core proves an answer
    // only where it is TLC's whichever operand is the receiver, and leaves the rest to the
    // reference evaluator
    for (x, y) in [
        (set(ints(&[1])), set(vec![s("a"), s("b")])),
        (seq(ints(&[1, 2])), rec(vec![("a", int(1))])),
        (m("a_1"), int(1)),
        (m("a_1"), m("b_1")),
    ] {
        assert!(
            matches!(
                eq(x.clone(), y.clone()),
                Err(RtError::Decline(Decline::Incomparable { .. }))
            ),
            "{x:?} {y:?}"
        );
    }
}

#[test]
fn functions_on_different_domains_are_unequal_before_values_are_compared() {
    let a = InternArena::new();
    let eq = |x: DynVal, y: DynVal| a.rt_eq(h(&a, x), h(&a, y));
    // the values at "a" do not compare, but the domains differ first, so the records'
    // sorts join and TLC's answer is proven
    assert_eq!(
        eq(
            rec(vec![("a", int(1)), ("b", int(0))]),
            rec(vec![("a", s("bad")), ("c", int(0))])
        ),
        Ok(false)
    );
    // a sequence and a function on other integers: TLC answers FALSE either way, but which
    // object is the receiver can decide it for other keys, so the core declines the pair
    assert!(matches!(
        eq(
            seq(vec![s("x"), int(3)]),
            func(vec![(int(1), int(1)), (int(3), int(3))])
        ),
        Err(RtError::Decline(_))
    ));
    // on one domain, values whose kinds clash raise TLC's error whichever is the receiver
    assert!(matches!(
        eq(rec(vec![("a", int(1))]), rec(vec![("a", s("bad"))])),
        Err(RtError::Tlc(OpFault::KindClash { .. }))
    ));
}

#[test]
fn strings_are_sequences_to_len_tail_subseq_and_concat() {
    let a = InternArena::new();
    let st = |x: &str| a.intern_str(x).unwrap();
    assert_eq!(a.rt_len(st("abc")), Ok(3));
    assert_eq!(a.rt_len(st("")), Ok(0));
    assert_eq!(a.rt_tail(st("abc")), Ok(st("bc")));
    // the tail of a one-character string is the empty string, not <<>>
    assert_eq!(a.rt_tail(st("a")), Ok(st("")));
    assert_eq!(
        a.rt_tail(st("")),
        Err(RtError::Tlc(OpFault::EmptySeq { op: "Tail" }))
    );
    assert_eq!(a.rt_subseq(st("abc"), 2, 3), Ok(st("bc")));
    assert_eq!(a.rt_subseq(st("abc"), 3, 2), Ok(st("")));
    assert_eq!(
        a.rt_subseq(st("abc"), 2, 4),
        Err(RtError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Module,
            index: 4,
            len: 3,
        }))
    );
    assert_eq!(a.rt_concat(st("ab"), st("cd")), Ok(st("abcd")));
    // as in TLC, Head, Append, indexing and mixing a string with a sequence are errors
    let one = a.intern_int(1).unwrap();
    let s1 = h(&a, seq(ints(&[1])));
    assert!(matches!(
        a.rt_head(st("abc")),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_append(st("ab"), one),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_index(st("ab"), 1),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_concat(st("ab"), s1),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_concat(s1, st("ab")),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
}

#[test]
fn a_collection_of_members_that_do_not_all_compare_is_declined() {
    let a = InternArena::new();
    // the untyped z compares with every member, but a_1 and 1 do not compare, so no order of
    // the set is proven TLC's: the set is declined rather than sorted by a search that might
    // skip the pair TLC compares
    let mixed = vec![m("a_1"), m("a_2"), m("z"), int(1), int(2), int(3)];
    assert!(matches!(
        a.intern(&set(mixed.clone())),
        Err(RtError::Decline(Decline::Mixed { .. }))
    ));
    assert!(matches!(
        a.intern(&func(
            mixed
                .iter()
                .cloned()
                .zip(ints(&[10, 20, 30, 40, 50, 60]))
                .collect(),
        )),
        Err(RtError::Decline(Decline::Mixed { .. }))
    ));
    // typed model values of one type with an untyped one join, so membership is proven
    let models = h(&a, set(vec![m("a_1"), m("a_2"), m("z")]));
    assert_eq!(a.rt_mem(h(&a, m("a_2")), models), Ok(true));
    assert_eq!(a.rt_mem(h(&a, m("a_3")), models), Ok(false));
    assert_eq!(a.rt_mem(h(&a, m("y")), models), Ok(false));
    // an integer does not join a typed model value, so testing it is declined
    assert!(matches!(
        a.rt_mem(h(&a, int(1)), models),
        Err(RtError::Decline(Decline::Incomparable { .. }))
    ));
    let sub = h(&a, set(vec![m("a_1"), m("z")]));
    assert_eq!(a.rt_is_subseteq(sub, models), Ok(true));
}

#[test]
fn dot_access_applies_any_function_to_the_field_name() {
    let a = InternArena::new();
    let f = h(&a, func(vec![(m("Z"), int(0)), (s("a"), int(1))]));
    let name = |x: &str| a.str_id(x).unwrap();
    assert_eq!(a.rt_field(f, name("a")), a.intern_int(1));
    assert!(matches!(
        a.rt_field(f, name("b")),
        Err(RtError::Tlc(OpFault::NotInDomain { .. }))
    ));
    let r = h(&a, rec(vec![("a", int(7))]));
    assert_eq!(a.rt_field(r, name("a")), a.intern_int(7));
    assert!(matches!(
        a.rt_field(r, name("b")),
        Err(RtError::Tlc(OpFault::NotInDomain { .. }))
    ));
    // a sequence takes only integers, and an integer is not a function
    let s1 = h(&a, seq(ints(&[1])));
    assert!(matches!(
        a.rt_field(s1, name("a")),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_field(a.intern_int(1).unwrap(), name("a")),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
}

#[test]
fn dot_access_on_a_full_arena_reports_the_receiver() {
    let a = InternArena::with_config(warpspec_intern::ArenaConfig {
        shard_bits: 0,
        shard_capacity: 4,
    });
    // FALSE, TRUE, <<>> and {} fill it; the field name is a string, not yet a value
    let name = a.str_id("a").unwrap();
    assert!(matches!(
        a.rt_field(a.empty_seq(), name),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_field(a.empty_set(), name),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
}

#[test]
fn sequence_operators() {
    let a = InternArena::new();
    let s123 = h(&a, seq(ints(&[1, 2, 3])));
    let e = a.empty_seq();
    let one = a.intern_int(1).unwrap();
    assert_eq!(a.rt_len(s123), Ok(3));
    assert_eq!(a.rt_len(e), Ok(0));
    assert_eq!(a.rt_head(s123), Ok(one));
    assert_eq!(a.rt_tail(s123), Ok(h(&a, seq(ints(&[2, 3])))));
    assert_eq!(a.rt_tail(h(&a, seq(ints(&[9])))), Ok(e));
    assert_eq!(a.rt_append(e, one), Ok(h(&a, seq(ints(&[1])))));
    assert_eq!(
        a.rt_concat(s123, h(&a, seq(ints(&[4])))),
        Ok(h(&a, seq(ints(&[1, 2, 3, 4]))))
    );
    assert_eq!(a.rt_concat(e, s123), Ok(s123));
    assert_eq!(a.rt_subseq(s123, 2, 3), Ok(h(&a, seq(ints(&[2, 3])))));
    assert_eq!(a.rt_subseq(s123, 3, 2), Ok(e));
    assert_eq!(a.rt_subseq(s123, 1, 3), Ok(s123));
    assert_eq!(
        a.rt_subseq(s123, 0, 1),
        Err(RtError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Module,
            index: 0,
            len: 3,
        }))
    );
    assert_eq!(
        a.rt_subseq(s123, 2, 4),
        Err(RtError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Module,
            index: 4,
            len: 3,
        }))
    );
    assert_eq!(a.rt_index(s123, 2), Ok(a.intern_int(2).unwrap()));
    assert_eq!(
        a.rt_index(s123, 0),
        Err(RtError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Core,
            index: 0,
            len: 3,
        }))
    );
    assert_eq!(
        a.rt_index(s123, 4),
        Err(RtError::Tlc(OpFault::IndexOutOfBounds {
            class: warpspec_value::canon::OpErrorClass::Core,
            index: 4,
            len: 3,
        }))
    );
    assert_eq!(
        a.rt_head(e),
        Err(RtError::Tlc(OpFault::EmptySeq { op: "Head" }))
    );
    assert_eq!(
        a.rt_tail(e),
        Err(RtError::Tlc(OpFault::EmptySeq { op: "Tail" }))
    );
    let odd = a
        .rt_select_seq(s123, |x| Ok(a.rt_int(x)? % 2 == 1))
        .unwrap();
    assert_eq!(odd, h(&a, seq(ints(&[1, 3]))));
    // a record or set is not a sequence
    let r = h(&a, rec(vec![("a", int(1))]));
    assert!(matches!(
        a.rt_len(r),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_append(a.empty_set(), one),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
}

#[test]
fn set_operators() {
    let a = InternArena::new();
    let x = h(&a, set(ints(&[1, 2, 3])));
    let y = h(&a, set(ints(&[2, 3, 4])));
    let i = |n| a.intern_int(n).unwrap();
    assert_eq!(a.rt_mem(i(2), x), Ok(true));
    assert_eq!(a.rt_mem(i(4), x), Ok(false));
    assert_eq!(a.rt_union(x, y), Ok(h(&a, set(ints(&[1, 2, 3, 4])))));
    assert_eq!(a.rt_intersect(x, y), Ok(h(&a, set(ints(&[2, 3])))));
    assert_eq!(a.rt_diff(x, y), Ok(h(&a, set(ints(&[1])))));
    assert_eq!(a.rt_diff(x, a.empty_set()), Ok(x));
    assert_eq!(a.rt_cardinality(x), Ok(3));
    assert_eq!(a.rt_is_subseteq(h(&a, set(ints(&[2, 3]))), x), Ok(true));
    assert_eq!(a.rt_is_subseteq(y, x), Ok(false));
    assert_eq!(a.rt_is_subseteq(a.empty_set(), x), Ok(true));
    // TLC fails on whichever member it tests first
    assert!(matches!(
        a.rt_is_subseteq(x, h(&a, set(vec![s("a")]))),
        Err(RtError::Tlc(OpFault::KindClash { .. }))
    ));
    let sub = a.rt_subset(x).unwrap();
    assert_eq!(a.rt_cardinality(sub), Ok(8));
    assert_eq!(
        a.rt_fmt_tlc(sub),
        "{{}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}"
    );
    // listed in TLC's order, so equal to the same set built and sorted member by member
    let sorted = a.intern_set(
        a.set_members(sub, "")
            .unwrap()
            .iter()
            .rev()
            .copied()
            .collect(),
    );
    assert_eq!(sorted, Ok(sub));
    assert_eq!(a.rt_big_union(sub), Ok(x));
    assert_eq!(a.rt_big_union(a.empty_set()), Ok(a.empty_set()));
    let even = a.rt_filter(y, |v| Ok(a.rt_int(v)? % 2 == 0)).unwrap();
    assert_eq!(even, h(&a, set(ints(&[2, 4]))));
    let parity = a
        .rt_map(x, |v| a.intern_int(i64::from(a.rt_int(v)? % 2)))
        .unwrap();
    assert_eq!(parity, h(&a, set(ints(&[0, 1]))));
    assert_eq!(a.rt_choose_min(y), Ok(i(2)));
    assert_eq!(
        a.rt_choose_min(a.empty_set()),
        Err(RtError::Tlc(OpFault::ChooseEmpty))
    );
    assert_eq!(
        a.rt_choose(x, |v| Ok(a.rt_int(v)? > 5)),
        Err(RtError::Tlc(OpFault::ChooseEmpty))
    );
    // a string in a set of integers is TLC's error: TLC compares it with a member
    let str_a = a.intern_str("a").unwrap();
    assert!(matches!(
        a.rt_mem(str_a, x),
        Err(RtError::Tlc(OpFault::KindClash { .. }))
    ));
    // SUBSET of a set too large to list
    let big = a.intern_set((0..21).map(i).collect()).unwrap();
    assert!(matches!(
        a.rt_subset(big),
        Err(RtError::Stop(ResourceStop::TooLarge { .. }))
    ));
    assert!(matches!(
        a.rt_big_union(x),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
}

#[test]
fn function_and_record_operators() {
    let a = InternArena::new();
    let i = |n| a.intern_int(n).unwrap();
    let st = |x: &str| a.intern_str(x).unwrap();
    let s3 = h(&a, seq(ints(&[10, 20, 30])));
    let r = h(&a, rec(vec![("a", int(1)), ("b", int(2))]));
    let f = h(&a, func(vec![(int(0), s("z")), (int(5), s("y"))]));
    assert_eq!(a.rt_domain(s3), Ok(h(&a, set(ints(&[1, 2, 3])))));
    assert_eq!(a.rt_domain(r), Ok(h(&a, set(vec![s("a"), s("b")]))));
    assert_eq!(a.rt_domain(f), Ok(h(&a, set(ints(&[0, 5])))));
    assert_eq!(a.rt_domain(a.empty_seq()), Ok(a.empty_set()));
    assert_eq!(a.rt_apply(s3, i(2)), Ok(i(20)));
    assert_eq!(a.rt_apply(r, st("b")), Ok(i(2)));
    assert_eq!(a.rt_apply(f, i(5)), Ok(st("y")));
    assert_eq!(a.rt_field(r, a.str_id("a").unwrap()), Ok(i(1)));
    assert!(matches!(
        a.rt_apply(s3, i(4)),
        Err(RtError::Tlc(OpFault::NotInDomain { .. }))
    ));
    assert!(matches!(
        a.rt_apply(r, st("c")),
        Err(RtError::Tlc(OpFault::NotInDomain { .. }))
    ));
    assert!(matches!(
        a.rt_apply(f, i(1)),
        Err(RtError::Tlc(OpFault::NotInDomain { .. }))
    ));
    assert!(matches!(
        a.rt_apply(s3, st("a")),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    assert!(matches!(
        a.rt_apply(r, i(1)),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));
    // TLC compares a string key with a function's integer keys and fails
    assert!(matches!(
        a.rt_apply(f, st("a")),
        Err(RtError::Tlc(OpFault::KindClash { .. }))
    ));
    assert!(matches!(
        a.rt_apply(i(1), i(1)),
        Err(RtError::Tlc(OpFault::TypeMismatch { .. }))
    ));

    assert_eq!(
        a.rt_except(s3, i(2), i(0)),
        Ok(h(&a, seq(ints(&[10, 0, 30]))))
    );
    assert_eq!(
        a.rt_except(r, st("a"), st("q")),
        Ok(h(&a, rec(vec![("a", s("q")), ("b", int(2))])))
    );
    assert_eq!(
        a.rt_except(f, i(0), st("w")),
        Ok(h(&a, func(vec![(int(0), s("w")), (int(5), s("y"))])))
    );
    // outside the domain EXCEPT leaves the function as it is
    assert_eq!(a.rt_except(s3, i(9), i(0)), Ok(s3));
    assert_eq!(a.rt_except(r, st("c"), i(0)), Ok(r));

    // @@ prefers its left operand and keeps forms canonical
    let one_a = a.rt_override(i(1), st("a")).unwrap();
    let two_b = a.rt_override(i(2), st("b")).unwrap();
    assert_eq!(
        a.rt_func_merge(one_a, two_b),
        Ok(h(&a, seq(vec![s("a"), s("b")])))
    );
    assert_eq!(
        a.rt_func_merge(
            a.rt_override(i(1), st("c")).unwrap(),
            a.rt_func_merge(one_a, two_b).unwrap()
        ),
        Ok(h(&a, seq(vec![s("c"), s("b")])))
    );
    let ra = h(&a, rec(vec![("a", int(1))]));
    let rb = h(&a, rec(vec![("b", int(2)), ("a", int(9))]));
    assert_eq!(a.rt_func_merge(ra, rb), Ok(r));
    assert_eq!(a.rt_override(st("a"), i(1)), Ok(ra));
    assert_eq!(a.rt_func_merge(a.empty_seq(), f), Ok(f));
    // a record and a function on integers do not merge: their keys' sorts do not join
    assert!(matches!(a.rt_func_merge(r, s3), Err(RtError::Decline(_))));
}

#[test]
fn integers_are_32_bit() {
    let a = InternArena::new();
    assert_eq!(
        a.rt_int(a.intern_int(i64::from(i32::MAX)).unwrap()),
        Ok(i32::MAX)
    );
    assert!(matches!(
        a.intern_int(1 << 31),
        Err(RtError::Tlc(OpFault::IntOverflow { .. }))
    ));
    assert!(matches!(
        a.intern_int(-(1 << 31) - 1),
        Err(RtError::Tlc(OpFault::IntOverflow { .. }))
    ));
    let max = a.intern_int(i64::from(i32::MAX)).unwrap();
    let one = a.intern_int(1).unwrap();
    let min = a.intern_int(i64::from(i32::MIN)).unwrap();
    assert!(matches!(
        a.rt_add(max, one),
        Err(RtError::Tlc(OpFault::IntOverflow { .. }))
    ));
    assert!(matches!(
        a.rt_sub(min, one),
        Err(RtError::Tlc(OpFault::IntOverflow { .. }))
    ));
    assert!(matches!(
        a.rt_mul(max, max),
        Err(RtError::Tlc(OpFault::IntOverflow { .. }))
    ));
    assert_eq!(a.rt_sub(max, one), a.intern_int(i64::from(i32::MAX) - 1));
}

#[test]
fn values_print_as_tlc_prints_them() {
    let a = InternArena::new();
    assert_eq!(tla(&a, b(true)), "TRUE");
    assert_eq!(tla(&a, int(-3)), "-3");
    assert_eq!(tla(&a, s("a\"b\\c\n\t\r\x0c")), r#""a\"b\\c\n\t\r\f""#);
    assert_eq!(tla(&a, m("n1")), "n1");
    assert_eq!(tla(&a, set(vec![])), "{}");
    assert_eq!(tla(&a, seq(vec![])), "<<>>");
    assert_eq!(tla(&a, rec(vec![])), "<<>>");
    assert_eq!(tla(&a, set(ints(&[3, 1, 2]))), "{1, 2, 3}");
    assert_eq!(
        tla(&a, seq(vec![int(1), seq(ints(&[2, 3])), s("x")])),
        r#"<<1, <<2, 3>>, "x">>"#
    );
    assert_eq!(
        tla(&a, rec(vec![("b", s("x")), ("a", int(1))])),
        r#"[b |-> "x", a |-> 1]"#
    );
    // a field that is not a name prints the record as a function
    assert_eq!(tla(&a, rec(vec![("node-1", int(1))])), r#"("node-1" :> 1)"#);
    assert_eq!(
        tla(&a, func(vec![(int(1), b(false)), (int(0), b(true))])),
        "(0 :> TRUE @@ 1 :> FALSE)"
    );
    assert_eq!(
        tla(
            &a,
            func(vec![(m("n2"), set(vec![])), (m("n1"), seq(ints(&[1])))])
        ),
        "(n1 :> <<1>> @@ n2 :> {})"
    );
    assert_eq!(
        tla(&a, set(vec![seq(vec![m("n1")]), seq(vec![])])),
        "{<<>>, <<n1>>}"
    );
}

/// A value of a kind a described set cannot hold is TLC's error, except an untyped model
/// value, which such a set never holds; `SUBSET S` fails for it too
#[test]
fn described_sets_refuse_other_kinds_as_tlc_does() {
    let a = InternArena::new();
    let nat = || Box::new(Lazy::Nat);
    let one = h(&a, int(1)).raw();
    let untyped = h(&a, m("m")).raw();
    let typed = h(&a, m("a_1")).raw();
    let rec1 = h(&a, rec(vec![("a", int(1))])).raw();
    let f2 = h(&a, func(vec![(int(2), int(0))])).raw();
    let fx = h(&a, func(vec![(set(vec![]), int(0))])).raw();
    let empty = h(&a, seq(vec![])).raw();
    let sets = [
        Lazy::Int,
        Lazy::Nat,
        Lazy::Str,
        Lazy::Seq(nat()),
        Lazy::FuncSet(nat(), nat()),
        Lazy::RecSet(vec![(a.str_id("a").unwrap().raw(), Lazy::Nat)]),
        Lazy::Product(vec![Lazy::Nat, Lazy::Nat]),
    ];
    for l in &sets {
        assert_eq!(gm::mem_lazy(&a, untyped, l), (false, true), "{l:?}");
        assert!(!gm::mem_lazy(&a, typed, l).1, "{l:?}");
    }
    // 1 \in Seq(Nat), a record or a function on {2} as a sequence: all TLC's errors
    for x in [one, rec1, f2] {
        assert_eq!(gm::mem_lazy(&a, x, &sets[3]), (false, false));
    }
    assert_eq!(gm::mem_lazy(&a, rec1, &sets[0]), (false, false));
    assert_eq!(gm::mem_lazy(&a, rec1, &sets[2]), (false, false));
    assert_eq!(gm::mem_lazy(&a, one, &sets[4]), (false, false));
    // records: <<>> is the record with no fields, and another function is an error
    assert_eq!(gm::mem_lazy(&a, empty, &sets[5]), (false, true));
    assert_eq!(gm::mem_lazy(&a, f2, &sets[5]), (false, false));
    // tuples: a function on integers is no tuple, and one on other keys an error
    assert_eq!(gm::mem_lazy(&a, f2, &sets[6]), (false, true));
    assert_eq!(gm::mem_lazy(&a, fx, &sets[6]), (false, false));
    assert_eq!(gm::mem_lazy(&a, rec1, &sets[6]), (false, false));
    // <<1>> \in [{"bad"} -> Nat] compares the domains {1} and {"bad"}: TLC's error
    let bad_dom = Lazy::FuncSet(Box::new(Lazy::Fin(h(&a, set(vec![s("bad")])).raw())), nat());
    let one_seq = h(&a, seq(ints(&[1]))).raw();
    assert_eq!(gm::mem_lazy(&a, one_seq, &bad_dom), (false, false));
    // fields are checked in TLC's order of names: in an arena that met "z" before "a",
    // [z |-> 1, a |-> 2] meets 1 \in STRING first, or else 1 \in {0}
    let b = InternArena::new();
    let za = h(&b, rec(vec![("z", int(1)), ("a", int(2))])).raw();
    let (z, a_) = (b.str_id("z").unwrap().raw(), b.str_id("a").unwrap().raw());
    let zero = || Lazy::Fin(h(&b, set(ints(&[0]))).raw());
    let str_first = Lazy::RecSet(vec![(a_, zero()), (z, Lazy::Str)]);
    assert_eq!(gm::mem_lazy(&b, za, &str_first), (false, false));
    let zero_first = Lazy::RecSet(vec![(a_, Lazy::Str), (z, zero())]);
    assert_eq!(gm::mem_lazy(&b, za, &zero_first), (false, true));

    let sub = Lazy::Subset(nat());
    assert_eq!(gm::mem_lazy(&a, untyped, &sub), (false, false));
    assert_eq!(gm::mem_lazy(&a, one, &sub), (false, false));
}
