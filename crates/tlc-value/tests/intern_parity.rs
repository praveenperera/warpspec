//! Differential parity of the reference evaluator (`warpspec-tlc-value`, which keeps TLC's
//! receiver semantics), owned canonical values and the arena of `warpspec-intern`, across
//! identical `UniqueString` orders: wherever the value core answers, its answer is the
//! reference's for both operand orders, and wherever the reference raises TLC's error, the
//! core declines rather than answer

use std::cmp::Ordering;

use warpspec_value::canon::{CanonValue, CheckError, NameTable, OpError, Tree, ops};

use warpspec_intern::gm::Lazy as InternLazy;
use warpspec_intern::{DynVal, Handle, InternArena, NameOrder, RtError};
use warpspec_sema::Interner;
use warpspec_tlc_value::{Budget, Dom, Lazy, LazySet, Value, cmp, eq, member};

const B: Budget<'static> = Budget::TLC32_TEST;

/// The reference's answer must be the core's wherever the core answers, the reference must
/// raise TLC's error wherever the core does, and the core may decline anything else
fn agree<T: PartialEq + std::fmt::Debug>(
    what: &str,
    reference: Result<T, warpspec_value::Fault>,
    core: Result<T, RtError>,
) -> bool {
    match (reference, core) {
        (Ok(r), Ok(c)) => {
            assert_eq!(r, c, "{what}");
            true
        }
        (Err(_), Err(RtError::Tlc(_))) | (_, Err(RtError::Decline(_))) => false,
        (r, c) => panic!("{what}: reference {r:?}, core {c:?}"),
    }
}

/// Values in both representations, some of them functions in each of TLC's classes:
/// tuples, records, functions on their listed keys, a function on `1..n` listed and a record
/// built as a function
fn pairs(interner: &Interner) -> Vec<(Value, DynVal)> {
    let int = |i: i32| (Value::Int(i64::from(i)), DynVal::Int(i));
    let st = |s: &str| (Value::Str(interner.atom(s)), DynVal::Str(s.into()));
    let model = |s: &str| (Value::Model(interner.atom(s)), DynVal::Model(s.into()));
    let set = |xs: Vec<(Value, DynVal)>| {
        let (vs, ds): (Vec<_>, Vec<_>) = xs.into_iter().unzip();
        (Value::set(vs, B, true).unwrap(), DynVal::Set(ds))
    };
    let seq = |xs: Vec<(Value, DynVal)>| {
        let (vs, ds): (Vec<_>, Vec<_>) = xs.into_iter().unzip();
        (Value::seq(vs, B).unwrap(), DynVal::Seq(ds))
    };
    let rec = |fs: Vec<(&str, (Value, DynVal))>| {
        let vs = fs
            .iter()
            .map(|(n, (v, _))| (interner.atom(n), v.clone()))
            .collect();
        let ds = fs
            .into_iter()
            .map(|(n, (_, d))| (n.to_string(), d))
            .collect();
        (Value::rec(vs, B).unwrap(), DynVal::Record(ds))
    };
    let fun = |kv: Vec<((Value, DynVal), (Value, DynVal))>| {
        let vs = kv
            .iter()
            .map(|((k, _), (v, _))| (k.clone(), v.clone()))
            .collect();
        let ds = kv.into_iter().map(|((_, k), (_, v))| (k, v)).collect();
        (Value::fun(vs, Dom::Listed, B).unwrap(), DynVal::Func(ds))
    };
    vec![
        (Value::Bool(false), DynVal::Bool(false)),
        (Value::Bool(true), DynVal::Bool(true)),
        int(-5),
        int(0),
        int(42),
        st("z"),
        st("a"),
        model("m1"),
        model("a_1"),
        model("a_2"),
        model("b_1"),
        set(vec![]),
        set(vec![int(2), int(1)]),
        set(vec![int(3)]),
        set(vec![st("a"), st("z")]),
        set(vec![set(vec![int(1)]), set(vec![])]),
        set(vec![model("a_1"), model("m1")]),
        seq(vec![]),
        seq(vec![int(1), int(2)]),
        seq(vec![int(1), st("a")]),
        seq(vec![int(1), int(2), int(3)]),
        rec(vec![("a", int(1)), ("z", int(2))]),
        rec(vec![("a", st("z"))]),
        rec(vec![("z", int(1))]),
        fun(vec![(int(10), (Value::Bool(true), DynVal::Bool(true)))]),
        fun(vec![(int(0), int(1)), (int(1), int(2))]),
        fun(vec![(int(7), int(1)), (int(3), int(2))]),
        // a FcnRcdValue on 1..2 and one on strings, whose canonical forms are a sequence and
        // a record
        fun(vec![(int(1), int(1)), (int(2), int(2))]),
        fun(vec![(st("a"), int(1))]),
        fun(vec![(model("m1"), int(1)), (int(1), int(2))]),
    ]
}

#[test]
fn every_ordered_pair_agrees_with_the_reference_or_is_declined() {
    let order = ["z", "a", "m1", "a_1", "a_2", "b_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));
    let pairs = pairs(&interner);
    let handles: Vec<Handle> = pairs
        .iter()
        .map(|(_, d)| arena.intern(d).unwrap())
        .collect();
    let (mut answered, mut declined, mut apart) = (0, 0, 0);
    for (x, &hx) in pairs.iter().map(|(v, _)| v).zip(&handles) {
        for (y, &hy) in pairs.iter().map(|(v, _)| v).zip(&handles) {
            let c = agree(
                &format!("{x} compared with {y}"),
                cmp(x, y, B),
                arena.rt_cmp(hx, hy),
            );
            let e = agree(&format!("{x} = {y}"), eq(x, y, B), arena.rt_eq(hx, hy));
            if !c && e {
                // two sets differ where TLC's comparison ends, at the first members they do not
                // share. Their order among other sets stays open for the members after those
                let sets = matches!((x, y), (Value::Set(_), Value::Set(_)));
                assert!(sets, "{x} vs {y}");
                assert_eq!(arena.rt_eq(hx, hy), Ok(false), "{x} vs {y}");
                apart += 1;
            } else {
                // one proof decides both, so the core answers both or neither
                assert_eq!(c, e, "{x} vs {y}");
            }
            match c {
                true => answered += 1,
                false => declined += 1,
            }
        }
    }
    assert!(answered > pairs.len() * 5, "only {answered} pairs answered");
    assert!(declined > pairs.len(), "only {declined} pairs declined");
    assert!(
        apart > 0,
        "no two sets told apart at their first unshared members"
    );
}

#[test]
fn receiver_dependent_pairs_are_declined_in_both_orders() {
    let order = ["a", "b", "m1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));
    let rec = Value::rec(vec![(interner.atom("a"), Value::Int(1))], B).unwrap();
    let graph = vec![
        (Value::Int(0), Value::Int(1)),
        (Value::Int(2), Value::Int(3)),
    ];
    let fcn = Value::fun(graph, Dom::Listed, B).unwrap();
    // TLC: R = F fails converting F to a record, F = R is FALSE, as the domains' sizes differ
    assert!(eq(&rec, &fcn, B).is_err());
    assert_eq!(eq(&fcn, &rec, B).ok(), Some(false));
    let r = arena
        .intern(&DynVal::Record(vec![("a".into(), DynVal::Int(1))]))
        .unwrap();
    let f = arena
        .intern(&DynVal::Func(vec![
            (DynVal::Int(0), DynVal::Int(1)),
            (DynVal::Int(2), DynVal::Int(3)),
        ]))
        .unwrap();
    for (x, y) in [(r, f), (f, r)] {
        assert!(matches!(arena.rt_eq(x, y), Err(RtError::Decline(_))));
        assert!(matches!(arena.rt_cmp(x, y), Err(RtError::Decline(_))));
    }
    // the same pair as owned canonical values, admitted from the reference's values
    let tree = Tree::new(NameTable::new([]));
    let rc = rec.to_canon(&interner, &tree, B).unwrap();
    let fc = fcn.to_canon(&interner, &tree, B).unwrap();
    for (x, y) in [(&rc, &fc), (&fc, &rc)] {
        assert!(tree.eq(x, y).is_err());
        assert!(tree.cmp(x, y).is_err());
    }
    // `1 :> 1` is a FcnRcdValue whose canonical form is the tuple <<1>>, which TLC holds and
    // compares apart, so it is not admitted
    let one = Value::fun(vec![(Value::Int(1), Value::Int(1))], Dom::Listed, B).unwrap();
    assert!(one.to_canon(&interner, &tree, B).is_err());
}

#[test]
fn lazy_set_membership_agrees_with_the_reference_or_is_declined() {
    let order = ["a", "b", "m1", "a_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));

    let fin_v = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
    let fin_h = arena
        .intern(&DynVal::Set(vec![DynVal::Int(1), DynVal::Int(2)]))
        .unwrap();
    let fa = arena.str_id("a").unwrap().raw();
    let fb = arena.str_id("b").unwrap().raw();
    let nat = || Value::Lazy(LazySet::new(Lazy::Nat));

    let lazy_sets: Vec<(Value, InternLazy)> = vec![
        (Value::Lazy(LazySet::new(Lazy::Int)), InternLazy::Int),
        (nat(), InternLazy::Nat),
        (Value::Lazy(LazySet::new(Lazy::Strings)), InternLazy::Str),
        (
            Value::Lazy(LazySet::new(Lazy::Subset(fin_v.clone()))),
            InternLazy::Subset(Box::new(InternLazy::Fin(fin_h.raw()))),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::Seq(nat()))),
            InternLazy::Seq(Box::new(InternLazy::Nat)),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::FunSet(fin_v.clone(), nat()))),
            InternLazy::FuncSet(
                Box::new(InternLazy::Fin(fin_h.raw())),
                Box::new(InternLazy::Nat),
            ),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::RecSet(vec![
                (interner.atom("a"), fin_v.clone()),
                (interner.atom("b"), nat()),
            ]))),
            InternLazy::RecSet(vec![
                (fa, InternLazy::Fin(fin_h.raw())),
                (fb, InternLazy::Nat),
            ]),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::Product(vec![fin_v.clone(), nat()]))),
            InternLazy::Product(vec![InternLazy::Fin(fin_h.raw()), InternLazy::Nat]),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::cup(
                nat(),
                Value::Lazy(LazySet::new(Lazy::Strings)),
            ))),
            InternLazy::Cup(Box::new(InternLazy::Nat), Box::new(InternLazy::Str)),
        ),
    ];

    let probes = pairs(&interner);
    let probe_handles: Vec<Handle> = probes
        .iter()
        .map(|(_, d)| arena.intern(d).unwrap())
        .collect();
    let mut answered = 0;
    for (lval, lintern) in &lazy_sets {
        for ((pv, _), &ph) in probes.iter().zip(&probe_handles) {
            let what = format!("{pv} \\in {lval}");
            match (member(pv, lval, B), lintern.holds(&arena, ph)) {
                (Ok(r), Ok(c)) => {
                    assert_eq!(r, c, "{what}");
                    answered += 1;
                }
                // both raise TLC's error, or the core declines
                (Err(_), Err(RtError::Tlc(_))) | (_, Err(RtError::Decline(_))) => {}
                (r, c) => panic!("{what}: reference {r:?}, core {c:?}"),
            }
        }
    }
    assert!(answered > lazy_sets.len() * 5, "only {answered} answered");
}

/// The values both canonical stores read, each admitted from the reference's value
fn admitted(interner: &Interner, tree: &Tree) -> Vec<(CanonValue, DynVal)> {
    pairs(interner)
        .into_iter()
        .filter_map(|(v, d)| Some((v.to_canon(interner, tree, B).ok()?, d)))
        .collect()
}

#[test]
fn canonical_values_print_and_compare_as_the_arena_does() {
    let order = ["z", "a", "m1", "a_1", "a_2", "b_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));
    let tree = Tree::new(NameTable::new([]));
    let vals = admitted(&interner, &tree);
    // only the two FcnRcdValues whose canonical forms are a sequence and a record are not
    // admitted
    assert_eq!(vals.len(), pairs(&interner).len() - 2);
    let hs: Vec<Handle> = vals.iter().map(|(_, d)| arena.intern(d).unwrap()).collect();
    for ((c, _), &h) in vals.iter().zip(&hs) {
        assert_eq!(c.to_string(), arena.rt_fmt_tlc(h));
    }
    let (mut compared, mut declined, mut apart) = (0, 0, 0);
    for ((x, _), &hx) in vals.iter().zip(&hs) {
        for ((y, _), &hy) in vals.iter().zip(&hs) {
            match (tree.cmp(x, y), arena.rt_cmp(hx, hy)) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a, b, "{x} vs {y}");
                    assert_eq!(tree.eq(x, y), Ok(a == Ordering::Equal), "{x} = {y}");
                    compared += 1;
                }
                (Err(CheckError::Decline(_)), Err(RtError::Decline(_))) => {
                    // both stores tell the same sets apart at their first unshared members
                    match (tree.eq(x, y), arena.rt_eq(hx, hy)) {
                        (Ok(false), Ok(false)) => apart += 1,
                        (Err(CheckError::Decline(_)), Err(RtError::Decline(_))) => declined += 1,
                        (a, b) => panic!("{x} = {y}: canonical {a:?}, arena {b:?}"),
                    }
                }
                (Err(CheckError::Tlc(a)), Err(RtError::Tlc(b))) => assert_eq!(a, b, "{x} vs {y}"),
                (a, b) => panic!("{x} vs {y}: canonical {a:?}, arena {b:?}"),
            }
        }
    }
    // same-sized integer-keyed and mixed int/model-keyed functions are soundly declined in both
    // orders on both stores rather than joined across incompatible domain kinds
    let int_fcn = vals
        .iter()
        .zip(&hs)
        .find(|((c, _), _)| c.to_string() == "(0 :> 1 @@ 1 :> 2)")
        .expect("size-2 int function");
    let mixed_fcn = vals
        .iter()
        .zip(&hs)
        .find(|((c, _), _)| c.to_string() == "(m1 :> 1 @@ 1 :> 2)")
        .expect("size-2 mixed function");
    for (((ax, _), &ah), ((by, _), &bh)) in [(int_fcn, mixed_fcn), (mixed_fcn, int_fcn)] {
        assert!(matches!(tree.cmp(ax, by), Err(CheckError::Decline(_))));
        assert!(matches!(arena.rt_cmp(ah, bh), Err(RtError::Decline(_))));
    }
    assert!(compared >= vals.len() * 4, "only {compared} pairs compared");
    assert!(declined >= 4, "only {declined} pairs declined");
    assert!(
        apart > 0,
        "no two sets told apart at their first unshared members"
    );
}

#[test]
fn canonical_operators_agree_with_the_arena() {
    let order = ["z", "a", "m1", "a_1", "a_2", "b_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));
    let tree = Tree::new(NameTable::new([]));
    let vals = admitted(&interner, &tree);
    let hs: Vec<Handle> = vals.iter().map(|(_, d)| arena.intern(d).unwrap()).collect();
    // the same answer, the same TLC error, or a decline, from both stores
    let agree =
        |what: &str, c: Result<CanonValue, OpError>, h: Result<Handle, RtError>| match (c, h) {
            (Ok(c), Ok(h)) => {
                assert_eq!(c.to_string(), arena.rt_fmt_tlc(h), "{what}");
                true
            }
            (Err(OpError::Tlc(a)), Err(RtError::Tlc(b))) => {
                assert_eq!(a, b, "{what}");
                false
            }
            (Err(OpError::Decline(_)), Err(RtError::Decline(_))) => false,
            (c, h) => panic!("{what}: canonical {c:?}, arena {h:?}"),
        };
    let mut answered = 0;
    for ((x, _), &hx) in vals.iter().zip(&hs) {
        agree(
            &format!("UNION {x}"),
            ops::big_union(&tree, x),
            arena.rt_big_union(hx),
        );
        agree(
            &format!("DOMAIN {x}"),
            ops::domain(&tree, x),
            arena.rt_domain(hx),
        );
        agree(
            &format!("Tail({x})"),
            ops::tail(&tree, x),
            arena.rt_tail(hx),
        );
        for ((y, _), &hy) in vals.iter().zip(&hs) {
            answered += usize::from(agree(
                &format!("{x} \\cup {y}"),
                ops::union(&tree, x, y),
                arena.rt_union(hx, hy),
            ));
            agree(
                &format!("{x} \\ {y}"),
                ops::diff(&tree, x, y),
                arena.rt_diff(hx, hy),
            );
            agree(
                &format!("{x} \\o {y}"),
                ops::concat(&tree, x, y),
                arena.rt_concat(hx, hy),
            );
            agree(
                &format!("{x}[{y}]"),
                ops::apply(&tree, x, y),
                arena.rt_apply(hx, hy),
            );
            agree(
                &format!("Append({x}, {y})"),
                ops::append(&tree, x, y),
                arena.rt_append(hx, hy),
            );
            agree(
                &format!("{x} @@ {y}"),
                ops::merge_fcn(&tree, x, y),
                arena.rt_func_merge(hx, hy),
            );
        }
    }
    assert!(answered >= 15, "only {answered} unions answered");
}
