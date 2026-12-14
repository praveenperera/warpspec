//! Differential parity tests verifying that `warpspec-value` and `warpspec-intern` agree on
//! TLC ordering, equality, membership, and lazy-set semantics across identical `UniqueString`
//! intern orders.

use warpspec_value::LazySet;

use warpspec_intern::gm::{self, Lazy as InternLazy};
use warpspec_intern::{DynVal, InternArena, NameOrder};
use warpspec_sema::Interner;
use warpspec_value::{Budget, Dom, Lazy, Value, cmp, eq, member};

const B: Budget<'static> = Budget::OUTSIDE_EVAL;

#[test]
fn ordering_and_equality_match_intern_arena() {
    let order = ["z", "a", "m1", "a_1", "a_2", "b_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));

    let pairs: Vec<(Value, DynVal)> = vec![
        (Value::Bool(false), DynVal::Bool(false)),
        (Value::Bool(true), DynVal::Bool(true)),
        (Value::Int(-5), DynVal::Int(-5)),
        (Value::Int(0), DynVal::Int(0)),
        (Value::Int(42), DynVal::Int(42)),
        (Value::Str(interner.atom("z")), DynVal::Str("z".into())),
        (Value::Str(interner.atom("a")), DynVal::Str("a".into())),
        (
            Value::Model(interner.atom("m1")),
            DynVal::Model("m1".into()),
        ),
        (
            Value::Model(interner.atom("a_1")),
            DynVal::Model("a_1".into()),
        ),
        (
            Value::Model(interner.atom("a_2")),
            DynVal::Model("a_2".into()),
        ),
        (
            Value::Model(interner.atom("b_1")),
            DynVal::Model("b_1".into()),
        ),
        (
            Value::set(vec![Value::Int(2), Value::Int(1)], B, false).unwrap(),
            DynVal::Set(vec![DynVal::Int(2), DynVal::Int(1)]),
        ),
        (
            Value::set(
                vec![
                    Value::Str(interner.atom("a")),
                    Value::Str(interner.atom("z")),
                ],
                B,
                false,
            )
            .unwrap(),
            DynVal::Set(vec![DynVal::Str("a".into()), DynVal::Str("z".into())]),
        ),
        (
            Value::seq(vec![Value::Int(1), Value::Int(2)], B).unwrap(),
            DynVal::Seq(vec![DynVal::Int(1), DynVal::Int(2)]),
        ),
        (
            Value::rec(
                vec![
                    (interner.atom("a"), Value::Int(1)),
                    (interner.atom("z"), Value::Int(2)),
                ],
                B,
            )
            .unwrap(),
            DynVal::Record(vec![
                ("a".into(), DynVal::Int(1)),
                ("z".into(), DynVal::Int(2)),
            ]),
        ),
        (
            Value::fun(
                vec![
                    (Value::Int(10), Value::Bool(true)),
                    (Value::Int(20), Value::Bool(false)),
                ],
                Dom::Listed,
                B,
            )
            .unwrap(),
            DynVal::Func(vec![
                (DynVal::Int(10), DynVal::Bool(true)),
                (DynVal::Int(20), DynVal::Bool(false)),
            ]),
        ),
    ];

    let handles: Vec<_> = pairs
        .iter()
        .map(|(_, d)| arena.intern(d).unwrap())
        .collect();

    for i in 0..pairs.len() {
        for j in 0..pairs.len() {
            let (va, vb) = (&pairs[i].0, &pairs[j].0);
            let (ha, hb) = (handles[i], handles[j]);

            // Compare only when both are comparable or non-mixed-function kinds (interp refuses
            // mixed-function comparison where TLC depends on internal representation).
            let mixed_fcn = va.is_fcn()
                && vb.is_fcn()
                && std::mem::discriminant(va) != std::mem::discriminant(vb);
            if mixed_fcn {
                continue;
            }

            let vc = cmp(va, vb, B);
            let hc = arena.rt_cmp(ha, hb);
            match (vc, hc) {
                (Ok(o1), Ok(o2)) => assert_eq!(o1, o2, "cmp mismatch for {va} vs {vb}"),
                (Err(_), Err(_)) => {}
                (v, h) => panic!("cmp error mismatch for {va} vs {vb}: value={v:?}, intern={h:?}"),
            }

            let ve = eq(va, vb, B);
            let he = arena.rt_eq(ha, hb);
            match (ve, he) {
                (Ok(b1), Ok(b2)) => assert_eq!(b1, b2, "eq mismatch for {va} vs {vb}"),
                (Err(_), Err(_)) => {}
                (v, h) => panic!("eq error mismatch for {va} vs {vb}: value={v:?}, intern={h:?}"),
            }
        }
    }
}

#[test]
fn lazy_set_membership_matches_intern_arena() {
    let order = ["a", "b", "m1", "a_1"];
    let arena = InternArena::new().with_order(NameOrder::new(order));
    let interner = Interner::with_order(order.iter().map(|s| (*s).to_string()));

    let fin_v = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
    let fin_h = arena
        .intern(&DynVal::Set(vec![DynVal::Int(1), DynVal::Int(2)]))
        .unwrap();

    let fa = arena.str_id("a").unwrap().raw();
    let fb = arena.str_id("b").unwrap().raw();

    let lazy_sets: Vec<(Value, InternLazy)> = vec![
        (Value::Lazy(LazySet::new(Lazy::Int)), InternLazy::Int),
        (Value::Lazy(LazySet::new(Lazy::Nat)), InternLazy::Nat),
        (Value::Lazy(LazySet::new(Lazy::Strings)), InternLazy::Str),
        (
            Value::Lazy(LazySet::new(Lazy::Subset(fin_v.clone()))),
            InternLazy::Subset(Box::new(InternLazy::Fin(fin_h.raw()))),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::Seq(Value::Lazy(LazySet::new(
                Lazy::Nat,
            ))))),
            InternLazy::Seq(Box::new(InternLazy::Nat)),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::FunSet(
                fin_v.clone(),
                Value::Lazy(LazySet::new(Lazy::Nat)),
            ))),
            InternLazy::FuncSet(
                Box::new(InternLazy::Fin(fin_h.raw())),
                Box::new(InternLazy::Nat),
            ),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::RecSet(vec![
                (interner.atom("a"), fin_v.clone()),
                (interner.atom("b"), Value::Lazy(LazySet::new(Lazy::Nat))),
            ]))),
            InternLazy::RecSet(vec![
                (fa, InternLazy::Fin(fin_h.raw())),
                (fb, InternLazy::Nat),
            ]),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::Product(vec![
                fin_v.clone(),
                Value::Lazy(LazySet::new(Lazy::Nat)),
            ]))),
            InternLazy::Product(vec![InternLazy::Fin(fin_h.raw()), InternLazy::Nat]),
        ),
        (
            Value::Lazy(LazySet::new(Lazy::cup(
                Value::Lazy(LazySet::new(Lazy::Nat)),
                Value::Lazy(LazySet::new(Lazy::Strings)),
            ))),
            InternLazy::Cup(Box::new(InternLazy::Nat), Box::new(InternLazy::Str)),
        ),
    ];

    let probes: Vec<(Value, DynVal)> = vec![
        (Value::Int(-1), DynVal::Int(-1)),
        (Value::Int(0), DynVal::Int(0)),
        (Value::Int(2), DynVal::Int(2)),
        (Value::Str(interner.atom("a")), DynVal::Str("a".into())),
        (
            Value::Model(interner.atom("m1")),
            DynVal::Model("m1".into()),
        ),
        (
            Value::Model(interner.atom("a_1")),
            DynVal::Model("a_1".into()),
        ),
        (
            Value::set(vec![Value::Int(1)], B, false).unwrap(),
            DynVal::Set(vec![DynVal::Int(1)]),
        ),
        (
            Value::set(vec![Value::Int(3)], B, false).unwrap(),
            DynVal::Set(vec![DynVal::Int(3)]),
        ),
        (
            Value::seq(vec![Value::Int(1), Value::Int(5)], B).unwrap(),
            DynVal::Seq(vec![DynVal::Int(1), DynVal::Int(5)]),
        ),
        (
            Value::seq(vec![Value::Int(1), Value::Int(-2)], B).unwrap(),
            DynVal::Seq(vec![DynVal::Int(1), DynVal::Int(-2)]),
        ),
        (
            Value::rec(
                vec![
                    (interner.atom("a"), Value::Int(2)),
                    (interner.atom("b"), Value::Int(0)),
                ],
                B,
            )
            .unwrap(),
            DynVal::Record(vec![
                ("a".into(), DynVal::Int(2)),
                ("b".into(), DynVal::Int(0)),
            ]),
        ),
    ];

    let probe_handles: Vec<_> = probes
        .iter()
        .map(|(_, d)| arena.intern(d).unwrap())
        .collect();

    for (lval, lintern) in &lazy_sets {
        for ((pv, _), &ph) in probes.iter().zip(&probe_handles) {
            let vm = member(pv, lval, B);
            let (im, ok) = gm::mem_lazy(&arena, ph.raw(), lintern);
            match (vm, ok) {
                (Ok(b), true) => assert_eq!(b, im, "lazy mem mismatch: {pv} \\in {lval}"),
                (Err(_), false) => {}
                (v, ok) => panic!(
                    "lazy mem error mismatch: {pv} \\in {lval}: value={v:?}, intern=({im}, {ok})"
                ),
            }
        }
    }
}
