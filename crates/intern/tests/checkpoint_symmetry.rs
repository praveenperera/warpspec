//! Symmetry permutations, checkpoints that keep every handle, content hashes that agree
//! across arenas, and the capacity guard

#[allow(dead_code)]
#[path = "support/values.rs"]
mod values;

use std::sync::Barrier;
use std::thread;

use values::*;
use warpspec_intern::{
    ArenaConfig, ArenaVal, DynVal, Handle, Held, InternArena, NameOrder, OpFault, Perm, Permuter,
    ResourceStop, RtError, Snapshot,
};

/// `v` with model values renamed by `f`
fn rename(v: &DynVal, f: &impl Fn(&str) -> String) -> DynVal {
    match v {
        DynVal::Model(n) => DynVal::Model(f(n)),
        DynVal::Set(xs) => DynVal::Set(xs.iter().map(|x| rename(x, f)).collect()),
        DynVal::Seq(xs) => DynVal::Seq(xs.iter().map(|x| rename(x, f)).collect()),
        DynVal::Record(fs) => {
            DynVal::Record(fs.iter().map(|(n, x)| (n.clone(), rename(x, f))).collect())
        }
        DynVal::Func(kv) => DynVal::Func(
            kv.iter()
                .map(|(k, x)| (rename(k, f), rename(x, f)))
                .collect(),
        ),
        v => v.clone(),
    }
}

#[test]
fn orbit_comparison_distinguishes_positions_from_moving_keys() {
    use warpspec_intern::gm::orbit_ok;
    let a = InternArena::new();
    let [x, y, z] = ["x", "y", "z"].map(|n| a.model_id(n).unwrap());
    let rot = Perm::new(&[(x, y), (y, z), (z, x)]).unwrap();
    let group = [rot.inverse(), rot];
    let check = |v| orbit_ok(&a, a.intern(&v).unwrap().raw(), &group);
    let fixed = seq(vec![m("x"), int(0), b(false)]);
    assert_eq!(check(fixed), (true, true));
    // a function whose keys move has images whose values at one key are of sorts that do not
    // join, so no comparison of them is proven: the search must settle it
    let moved = func(vec![(m("x"), int(0)), (m("y"), b(false)), (m("z"), int(1))]);
    assert_eq!(check(seq(vec![moved])), (false, false));
    // with values of one sort the images compare
    let moved = func(vec![(m("x"), int(0)), (m("y"), int(2)), (m("z"), int(1))]);
    assert_eq!(check(seq(vec![moved])), (true, true));
    // an untyped model compares with both typed images, which do not compare with each other
    let [u, v] = ["a_1", "b_1"].map(|n| a.model_id(n).unwrap());
    let rot = Perm::new(&[(x, u), (u, v), (v, x)]).unwrap();
    let h = a.intern(&seq(vec![m("x")])).unwrap();
    assert_eq!(orbit_ok(&a, h.raw(), &[rot.inverse(), rot]), (false, false));
}

#[test]
fn permutations_round_trip_over_nested_values() {
    let a = InternArena::new();
    let [n1, n2, n3] = ["n1", "n2", "n3"].map(|n| a.model_id(n).unwrap());
    // n1 -> n2 -> n3 -> n1
    let rot = Perm::new(&[(n1, n2), (n2, n3), (n3, n1)]).unwrap();
    let back = rot.inverse();
    let name = |n: &str| match n {
        "n1" => "n2".to_string(),
        "n2" => "n3".to_string(),
        "n3" => "n1".to_string(),
        n => n.to_string(),
    };
    let mut moved = 0;
    for seed in 0..500 {
        let v = nested(seed, 4);
        let h = a.intern(&v).unwrap();
        let img = a.rt_permute_handle(h, &rot).unwrap();
        // the image is the value with its model values renamed, canonical
        assert_eq!(img, a.intern(&rename(&v, &name)).unwrap());
        assert_eq!(a.rt_permute_handle(img, &back), Ok(h));
        moved += usize::from(img != h);
    }
    assert!(moved > 100, "{moved}");

    // a set and a function keyed by model values re-sort under the permutation
    let s = a.intern(&set(vec![m("n1"), m("n3")])).unwrap();
    let img = a.rt_permute_handle(s, &rot).unwrap();
    assert_eq!(a.rt_fmt_tlc(img), "{n1, n2}");
    let f = a
        .intern(&func(vec![(m("n1"), int(1)), (m("n3"), int(3))]))
        .unwrap();
    assert_eq!(
        a.rt_fmt_tlc(a.rt_permute_handle(f, &rot).unwrap()),
        "(n1 :> 3 @@ n2 :> 1)"
    );
    // a value symmetric under a swap is its own image; one without model values is
    // returned as is
    let swap = Perm::new(&[(n1, n2), (n2, n1)]).unwrap();
    let both = a.intern(&set(vec![m("n1"), m("n2")])).unwrap();
    assert_eq!(a.rt_permute_handle(both, &swap), Ok(both));
    let plain = a.intern(&seq(vec![set(ints(&[1, 2])), s_rec()])).unwrap();
    assert_eq!(a.rt_permute_handle(plain, &swap), Ok(plain));

    // one permuter shares its work across values
    let mut p = Permuter::new(&a, &swap);
    let x = a.intern(&seq(vec![m("n1"), m("n3")])).unwrap();
    let y = a.intern(&set(vec![seq(vec![m("n1"), m("n3")])])).unwrap();
    assert_eq!(a.rt_fmt_tlc(p.permute(x).unwrap()), "<<n2, n3>>");
    assert_eq!(a.rt_fmt_tlc(p.permute(y).unwrap()), "{<<n2, n3>>}");

    // only bijections are permutations
    assert!(Perm::new(&[(n1, n2)]).is_err());
    assert!(Perm::new(&[(n1, n2), (n1, n3), (n2, n1), (n3, n3)]).is_err());
}

fn s_rec() -> DynVal {
    rec(vec![("a", s("x"))])
}

#[test]
fn snapshots_keep_every_handle() {
    let a = InternArena::new();
    // interned from several threads, so ids follow no single order
    let values: Vec<DynVal> = (0..800).map(|i| nested(i, 4)).collect();
    let start = Barrier::new(8);
    thread::scope(|sc| {
        for t in 0..8u64 {
            let (a, values, start) = (&a, &values, &start);
            sc.spawn(move || {
                let mut order: Vec<usize> = (0..values.len()).collect();
                Lcg(t + 7).shuffle(&mut order);
                start.wait();
                for i in order {
                    a.intern(&values[i]).unwrap();
                }
            });
        }
    });
    let handles: Vec<Handle> = values.iter().map(|v| a.intern(v).unwrap()).collect();
    let snap = a.export_arena();
    let bytes = snap.to_bytes();
    let read = Snapshot::from_bytes(&bytes).unwrap();
    assert_eq!(read, snap);
    let b = InternArena::import_arena(&read, NameOrder::default()).unwrap();
    assert_eq!(b.len(), a.len());
    assert_eq!(b.str_count(), a.str_count());
    assert_eq!(b.model_count(), a.model_count());
    for (v, &h) in values.iter().zip(&handles) {
        assert_eq!(b.decode(h), a.decode(h));
        assert_eq!(b.rt_fmt_tlc(h), a.rt_fmt_tlc(h));
        assert_eq!(b.content_hash(h), a.content_hash(h));
        // interning again in the imported arena finds the same handle
        assert_eq!(b.intern(v), Ok(h));
    }
    assert_eq!(b.len(), a.len());
    assert_eq!(b.empty_seq(), a.empty_seq());
    assert_eq!(b.intern_bool(true), a.intern_bool(true));
    // an exported import is the same snapshot
    assert_eq!(b.export_arena(), snap);

    // damaged snapshots are refused
    assert!(Snapshot::from_bytes(&bytes[..bytes.len() - 1]).is_err());
    assert!(Snapshot::from_bytes(b"not a snapshot").is_err());
    let mut extra = bytes.clone();
    extra.push(0);
    assert!(Snapshot::from_bytes(&extra).is_err());
    let mut swapped = snap.clone();
    swapped.vals.swap(0, 1);
    assert!(InternArena::import_arena(&swapped, NameOrder::default()).is_err());
    let mut dup = snap.clone();
    let first = dup.strs.iter().find(|s| !s.is_empty()).unwrap()[0].clone();
    dup.strs
        .iter_mut()
        .find(|s| !s.is_empty())
        .unwrap()
        .push(first);
    assert!(InternArena::import_arena(&dup, NameOrder::default()).is_err());
}

#[test]
fn damaged_snapshots_that_stay_well_formed_are_refused() {
    // one shard, so a changed value always hashes to the shard it was in
    let a = InternArena::with_config(ArenaConfig {
        shard_bits: 0,
        ..ArenaConfig::default()
    });
    let zero = a.intern_int(0).unwrap();
    let pair = a.intern(&set(ints(&[0, 53]))).unwrap();
    let f = a
        .intern(&func(vec![(int(0), b(true)), (int(5), b(false))]))
        .unwrap();
    let snap = a.export_arena();
    let find = |want: &ArenaVal| snap.vals[0].iter().position(|v| v == want).unwrap();
    let (at_pair, at_f) = (find(a.get(pair)), find(a.get(f)));

    // {0, 53} read back as {0, 0} would hold 0 twice and miss 53
    let mut dup = snap.clone();
    dup.vals[0][at_pair] = ArenaVal::Set(vec![zero, zero].into());
    let Err(err) = InternArena::import_arena(&dup, NameOrder::default()) else {
        panic!("a set holding one member twice was imported");
    };
    assert!(err.0.contains("not a canonical layout"), "{err}");
    // members out of order
    let mut unsorted = snap.clone();
    let ArenaVal::Set(xs) = a.get(pair) else {
        unreachable!()
    };
    unsorted.vals[0][at_pair] = ArenaVal::Set(xs.iter().rev().copied().collect());
    assert!(InternArena::import_arena(&unsorted, NameOrder::default()).is_err());
    // a function on 1..n is a sequence, and one on strings a record
    let one = a.intern_int(1).unwrap();
    let str_a = a.intern_str("a").unwrap();
    let t = a.intern_bool(true).unwrap();
    let snap = a.export_arena();
    for kv in [vec![(one, t)], vec![(str_a, t)], vec![]] {
        let mut bad = snap.clone();
        bad.vals[0][at_f] = ArenaVal::Func(kv.into());
        assert!(InternArena::import_arena(&bad, NameOrder::default()).is_err());
    }
    assert!(InternArena::import_arena(&snap, NameOrder::default()).is_ok());

    // a flipped bit anywhere in the bytes fails the checksum, even where it would still
    // read as a canonical snapshot
    let bytes = snap.to_bytes();
    for i in (8..bytes.len()).step_by(7) {
        let mut flipped = bytes.clone();
        flipped[i] ^= 1;
        assert!(Snapshot::from_bytes(&flipped).is_err(), "byte {i}");
    }
    assert_eq!(Snapshot::from_bytes(&bytes), Ok(snap));
}

#[test]
fn sets_whose_neighbours_do_not_compare_survive_a_checkpoint() {
    let a = InternArena::new();
    // TLC fails to sort the first and sorts the second past the pair that does not compare
    let apart = a.intern(&set(vec![m("a_1"), int(1)])).unwrap();
    let past = a.intern(&set(vec![m("a_1"), m("z"), int(1)])).unwrap();
    assert!(matches!(a.get(apart), ArenaVal::Unsorted(_)));
    assert!(matches!(a.get(past), ArenaVal::Set(_)));
    let snap = a.export_arena();
    let b = InternArena::import_arena(
        &Snapshot::from_bytes(&snap.to_bytes()).unwrap(),
        NameOrder::default(),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    for (x, text) in [(apart, "{a_1, 1}"), (past, "{a_1, z, 1}")] {
        assert_eq!(a.rt_fmt_tlc(x), text);
        assert_eq!(b.rt_fmt_tlc(x), text);
        assert_eq!(b.get(x), a.get(x));
    }
    let a_1 = b.intern_model_named("a_1").unwrap();
    assert_eq!(b.rt_mem(a_1, apart), Ok(true));
    assert!(matches!(
        b.rt_cardinality(apart),
        Err(RtError::Tlc(OpFault::Unsorted { .. }))
    ));
    // a member repeated past a neighbour it does not compare with is still refused
    let one = a.intern_int(1).unwrap();
    for (held, members) in [
        (apart, ArenaVal::Unsorted(vec![one, a_1, one].into())),
        (past, ArenaVal::Set(vec![one, a_1, one].into())),
    ] {
        let mut bad = a.export_arena();
        let shard = (bad.vals.iter_mut())
            .find(|s| s.iter().any(|v| v == a.get(held)))
            .unwrap();
        let at = shard.iter().position(|v| v == a.get(held)).unwrap();
        shard[at] = members;
        assert!(InternArena::import_arena(&bad, NameOrder::default()).is_err());
    }
}

/// A compiled program knows which classes its functions have, and so that TLC fails to sort a
/// record after a shorter tuple. The snapshot does not say what it knew
#[test]
fn a_set_unsorted_for_its_program_survives_a_checkpoint() {
    let a = InternArena::new();
    let tuple = a.intern(&seq(vec![int(0)])).unwrap();
    let record = a.intern(&rec(vec![("a", int(0)), ("b", int(0))])).unwrap();
    let records_only = Held {
        functions_on_strings: false,
        ..Held::ANY
    };
    let set = a.holding(records_only).set(vec![tuple, record]).unwrap();
    assert!(matches!(a.get(set), ArenaVal::Unsorted(_)));
    let snap = a.export_arena();
    let b = InternArena::import_arena(
        &Snapshot::from_bytes(&snap.to_bytes()).unwrap(),
        NameOrder::default(),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(b.get(set), a.get(set));
    assert_eq!(b.rt_mem(tuple, set), Ok(true));
    // a set TLC sorts is still refused in that form
    let sorted = a.intern(&DynVal::Set(vec![int(1), int(2)])).unwrap();
    let ArenaVal::Set(members) = a.get(sorted) else {
        panic!("a set of integers sorts");
    };
    let mut bad = a.export_arena();
    let shard = (bad.vals.iter_mut())
        .find(|s| s.iter().any(|v| v == a.get(sorted)))
        .unwrap();
    let at = shard.iter().position(|v| v == a.get(sorted)).unwrap();
    shard[at] = ArenaVal::Unsorted(members.clone());
    let refused = InternArena::import_arena(&bad, NameOrder::default());
    assert!(format!("{}", refused.err().unwrap()).contains("held unsorted"));
}

#[test]
fn a_restored_collection_is_checked_as_interning_checks_it() {
    let a = InternArena::new();
    let all = a.intern(&set(vec![m("a_1"), m("z"), m("a_2")])).unwrap();
    let z = a.intern(&set(vec![m("z")])).unwrap();
    let apart = a.rt_diff(all, z).unwrap();
    assert_eq!(a.rt_fmt_tlc(apart), "{a_1, a_2}");
    let f = a
        .rt_func_merge(
            a.intern(&func(vec![(m("a_1"), int(0))])).unwrap(),
            a.intern(&func(vec![(m("z"), int(0))])).unwrap(),
        )
        .unwrap();
    let snap = a.export_arena();
    let b = InternArena::import_arena(
        &Snapshot::from_bytes(&snap.to_bytes()).unwrap(),
        NameOrder::default(),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(b.rt_fmt_tlc(apart), "{a_1, a_2}");
    assert_eq!(b.decode(f), a.decode(f));
    assert_eq!(
        b.rt_mem(b.intern_model_named("a_2").unwrap(), apart),
        Ok(true)
    );
    // a snapshot whose set holds other members than it was stored with is refused, members that
    // do not compare included
    let one = a.intern_int(1).unwrap();
    let a_1 = a.intern_model_named("a_1").unwrap();
    let at = |snap: &mut Snapshot| -> (usize, usize) {
        let s = snap
            .vals
            .iter()
            .position(|s| s.iter().any(|v| v == a.get(apart)))
            .unwrap();
        let i = snap.vals[s].iter().position(|v| v == a.get(apart)).unwrap();
        (s, i)
    };
    for members in [vec![a_1, one], vec![one, a_1], vec![one, a_1, one]] {
        let mut bad = a.export_arena();
        let (s, i) = at(&mut bad);
        bad.vals[s][i] = ArenaVal::Set(members.into());
        let Err(err) = InternArena::import_arena(&bad, NameOrder::default()) else {
            panic!("a set of other members was restored");
        };
        assert!(
            err.0.contains("its content hashes to") || err.0.contains("is not before"),
            "{err}"
        );
    }
}

#[test]
fn content_hashes_agree_across_arenas_and_orders() {
    let values: Vec<DynVal> = (0..300).map(|i| nested(i, 4)).collect();
    let a = InternArena::new();
    let b = InternArena::with_config(ArenaConfig {
        shard_bits: 3,
        ..ArenaConfig::default()
    });
    let ha: Vec<Handle> = values.iter().map(|v| a.intern(v).unwrap()).collect();
    let hb: Vec<Handle> = values.iter().rev().map(|v| b.intern(v).unwrap()).collect();
    for (x, y) in ha.iter().zip(hb.iter().rev()) {
        assert_eq!(a.content_hash(*x), b.content_hash(*y));
        assert_eq!(a.rt_fmt_tlc(*x), b.rt_fmt_tlc(*y));
    }
}

#[test]
fn a_full_arena_reports_capacity() {
    let a = InternArena::with_config(ArenaConfig {
        shard_bits: 0,
        shard_capacity: 10,
    });
    // FALSE, TRUE, <<>> and {} take four
    for i in 0..6 {
        a.intern_int(i).unwrap();
    }
    assert_eq!(a.len(), 10);
    assert_eq!(
        a.intern_int(99),
        Err(RtError::Stop(ResourceStop::Capacity {
            table: "intern arena's value"
        }))
    );
    // values already held still intern
    assert!(a.intern_int(5).is_ok());
    // the default arena's handles fit 32 bits with room for 2^26 - 1 values a shard
    assert_eq!(InternArena::new().config().shard_capacity, (1 << 26) - 1);
}
