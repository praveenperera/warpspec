//! Runs of one compiled model in one process: what they share, what ends with each, and which
//! arenas may cross from one to another as a checkpoint

#[allow(dead_code)]
#[path = "support/values.rs"]
mod values;

use std::thread;

use values::*;
use warpspec_intern::gm::{SeedOp, encode_seed, int as intern_int, perm_named, permute, seed_op};
use warpspec_intern::{
    ArenaConfig, CheckpointError, Handle, InternArena, Leases, Model, NameOrder, Occupancy,
    ResourceStop, RestoreError, RtError, SeedImage, SeedMismatch, Unanswered,
};

const NODES: [&str; 3] = ["n1", "n2", "n3"];

/// Every name the model knows, those of `explore` included: two made during a search have no order
const ORDER: [&str; 8] = ["a", "b", "n1", "n2", "n3", "node-1", "x", "y"];

/// The seed `{n1, n2, n3}`, `<<7, "a">>`, and the id of each
fn constants(config: ArenaConfig) -> (Vec<u32>, Vec<String>, [u32; 2]) {
    let arena = InternArena::with_config(config).with_order(NameOrder::new(ORDER));
    let mut ops = Vec::new();
    let mut step = |op: SeedOp| {
        let raw = seed_op(&arena, &op).unwrap();
        ops.push((op, raw));
        raw
    };
    let nodes = NODES.map(|n| step(SeedOp::Model(n.into()))).to_vec();
    let all = step(SeedOp::Set(nodes));
    let seven = step(SeedOp::Int(7));
    let a = step(SeedOp::Str("a".into()));
    let pair = step(SeedOp::Seq(vec![seven, a]));
    let (steps, strs) = encode_seed(&ops);
    (steps, strs, [all, pair])
}

fn order() -> Vec<String> {
    ORDER.map(String::from).to_vec()
}

fn image(config: ArenaConfig) -> (SeedImage, [u32; 2]) {
    let (steps, strs, ids) = constants(config);
    (SeedImage::new(order(), steps, strs, config), ids)
}

fn now(run: &Model) -> Occupancy {
    run.occupancy().expect("the run is seeded").now
}

/// A search's worth of values: nested ones, and each image under a rotation of the nodes
fn explore(run: &Model) -> Vec<Handle> {
    let a = run.get();
    let rot = perm_named(a, &[("n1", "n2"), ("n2", "n3"), ("n3", "n1")]).unwrap();
    (0..300)
        .flat_map(|seed| {
            let h = a.intern(&nested(seed, 3)).unwrap();
            [h, a.rt_permute_handle(h, &rot).unwrap()]
        })
        .collect()
}

#[test]
fn identical_runs_give_one_answer_and_leave_nothing_behind() {
    let (image, [all, pair]) = image(ArenaConfig::default());
    let mut first = None;
    for done in 0..5 {
        let run = image.open();
        assert_eq!(
            run.occupancy(),
            None,
            "a run holds nothing until it is used"
        );
        assert_eq!(
            image.leases(),
            Leases {
                opened: done + 1,
                released: done
            }
        );
        let seen = explore(&run);
        let a = run.get();
        assert_eq!(a.rt_fmt_tlc(Handle::from_raw(all)), "{n1, n2, n3}");
        assert_eq!(a.rt_fmt_tlc(Handle::from_raw(pair)), "<<7, \"a\">>");
        let held = run.occupancy().unwrap();
        assert!(held.now.values > held.start.values + 100);
        assert_eq!((held.start.models, held.now.models), (3, 3));
        let (handles, occupancy) = first.get_or_insert_with(|| (seen.clone(), held));
        assert_eq!((&seen, &held), (&*handles, &*occupancy), "run {done}");
    }
    assert_eq!(image.leases().outstanding(), 0);
}

#[test]
fn runs_at_once_share_the_seed_and_no_value() {
    let (image, _) = image(ArenaConfig::default());
    let (big, small) = (image.open(), image.open());
    let seeded = {
        small.get();
        now(&small)
    };
    thread::scope(|s| {
        for t in 0..4 {
            let a = big.get();
            s.spawn(move || (0..1000).for_each(|i| assert!(intern_int(a, 8 + t * 1000 + i).1)));
        }
    });
    assert_eq!(now(&big).values, seeded.values + 4000);
    assert_eq!(now(&small), seeded);
    assert_eq!(image.leases().outstanding(), 2);
    drop(big);
    assert_eq!(image.leases().outstanding(), 1);
    assert_eq!(now(&small), seeded);
}

/// A cloned image and a value reached again through a permutation are names for what is there
#[test]
fn aliases_and_symmetric_images_add_no_value() {
    let (image, [all, _]) = image(ArenaConfig::default());
    let alias = image.clone();
    let run = alias.open();
    assert_eq!(image.leases().outstanding(), 1);
    let a = run.get();
    let rot = perm_named(a, &[("n1", "n2"), ("n2", "n3"), ("n3", "n1")]).unwrap();
    let before = now(&run);
    assert_eq!(permute(a, all, &rot), all, "the group fixes the whole set");
    assert_eq!(now(&run), before);

    let owner = a.intern(&rec(vec![("owner", m("n1"))])).unwrap().raw();
    let orbit = now(&run).values;
    let second = permute(a, owner, &rot);
    let third = permute(a, second, &rot);
    assert_eq!(permute(a, third, &rot), owner);
    let whole = now(&run);
    assert_eq!(whole.values, orbit + 2);
    for _ in 0..50 {
        permute(a, third, &rot);
    }
    assert_eq!(now(&run), whole);
}

#[test]
fn occupancy_grows_with_distinct_values_and_not_with_repeats() {
    let (image, _) = image(ArenaConfig::default());
    let run = image.open();
    let a = run.get();
    let keys: Vec<Handle> = (0..10_000).map(|i| a.intern_int(i).unwrap()).collect();
    let scalars = now(&run);
    // 7 is the seed's
    assert_eq!(
        scalars.values,
        run.occupancy().unwrap().start.values + 9_999
    );
    let pair = |w: &[Handle]| a.intern_seq(w).unwrap();
    let pairs: Vec<Handle> = keys.windows(2).map(pair).collect();
    let grown = now(&run);
    assert_eq!(grown.values, scalars.values + 9_999);
    assert_eq!(
        grown.payload_bytes,
        scalars.payload_bytes + 9_999 * 2 * size_of::<Handle>() as u64
    );
    assert!(grown.table_bytes > scalars.table_bytes);
    for _ in 0..3 {
        assert_eq!(keys.windows(2).map(pair).collect::<Vec<_>>(), pairs);
    }
    assert_eq!(now(&run), grown);
}

#[test]
fn a_seed_that_does_not_replay_publishes_nothing() {
    let (steps, strs, _) = constants(ArenaConfig::default());
    let mut wrong = steps.clone();
    *wrong.last_mut().unwrap() ^= 1;
    let image = SeedImage::new(order(), wrong, strs.clone(), ArenaConfig::default());
    for _ in 0..2 {
        let run = image.open();
        assert!(run.get().is_empty(), "no constant is half seeded");
        assert!(run.unanswered().is_some());
        assert_eq!(run.occupancy(), None);
        assert!(matches!(run.checkpoint(), Err(CheckpointError::Seed(_))));
        // the run is settled, so a checkpoint cannot revive it
        assert_eq!(run.install(&[]), Err(RestoreError::InUse));
    }
    assert_eq!(image.leases().outstanding(), 0);

    // the same constants spelled right are another image, which the failures did not touch
    let good = SeedImage::new(order(), steps, strs, ArenaConfig::default());
    let run = good.open();
    assert!(!run.get().is_empty() && run.unanswered().is_none());
}

#[test]
fn a_checkpoint_crosses_to_another_run_under_the_same_ids() {
    let (image, _) = image(ArenaConfig::default());
    let run = image.open();
    let seen = explore(&run);
    let snap = run.checkpoint().unwrap();
    assert_eq!(image.check(&snap), Ok(()));
    let held = now(&run);
    let shown: Vec<String> = seen.iter().map(|&h| run.get().rt_fmt_tlc(h)).collect();
    drop(run);

    let next = image.open();
    next.install(&snap.to_bytes()).unwrap();
    // the run starts from all the checkpoint held, and the same work adds nothing
    let start = next.occupancy().unwrap().start;
    assert_eq!(
        (
            start.values,
            start.strings,
            start.models,
            start.payload_bytes
        ),
        (held.values, held.strings, held.models, held.payload_bytes)
    );
    assert_eq!(explore(&next), seen);
    assert_eq!(now(&next).values, held.values);
    let restored: Vec<String> = seen.iter().map(|&h| next.get().rt_fmt_tlc(h)).collect();
    assert_eq!(restored, shown);
}

/// Each snapshot is whole and names real values, but not by the ids this image gives them
#[test]
fn a_checkpoint_of_another_image_is_refused_by_what_differs() {
    let config = ArenaConfig::default();
    let (steps, strs, _) = constants(config);
    let (image, _) = image(config);
    let taken = |order: Vec<String>, steps: &[u32], strs: &[String], config| {
        SeedImage::new(order, steps.to_vec(), strs.to_vec(), config)
            .open()
            .checkpoint()
            .unwrap()
    };

    let narrow = ArenaConfig {
        shard_bits: 2,
        ..config
    };
    let (narrow_steps, narrow_strs, _) = constants(narrow);
    let mut longer = order();
    longer.push("n4".into());
    let cut = steps.len() - 5;
    let cases = [
        (InternArena::new().export_arena(), SeedMismatch::Unseeded),
        (
            taken(longer, &steps, &strs, config),
            SeedMismatch::NameOrder,
        ),
        (
            taken(order(), &steps[..cut], &strs, config),
            SeedMismatch::Steps,
        ),
    ];
    for (snap, why) in cases {
        assert_eq!(image.check(&snap), Err(why));
        let run = image.open();
        assert_eq!(
            run.install(&snap.to_bytes()),
            Err(RestoreError::IdentityMismatch)
        );
        // a refused checkpoint leaves the run to start over
        assert!(run.occupancy().is_none() && !run.get().is_empty());
    }
    let other = taken(order(), &narrow_steps, &narrow_strs, narrow);
    match image.check(&other) {
        Err(SeedMismatch::Layout { expected, found }) => {
            assert_eq!((expected.shard_bits, found.shard_bits), (6, 2));
            // a table holds no more than its ids can name, whatever the layout asks for
            assert_eq!(expected.shard_capacity, (1 << 26) - 1);
        }
        other => panic!("expected a layout mismatch, got {other:?}"),
    }
    assert_eq!(
        image.open().install(&other.to_bytes()),
        Err(RestoreError::IdentityMismatch)
    );
}

#[test]
fn a_full_arena_stops_its_run_and_cannot_be_checkpointed() {
    let config = ArenaConfig {
        shard_bits: 0,
        shard_capacity: 64,
    };
    let (image, _) = image(config);
    let run = image.open();
    let a = run.get();
    let full = (100..).find(|&i| !intern_int(a, i).1).unwrap();
    assert_eq!(now(&run).values, 64);
    assert!(matches!(
        a.intern_int(full),
        Err(RtError::Stop(ResourceStop::Capacity { .. }))
    ));
    assert!(matches!(
        run.checkpoint(),
        Err(CheckpointError::Unanswered(Unanswered::Stopped(
            ResourceStop::Capacity { .. }
        )))
    ));
    // values already held still answer, and another run of the image has the room back
    assert!(intern_int(a, 100).1);
    let next = image.open();
    assert!(intern_int(next.get(), full).1);
    assert!(next.checkpoint().is_ok());
}

#[test]
fn a_bound_value_belongs_to_its_arena() {
    let (a, b) = (InternArena::new(), InternArena::new());
    let pair = a.intern(&seq(ints(&[1, 2]))).unwrap();
    let bound = a.bind(pair).unwrap();
    assert_eq!(bound.handle(), pair);
    assert!(std::ptr::eq(bound.arena(), &a));
    assert_eq!(bound.get(), a.get(pair));
    assert!(bound == a.bind(pair).unwrap());
    assert!(bound != a.bind(a.empty_seq()).unwrap());
    // the other arena never gave the id, and its own empty sequence is not this one's
    assert!(matches!(b.bind(pair), Err(RtError::InvalidHandle(h)) if h == pair));
    assert!(a.bind(a.empty_seq()).unwrap() != b.bind(b.empty_seq()).unwrap());
}
