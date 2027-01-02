//! The models warpspec-gen wrote (model/gen/*.rs), as the `Spec` trait each generated module
//! implements through `models!`, and what every driver over it shares: how a run names its
//! model, how a check fails and where the search stopped

use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Report, Result, bail, eyre};
use serde_json::{Value, json};

use super::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals, check_err, cset, err_message};
use crate::trace;
pub(crate) use warpspec_store::spill::first_failure;
pub use warpspec_store::fp::{Fp128, FpKey};

pub(crate) use crate::check_order::{
    LevelStop, PrunedCheck as PrunedFail, SPEC_ERRORS, SafetyStop, StopReplay,
    check_post_init_stop as init_error, first_init_invariant_code as first_init_failure,
    init_fails_code as fails_initially,
};

mod adapters;
mod claims;
mod drivers;
mod fault;
mod model;
mod recovery;
mod registration;
mod registry;
mod runtime;
mod table;

pub use adapters::*;
pub use claims::*;
pub use drivers::*;
pub use fault::*;
pub use model::*;
pub use recovery::*;
pub use registry::*;
pub(crate) use runtime::*;
pub(crate) use table::*;

// the repository's own models, which build.rs finds beside this package only in a checkout
#[cfg(any(warpspec_repo_models, all(test, feature = "sweep")))]
crate::models! {
    ewd998_n3 => "../../../model/gen/ewd998_n3.rs",
    ewd998_n4 => "../../../model/gen/ewd998_n4.rs",
    ewd998big_n2 => "../../../model/gen/ewd998big_n2.rs",
    ewd998big_n4 => "../../../model/gen/ewd998big_n4.rs",
    ewd998p5_n4 => "../../../model/gen/ewd998p5_n4.rs",
    lm_c6 => "../../../model/gen/lm_c6.rs",
    lm_c7 => "../../../model/gen/lm_c7.rs",
    lm_c8 => "../../../model/gen/lm_c8.rs",
    lm_c9 => "../../../model/gen/lm_c9.rs",
    lm_c10 => "../../../model/gen/lm_c10.rs",
    lm_n4c3 => "../../../model/gen/lm_n4c3.rs",
    lm_n4c4 => "../../../model/gen/lm_n4c4.rs",
    lm_n4c5 => "../../../model/gen/lm_n4c5.rs",
    pc_r2 => "../../../model/gen/pc_r2.rs",
    pc_r3 => "../../../model/gen/pc_r3.rs",
    kvs_small => "../../../model/gen/kvs_small.rs",
    kvs_medium => "../../../model/gen/kvs_medium.rs",
    kvs_large => "../../../model/gen/kvs_large.rs",
    voting => "../../../model/gen/voting.rs",
    german_data => "../../../model/gen/german_data.rs",
    german_control => "../../../model/gen/german_control.rs",
    german_cmp => "../../../model/gen/german_cmp.rs",
    kvs_medium_nosym => "../../../model/gen/kvs_medium_nosym.rs",
    pc_a4 => "../../../model/gen/pc_a4.rs",
    trace_diehard => "../../../model/gen/trace_diehard.rs",
    trace_mcdieharder => "../../../model/gen/trace_mcdieharder.rs",
    trace_missionaries => "../../../model/gen/trace_missionaries.rs",
    trace_hanoi => "../../../model/gen/trace_hanoi.rs",
    trace_deadlock => "../../../model/gen/trace_deadlock.rs",
    trace_rich => "../../../model/gen/trace_rich.rs",
    trace_values => "../../../model/gen/trace_values.rs",
    trace_wideseq => "../../../model/gen/trace_wideseq.rs",
    trace_twoinv => "../../../model/gen/trace_twoinv.rs",
    continue_all => "../../../model/gen/continue_all.rs",
    trace_overflow => "../../../model/gen/trace_overflow.rs",
    trace_familycut => "../../../model/gen/trace_familycut.rs",
    trace_deadinv => "../../../model/gen/trace_deadinv.rs",
    trace_widedead => "../../../model/gen/trace_widedead.rs",
    trace_initinv => "../../../model/gen/trace_initinv.rs",
    trace_widenext => "../../../model/gen/trace_widenext.rs",
    trace_samelevel => "../../../model/gen/trace_samelevel.rs",
    trace_invdepths => "../../../model/gen/trace_invdepths.rs",
    view_init_error => "../../../model/gen/view_init_error.rs",
    view_init_inv => "../../../model/gen/view_init_inv.rs",
    live_stayslow => "../../../model/gen/live_stayslow.rs",
    live_weak => "../../../model/gen/live_weak.rs",
    live_strong => "../../../model/gen/live_strong.rs",
    live_idle => "../../../model/gen/live_idle.rs",
    live_unfair => "../../../model/gen/live_unfair.rs",
    live_eachdone => "../../../model/gen/live_eachdone.rs",
    live_loop => "../../../model/gen/live_loop.rs",
    live_anglestutter => "../../../model/gen/live_anglestutter.rs",
    live_square_order => "../../../model/gen/live_square_order.rs",
    live_source_atom => "../../../model/gen/live_source_atom.rs",
    live_counter => "../../../model/gen/live_counter.rs",
    live_counter_action => "../../../model/gen/live_counter_action.rs",
    live_counter_init => "../../../model/gen/live_counter_init.rs",
    live_term => "../../../model/gen/live_term.rs",
    live_review_enabled => "../../../model/gen/live_review_enabled.rs",
    live_review_mixed => "../../../model/gen/live_review_mixed.rs",
    live_strong_only => "../../../model/gen/live_strong_only.rs",
    live_action_order => "../../../model/gen/live_action_order.rs",
    live_pure_order => "../../../model/gen/live_pure_order.rs",
    live_init_order => "../../../model/gen/live_init_order.rs",
    live_init_replay => "../../../model/gen/live_init_replay.rs",
    live_init_prune_div => "../../../model/gen/live_init_prune_div.rs",
    live_safety_order => "../../../model/gen/live_safety_order.rs",
    live_safety_order_dead => "../../../model/gen/live_safety_order_dead.rs",
    live_fair_walk => "../../../model/gen/live_fair_walk.rs",
    live_ewd998_atd => "../../../model/gen/live_ewd998_atd.rs",
    live_aba_asyn_byz => "../../../model/gen/live_aba_asyn_byz.rs",
    trace_pruned => "../../../model/gen/trace_pruned.rs",
    trace_pruned_init => "../../../model/gen/trace_pruned_init.rs",
    pruned_seq_prop => "../../../model/gen/pruned_seq_prop.rs",
    init_prop_error => "../../../model/gen/init_prop_error.rs",
    init_prop_error_pruned => "../../../model/gen/init_prop_error_pruned.rs",
    seq_cap_enabled => "../../../model/gen/seq_cap_enabled.rs",
    pruned_seq_guard_fold => "../../../model/gen/pruned_seq_guard_fold.rs",
    pruned_seq_guard_fork => "../../../model/gen/pruned_seq_guard_fork.rs",
    pruned_seq_guard_elem => "../../../model/gen/pruned_seq_guard_elem.rs",
    spill_all_pruned => "../../../model/gen/spill_all_pruned.rs",
    spill_full_pruned => "../../../model/gen/spill_full_pruned.rs",
    pruned_unshown => "../../../model/gen/pruned_unshown.rs",
    pruned_kept_trace => "../../../model/gen/pruned_kept_trace.rs",
    trace_constraint_fault => "../../../model/gen/trace_constraint_fault.rs",
    sym_sparse => "../../../model/gen/sym_sparse.rs",
    sym_wide_seq => "../../../model/gen/sym_wide_seq.rs",
    sym_wide_split => "../../../model/gen/sym_wide_split.rs",
}

// a build outside the repository without the sweep feature has no models of its own
#[cfg(all(not(feature = "sweep"), not(warpspec_repo_models)))]
crate::models! {}

// with the sweep feature the runner binary lists its models instead (src/main.rs)

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bfs::test_support::{args, breadth_first};

    #[test]
    fn arena_unanswered_classifies_invalid_handle_as_internal_fault() {
        use warpspec_abi::wire::claim::{EngineStop, Progress, SearchExit, Stop};
        use warpspec_intern::{Handle, ResourceStop, Unanswered};

        let invalid = Unanswered::InvalidHandle(Handle::FAILED);
        let mapped_invalid = ArenaUnanswered::from_intern(&invalid);
        assert!(matches!(mapped_invalid, ArenaUnanswered::Internal(_)));
        assert!(matches!(
            mapped_invalid.into_stop(Progress::Unavailable),
            SearchExit::Stopped(EngineStop { reason: Stop::Internal { .. }, .. })
        ));

        let stopped = Unanswered::Stopped(ResourceStop::Capacity { table: "value" });
        let mapped_stopped = ArenaUnanswered::from_intern(&stopped);
        assert!(matches!(mapped_stopped, ArenaUnanswered::Unsettled(_)));
        assert!(matches!(
            mapped_stopped.into_stop(Progress::BeforeInit),
            SearchExit::Stopped(EngineStop { reason: Stop::Unsettled { .. }, .. })
        ));
    }

    #[test]
    fn decoder_failure_takes_precedence_over_visitor_output() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use warpspec_trace::layout::DecodeError;

        let result = Visitor::decode(|visitor| {
            visitor.0.int(7);
            Err(DecodeError::InvalidHandle(u32::MAX))
        });
        assert_eq!(result.unwrap_err().downcast_ref::<DecodeError>(), Some(&DecodeError::InvalidHandle(u32::MAX)));
        assert_eq!(Visitor::decode(|visitor| visitor.0.int(7)).unwrap(), trace::Val::Int(7));
    }

    // the registry a build with no models of its own lists, as the packaged crate's default
    // build does, under the release build's `-D warnings`, beside a caller's own `drop`
    mod empty_registry {
        #![deny(warnings)]
        pub fn drop(_: ()) {}
        crate::models! {}
    }

    #[test]
    fn a_completed_recount_has_no_competing_property_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use warpspec_abi::wire::{Property, PropertyStatus};
        assert!(!PropertyStatus::placed_failure(&PropertyStatus::Ok.record()));
        let failure = PropertyStatus::PropertyViolated { kind: Property::Action, property: "Step".into() };
        assert!(PropertyStatus::placed_failure(&failure.record()));
    }

    #[test]
    fn an_empty_registry_names_no_model_and_refuses_every_name() {
        let _runtime = crate::rt::test_support::runtime_alone();
        struct Never;
        impl WithModel for Never {
            type Out = ();
            fn run<P: Spec>(self) {
                unreachable!("an empty registry runs no model")
            }
        }
        empty_registry::drop(());
        assert!(<empty_registry::Models as Registry>::NAMES.is_empty());
        let e = <empty_registry::Models as Registry>::with("ewd998_n3", Never).unwrap_err();
        assert_eq!(e.to_string(), "unknown generated model ewd998_n3; have ");
    }

    #[test]
    fn a_check_of_a_cut_short_append_is_never_judged() {
        // TLC finds a violation in each: Inv in SeqCapEnabled's initial state, where ENABLED
        // tests Len(Append(s, 1)) of a sequence at its cap, and each Prop on the step the
        // CONSTRAINT prunes, where the check reads Append(s, 1) past the cap, its length or its
        // last element. The checker cannot hold that value, so the claim says so, or that these
        // models have no ordered walk to report the cut, rather than judge the cut-short one
        use warpspec_abi::wire::claim::{
            BfsExit, EngineStop, InitExit, InitFault, InitialCheck, Predicate, Search, SearchExit, Stop,
        };

        use crate::search::test_support::{claim, request};

        fn stops<P: Spec>() {
            let exit = claim::<P>(&request::<P>(Search::Bfs), &crate::Storage::default()).unwrap();
            let outcome = exit.claim().outcome();
            let SearchExit::Stopped(EngineStop { reason: Stop::Internal { message }, .. }) = outcome else {
                panic!("{}: {outcome:?}", P::meta().name);
            };
            assert_eq!(message.as_str(), "missing original build evidence", "{}", P::meta().name);
        }
        let _runtime = crate::rt::test_support::runtime_alone();
        let exit = claim::<seq_cap_enabled::Params>(&request::<seq_cap_enabled::Params>(Search::Bfs), &crate::Storage::default()).unwrap();
        let SearchExit::Bfs(BfsExit::InitFailure(InitExit { failure: InitFault::Check(InitialCheck::Invariant { which, predicate, .. }), .. })) = exit.claim().outcome() else {
            panic!("{:?}", exit.claim().outcome());
        };
        assert_eq!((which.index, predicate), (1, &Predicate::EncodingOverflow { reason: None }));
        stops::<pruned_seq_prop::Params>();
        stops::<pruned_seq_guard_fold::Params>();
        stops::<pruned_seq_guard_fork::Params>();
        stops::<pruned_seq_guard_elem::Params>();
    }

    #[test]
    fn enabled_over_a_cut_short_append_stops_the_run() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC finds Inv violated in the initial state, where ENABLED tests Len(Append(s, 1))
        // of a sequence at its cap; the checker cannot hold that value, so it stops rather
        // than evaluate ENABLED on the cut-short one and pass
        let e = breadth_first(&args("seq_cap_enabled"), 1).run::<seq_cap_enabled::Params>().unwrap_err();
        assert_eq!(
            e.to_string(),
            "checker error: encoding overflow in invariant Inv"
        );
    }

    #[test]
    fn a_lookup_probes_past_collisions_and_stops_at_empty_or_cap() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type M = Collide<false>;
        let table = FpTable::new(4, slot_hash::<M>()).unwrap();
        let fps = [10u64, 20, 30, 40];
        for &fp in &fps[..3] {
            assert!(matches!(table.insert(fp), Inserted::Added(_)));
            assert!(table.find_slot(fp).is_some());
        }
        assert_eq!(table.find_slot(fps[3]), None);
        assert!(matches!(table.insert(fps[3]), Inserted::Added(_)));
        for &fp in &fps {
            assert!(table.find_slot(fp).is_some());
        }
        // table is completely full: absent key must still terminate and return false
        assert_eq!(table.find_slot(99), None);
        assert_eq!(table.insert(99), Inserted::Full);
    }

    /// Levels below the root of [`Collide`]'s binary tree
    const TREE_LEVELS: u64 = 6;

    /// A binary tree of states `[a, b]`, `b` one of the `2^a` nodes of level `a`, each with
    /// children `[a + 1, 2b]` and `[a + 1, 2b + 1]` down to level [`TREE_LEVELS`], whose 64-bit
    /// fingerprint drops `b`'s lowest bit, so each pair of siblings collides, while
    /// `fingerprint_hi` hashes the whole state. When `INV`, the invariant fails on the last
    /// node of the deepest level, which only the odd children lead to
    struct Collide<const INV: bool>;

    impl<const INV: bool> Spec for Collide<INV> {
        const W: usize = 2;
        type St = [u64; 2];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "collide_mock",
                code: ModelCode::Generated(b"collide_mock"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["a", "b"],
                slot_names: &["Step", "Step"],
                tlc_action_ids: &[0, 0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 2]; 1] = [[0, 0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0], w[1]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] == TREE_LEVELS {
                return 0;
            }
            for t in [[s[0] + 1, 2 * s[1]], [s[0] + 1, 2 * s[1] + 1]] {
                sink.generated();
                sink.emit(&t);
            }
            2
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(INV && *s == [TREE_LEVELS, (1 << TREE_LEVELS) - 1])
        }

        fn fingerprint(s: &Self::St) -> u64 {
            ((s[0] + 1) << 40) | ((s[1] >> 1) + 1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            (((s[0] + 1) << 40) | (s[1] + 1)).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp.wrapping_mul(0x9e37_79b9_7f4a_7c15) % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, i: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[i] as i64))
        }

        fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[i].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] < TREE_LEVELS {
                f(0, &[s[0] + 1, 2 * s[1]]);
                f(1, &[s[0] + 1, 2 * s[1] + 1]);
            }
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            let mut count = 0;
            if s[0] < TREE_LEVELS {
                for (slot, state) in [[s[0] + 1, 2 * s[1]], [s[0] + 1, 2 * s[1] + 1]].iter().enumerate() {
                    count += 1;
                    if visit(OrderedBuild { slot: slot as u32, copies: 1, cursor: &[], outcome: BuildOutcome::Kept, state }) {
                        break;
                    }
                }
            }
            OrderedWalk::Walked(count)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    /// (distinct, generated_all, depth) of a run's JSON
    fn tree_counts(v: &Value) -> (u64, u64, u64) {
        (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
    }

    #[test]
    fn wide_keys_keep_apart_states_whose_64_bit_fingerprints_collide() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (narrow, wider) = (args("collide_mock"), GenArgs { fp128: true, ..args("collide_mock") });
        // a 64-bit run keeps one state of each colliding pair: the root and one child a level,
        // each generating two successors; 128 bits keep all 2^7 - 1 nodes of the tree
        let plain = (TREE_LEVELS + 1, 1 + 2 * TREE_LEVELS, TREE_LEVELS + 1);
        let wide = ((1 << (TREE_LEVELS + 1)) - 1, (1 << (TREE_LEVELS + 1)) - 1, TREE_LEVELS + 1);
        for threads in [1, 4] {
            let v = breadth_first(&narrow, threads).run::<Collide<false>>().unwrap();
            assert_eq!(tree_counts(&v), plain, "64-bit, {threads} threads");
            let v = breadth_first(&wider, threads).run::<Collide<false>>().unwrap();
            assert_eq!(tree_counts(&v), wide, "128-bit, {threads} threads");
        }
    }

    #[test]
    fn wide_keys_reach_and_trace_a_violation_behind_a_collision() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (narrow, wider) = (args("collide_mock"), GenArgs { fp128: true, ..args("collide_mock") });
        for threads in [1, 4] {
            // the 64-bit run keeps the even child of each pair, so it never meets the violation
            let v = breadth_first(&narrow, threads).run::<Collide<true>>().unwrap();
            assert_eq!(tree_counts(&v), (TREE_LEVELS + 1, 1 + 2 * TREE_LEVELS, TREE_LEVELS + 1), "{threads} threads");
            let e = breadth_first(&wider, threads).run::<Collide<true>>().unwrap_err();
            let stop = e.downcast_ref::<Stopped>().unwrap_or_else(|| panic!("{threads} threads: expected Stopped, got {e:#}"));
            assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") }, "{threads} threads");
            // the behavior to it runs through the odd child at every level, each of which
            // collides with its even sibling on 64 bits
            let text = &stop.rendered().expect("a trace").text;
            let want: String = (0..=TREE_LEVELS)
                .map(|a| {
                    let action = if a == 0 { "Initial predicate" } else { "Step" };
                    format!("State {}: <{action}>\n/\\ a = {a}\n/\\ b = {}\n", a + 1, (1u64 << a) - 1)
                })
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(text.trim_end(), format!("Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n{want}").trim_end(), "{threads} threads");
        }
    }

    #[test]
    fn a_wide_table_adds_each_key_once_across_racing_inserts() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type M = Collide<false>;
        // 4096 keys in 2048 pairs sharing a low word, inserted twice over by 8 threads in
        // different orders into a table with room for 8192
        let keys: Vec<Fp128> = (0..4096u64).map(|i| Fp128 { lo: (i >> 1) + 1, hi: i.rotate_left(17) | 1 }).collect();
        let table = FpTable::<Fp128>::new(8192, slot_hash::<M>()).unwrap();
        let added = std::sync::atomic::AtomicU64::new(0);
        std::thread::scope(|sc| {
            for t in 0..8u64 {
                let (keys, table, added) = (&keys, &table, &added);
                sc.spawn(move || {
                    for j in 0..keys.len() as u64 {
                        let k = keys[((j * 2_654_435_761 + t * 977) % keys.len() as u64) as usize];
                        match table.insert(k) {
                            Inserted::Added(_) => {
                                added.fetch_add(1, Ordering::Relaxed);
                            }
                            Inserted::Present(_) => {}
                            Inserted::Full => panic!("the table has room for every key"),
                        }
                    }
                });
            }
        });
        assert_eq!(added.into_inner(), 4096);
        let mut held: Vec<Fp128> = (0..8192).filter_map(|i| table.key_at(i)).collect();
        held.sort_unstable();
        let mut want = keys.clone();
        want.sort_unstable();
        assert_eq!(held, want);
        for &k in &keys {
            assert!(table.find_slot(k).is_some());
        }
        // a key that shares a held key's low word but not its high one is absent
        assert_eq!(table.find_slot(Fp128 { lo: 1, hi: 7 }), None);
    }
}
