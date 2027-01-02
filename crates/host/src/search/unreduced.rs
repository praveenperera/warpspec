//! Unreduced concrete-state temporal search under SYMMETRY (`TemporalGraph::FullStates`)
//!
//! After the reduced orbit search finishes safety checks with TLC's symmetry-reduced counts,
//! this pass explores every concrete state (keyed on raw state words without symmetry
//! canonicalization), checking only temporal properties and fairness while leaving invariants,
//! initial/action properties, deadlock, and runtime effects alone

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::wire::LivenessStats;
use warpspec_abi::wire::claim::{Check, Lasso, Path};

use super::evidence::{finite_path_from_lineage, lasso_from_lineage};
use super::frontier::Discovered;
use super::lineage::Lineage;
use super::row::{check_ordered_walk, named_check};
use super::visited::{Admitted, IndexStop, Numbering, Visited};
<<<<<<< HEAD
use crate::Storage;
use crate::check_order::{AtomRaised, Item};
||||||| 3e86a7b80
use crate::Storage;
use crate::check_order::Item;
=======
use crate::ResolvedStorage;
use crate::check_order::Item;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use crate::generated::{BuildOutcome, Spec};
use crate::init_order::{ClaimRoot, claim_roots};
use crate::liveness::claim::{Generated, Next, Recorder};

/// Outcome of the unreduced concrete-state liveness pass
pub(super) enum Outcome<St> {
    Passed { stats: LivenessStats },
    Lasso { lasso: Lasso, stats: LivenessStats },
    /// A finite path that violates the safety part of `property`
    Prefix { property: Check, path: Path, stats: LivenessStats },
    /// A temporal atom raised
    Raised(AtomRaised<St>),
    Full(IndexStop),
}

struct MuteGuard(Option<crate::rt::Mute>);

impl MuteGuard {
    fn enter<P: Spec>() -> Self {
        if P::meta().runtime.is_some() {
            Self(Some(crate::rt::mute(crate::rt::Mute::All)))
        } else {
            Self(None)
        }
    }
}

impl Drop for MuteGuard {
    fn drop(&mut self) {
        if let Some(prev) = self.0 {
            crate::rt::mute(prev);
        }
    }
}

fn unreduced_stop(what: &str) -> color_eyre::eyre::Report {
    crate::HostStop::unsupported(format!(
        "under the SYMMETRY, the search over every state for the temporal PROPERTIES met an error on a state the search by orbits did not stand for: {what}"
    ))
    .into()
}

/// Checks temporal PROPERTIES over the full concrete state graph
<<<<<<< HEAD
pub(super) fn check<P: Spec>(storage: &Storage) -> Result<Outcome<P::St>> {
||||||| 3e86a7b80
pub(super) fn check<P: Spec>(storage: &Storage) -> Result<Outcome> {
=======
pub(super) fn check<P: Spec>(storage: &ResolvedStorage) -> Result<Outcome> {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    let meta = P::meta();
    if meta.runtime.is_some_and(|rt| rt.one_worker) {
        return Err(crate::HostStop::unsupported(
            "temporal PROPERTIES under SYMMETRY cannot run a second pass when the model writes TLC registers or random draws",
        )
        .into());
    }
    let _mute = MuteGuard::enter::<P>();
    let mut recorder = Recorder::<P>::new_full_states(storage.live_spill())?;
    let mut table = Visited::new_concrete(storage, Numbering::Numbered)?;
    let mut states = Discovered::<P>::new(storage.state_spill().as_ref())?;
    let mut lineage = Lineage::new(storage.lineage_spill().as_ref())?;

    let mut gen_all = meta.init_generated;
    let mut gen_kept = 0u64;
    for (at, item) in claim_roots::<P>(CheckMode::Bfs) {
        let ordinal = u64::from(at);
        let (state, init_index) = match item {
            ClaimRoot::Listed(Item::Kept(index)) => (P::init()[index], index),
            ClaimRoot::Listed(Item::Pruned(_)) | ClaimRoot::Unkeyed(_) => continue,
        };
        gen_kept = gen_kept.checked_add(1).ok_or_else(|| eyre!("generated count overflow"))?;
        table.start_row(states.len());
        match table.admit::<P>(states.len() as u64, &state) {
            Ok(Admitted::New) => {
                states.push(&state)?;
                lineage.push_root(ordinal, u32::try_from(init_index)?)?;
                if let Some(raised) = recorder.admit(&state, true)? {
                    return Ok(Outcome::Raised(raised));
                }
            }
            Ok(Admitted::Repeat(_)) => {}
            Err(stop) => return Ok(Outcome::Full(stop)),
        }
    }
    recorder.start()?;

    let init_count = states.len() as u64;
    let mut expanded = 0usize;
    let mut level_end = states.len();
    let mut level = 1u64;
    if let Err(stop) = table.start_level(level_end) {
        return Ok(Outcome::Full(stop));
    }

    let mut kept: Vec<(u32, P::St)> = Vec::new();
    while expanded < states.len() {
        if expanded == level_end {
            level += 1;
            level_end = states.len();
            if let Err(stop) = table.start_level(level_end) {
                return Ok(Outcome::Full(stop));
            }
            states.start_level(true);
            states.drop_before(expanded)?;
        }
        let index = expanded;
        let state = states.get(index)?;
        if meta.runtime.is_some() {
            crate::rt::set_level(level);
            crate::rt::expand_begin();
        }
        kept.clear();
        table.start_row(states.len());
        let mut row_kept = 0u64;
        let mut built = 0u64;
        let mut build_failed: Option<&'static str> = None;
        let mut storage_stop: Option<IndexStop> = None;
        let mut host_err: Option<color_eyre::eyre::Report> = None;
        let mut atom_raised: Option<AtomRaised<P::St>> = None;

        let walked = P::ordered_builds(&state, &mut |b| {
            if b.copies == 0 {
                build_failed = Some("malformed build evidence");
                return true;
            }
            built = built.saturating_add(u64::from(b.copies));
            match b.outcome {
                BuildOutcome::Kept => {
                    for _ in 0..b.copies {
                        let kept_ord = row_kept;
                        row_kept += 1;
                        gen_all = gen_all.saturating_add(1);
                        gen_kept = gen_kept.saturating_add(1);
                        let t = *b.state;
                        match table.admit::<P>(states.len() as u64, &t) {
                            Ok(Admitted::New) => {
                                let id = match u32::try_from(states.len()) {
                                    Ok(id) => id,
                                    Err(_) => {
                                        host_err = Some(eyre!("checker error: the liveness graph has over 2^32 states"));
                                        return true;
                                    }
                                };
                                if let Err(e) = states.push(&t) {
                                    host_err = Some(e);
                                    return true;
                                }
                                if let Err(e) = lineage.push(index as u64, kept_ord) {
                                    host_err = Some(e);
                                    return true;
                                }
                                match recorder.admit(&t, false) {
                                    Ok(None) => {}
                                    Ok(Some(raised)) => {
                                        atom_raised = Some(raised);
                                        return true;
                                    }
                                    Err(e) => {
                                        host_err = Some(e);
                                        return true;
                                    }
                                }
                                kept.push((id, t));
                            }
                            Ok(Admitted::Repeat(Some(id))) => match u32::try_from(id) {
                                Ok(id) => kept.push((id, t)),
                                Err(_) => {
                                    host_err = Some(eyre!("checker error: discovery id overflow"));
                                    return true;
                                }
                            },
                            Ok(Admitted::Repeat(None)) => {
                                host_err = Some(eyre!("checker error: unnumbered visited set in liveness"));
                                return true;
                            }
                            Err(stop) => {
                                storage_stop = Some(stop);
                                return true;
                            }
                        }
                    }
                    false
                }
                BuildOutcome::Intermediate | BuildOutcome::Pruned { .. } => {
                    gen_all = gen_all.saturating_add(u64::from(b.copies));
                    false
                }
                BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                    build_failed = Some("computing a successor");
                    true
                }
            }
        });

        if let Some(stop) = storage_stop {
            return Ok(Outcome::Full(stop));
        }
        if let Some(e) = host_err {
            return Err(e);
        }
        if let Some(raised) = atom_raised {
            return Ok(Outcome::Raised(raised));
        }
        if let Some(why) = build_failed {
            return Err(unreduced_stop(why));
        }
        if let Err(why) = check_ordered_walk(walked, built) {
            bail!("checker error: {why} in unreduced liveness");
        }

        let initial = (index as u64) < init_count;
        match recorder.expanded(index as u32, &state, initial, &kept)? {
            Next::Passed => {}
            Next::Atom(raised) => return Ok(Outcome::Raised(raised)),
            Next::Safety { check, path } => {
                let property = named_check(check, meta.live.checks[check].0).ok_or_else(|| eyre!("missing temporal property"))?;
                let path = finite_path_from_lineage::<P>(&lineage, &table, &path)?;
                return Ok(Outcome::Prefix { property, path, stats: recorder.stats() });
            }
        }
        expanded += 1;
    }

    let threads = storage.workers.map_or(1, std::num::NonZeroUsize::get);
    let generated = Generated { all: gen_all, kept: gen_kept };
    let (cycle, stats) = recorder.finish(threads, generated)?;
    match cycle {
        None => Ok(Outcome::Passed { stats }),
        Some(cycle) => {
            let lasso = lasso_from_lineage::<P>(&lineage, &table, meta.live.checks[cycle.check].0, &cycle)?;
            Ok(Outcome::Lasso { lasso, stats })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Storage;
    use crate::generated::{
        GenSink, InitReplay, LiveMeta, ModelCode, OrderedBuild, OrderedWalk, OverflowAction,
        SpecMeta,
    };

    const fn live_meta() -> LiveMeta {
        LiveMeta {
            on: true,
            state_atoms: 1,
            step_atoms: 0,
            atom_names: &["A"],
            fair: &[],
            init: &[],
            action: &[],
            checks: &[("Live", &[], &[])],
            tableau: None,
            solutions: &[],
            safety_sinks: &[],
        }
    }

    /// Minimal spec for testing `unreduced::check` walk validation:
    /// - `MODE = 0`: truncated walk (emits 1 build, returns `OrderedWalk::Walked(0)`)
    /// - `MODE = 1`: saturated walk (emits 1 build, returns `OrderedWalk::Walked(u32::MAX)`)
    struct BadWalkSpec<const MODE: u8>;

    impl<const MODE: u8> Spec for BadWalkSpec<MODE> {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "bad_walk_unreduced",
                code: ModelCode::Generated(b"bad_walk_unreduced"),
                check_deadlock: true,
                symmetry: true,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: live_meta(),
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
            0
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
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

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            bail!("no overflow")
        }

        fn ordered_builds(
            s: &Self::St,
            visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool,
        ) -> OrderedWalk {
            let _ = visit(OrderedBuild {
                slot: 0,
                copies: 1,
                cursor: &[0],
                outcome: BuildOutcome::Kept,
                state: s,
            });
            match MODE {
                0 => OrderedWalk::Walked(0),
                1 => OrderedWalk::Walked(u32::MAX),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn unreduced_check_rejects_truncated_and_saturated_walks() {
        let storage = Storage::default().resolve().unwrap();
        let err_trunc = match check::<BadWalkSpec<0>>(&storage) {
            Err(e) => e,
            Ok(_) => panic!("expected truncated walk error"),
        };
        assert!(format!("{err_trunc:#}").contains("missing original build evidence"), "{err_trunc:#}");

        let err_sat = match check::<BadWalkSpec<1>>(&storage) {
            Err(e) => e,
            Ok(_) => panic!("expected saturated walk error"),
        };
        assert!(format!("{err_sat:#}").contains("missing original build evidence"), "{err_sat:#}");

        assert_eq!(check_ordered_walk(OrderedWalk::Walked(2), 2), Ok(()));
        assert!(check_ordered_walk(OrderedWalk::Walked(1), 2).is_err());
        assert!(check_ordered_walk(OrderedWalk::Walked(u32::MAX), u64::from(u32::MAX)).is_err());
        assert!(check_ordered_walk(OrderedWalk::Missing, 0).is_err());
        assert!(check_ordered_walk(OrderedWalk::Malformed, 0).is_err());
    }

    /// Two-word spec whose initial states are the raw preimages of `0` under `state_fp` and
    /// `state_fp_hi`, each with a self-loop transition
    struct ZeroPreimageSpec;

    impl Spec for ZeroPreimageSpec {
        const W: usize = 2;
        type St = [u64; 2];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "zero_preimage_unreduced",
                code: ModelCode::Generated(b"zero_preimage_unreduced"),
                check_deadlock: true,
                symmetry: true,
                init_generated: 2,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["m", "s"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: live_meta(),
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 2]; 2] = [
                [0, 0xe9e0_033e_3bad_af36],
                [0, 0xc25a_bb1c_bd5e_0221],
            ];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0], w[1]]
        }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
            0
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] ^ s[1]).max(1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17).max(1)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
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

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            bail!("no overflow")
        }

        fn ordered_builds(
            s: &Self::St,
            visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool,
        ) -> OrderedWalk {
            let _ = visit(OrderedBuild {
                slot: 0,
                copies: 1,
                cursor: &[0],
                outcome: BuildOutcome::Kept,
                state: s,
            });
            OrderedWalk::Walked(1)
        }
    }

    #[test]
    fn unreduced_check_terminates_on_zero_fingerprint_preimages() {
        for storage in [
            Storage::default().resolve().unwrap(),
            Storage {
                table: crate::storage::Table::Wide,
                ..Default::default()
            }.resolve().unwrap(),
        ] {
            match check::<ZeroPreimageSpec>(&storage).expect("unreduced check") {
                Outcome::Passed { stats } => {
                    assert_eq!(stats.states, 2);
                    assert_eq!(stats.edges, 2);
                }
                Outcome::Lasso { .. } | Outcome::Prefix { .. } => panic!("unexpected violation"),
                Outcome::Raised(_) => panic!("unexpected atom error"),
                Outcome::Full(stop) => panic!("unexpected capacity stop: {stop:?}"),
            }
        }
    }
}
