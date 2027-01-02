//! Shared GPU liveness pass orchestration: graph recording, Init-order checking, product
//! reachability, coloring SCC decomposition with trimming, fairness verdicts, and lasso
//! reconstruction + validation.
//!
//! Both `warpspec-cuda` (direct PTX kernels and the host PTX simulator) and `warpspec-metal`
//! (MSL kernels) implement [`LiveDevice`] and delegate the entire host algorithm to [`run`].

mod product;
mod record;
mod tableau;
mod validate;

use std::borrow::Cow;
use std::fmt;
use std::time::Instant;

use warpspec_lir::admission::{self, Admitted};
use warpspec_lir::meta::{AtomError, Check, InitItem, Stop};
use warpspec_trace::Lasso;

use crate::Totals;
use crate::error::LiveError;
use product::{State, check};
use record::record;
pub use tableau::{BAND_EDGES, GraphSizes, Tableau, TableauLayout, TableauWords, graph_sizes};

/// How the liveness pass ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every check holds.
    Holds,
    /// The search stopped on an invariant, a deadlock, or an encoding overflow.
    Stopped(Stop),
    /// Evaluating a liveness atom raised an error.
    AtomError(AtomError),
    /// PROPERTY `property`'s initial predicate is false on this initial state in Init's order.
    InitialViolated { property: String, at: InitItem },
    /// Check `check` of `property` failed, with a lasso the host checked against the graph.
    Temporal {
        property: String,
        check: usize,
        lasso: Lasso,
        /// The product cells the lasso walks, stuttering steps kept
        walk: ProductWalk,
    },
    /// At this depth several steps or states fail differently, and which one TLC names
    /// depends on the order a one-worker search meets them, which the GPU does not keep.
    Unordered(String),
}

/// A fair accepting cycle of the product of the state graph with a check's tableau, and the
/// path to it from an initial state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProductWalk {
    /// Each node's state words and tableau node, the stem followed by one turn of the cycle,
    /// whose last node steps back to `close`.
    pub nodes: Vec<(Vec<u64>, u32)>,
    /// Where the cycle starts.
    pub close: usize,
    /// For each acceptance set of the check, a node of the cycle in it.
    pub witnesses: Vec<usize>,
}

/// A finished liveness pass.
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub verdict: Verdict,
    pub device: String,
    /// The recording's visited-set slots.
    pub slots: u64,
    /// Buffer allocation and clearing.
    pub setup_s: f64,
    /// The recording search.
    pub search_s: f64,
    /// The product checks after recording.
    pub check_s: f64,
    /// Steps Next generated that the recording kept, stuttering steps aside; a run that
    /// stopped counts the steps up to its stop.
    pub steps: u64,
    /// The most reachable product cells of any check.
    pub product_nodes: u64,
    /// Kernel launches/dispatches each check took.
    pub launches: Vec<u64>,
}

/// The 18 product sweeps executed during each liveness check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sweep {
    ReachInit,
    ReachStep,
    LabInit,
    ColInit,
    ColStep,
    MarkInit,
    MarkStep,
    Settle,
    FlagsCell,
    FlagsEdge,
    Verdict,
    Prune,
    Start,
    SeekInit,
    SeekStep,
    TrimInit,
    TrimEdge,
    TrimCell,
}

impl Sweep {
    pub const ALL: [Sweep; 18] = [
        Sweep::ReachInit,
        Sweep::ReachStep,
        Sweep::LabInit,
        Sweep::ColInit,
        Sweep::ColStep,
        Sweep::MarkInit,
        Sweep::MarkStep,
        Sweep::Settle,
        Sweep::FlagsCell,
        Sweep::FlagsEdge,
        Sweep::Verdict,
        Sweep::Prune,
        Sweep::Start,
        Sweep::SeekInit,
        Sweep::SeekStep,
        Sweep::TrimInit,
        Sweep::TrimEdge,
        Sweep::TrimCell,
    ];
}

/// Scalar parameters for one product sweep dispatch.
#[derive(Clone, Copy, Debug, Default)]
pub struct SweepArgs {
    pub lo: u64,
    pub n: u64,
    pub round: u64,
    pub need: u32,
    pub need_x: u32,
}

/// Recording control words read back after `seed` or `expand`.
#[derive(Clone, Copy, Debug, Default)]
pub struct RecCtl {
    pub states: u64,
    pub edges: u64,
    pub gen_all: u64,
    pub gen_in: u64,
    pub err: u64,
    pub inv_key: u32,
    /// Three `(min, max)` pairs: `[action_violation, step_atom_err, state_atom_err]`.
    pub act_minmax: [(u64, u64); 3],
}

/// Backend adapter for the shared GPU liveness pass ([`run`]).
pub trait LiveDevice {
    fn device_name(&self) -> String;
    fn backend_label(&self) -> &'static str;
    fn slots(&self) -> u64;

    /// Resets the three `(min, max)` failure pairs in recording control words to `(MAX, 0)`.
    fn reset_act_mins(&mut self) -> Result<(), LiveError>;

    /// Launches `lv_seed` over `0..n_init`.
    fn seed(&mut self, n_init: u64) -> Result<(), LiveError>;

    /// Launches `lv_expand` over `lo..lo + n` with `deadlock` flag.
    fn expand(&mut self, lo: u64, n: u64, deadlock: bool) -> Result<(), LiveError>;

    /// Launches `lv_resolve` over `m` real edges starting at edge offset `n`.
    fn resolve(&mut self, n: u32, m: u32) -> Result<(), LiveError>;

    /// Reads the recording control words.
    fn read_rec_ctl(&self) -> Result<RecCtl, LiveError>;

    /// Reads `init_err` (`3 * n_init` u32s: `[temp_err, state_err, inv]` per initial state),
    /// borrowing unified memory in place when possible.
    fn read_init_err(&self, n_init: u64) -> Result<Cow<'_, [u32]>, LiveError>;

    /// Reads initial states' state-atom bits (`n_init * sw` u64 words), borrowing unified
    /// memory in place when possible.
    fn read_init_sbits(&self, n_init: u64, sw: usize) -> Result<Cow<'_, [u64]>, LiveError>;

    /// Prepares product buffers and tableau for check `c`: zeroes product arrays & `pctl`,
    /// sets `P_FOUND = NONE`, and uploads any per-check tableau buffers.
    fn prepare_check(&mut self, c: usize, chk: &Check) -> Result<(), LiveError>;

    /// Zeroes the component flags buffer (`flags`).
    fn clear_flags(&mut self) -> Result<(), LiveError>;

    /// Reads product control word `idx` (`P_*`).
    fn read_pctl(&self, idx: usize) -> Result<u32, LiveError>;

    /// Writes product control word `idx` (`P_*`).
    fn write_pctl(&mut self, idx: usize, val: u32) -> Result<(), LiveError>;

    /// Runs a batch of product sweeps for check `c`.
    ///
    /// On Metal, all sweeps in `sweeps` are encoded into a single command buffer.
    /// On CUDA, each sweep is launched directly onto the default stream.
    fn run_sweeps(&mut self, c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError>;

    /// Reads `reach[cell]` during lasso stem reconstruction.
    fn read_reach(&self, cell: u32) -> Result<u32, LiveError>;
    /// Reads `par[cell]` during lasso stem reconstruction.
    fn read_par(&self, cell: u32) -> Result<u32, LiveError>;
    /// Reads `col[cell]` during lasso seek parent reconstruction.
    fn read_col(&self, cell: u32) -> Result<u32, LiveError>;
    /// Reads `fw` 32-bit flag words for component `root`.
    fn read_flags(&self, root: u32, fw: u32) -> Result<Vec<u32>, LiveError>;
    /// Reads `w` state words for recorded state `s`.
    fn read_state_words(&self, s: u32, w: usize) -> Result<Vec<u64>, LiveError>;
    /// Reads `sw` state-atom words for recorded state `s`, borrowing unified memory in place when possible.
    fn read_state_bits(&self, s: u32, sw: usize) -> Result<Cow<'_, [u64]>, LiveError>;
    /// Reads `ew` step-atom words for recorded edge `e`, borrowing unified memory in place when possible.
    fn read_step_bits(&self, e: u64, ew: usize) -> Result<Cow<'_, [u64]>, LiveError>;
    /// Visits every recorded edge `(edge_index, src, dst)` in `lo..hi` without forcing
    /// unified-memory backends to clone the entire level's edge arrays.
    fn scan_edges(
        &self,
        lo: u64,
        hi: u64,
        visit: &mut dyn FnMut(u64, u32, u32) -> Result<(), LiveError>,
    ) -> Result<(), LiveError>;
}

/// Parameters for [`run`].
#[derive(Clone, Debug)]
pub struct RunParams {
    pub cap_states: u64,
    pub cap_edges: u64,
    pub n_init: u32,
    pub kept_id: Vec<usize>,
    pub deadlock: bool,
    pub setup_s: f64,
}

fn checker(why: impl fmt::Display) -> LiveError {
    LiveError::Failed(format!("checker error: {why}"))
}

/// Runs the liveness recording search and temporal property checks on `dev`.
pub fn run<D: LiveDevice>(
    dev: &mut D,
    admitted: Admitted<'_, admission::Live>,
    params: RunParams,
) -> Result<Outcome, LiveError> {
    let (meta, live) = (admitted.meta(), admitted.tables());
    let slots = dev.slots();
    let device = dev.device_name();
    let mut state = State {
        dev,
        meta,
        live,
        n: 0,
        m: 0,
        n_init: params.n_init,
        kept_id: params.kept_id,
        levels: Vec::new(),
        bands: Vec::new(),
        launches: 0,
    };

    let start = Instant::now();
    let mut tot = Totals {
        gen_in: meta.init_states() as u64,
        gen_all: meta.init_generated,
        ..Totals::default()
    };
    let verdict = record(&mut state, &mut tot, params.deadlock)?;
    let steps = state.dev.read_rec_ctl()?.edges;
    let search_s = start.elapsed().as_secs_f64();
    let t_check = Instant::now();
    let mut product_nodes = 0;
    let mut launches = Vec::new();
    let verdict = match verdict {
        Some(v) => v,
        None => {
            if u64::from(state.n) != params.cap_states || u64::from(state.m) != params.cap_edges {
                return Err(checker(format!(
                    "the liveness search recorded {} states and {} steps, the safety search {} and {}",
                    state.n, state.m, params.cap_states, params.cap_edges
                )));
            }
            state.dev.resolve(state.n, state.m)?;
            let mut found = Verdict::Holds;
            for (c, chk) in live.checks.iter().enumerate() {
                let before = state.launches;
                let (lasso, nodes) = check(&mut state, c, chk)?;
                launches.push(state.launches - before);
                product_nodes = product_nodes.max(nodes);
                if let Some((lasso, walk)) = lasso {
                    found = Verdict::Temporal {
                        property: chk.property.clone(),
                        check: c,
                        lasso,
                        walk,
                    };
                    break;
                }
            }
            found
        }
    };
    Ok(Outcome {
        totals: tot,
        verdict,
        device,
        slots,
        setup_s: params.setup_s,
        search_s,
        check_s: t_check.elapsed().as_secs_f64(),
        steps,
        product_nodes,
        launches,
    })
}

#[cfg(test)]
mod tests {
    use warpspec_lir::meta::Node;

    use super::*;
    use crate::abi::ERR_DEADLOCK;
    use warpspec_lir::meta::{AtomPhase, LIVE_TRAPPED, LiveMeta};

    fn node(init: bool, lits: &[u32], succ: &[u32]) -> Node {
        Node {
            init,
            lits: lits.to_vec(),
            succ: succ.to_vec(),
        }
    }

    /// `k` nodes with no literal or successor, and `n_acc` acceptance sets of which only the
    /// first holds a node
    fn sparse(k: usize, n_acc: usize) -> Check {
        let mut accept = vec![Vec::new(); n_acc];
        accept[0].push(0);
        Check {
            property: "Sparse".into(),
            nodes: vec![node(false, &[], &[]); k],
            accept,
        }
    }

    fn small() -> Check {
        let mut accept = vec![Vec::new(); 33];
        accept[0] = vec![0, 2];
        accept[31] = vec![1];
        accept[32] = vec![2];
        Check {
            property: "Small".into(),
            nodes: vec![
                node(true, &[1, 6], &[1]),
                node(false, &[], &[0, 1, 2]),
                node(true, &[4], &[]),
            ],
            accept,
        }
    }

    fn live(checks: Vec<Check>) -> LiveMeta {
        LiveMeta {
            state_atoms: 0,
            step_atoms: 0,
            atom_names: vec![],
            init: vec![],
            action: vec![],
            fair: vec![],
            checks,
            solutions: vec![],
            tableau_atoms: vec![],
            safety_sinks: vec![],
        }
    }

    fn too_large<T: fmt::Debug>(r: Result<T, LiveError>, what: &str) {
        match r {
            Err(LiveError::TooLarge(m)) => assert!(m.contains(what), "{m}"),
            r => panic!("expected a too-large {what}, got {r:?}"),
        }
    }

    fn failed<T: fmt::Debug>(r: Result<T, LiveError>, message: &str) {
        match r {
            Err(LiveError::Failed(m)) => assert_eq!(m, message),
            r => panic!("expected {message:?}, got {r:?}"),
        }
    }

    #[test]
    fn acceptance_words_stop_at_32_bit_indices() {
        // 65537 nodes of 65535 words are 2^32 - 1 words
        let layout = TableauLayout::of(&sparse(65537, 65535 * 32)).unwrap();
        assert_eq!((layout.k, layout.accw), (65537, 65535));
        assert_eq!(layout.acc, u32::MAX);
        assert_eq!(
            layout.words()[5],
            ("tableau acceptance words", u64::from(u32::MAX))
        );

        // 2^17 nodes of 2^15 words are 2^32 words
        let wraps = sparse(131072, 1048576);
        too_large(TableauLayout::of(&wraps), "acceptance words");
        too_large(Tableau::try_of(&wraps), "acceptance words");
        too_large(
            graph_sizes(&live(vec![small(), wraps]), 1, 1, 0, "test"),
            "acceptance words",
        );
    }

    #[test]
    fn cumulative_lengths_stop_at_32_bit_offsets() {
        const MAX: usize = u32::MAX as usize;
        let half = 1 << 31;
        let layout = TableauLayout::of_lens(2, 0, [half, half - 1], [MAX, 0]).unwrap();
        assert_eq!((layout.lits, layout.succ), (u32::MAX, u32::MAX));
        too_large(
            TableauLayout::of_lens(2, 0, [half, half], [0, 0]),
            "literals",
        );
        too_large(TableauLayout::of_lens(2, 0, [0, 0], [MAX, 1]), "successors");
        too_large(
            TableauLayout::of_lens(3, 0, [usize::MAX; 3], [0; 3]),
            "literals",
        );
        too_large(TableauLayout::of_lens(MAX + 1, 0, [], []), "nodes");
        too_large(
            TableauLayout::of_lens(1, MAX + 1, [0], [0]),
            "acceptance sets",
        );
    }

    #[test]
    fn small_tableau_is_flattened_exactly() {
        let t = Tableau::try_of(&small()).unwrap();
        assert_eq!((t.k, t.n_acc, t.accw), (3, 33, 2));
        assert_eq!(t.init, [1, 0, 1]);
        assert_eq!(t.lo, [0, 2, 2, 3]);
        assert_eq!(t.lits, [1, 6, 4]);
        assert_eq!(t.so, [0, 1, 4, 4]);
        assert_eq!(t.succ, [1, 0, 1, 2]);
        assert_eq!(t.acc, [1, 0, 1 << 31, 0, 1, 1]);

        let none = Check {
            accept: vec![],
            ..small()
        };
        let t = Tableau::try_of(&none).unwrap();
        assert_eq!((t.n_acc, t.accw), (0, 1));
        assert_eq!(t.acc, [0, 0, 0]);
    }

    #[test]
    fn graph_sizes_hold_the_longest_tableau_arrays() {
        let sz = graph_sizes(&live(vec![small(), sparse(5, 1)]), 1, 4, 6, "test").unwrap();
        assert_eq!((sz.cells, sz.total_edges), (20, 10));
        assert_eq!(sz.tableau.map(|(_, words)| words), [5, 6, 3, 6, 4, 6]);
    }

    #[test]
    fn node_ids_out_of_range_are_refused() {
        let mut accept = small();
        accept.accept[32] = vec![3];
        let message = "checker error: the liveness tableau's acceptance sets name node 3 of 3";
        failed(Tableau::try_of(&accept), message);
        failed(graph_sizes(&live(vec![accept]), 1, 1, 0, "test"), message);

        let mut succ = small();
        succ.nodes[2].succ = vec![7];
        failed(
            Tableau::try_of(&succ),
            "checker error: the liveness tableau's successors name node 7 of 3",
        );
    }

    /// Records one initial state and one level, whose atom codes and error bits are given
    struct Recorded {
        init_err: [u32; 3],
        level: RecCtl,
        expanded: bool,
    }

    impl LiveDevice for Recorded {
        fn device_name(&self) -> String {
            "recorded".into()
        }
        fn backend_label(&self) -> &'static str {
            "Recorded"
        }
        fn slots(&self) -> u64 {
            16
        }
        fn reset_act_mins(&mut self) -> Result<(), LiveError> {
            Ok(())
        }
        fn seed(&mut self, _: u64) -> Result<(), LiveError> {
            Ok(())
        }
        fn expand(&mut self, _: u64, _: u64, _: bool) -> Result<(), LiveError> {
            self.expanded = true;
            Ok(())
        }
        fn resolve(&mut self, _: u32, _: u32) -> Result<(), LiveError> {
            Ok(())
        }
        fn read_rec_ctl(&self) -> Result<RecCtl, LiveError> {
            let seeded = RecCtl {
                states: 1,
                act_minmax: [(u64::from(u32::MAX), 0); 3],
                ..RecCtl::default()
            };
            Ok(if self.expanded { self.level } else { seeded })
        }
        fn read_init_err(&self, _: u64) -> Result<Cow<'_, [u32]>, LiveError> {
            Ok(Cow::Borrowed(&self.init_err))
        }
        fn read_init_sbits(&self, _: u64, _: usize) -> Result<Cow<'_, [u64]>, LiveError> {
            unreachable!("no PROPERTY has an initial predicate")
        }
        fn prepare_check(&mut self, _: usize, _: &Check) -> Result<(), LiveError> {
            unreachable!("no check")
        }
        fn clear_flags(&mut self) -> Result<(), LiveError> {
            unreachable!("no check")
        }
        fn read_pctl(&self, _: usize) -> Result<u32, LiveError> {
            unreachable!("no check")
        }
        fn write_pctl(&mut self, _: usize, _: u32) -> Result<(), LiveError> {
            unreachable!("no check")
        }
        fn run_sweeps(&mut self, _: usize, _: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
            unreachable!("no check")
        }
        fn read_reach(&self, _: u32) -> Result<u32, LiveError> {
            unreachable!("no check")
        }
        fn read_par(&self, _: u32) -> Result<u32, LiveError> {
            unreachable!("no check")
        }
        fn read_col(&self, _: u32) -> Result<u32, LiveError> {
            unreachable!("no check")
        }
        fn read_flags(&self, _: u32, _: u32) -> Result<Vec<u32>, LiveError> {
            unreachable!("no check")
        }
        fn read_state_words(&self, _: u32, _: usize) -> Result<Vec<u64>, LiveError> {
            unreachable!("no check")
        }
        fn read_state_bits(&self, _: u32, _: usize) -> Result<Cow<'_, [u64]>, LiveError> {
            unreachable!("no check")
        }
        fn read_step_bits(&self, _: u64, _: usize) -> Result<Cow<'_, [u64]>, LiveError> {
            unreachable!("no check")
        }
        fn scan_edges(
            &self,
            _: u64,
            _: u64,
            _: &mut dyn FnMut(u64, u32, u32) -> Result<(), LiveError>,
        ) -> Result<(), LiveError> {
            unreachable!("no check")
        }
    }

    /// `init_err`'s temporal and state codes, then a level's error bits and its least and
    /// greatest step and state codes
    fn recorded(
        init: [u32; 2],
        err: u64,
        step: (u64, u64),
        state: (u64, u64),
    ) -> Result<Verdict, LiveError> {
        let live = LiveMeta {
            state_atoms: 1,
            step_atoms: 1,
            atom_names: vec!["P".into(), "A".into()],
            ..live(vec![])
        };
        let mut dev = Recorded {
            init_err: [init[0], init[1], 0],
            level: RecCtl {
                states: 1,
                edges: 1,
                err,
                act_minmax: [CLEAN, step, state],
                ..RecCtl::default()
            },
            expanded: false,
        };
        let params = RunParams {
            cap_states: 1,
            cap_edges: 1,
            n_init: 1,
            kept_id: vec![0],
            deadlock: true,
            setup_s: 0.0,
        };
        let mut meta = crate::mock::base_meta(vec![0], vec![]);
        meta.liveness = Some(warpspec_lir::meta::Liveness::Lowered(live));
        run(&mut dev, crate::mock::admit(&meta), params).map(|out| out.verdict)
    }

    /// The pair no failure touched, whose least is every bit set
    const CLEAN: (u64, u64) = (u32::MAX as u64, 0);

    #[test]
    fn a_trapped_atom_is_no_answer() {
        const TRAP: u64 = LIVE_TRAPPED as u64;
        for (init, err, step, state) in [
            ([LIVE_TRAPPED, 0], 0, CLEAN, CLEAN),
            ([0, LIVE_TRAPPED], 0, CLEAN, CLEAN),
            ([1, LIVE_TRAPPED], 0, CLEAN, CLEAN),
            ([0, 0], 0, (TRAP, TRAP), CLEAN),
            ([0, 0], 0, CLEAN, (TRAP, TRAP)),
            // beside an atom's own error, and beside a stop of the search
            ([0, 0], 0, (1, TRAP), CLEAN),
            ([0, 0], ERR_DEADLOCK, CLEAN, (1, TRAP)),
        ] {
            failed(
                recorded(init, err, step, state),
                "checker error: evaluating a liveness atom trapped on the device",
            );
        }

        assert_eq!(recorded([0, 0], 0, CLEAN, CLEAN).unwrap(), Verdict::Holds);
        let atom = |name: &str, phase| {
            Verdict::AtomError(AtomError {
                atom: name.into(),
                phase,
            })
        };
        assert_eq!(
            recorded([1, 0], 0, CLEAN, CLEAN).unwrap(),
            atom("P", AtomPhase::Initial)
        );
        assert_eq!(
            recorded([0, 0], 0, (1, 1), CLEAN).unwrap(),
            atom("A", AtomPhase::Search)
        );
    }
}
