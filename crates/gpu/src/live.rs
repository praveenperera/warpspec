//! Shared GPU liveness pass orchestration: graph recording, Init-order checking, product
//! reachability, coloring SCC decomposition with trimming, fairness verdicts, and lasso
//! reconstruction + validation.
//!
//! Both `warpspec-cuda` (direct PTX kernels and the host PTX simulator) and `warpspec-metal`
//! (MSL kernels) implement [`LiveDevice`] and delegate the entire host algorithm to [`run`].

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::time::Instant;

use warpspec_lir::meta::{
    AtomError, AtomPhase, Check, Fair, InitCutoff, InitItem, InitPropCheck, LIVE_TRAPPED, LiveMeta,
    ModelMeta, PrunedFail, Stop,
};
use warpspec_trace::Lasso;

use crate::Totals;
use crate::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_INIT, ERR_INVARIANT, ERR_TABLE_FULL, F_CYCLIC, HERE, LIVE_FULL,
    NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, NONE, P_ACTIVE, P_AGAIN,
    P_CHANGED, P_CUR, P_FOUND, P_HIT, P_HIT_U, P_HIT_V, P_NODES, P_ROOT, P_START, component_words,
    fair_bit, flag_words, inv_code,
};
use crate::error::LiveError;

/// Edges a band of BFS levels holds at least before the fixed points launch it on its own.
pub const BAND_EDGES: u64 = 1 << 15;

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

/// Narrows a length or offset into a flattened tableau array to the kernels' 32-bit indices.
fn tableau_index(n: impl TryInto<u32>, what: &str) -> Result<u32, LiveError> {
    n.try_into().map_err(|_| {
        LiveError::TooLarge(format!(
            "the liveness tableau's {what} exceed the kernels' 32-bit indices"
        ))
    })
}

/// The length of a flattened tableau array that joins lists of these lengths.
fn tableau_total(lens: impl IntoIterator<Item = usize>, what: &str) -> Result<u32, LiveError> {
    let sum = lens
        .into_iter()
        .try_fold(0u64, |sum, n| sum.checked_add(n as u64));
    tableau_index(sum.unwrap_or(u64::MAX), what)
}

/// The array lengths of a check's flattened [`Tableau`], computed without allocating it. Every
/// length fits in 32 bits, so no kernel index into the arrays wraps, and every node id is in
/// range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableauLayout {
    k: u32,
    n_acc: u32,
    accw: u32,
    acc: u32,
    lits: u32,
    succ: u32,
}

impl TableauLayout {
    pub fn of(c: &Check) -> Result<Self, LiveError> {
        let layout = Self::of_lens(
            c.nodes.len(),
            c.accept.len(),
            c.nodes.iter().map(|n| n.lits.len()),
            c.nodes.iter().map(|n| n.succ.len()),
        )?;
        let k = layout.k;
        let in_range = |what: &str, ids: &[u32]| match ids.iter().find(|&&q| q >= k) {
            Some(q) => Err(checker(format!(
                "the liveness tableau's {what} name node {q} of {k}"
            ))),
            None => Ok(()),
        };
        for n in &c.nodes {
            in_range("successors", &n.succ)?;
        }
        for set in &c.accept {
            in_range("acceptance sets", set)?;
        }
        Ok(layout)
    }

    fn of_lens(
        nodes: usize,
        accept: usize,
        lits: impl IntoIterator<Item = usize>,
        succ: impl IntoIterator<Item = usize>,
    ) -> Result<Self, LiveError> {
        let k = tableau_index(nodes, "nodes")?;
        let n_acc = tableau_index(accept, "acceptance sets")?;
        let accw = n_acc.div_ceil(32).max(1);
        Ok(Self {
            k,
            n_acc,
            accw,
            acc: tableau_index(u64::from(k) * u64::from(accw), "acceptance words")?,
            lits: tableau_total(lits, "literals")?,
            succ: tableau_total(succ, "successors")?,
        })
    }

    /// Each flattened array and its length in 32-bit words.
    fn words(&self) -> TableauWords {
        let offsets = u64::from(self.k) + 1;
        [
            ("tableau initial nodes", u64::from(self.k)),
            ("tableau literal offsets", offsets),
            ("tableau literals", u64::from(self.lits)),
            ("tableau successor offsets", offsets),
            ("tableau successors", u64::from(self.succ)),
            ("tableau acceptance words", u64::from(self.acc)),
        ]
    }
}

/// A name and a length in 32-bit words for each array of a flattened [`Tableau`].
pub type TableauWords = [(&'static str, u64); 6];

/// Flattened tableau arrays as consumed by MSL/generic product kernels.
#[derive(Clone, Debug)]
pub struct Tableau {
    pub k: u32,
    pub init: Vec<u32>,
    pub lo: Vec<u32>,
    pub lits: Vec<u32>,
    pub so: Vec<u32>,
    pub succ: Vec<u32>,
    pub acc: Vec<u32>,
    pub accw: u32,
    pub n_acc: u32,
}

impl Tableau {
    pub fn try_of(c: &Check) -> Result<Self, LiveError> {
        let layout = TableauLayout::of(c)?;
        let offsets = || {
            let mut v = Vec::with_capacity(c.nodes.len() + 1);
            v.push(0);
            v
        };
        let accw = layout.accw as usize;
        let mut t = Tableau {
            k: layout.k,
            init: c.nodes.iter().map(|n| u32::from(n.init)).collect(),
            lo: offsets(),
            lits: Vec::with_capacity(layout.lits as usize),
            so: offsets(),
            succ: Vec::with_capacity(layout.succ as usize),
            acc: vec![0; layout.acc as usize],
            accw: layout.accw,
            n_acc: layout.n_acc,
        };
        for n in &c.nodes {
            t.lits.extend_from_slice(&n.lits);
            t.lo.push(tableau_index(t.lits.len(), "literals")?);
            t.succ.extend_from_slice(&n.succ);
            t.so.push(tableau_index(t.succ.len(), "successors")?);
        }
        for (i, set) in c.accept.iter().enumerate() {
            for &q in set {
                t.acc[q as usize * accw + i / 32] |= 1 << (i % 32);
            }
        }
        Ok(t)
    }
}

/// Graph dimensions validated before allocating recording and product buffers.
#[derive(Clone, Copy, Debug)]
pub struct GraphSizes {
    pub cap_states: u64,
    pub cap_edges: u64,
    pub total_edges: u64,
    pub k_max: u64,
    pub fw_max: u64,
    pub cells: u64,
    /// The most words any check needs for each flattened tableau array.
    pub tableau: TableauWords,
}

/// Computes and validates 32-bit id bounds for the liveness graph, products and tableaux.
pub fn graph_sizes(
    live: &LiveMeta,
    n_init: u64,
    states: u64,
    edges: u64,
    backend_label: &str,
) -> Result<GraphSizes, LiveError> {
    let cap_states = states.max(n_init);
    let k_max = live
        .checks
        .iter()
        .map(|c| c.nodes.len() as u64)
        .max()
        .unwrap_or(0);
    let mut fw_max = 1;
    let mut tableau = TableauLayout::of_lens(0, 0, [], [])?.words();
    for check in &live.checks {
        for (most, (_, words)) in tableau.iter_mut().zip(TableauLayout::of(check)?.words()) {
            most.1 = most.1.max(words);
        }
        let words = component_words(check.accept.len(), live.fair.len()).ok_or_else(|| {
            LiveError::TooLarge("component flags exceed the device bit index range".into())
        })?;
        fw_max = fw_max.max(u64::from(words));
    }
    let total_edges = cap_states.checked_add(edges);
    let cells = cap_states.checked_mul(k_max);
    let (Some(total_edges), Some(cells)) = (total_edges, cells) else {
        return Err(LiveError::TooLarge(
            "the liveness graph overflows its counters".into(),
        ));
    };
    // Ids of states, edges and cells are 32 bits; NONE marks no cell.
    if total_edges >= u64::from(u32::MAX) || cells >= u64::from(u32::MAX) {
        return Err(LiveError::TooLarge(format!(
            "{cap_states} states, {total_edges} edges and {cells} product cells exceed the {backend_label} liveness pass's 32-bit ids"
        )));
    }
    Ok(GraphSizes {
        cap_states,
        cap_edges: edges,
        total_edges,
        k_max,
        fw_max,
        cells,
        tableau,
    })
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Up,
    Down,
}

#[derive(Clone, Copy, Debug)]
struct Band {
    states: (u32, u32),
    edges: (u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Need {
    Accept(u32),
    Disabled(u32),
    Taken(u32),
    AnyEdge,
    Cell(u32),
}

impl Need {
    fn code(self) -> (u32, u32) {
        match self {
            Need::Accept(i) => (NEED_ACCEPT, i),
            Need::Disabled(j) => (NEED_DISABLED, j),
            Need::Taken(j) => (NEED_TAKEN, j),
            Need::AnyEdge => (NEED_ANY_EDGE, 0),
            Need::Cell(v) => (NEED_CELL, v),
        }
    }
}

fn bit(words: &[u64], atom: u32) -> bool {
    words[atom as usize / 64] >> (atom % 64) & 1 != 0
}

struct State<'a, D: LiveDevice> {
    dev: &'a mut D,
    meta: &'a ModelMeta,
    live: &'a LiveMeta,
    n: u32,
    m: u32,
    n_init: u32,
    kept_id: Vec<usize>,
    levels: Vec<Band>,
    bands: Vec<Band>,
    launches: u64,
}

impl<D: LiveDevice> State<'_, D> {
    fn sweep_batch(&mut self, c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
        let non_empty: Vec<(Sweep, SweepArgs)> =
            sweeps.iter().copied().filter(|(_, a)| a.n > 0).collect();
        if non_empty.is_empty() {
            return Ok(());
        }
        self.dev.run_sweeps(c, &non_empty)?;
        self.launches += non_empty.len() as u64;
        Ok(())
    }

    fn over_states(&mut self, c: usize, sweep: Sweep, base: SweepArgs) -> Result<(), LiveError> {
        let n = if sweep == Sweep::ReachInit {
            self.n_init
        } else {
            self.n
        };
        self.sweep_batch(
            c,
            &[(
                sweep,
                SweepArgs {
                    lo: 0,
                    n: u64::from(n),
                    ..base
                },
            )],
        )
    }

    fn over_edges(&mut self, c: usize, sweep: Sweep, base: SweepArgs) -> Result<(), LiveError> {
        let n = u64::from(self.n) + u64::from(self.m);
        self.sweep_batch(c, &[(sweep, SweepArgs { lo: 0, n, ..base })])
    }

    fn fixpoint(&mut self, c: usize, sweep: Sweep, order: Order) -> Result<(), LiveError> {
        loop {
            self.dev.write_pctl(P_CHANGED, 0)?;
            let mut batch = Vec::with_capacity(self.bands.len() * 2);
            let push_band = |batch: &mut Vec<(Sweep, SweepArgs)>, band: Band, n_states: u32| {
                let stutter = SweepArgs {
                    lo: u64::from(band.states.0),
                    n: u64::from(band.states.1 - band.states.0),
                    ..SweepArgs::default()
                };
                // Real edges follow the n stuttering ones.
                let real = SweepArgs {
                    lo: u64::from(n_states) + u64::from(band.edges.0),
                    n: u64::from(band.edges.1 - band.edges.0),
                    ..SweepArgs::default()
                };
                match order {
                    Order::Up => {
                        batch.push((sweep, stutter));
                        batch.push((sweep, real));
                    }
                    Order::Down => {
                        batch.push((sweep, real));
                        batch.push((sweep, stutter));
                    }
                }
            };
            match order {
                Order::Up => {
                    for &band in &self.bands {
                        push_band(&mut batch, band, self.n);
                    }
                }
                Order::Down => {
                    for &band in self.bands.iter().rev() {
                        push_band(&mut batch, band, self.n);
                    }
                }
            }
            self.sweep_batch(c, &batch)?;
            if self.dev.read_pctl(P_CHANGED)? == 0 {
                return Ok(());
            }
        }
    }

    fn bands_push(&mut self, level: Band) {
        self.levels.push(level);
        match self.bands.last_mut() {
            Some(b)
                if u64::from(b.edges.1 - b.edges.0) + u64::from(b.states.1 - b.states.0)
                    < BAND_EDGES =>
            {
                b.states.1 = level.states.1;
                b.edges.1 = level.edges.1;
            }
            _ => self.bands.push(level),
        }
    }
}

/// Runs the liveness recording search and temporal property checks on `dev`.
pub fn run<D: LiveDevice>(
    dev: &mut D,
    meta: &ModelMeta,
    live: &LiveMeta,
    params: RunParams,
) -> Result<Outcome, LiveError> {
    crate::checks_pruned(meta).map_err(|e| LiveError::Load(e.to_string()))?;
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

fn failures(c: &RecCtl, kind: usize) -> Option<(u64, u64)> {
    let (lo, hi) = c.act_minmax[kind];
    (hi != 0).then_some((lo, hi))
}

/// Refuses the recording when an atom trapped, before any of its codes is read as an atom's error
fn refuse_trap(codes: impl IntoIterator<Item = u64>) -> Result<(), LiveError> {
    if codes.into_iter().any(|c| c == u64::from(LIVE_TRAPPED)) {
        return Err(checker("evaluating a liveness atom trapped on the device"));
    }
    Ok(())
}

fn record<D: LiveDevice>(
    run: &mut State<D>,
    tot: &mut Totals,
    deadlock: bool,
) -> Result<Option<Verdict>, LiveError> {
    let live = run.live;
    let meta = run.meta;
    let slots = run.dev.slots();
    let check_capacity = |err: u64| -> Result<(), LiveError> {
        if err & LIVE_FULL == ERR_TABLE_FULL {
            return Err(LiveError::TableFull { slots });
        }
        if err & LIVE_FULL != 0 {
            return Err(checker(format!(
                "the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            )));
        }
        if err & ERR_INIT != 0 {
            return Err(checker("two initial states share a fingerprint"));
        }
        Ok(())
    };
    let stop = |c: &RecCtl| -> Result<Option<Verdict>, LiveError> {
        check_capacity(c.err)?;
        Ok((c.err & (ERR_INVARIANT | ERR_DEADLOCK | ERR_ENCODING) != 0)
            .then(|| Verdict::Stopped(Stop::new(c.err, inv_code(u64::from(c.inv_key))))))
    };
    let atom = |base: u32, code: u64, phase: AtomPhase| {
        Verdict::AtomError(live.atom_error(base, code as u32, phase))
    };

    // Init, in Init's order, at ids 0..n_init.
    run.dev.reset_act_mins()?;
    let n_init = u64::from(run.n_init);
    run.dev.seed(n_init)?;
    let c = run.dev.read_rec_ctl()?;
    // Capacity or duplicate-fingerprint errors abort before reading per-state Init arrays.
    check_capacity(c.err)?;
    tot.init = c.states;
    tot.distinct = tot.init;
    let init_err = run.dev.read_init_err(n_init)?;
    refuse_trap(
        init_err
            .chunks(3)
            .flat_map(|e| e.iter().take(2))
            .map(|&c| c.into()),
    )?;
    let sw = live.state_words();
    let init_bits = if !live.init.is_empty() && n_init > 0 {
        run.dev.read_init_sbits(n_init, sw)?
    } else {
        Cow::Borrowed(&[][..])
    };

    // Walk kept and pruned initial states in Init's generation order (`init_at`), checking
    // temporal state atoms first, then invariants and initial-state PROPERTY predicates as
    // TLC does. A temporal atom's error (`AtomPhase::Initial`) goes to the CPU, which replays
    // TLC's second pass over Init.
    let mut seen_ids = HashSet::with_capacity(n_init as usize);
    let mut kept_seen: u64 = 0;
    let init = meta.init_evidence().map_err(checker)?;
    if init_err.len() != n_init as usize * 3
        || (!live.init.is_empty() && init_bits.len() != n_init as usize * sw)
        || run.kept_id.iter().any(|&id| id >= n_init as usize)
    {
        return Err(checker("invalid Init liveness tables"));
    }
    let codes: Vec<_> = run.kept_id.iter().map(|&id| init_err[3 * id + 2]).collect();
    let codes = init.invariants(&codes).map_err(checker)?;
    let cutoff = |at: u32, distinct: usize| InitCutoff {
        generated: (u64::from(at) + 1).min(meta.init_generated),
        distinct: distinct as u64,
    };
    let apply_cutoff = |tot: &mut Totals, cut: InitCutoff, kept: u64| {
        tot.gen_all = cut.generated;
        tot.gen_in = kept;
        tot.distinct = cut.distinct;
        tot.depth = 1;
    };
    for (at, item) in init.items() {
        match item {
            InitItem::Kept(i) => {
                let id = run.kept_id[i];
                if !seen_ids.insert(id) {
                    continue;
                }
                kept_seen += 1;
                let cut = cutoff(at, seen_ids.len());
                let temp_err = init_err[3 * id];
                let state_err = init_err[3 * id + 1];
                let inv = codes[i];
                if temp_err != 0 {
                    return Ok(Some(atom(0, u64::from(temp_err), AtomPhase::Initial)));
                }
                if inv != 0 {
                    apply_cutoff(tot, cut, kept_seen);
                    return Ok(Some(Verdict::Stopped(Stop::in_init(
                        ERR_INVARIANT,
                        inv,
                        cut,
                    ))));
                }
                if !live.init.is_empty() {
                    let bits = &init_bits[id * sw..(id + 1) * sw];
                    match live.check_init_props(bits, state_err) {
                        InitPropCheck::Holds => {}
                        InitPropCheck::Violated(k) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(Verdict::InitialViolated {
                                property: live.init[k].0.clone(),
                                at: item,
                            }));
                        }
                        // `temp_err == 0` guarantees every ordinary temporal atom succeeded,
                        // so any error here is in a PROPERTY's initial predicate.
                        InitPropCheck::Error(e) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, u64::from(e), AtomPhase::Init(cut))));
                        }
                    }
                }
                if state_err != 0 {
                    return Ok(Some(atom(0, u64::from(state_err), AtomPhase::Initial)));
                }
            }
            InitItem::Pruned(j) => {
                let cut = cutoff(at, seen_ids.len());
                match init.pruned()[j] {
                    PrunedFail::Invariant(inv) => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(
                            ERR_INVARIANT,
                            inv,
                            cut,
                        ))));
                    }
                    PrunedFail::Truncated => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(ERR_ENCODING, 0, cut))));
                    }
                    PrunedFail::Property {
                        index: k,
                        error: is_err,
                    } => {
                        if is_err {
                            let Some(&(_, a)) = live.init.get(k) else {
                                return Err(LiveError::Failed(format!(
                                    "out-of-range pruned initial property index {k}"
                                )));
                            };
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, u64::from(a + 1), AtomPhase::Init(cut))));
                        }
                        let Some((name, _)) = live.init.get(k) else {
                            return Err(LiveError::Failed(format!(
                                "out-of-range pruned initial property index {k}"
                            )));
                        };
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::InitialViolated {
                            property: name.clone(),
                            at: item,
                        }));
                    }
                }
            }
        }
    }
    if let Some(v) = stop(&c)? {
        return Ok(Some(v));
    }

    let (mut lo, mut hi) = (0u64, c.states);
    let mut edges = 0u64;
    while lo < hi {
        tot.depth += 1;
        tot.widest = tot.widest.max(hi - lo);
        run.dev.reset_act_mins()?;
        run.dev.expand(lo, hi - lo, deadlock)?;
        let c = run.dev.read_rec_ctl()?;
        tot.gen_all = meta.init_generated + c.gen_all;
        tot.gen_in = meta.init_states() as u64 + c.gen_in;
        tot.distinct = c.states;
        let stopped = stop(&c)?;
        let depth = tot.depth;
        let unordered = |a: String, b: String| {
            Verdict::Unordered(format!("at depth {depth} one step {a} and another {b}"))
        };
        // Step failure key: 2k + 1 violates `[][A]_v` conjunct k, 2k + 2 errs in it.
        let step = |key: u64| {
            let (name, at) = &live.action[((key - 1) / 2) as usize];
            if (key - 1).is_multiple_of(2) {
                format!("violates {name}")
            } else {
                format!(
                    "fails evaluating liveness atom {}",
                    live.atom_name(live.state_atoms, at + 1)
                )
            }
        };
        let atom_err_msg = |base: u32, x: u64| {
            format!(
                "fails evaluating liveness atom {}",
                live.atom_name(base, x as u32)
            )
        };
        let step_err = failures(&c, 1);
        let state_err = failures(&c, 2);
        // a level's greatest code, which no atom's code can hide
        refuse_trap(
            [step_err, state_err]
                .into_iter()
                .flatten()
                .map(|(_, hi)| hi),
        )?;
        // TLC evaluates an atom no tableau reads on a state only as it expands the state, an
        // order the recording keeps no record of.
        if let Some((a, b)) = state_err
            && !(live.only_found_on_admission(a as u32) && live.only_found_on_admission(b as u32))
        {
            return Ok(Some(Verdict::Unordered(format!(
                "at depth {depth} a new state {}, which TLC evaluates only as it expands the state",
                atom_err_msg(0, a)
            ))));
        }
        if let Some(v) = stopped {
            if let Some((a, _)) = failures(&c, 0) {
                return Ok(Some(unordered(step(a), "stops the search".into())));
            }
            if let Some((a, _)) = step_err {
                return Ok(Some(unordered(
                    atom_err_msg(live.state_atoms, a),
                    "stops the search".into(),
                )));
            }
            if let Some((a, _)) = state_err {
                return Ok(Some(unordered(
                    atom_err_msg(0, a),
                    "stops the search".into(),
                )));
            }
            return Ok(Some(v));
        }
        if let Some((a, b)) = failures(&c, 0) {
            return Ok(Some(if a != b {
                unordered(step(a), step(b))
            } else {
                Verdict::Unordered(format!(
                    "at depth {depth} a step {}, and TLC counts the states only up to the first that does",
                    step(a)
                ))
            }));
        }
        if let (Some((a, _)), Some((b, _))) = (step_err, state_err) {
            return Ok(Some(unordered(
                atom_err_msg(live.state_atoms, a),
                atom_err_msg(0, b),
            )));
        }
        for (found, base) in [(step_err, live.state_atoms), (state_err, 0)] {
            if let Some((a, b)) = found {
                return Ok(Some(if a == b {
                    atom(base, a, AtomPhase::Search)
                } else {
                    unordered(atom_err_msg(base, a), atom_err_msg(base, b))
                }));
            }
        }
        let e_hi = c.edges;
        run.bands_push(Band {
            states: (lo as u32, hi as u32),
            edges: (edges as u32, e_hi as u32),
        });
        edges = e_hi;
        (lo, hi) = (hi, c.states);
    }
    run.n = hi as u32;
    run.m = edges as u32;
    Ok(None)
}

fn check<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    chk: &Check,
) -> Result<(Option<(Lasso, ProductWalk)>, u64), LiveError> {
    run.dev.prepare_check(c, chk)?;
    let base = SweepArgs::default();

    run.over_states(c, Sweep::ReachInit, base)?;
    run.fixpoint(c, Sweep::ReachStep, Order::Up)?;
    run.over_states(c, Sweep::LabInit, base)?;
    let nodes = u64::from(run.dev.read_pctl(P_NODES)?);
    if nodes == 0 {
        return Ok((None, 0));
    }

    loop {
        // Decompose every active work set into strongly connected components.
        loop {
            if !trim(run, c)? {
                break;
            }
            run.over_states(c, Sweep::ColInit, base)?;
            run.fixpoint(c, Sweep::ColStep, Order::Up)?;
            run.over_states(c, Sweep::MarkInit, base)?;
            run.fixpoint(c, Sweep::MarkStep, Order::Down)?;
            run.dev.write_pctl(P_ACTIVE, 0)?;
            run.over_states(c, Sweep::Settle, base)?;
            if run.dev.read_pctl(P_ACTIVE)? == 0 {
                break;
            }
        }

        run.dev.clear_flags()?;
        run.over_states(c, Sweep::FlagsCell, base)?;
        run.over_edges(c, Sweep::FlagsEdge, base)?;
        run.dev.write_pctl(P_FOUND, NONE)?;
        run.dev.write_pctl(P_AGAIN, 0)?;
        run.over_states(c, Sweep::Verdict, base)?;
        let found = run.dev.read_pctl(P_FOUND)?;
        if found != NONE {
            return Ok((Some(lasso(run, c, chk, found)?), nodes));
        }
        if run.dev.read_pctl(P_AGAIN)? == 0 {
            return Ok((None, nodes));
        }
        run.dev.write_pctl(P_ACTIVE, 0)?;
        run.over_states(c, Sweep::Prune, base)?;
        if run.dev.read_pctl(P_ACTIVE)? == 0 {
            return Ok((None, nodes));
        }
    }
}

fn trim<D: LiveDevice>(run: &mut State<D>, c: usize) -> Result<bool, LiveError> {
    let states = SweepArgs {
        lo: 0,
        n: u64::from(run.n),
        ..SweepArgs::default()
    };
    let edges = SweepArgs {
        lo: 0,
        n: u64::from(run.n) + u64::from(run.m),
        ..SweepArgs::default()
    };
    loop {
        run.dev.write_pctl(P_CHANGED, 0)?;
        run.dev.write_pctl(P_ACTIVE, 0)?;
        run.sweep_batch(
            c,
            &[
                (Sweep::TrimInit, states),
                (Sweep::TrimEdge, edges),
                (Sweep::TrimCell, states),
            ],
        )?;
        if run.dev.read_pctl(P_ACTIVE)? == 0 {
            return Ok(false);
        }
        if run.dev.read_pctl(P_CHANGED)? == 0 {
            return Ok(true);
        }
    }
}

fn lasso<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    chk: &Check,
    root: u32,
) -> Result<(Lasso, ProductWalk), LiveError> {
    let k = chk.nodes.len() as u32;
    let n_acc = chk.accept.len() as u32;
    let base = SweepArgs::default();
    run.dev.write_pctl(P_ROOT, root)?;
    run.dev.write_pctl(P_START, NONE)?;
    run.over_states(c, Sweep::Start, base)?;
    let start = run.dev.read_pctl(P_START)?;
    let cells = u64::from(run.n) * u64::from(k);
    if u64::from(start) >= cells {
        return Err(checker(format!(
            "the liveness pass reported an out-of-range lasso start cell {start} (cells {cells})"
        )));
    }

    let mut stem = vec![start];
    let mut v = start;
    while run.dev.read_reach(v)? != 1 {
        if stem.len() as u64 > cells {
            return Err(checker(
                "the liveness pass's reachability parents form a cycle",
            ));
        }
        v = run.dev.read_par(v)?;
        if u64::from(v) >= cells {
            return Err(checker(format!(
                "the liveness pass reported an out-of-range parent cell {v} (cells {cells})"
            )));
        }
        stem.push(v);
    }
    stem.reverse();

    let fw = flag_words(n_acc, run.live.fair.len() as u32);
    let flags = run.dev.read_flags(root, fw)?;
    let flag = |b: u32| flags[(b / 32) as usize] >> (b % 32) & 1 != 0;
    let mut needs: Vec<Need> = (0..n_acc).map(Need::Accept).collect();
    for (j, f) in run.live.fair.iter().enumerate() {
        let j = j as u32;
        if flag(fair_bit(n_acc, j, 2)) {
            needs.push(Need::Taken(j));
        } else if !f.strong {
            needs.push(Need::Disabled(j));
        }
    }
    if !flag(F_CYCLIC) {
        return Err(checker(
            "the liveness pass reported a component with no internal edge",
        ));
    }

    let mut cycle = vec![start];
    for need in needs {
        let cur = *cycle.last().expect("nonempty");
        cycle.extend(seek(run, c, k, cur, need)?);
    }
    if cycle.len() == 1 {
        cycle.extend(seek(run, c, k, start, Need::AnyEdge)?);
    }
    let cur = *cycle.last().expect("nonempty");
    cycle.extend(seek(run, c, k, cur, Need::Cell(start))?);

    let label = run.dev.backend_label();
    if let Err(e) = validate_lasso(run, chk, &run.live.fair, &stem, &cycle)? {
        return Err(checker(format!(
            "the {label} liveness pass found an invalid lasso: {e}"
        )));
    }
    let walk = product_walk(run, chk, &stem, &cycle)?;
    let state = |v: &u32| v / k;
    let (stem, cycle): (Vec<u32>, Vec<u32>) = (
        stem.iter().map(state).collect(),
        cycle.iter().map(state).collect(),
    );
    Ok((states(run, &stem, &cycle)?, walk))
}

/// The walk of a validated lasso, whose `stem` ends at the first cell of `cycle`, which ends
/// at its own first cell
fn product_walk<D: LiveDevice>(
    run: &State<D>,
    chk: &Check,
    stem: &[u32],
    cycle: &[u32],
) -> Result<ProductWalk, LiveError> {
    let k = chk.nodes.len() as u32;
    let close = stem.len() - 1;
    let ring = &cycle[..cycle.len() - 1];
    let nodes = stem[..close]
        .iter()
        .chain(ring)
        .map(|&v| Ok((run.dev.read_state_words(v / k, run.meta.words)?, v % k)))
        .collect::<Result<_, LiveError>>()?;
    let witnesses = chk
        .accept
        .iter()
        .map(|set| ring.iter().position(|&v| set.contains(&(v % k))))
        .map(|at| at.map(|i| close + i))
        .collect::<Option<_>>()
        .ok_or_else(|| checker("the cycle misses an acceptance set"))?;
    Ok(ProductWalk {
        nodes,
        close,
        witnesses,
    })
}

fn states<D: LiveDevice>(run: &State<D>, stem: &[u32], cycle: &[u32]) -> Result<Lasso, LiveError> {
    let w = run.meta.words;
    let words = |ids: &[u32]| -> Result<Vec<Vec<u64>>, LiveError> {
        let mut v = ids
            .iter()
            .map(|&s| run.dev.read_state_words(s, w))
            .collect::<Result<Vec<_>, _>>()?;
        v.dedup();
        Ok(v)
    };
    let mut cycle = words(cycle)?;
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    let mut stem = words(stem)?;
    if stem.last().is_some_and(|s| Some(s) == cycle.first()) {
        stem.pop();
    }
    Ok(Lasso { stem, cycle })
}

fn seek<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    k: u32,
    cur: u32,
    need: Need,
) -> Result<Vec<u32>, LiveError> {
    let (kind, x) = need.code();
    let base = SweepArgs {
        need: kind,
        need_x: x,
        ..SweepArgs::default()
    };
    run.dev.write_pctl(P_CUR, cur)?;
    run.dev.write_pctl(P_HIT, 0)?;
    run.over_states(c, Sweep::SeekInit, base)?;
    let mut round = 1u64;
    while run.dev.read_pctl(P_HIT)? == 0 {
        run.dev.write_pctl(P_CHANGED, 0)?;
        run.over_edges(c, Sweep::SeekStep, SweepArgs { round, ..base })?;
        if run.dev.read_pctl(P_HIT)? == 0 && run.dev.read_pctl(P_CHANGED)? == 0 {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's lasso search found no {need:?} in its component"
            )));
        }
        round += 1;
    }
    let (v, u) = (run.dev.read_pctl(P_HIT_V)?, run.dev.read_pctl(P_HIT_U)?);
    if u == HERE {
        return Ok(Vec::new());
    }
    let cells = u64::from(run.n) * u64::from(k);
    if u64::from(v) >= cells || u64::from(u) >= cells {
        let label = run.dev.backend_label();
        return Err(checker(format!(
            "the {label} liveness pass's seek returned out-of-range cells ({u}, {v}) (cells {cells})"
        )));
    }
    let mut path = vec![v];
    let mut x = u;
    while x != cur {
        if path.len() as u64 > cells {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's seek parents form a cycle"
            )));
        }
        path.push(x);
        x = run.dev.read_col(x)?;
        if u64::from(x) >= cells {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's seek parent {x} is out of range (cells {cells})"
            )));
        }
    }
    path.reverse();
    Ok(path)
}

fn state_ok(chk: &Check, sbits: &HashMap<u32, Cow<'_, [u64]>>, q: usize, s: u32) -> bool {
    let Some(bits) = sbits.get(&s) else {
        return false;
    };
    chk.nodes[q]
        .lits
        .iter()
        .all(|&l| l & 2 != 0 || bit(bits, l >> 2) == (l & 1 != 0))
}

fn step_ok(chk: &Check, q: usize, ebits: &[u64]) -> bool {
    chk.nodes[q]
        .lits
        .iter()
        .all(|&l| l & 2 == 0 || bit(ebits, l >> 2) == (l & 1 != 0))
}

/// Validates a lasso of product cells against the recorded graph in a single streaming pass
/// over the relevant BFS levels with O(|lasso| + |fair|) memory (retaining no edge arrays).
fn validate_lasso<D: LiveDevice>(
    run: &State<D>,
    chk: &Check,
    fair: &[Fair],
    stem: &[u32],
    cycle: &[u32],
) -> Result<Result<(), String>, LiveError> {
    let k = chk.nodes.len() as u32;
    let split = |v: u32| (v / k, (v % k) as usize);
    let Some(&first) = stem.first() else {
        return Ok(Err("the stem is empty".into()));
    };
    if stem.last() != cycle.first() || cycle.first() != cycle.last() || cycle.len() < 2 {
        return Ok(Err(format!(
            "the cycle does not close at the stem's end: stem {stem:?}, cycle {cycle:?}"
        )));
    }

    let sw = run.live.state_words();
    let ew = run.live.step_words();
    let states: HashSet<u32> = stem.iter().chain(cycle).map(|&v| v / k).collect();
    let mut sbits: HashMap<u32, Cow<'_, [u64]>> = HashMap::with_capacity(states.len());
    for &s in &states {
        sbits.insert(s, run.dev.read_state_bits(s, sw)?);
    }

    let (s0, q0) = split(first);
    if s0 >= run.n_init || !chk.nodes[q0].init || !state_ok(chk, &sbits, q0, s0) {
        return Ok(Err(format!(
            "the stem starts at cell {first} (state {s0}, node {q0}), not an initial one"
        )));
    }

    // Group each lasso transition `(a -> b)` by `(s, t)` after checking tableau successor and
    // target-state literals; any step failing those cannot be backed by any graph edge.
    struct StepReq {
        idx: usize,
        q: usize,
        in_cycle: bool,
    }
    let stem_steps = stem.windows(2).map(|w| (w[0], w[1], false));
    let cycle_steps = cycle.windows(2).map(|w| (w[0], w[1], true));
    let all_steps: Vec<(u32, u32, bool)> = stem_steps.chain(cycle_steps).collect();
    let mut by_pair: HashMap<(u32, u32), Vec<StepReq>> = HashMap::with_capacity(all_steps.len());
    let mut wanted_sources: HashSet<u32> = HashSet::with_capacity(all_steps.len());
    for (idx, &(a, b, in_cycle)) in all_steps.iter().enumerate() {
        let ((s, q), (t, q2)) = (split(a), split(b));
        if !chk.nodes[q].succ.contains(&(q2 as u32)) || !state_ok(chk, &sbits, q2, t) {
            return Ok(Err(format!("no product edge from cell {a} to cell {b}")));
        }
        wanted_sources.insert(s);
        by_pair
            .entry((s, t))
            .or_default()
            .push(StepReq { idx, q, in_cycle });
    }

    let ring = &cycle[..cycle.len() - 1];
    // Pre-compute which fairness constraints are already satisfied by the cycle's state bits
    // so edge streaming skips reading step bits once transitions and remaining constraints hold.
    let mut fair_ok: Vec<bool> = fair
        .iter()
        .map(|f| {
            let mut enabled = ring
                .iter()
                .map(|&v| sbits.get(&split(v).0).is_some_and(|b| bit(b, f.enabled)));
            if f.strong {
                !enabled.any(|x| x)
            } else {
                enabled.any(|x| !x)
            }
        })
        .collect();

    let mut step_matched = vec![false; all_steps.len()];

    let mut check_edge = |e: u64, s: u32, t: u32| -> Result<(), LiveError> {
        let Some(reqs) = by_pair.get(&(s, t)) else {
            return Ok(());
        };
        let needs_any = reqs
            .iter()
            .any(|r| !step_matched[r.idx] || (r.in_cycle && fair_ok.iter().any(|&ok| !ok)));
        if !needs_any {
            return Ok(());
        }
        let eb = run.dev.read_step_bits(e, ew)?;
        for r in reqs {
            if step_ok(chk, r.q, &eb) {
                step_matched[r.idx] = true;
                if r.in_cycle {
                    for (j, f) in fair.iter().enumerate() {
                        if !fair_ok[j] && bit(&eb, f.step) {
                            fair_ok[j] = true;
                        }
                    }
                }
            }
        }
        Ok(())
    };

    // Check stuttering edges `(s -> s)` for states on the lasso.
    for &s in &states {
        check_edge(u64::from(s), s, s)?;
    }

    // Stream real edges only from BFS levels containing lasso source states.
    let n = u64::from(run.n);
    let mut levels: Vec<usize> = wanted_sources
        .iter()
        .filter_map(|&s| {
            // `run.levels` partitions recorded state ids into contiguous sorted ranges.
            let idx = run.levels.partition_point(|l| l.states.1 <= s);
            run.levels
                .get(idx)
                .is_some_and(|l| (l.states.0..l.states.1).contains(&s))
                .then_some(idx)
        })
        .collect();
    levels.sort_unstable();
    levels.dedup();
    for l in levels {
        let band = run.levels[l];
        let (lo, hi) = (n + u64::from(band.edges.0), n + u64::from(band.edges.1));
        run.dev.scan_edges(lo, hi, &mut check_edge)?;
    }

    for (idx, &(a, b, _)) in all_steps.iter().enumerate() {
        if !step_matched[idx] {
            return Ok(Err(format!("no product edge from cell {a} to cell {b}")));
        }
    }

    for (i, set) in chk.accept.iter().enumerate() {
        if !ring.iter().any(|&v| set.contains(&(split(v).1 as u32))) {
            return Ok(Err(format!("the cycle misses acceptance set {i}")));
        }
    }
    for (j, f) in fair.iter().enumerate() {
        if !fair_ok[j] {
            return Ok(Err(format!(
                "the cycle is unfair to constraint {j} ({})",
                if f.strong { "SF" } else { "WF" }
            )));
        }
    }
    Ok(Ok(()))
}

#[cfg(test)]
mod tests {
    use warpspec_lir::meta::Node;

    use super::*;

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
        let meta = crate::mock::base_meta(vec![0], vec![]);
        run(&mut dev, &meta, &live, params).map(|out| out.verdict)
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
