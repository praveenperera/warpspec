//! A check's tableau and its product with the recorded graph, laid out in device buffers

use warpspec_lir::meta::{Check, LiveMeta};

use crate::abi::component_words;
use crate::error::LiveError;
use crate::live::checker;

/// Edges a band of BFS levels holds at least before the fixed points launch it on its own.
pub const BAND_EDGES: u64 = 1 << 15;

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
    pub(super) k: u32,
    pub(super) n_acc: u32,
    pub(super) accw: u32,
    pub(super) acc: u32,
    pub(super) lits: u32,
    pub(super) succ: u32,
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

    pub(super) fn of_lens(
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
    pub(super) fn words(&self) -> TableauWords {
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
