//! The liveness pass on Apple silicon (msl/live.metal): thin Metal `LiveDevice` adapter
//! delegating graph recording, Init-order checking, SCC decomposition, fairness verdicts, and
//! lasso validation to `warpspec-gpu::live`.

mod device;

use std::num::NonZeroUsize;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use warpspec_gpu::abi::P_WORDS;
use warpspec_gpu::distinct_init;
use warpspec_gpu::error::LiveError;
use warpspec_gpu::live::{RunParams, Sweep, graph_sizes, run as run_shared};

use crate::Model;
use crate::bfs::{MAX_SLOTS_LOG2, MIN_SLOTS_LOG2, Totals};
use crate::runtime::{Buffer, Gpu, Kernel};
use device::{FLAGS, MetalLive, ProdArgs, RecArgs, bytes, kernel_name};

pub use warpspec_gpu::abi::{ERR_EDGES_FULL, ERR_STATES_FULL};
pub use warpspec_gpu::live::{ProductWalk, Verdict};

/// The recording's control words (msl/live.metal `R_*`)
const R_STATES: usize = 0;
const R_EDGES: usize = 1;
const R_GEN_ALL: usize = 2;
const R_GEN_IN: usize = 4;
const R_ERR: usize = 6;
const R_INV: usize = 7;
const R_ACT_MIN: usize = 8;
const R_WORDS: usize = 16;

/// The recording's sizes, from a safety search of the same model
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The visited set's slots, log2; a table this size held every state
    pub slots_log2: u32,
    /// Distinct states the safety search found
    pub states: u64,
    /// Steps Next generated that passed the constraints, Init's states excluded
    pub edges: u64,
    /// Threads per threadgroup
    pub group: NonZeroUsize,
}

impl Options {
    /// The pass over a graph of `states` and `edges`, with twice the states' slots at least:
    /// the safety search's own table may be a dense bitmap, whose size says nothing here
    pub fn of_graph(states: u64, edges: u64, group: NonZeroUsize) -> Self {
        let slots_log2 = states
            .saturating_mul(2)
            .checked_next_power_of_two()
            .map_or(MAX_SLOTS_LOG2, u64::ilog2)
            .clamp(MIN_SLOTS_LOG2, MAX_SLOTS_LOG2);
        Self {
            slots_log2,
            states,
            edges,
            group,
        }
    }
}

/// The recording and the products do not fit the GPU; the caller can check on the CPU
#[derive(Debug)]
pub struct TooLarge(pub String);

impl std::fmt::Display for TooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TooLarge {}

/// The recording's visited set, of 2^`slots_log2` slots, filled although a table that size
/// held every state in the safety search
#[derive(Debug)]
pub struct TableFull {
    pub slots_log2: u32,
}

impl std::fmt::Display for TableFull {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the liveness recording's visited set of 2^{} slots filled",
            self.slots_log2
        )
    }
}

impl std::error::Error for TableFull {}

/// A finished pass
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub verdict: Verdict,
    pub device: String,
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// The recording search, and the checks after it
    pub search_s: f64,
    pub check_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    /// Steps Next generated that the recording kept, stuttering steps aside
    pub steps: u64,
    /// The most reachable product cells of any check
    pub product_nodes: u64,
    /// Dispatches each check took
    pub dispatches: Vec<u64>,
}

/// Checks the byte size of each named buffer (`None` where it overflowed) against the largest
/// buffer the GPU allows, and their sum against its working set
fn check_budget(
    sizes: impl IntoIterator<Item = (&'static str, Option<u64>)>,
    max_buffer: u64,
    working_set: u64,
) -> Result<(), TooLarge> {
    let mut sum = 0u64;
    for (what, b) in sizes {
        let b = b.ok_or_else(|| TooLarge(format!("the liveness {what} overflow")))?;
        if b > max_buffer {
            return Err(TooLarge(format!(
                "the liveness {what} need {b} bytes, over Metal's {max_buffer}-byte buffer limit"
            )));
        }
        sum = sum.saturating_add(b);
    }
    if sum > working_set {
        return Err(TooLarge(format!(
            "the liveness graph and products need {} MiB, over the GPU's {} MiB working set",
            sum >> 20,
            working_set >> 20
        )));
    }
    Ok(())
}

/// Records the state graph of `model` and checks its liveness properties
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(|e| eyre!("{e}"))?;
    crate::check_live_slots_log2(opts.slots_log2).map_err(|e| eyre!(e))?;
    let Some(live) = model.live_meta() else {
        bail!("the model has no lowered liveness pass");
    };
    let w = model.meta().words as u64;
    let (sw, ew) = (live.state_words() as u64, live.step_words() as u64);
    let (init, kept_id) = distinct_init(model.meta());
    let n_init = init.len() as u64;
    let sz = match graph_sizes(live, n_init, opts.states, opts.edges, "Metal") {
        Ok(s) => s,
        Err(LiveError::TooLarge(m)) => return Err(TooLarge(m).into()),
        Err(e) => return Err(eyre!("{e}")),
    };

    let cell_arrays = [
        "product reachability",
        "product parents",
        "product labels",
        "product colors",
        "product marks",
        "product components",
    ]
    .map(|what| (what, bytes(sz.cells, 1, 4)));
    let tableau = sz
        .tableau
        .map(|(what, words)| (what, bytes(words.max(1), 1, 4)));
    let sizes = [
        ("visited set", bytes(1 << opts.slots_log2, 1, 8)),
        ("state ids", bytes(1 << opts.slots_log2, 1, 4)),
        ("states", bytes(sz.cap_states, w, 8)),
        ("state atoms", bytes(sz.cap_states, sw, 8)),
        ("edge sources", bytes(sz.total_edges, 1, 4)),
        ("edge targets", bytes(sz.total_edges, 1, 4)),
        ("step atoms", bytes(sz.total_edges, ew, 8)),
        ("component flags", bytes(sz.cells, sz.fw_max, 4)),
    ];
    let gpu = Gpu::new()?;
    check_budget(
        sizes.into_iter().chain(cell_arrays).chain(tableau),
        gpu.max_buffer() as u64,
        gpu.working_set(),
    )?;

    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.live_source(), model.pipeline_cache())?;
    let sweeps = Sweep::ALL
        .iter()
        .map(|&s| gpu.kernel(&lib, kernel_name(s)))
        .collect::<Result<Vec<_>>>()?;
    let kernel = |n: &str| gpu.kernel(&lib, n);
    let (zero, seed, expand, resolve) = (
        kernel("ws_zero")?,
        kernel("lv_seed")?,
        kernel("lv_expand")?,
        kernel("lv_resolve")?,
    );
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = sweeps
        .iter()
        .chain([&seed, &expand])
        .map(Kernel::max_threads)
        .fold(opts.group, NonZeroUsize::min);

    let t_setup = Instant::now();
    let buf = |n: u64, words: u64, size: u64, what: &str| -> Result<Buffer> {
        let b = bytes(n, words, size).ok_or_else(|| eyre!("{what}: overflow"))?;
        gpu.buffer(usize::try_from(b)?, what)
    };
    let cell_words = |i: usize| if i == FLAGS { sz.fw_max } else { 1 };
    let prod: Vec<Buffer> = (0..7)
        .map(|i| buf(sz.cells.max(1), cell_words(i), 4, "liveness product"))
        .collect::<Result<_>>()?;
    let act: Vec<u32> = live.action.iter().map(|(_, a)| *a).collect();
    let fair: Vec<u32> = live
        .fair
        .iter()
        .flat_map(|f| [u32::from(f.strong), f.enabled, f.step])
        .collect();
    let small = |xs: &[u32], what: &str| -> Result<Buffer> {
        let b = gpu.buffer(xs.len().max(1) * 4, what)?;
        // SAFETY: nothing is queued on a new buffer
        unsafe { b.slice_mut::<u32>(xs.len()).copy_from_slice(xs) };
        Ok(b)
    };
    let mut adapter = MetalLive {
        group,
        table: buf(1 << opts.slots_log2, 1, 8, "liveness visited set")?,
        ids: buf(1 << opts.slots_log2, 1, 4, "liveness state ids")?,
        states: buf(sz.cap_states, w, 8, "liveness states")?,
        sbits: buf(sz.cap_states, sw, 8, "liveness state atoms")?,
        src: buf(sz.total_edges, 1, 4, "liveness edge sources")?,
        dst: buf(sz.total_edges, 1, 4, "liveness edge targets")?,
        ebits: buf(sz.total_edges, ew, 8, "liveness step atoms")?,
        ctl: gpu.buffer(R_WORDS * 4, "liveness control")?,
        act: small(&act, "liveness actions")?,
        init_err: gpu.buffer(init.len().max(1) * 12, "liveness init errors")?,
        rec: RecArgs {
            lo: 0,
            n: 0,
            k: opts.slots_log2,
            cap_states: sz.cap_states as u32,
            cap_edges: sz.cap_edges as u32,
            n_action: act.len() as u32,
            deadlock: u32::from(model.meta().check_deadlock),
        },
        prod: prod.try_into().map_err(|_| eyre!("seven product arrays"))?,
        pctl: gpu.buffer(P_WORDS * 4, "liveness product control")?,
        fair: small(&fair, "liveness fairness")?,
        n_fair: live.fair.len() as u32,
        tb: None,
        base: ProdArgs::default(),
        gpu_s: 0.0,
        sweeps,
        zero,
        seed,
        expand,
        resolve,
        gpu,
    };
    let mut b = adapter.gpu.batch()?;
    adapter.clear(&mut b, &adapter.table);
    adapter.gpu_s += b.finish()?.gpu_s;
    // SAFETY: nothing is queued
    unsafe {
        let st = adapter.states.slice_mut::<u64>(init.len() * w as usize);
        for (i, s) in init.iter().enumerate() {
            st[i * w as usize..(i + 1) * w as usize].copy_from_slice(s);
        }
        let c = adapter.ctl.slice_mut::<u32>(R_WORDS);
        c.fill(0);
        c[R_STATES] = n_init as u32;
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let out = match run_shared(
        &mut adapter,
        model.meta(),
        live,
        RunParams {
            cap_states: sz.cap_states,
            cap_edges: sz.cap_edges,
            n_init: n_init as u32,
            kept_id,
            deadlock: model.meta().check_deadlock,
            setup_s,
        },
    ) {
        Ok(o) => o,
        Err(LiveError::TableFull { .. }) => {
            return Err(TableFull {
                slots_log2: opts.slots_log2,
            }
            .into());
        }
        Err(LiveError::TooLarge(m)) => return Err(TooLarge(m).into()),
        Err(e) => return Err(eyre!("{e}")),
    };

    Ok(Outcome {
        totals: out.totals,
        verdict: out.verdict,
        device: out.device,
        compile_s,
        setup_s: out.setup_s,
        search_s: out.search_s,
        check_s: out.check_s,
        gpu_s: adapter.gpu_s,
        steps: out.steps,
        product_nodes: out.product_nodes,
        dispatches: out.launches,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn buffers_over_the_gpu_limits_are_refused() {
        let need = |words| {
            [
                ("states", Some(64)),
                ("tableau acceptance words", bytes(words, 1, 4)),
            ]
        };
        check_budget(need(16), 64, 128).unwrap();
        assert_eq!(
            check_budget(need(17), 64, 1 << 20).unwrap_err().0,
            "the liveness tableau acceptance words need 80 bytes, over Metal's 64-byte buffer limit"
        );
        // 2^32 - 1 words, the longest array the kernels can index
        assert_eq!(
            check_budget(need(u64::from(u32::MAX)), 1 << 33, 1 << 40)
                .unwrap_err()
                .0,
            "the liveness tableau acceptance words need 17179869184 bytes, over Metal's 8589934592-byte buffer limit"
        );
        assert_eq!(
            check_budget(need(16), 64, 127).unwrap_err().0,
            "the liveness graph and products need 0 MiB, over the GPU's 0 MiB working set"
        );
        assert_eq!(
            check_budget([("states", None)], 64, 128).unwrap_err().0,
            "the liveness states overflow"
        );
    }
}
