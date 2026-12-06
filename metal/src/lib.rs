//! The Metal backend of warpspec: breadth-first model checking on Apple silicon GPUs
//!
//! A model is MSL source (the generator's `--emit-msl` output, or a hand-written one) plus
//! [`ModelMeta`], the facts the host needs: words per state, Init's states, the invariants'
//! names and whether deadlock is checked. The host compiles the model together with
//! msl/prelude.metal and msl/bfs.metal in-process with `newLibraryWithSource`, so a check
//! needs neither rustc nor the Metal toolchain. When a search stops on a failure,
//! `trace::Tracer` runs msl/trace.metal over the same model to reconstruct the shortest
//! counterexample (`warpspec_trace::reconstruct`). A model whose PROPERTIES need the liveness
//! pass also gets msl/live.metal, which records the state graph and searches it for a fair
//! accepting cycle (`live::run`). `--simulate` compiles the model with msl/sim.metal instead,
//! whose threads each walk one random behavior (`sim::Simulator`). The searches and the
//! tracer exist only on macOS; elsewhere this crate is just the platform-independent metadata

pub use warpspec_cachefile::CacheDir;
pub use warpspec_lir::meta::{Check, Fair, InvFailure, LiveMeta, Liveness, ModelMeta, Node, Stop};

#[cfg(target_os = "macos")]
pub mod bfs;
#[cfg(target_os = "macos")]
pub mod compact;
#[cfg(target_os = "macos")]
pub mod live;
#[cfg(target_os = "macos")]
pub mod runtime;
#[cfg(target_os = "macos")]
pub mod sim;
#[cfg(target_os = "macos")]
mod spill;
#[cfg(target_os = "macos")]
pub mod trace;

// model/cset.rs asks cuda-oxide to unroll its scan; nothing to do on the host
#[cfg(target_os = "macos")]
macro_rules! unroll_full {
    () => {};
}

/// The compact set's geometry, shared with the CPU and CUDA drivers; the host decodes a
/// flushed bucket with it, and msl/compact.metal hashes and packs as it does
#[cfg(target_os = "macos")]
#[path = "../../model/cset.rs"]
#[allow(dead_code)]
#[rustfmt::skip]
pub mod cset;

/// The physical memory available, shared with the CPU runner, which sizes `--spill-ram` by
/// default
#[cfg(target_os = "macos")]
#[path = "../../host/src/memory.rs"]
#[rustfmt::skip]
pub mod memory;

/// Types and helpers every model sees, after `#define WS_W <words>`
pub const PRELUDE: &str = include_str!("../msl/prelude.metal");
/// The BFS kernels, compiled after the model
pub const KERNELS: &str = include_str!("../msl/bfs.metal");
/// The counterexample kernels, compiled after a lowered model when a search stops on a failure
pub const TRACE_KERNELS: &str = include_str!("../msl/trace.metal");
/// The compact visited set's kernels, compiled after `KERNELS` for a `--compact` search only
pub const COMPACT_KERNELS: &str = include_str!("../msl/compact.metal");
/// The liveness pass's kernels, compiled after `KERNELS` for the liveness pass only
pub const LIVE_KERNELS: &str = include_str!("../msl/live.metal");
/// The random-walk kernels of `--simulate`, compiled after a lowered model alone
pub const SIM_KERNELS: &str = include_str!("../msl/sim.metal");
/// The hand-ported EWD998 the runtime is checked against, with `EWD_N` defined
pub const GOLDEN_EWD998: &str = include_str!("../msl/golden_ewd998.metal");

/// A model ready to compile: its metadata, its MSL, and `#define`s placed before the prelude
#[derive(Clone, Debug)]
pub struct Model {
    pub meta: ModelMeta,
    pub msl: String,
    pub defines: Vec<(String, String)>,
    /// Where the compiled pipelines of its programs are kept between runs, as binary archives
    /// (`runtime::Gpu::compile_cached`); None compiles them each run, leaving reuse to the OS's
    /// shader cache
    pub pipeline_cache: Option<CacheDir>,
}

impl Model {
    pub fn init_states(&self) -> usize {
        self.meta.init.len() / self.meta.words.max(1)
    }

    /// The liveness tables, when the model's PROPERTIES need the pass and its atoms lowered
    pub fn live_meta(&self) -> Option<&LiveMeta> {
        match &self.meta.liveness {
            Some(Liveness::Lowered(m)) => Some(m),
            _ => None,
        }
    }

    /// The whole MSL program: defines, prelude, model, kernels
    pub fn source(&self) -> String {
        self.program(KERNELS)
    }

    /// The program of the counterexample kernels, which need the generator's
    /// `traced_successors`
    pub fn trace_source(&self) -> String {
        self.program(TRACE_KERNELS)
    }

    /// The program of the random-walk kernels, which need no visited set
    pub fn sim_source(&self) -> String {
        self.program(SIM_KERNELS)
    }

    fn program(&self, kernels: &str) -> String {
        let mut s = format!("#define WS_W {}\n", self.meta.words);
        for (k, v) in &self.defines {
            s.push_str(&format!("#define {k} {v}\n"));
        }
        s.push_str(PRELUDE);
        s.push('\n');
        s.push_str(&self.msl);
        s.push('\n');
        s.push_str(kernels);
        s
    }

    /// `source`, with invariants deferred to `ws_ccheck` and the compact set's kernels after
    /// the BFS kernels
    pub fn compact_source(&self) -> String {
        let mut s = String::from("#define WS_DEFER_INV 1\n");
        s.push_str(&self.source());
        s.push('\n');
        s.push_str(COMPACT_KERNELS);
        s
    }

    /// `source`, with the liveness pass's kernels after the BFS kernels
    pub fn live_source(&self) -> String {
        let mut s = self.source();
        s.push('\n');
        s.push_str(LIVE_KERNELS);
        s
    }
}
