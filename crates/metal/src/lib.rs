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

#![warn(clippy::dbg_macro, clippy::todo, clippy::fn_params_excessive_bools)]

use std::num::NonZeroUsize;

/// Default number of Metal threads per group
pub const DEFAULT_GROUP: NonZeroUsize = NonZeroUsize::new(256).unwrap();

/// Fewest table slots: the slot-relative key encoding needs the probe window of 2^16 slots to
/// cover at most 2^30 values of a key's top half
pub const MIN_SLOTS_LOG2: u32 = 18;
/// Most table slots supported by the Metal visited-set kernels
pub const MAX_SLOTS_LOG2: u32 = 32;

#[cfg(any(target_os = "macos", test))]
pub(crate) fn check_live_slots_log2(slots_log2: u32) -> Result<(), String> {
    if !(MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2).contains(&slots_log2) {
        return Err(format!(
            "the Metal liveness visited set needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{slots_log2}"
        ));
    }
    Ok(())
}

#[cfg(any(target_os = "macos", test))]
fn threadgroups(threads: u64, group: NonZeroUsize) -> usize {
    threads.div_ceil(group.get() as u64).max(1) as usize
}

#[cfg(any(target_os = "macos", test))]
fn level_depth(raw: u32) -> Option<u64> {
    (raw != u32::MAX).then_some(u64::from(raw))
}

pub use warpspec_abi::walk::StepRule;
pub use warpspec_cachefile::CacheDir;
use warpspec_lir::Dialect;
#[cfg(target_os = "macos")]
use warpspec_lir::admission::{Admitted, KernelMode};
use warpspec_lir::admission::{Artifact, Mode};
use warpspec_lir::gpu::{Blocker, step_rule_source};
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
pub mod trace;

#[cfg(all(test, target_os = "macos"))]
mod test_support;

/// The compact set's geometry, shared with the CPU and CUDA drivers; the host decodes a
/// flushed bucket with it, and msl/compact.metal hashes and packs as it does
#[cfg(target_os = "macos")]
pub use warpspec_store::cset;

// the physical memory available, shared with the CPU runner, which sizes `--spill-ram` by
// default
#[cfg(target_os = "macos")]
use warpspec_store::memory;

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

/// Wrap Metal Shading Language model source with its word-count macro, prelude, and kernel
/// definitions for standalone compile checks outside verdict execution
pub fn format_program_source(words: usize, msl: &str, kernels: &str) -> String {
    let mut s = format!("#define WS_W {words}\n");
    s.push_str(PRELUDE);
    s.push('\n');
    s.push_str(msl);
    s.push('\n');
    s.push_str(kernels);
    s
}

#[derive(Clone, Debug)]
enum ModelInner {
    Runnable(Box<warpspec_lir::RunnableGpu>),
    GoldenEwd998 {
        meta: Box<ModelMeta>,
        n: u32,
    },
    #[cfg(test)]
    Raw {
        meta: Box<ModelMeta>,
        msl: String,
    },
}

/// A verdict-ready Metal model sealed from a verified [`warpspec_lir::RunnableGpu`] (or the
/// checked-in [`Model::golden_ewd998`] fixture). Code, defines, and host metadata remain bound
/// together and read-only; only the optional binary-archive cache directory can be configured.
///
/// ```compile_fail
/// use warpspec_metal::{Model, ModelMeta};
/// fn forge(meta: ModelMeta, msl: String) -> Model {
///     Model { meta, msl, defines: Vec::new(), pipeline_cache: None }
/// }
/// ```
///
/// ```compile_fail
/// use warpspec_metal::Model;
/// fn mutate(mut model: Model, probe: String) {
///     model.msl = probe;
/// }
/// ```
#[derive(Clone, Debug)]
pub struct Model {
    inner: ModelInner,
    /// Where the compiled pipelines of its programs are kept between runs, as binary archives
    /// (`runtime::Gpu::compile_cached`); None compiles them each run, leaving reuse to the OS's
    /// shader cache
    pipeline_cache: Option<CacheDir>,
}

/// Metal compiles a mode's kernels when it launches, so a model has every mode's
impl Artifact for Model {
    fn meta(&self) -> &ModelMeta {
        self.meta()
    }

    fn holds(&self, _: Mode) -> bool {
        true
    }
}

/// A mode whose program [`load`] renders from the model itself
#[cfg(target_os = "macos")]
trait ModeProgram: KernelMode {
    /// What the program depends on beside the model
    type Options;

    fn source(model: &Model, options: Self::Options) -> Result<String, Blocker>;
}

#[cfg(target_os = "macos")]
macro_rules! mode_programs {
    ($($mode:ident => $source:ident),+ $(,)?) => {$(
        impl ModeProgram for warpspec_lir::admission::$mode {
            type Options = ();

            fn source(model: &Model, (): ()) -> Result<String, Blocker> {
                Ok(model.$source())
            }
        }
    )+};
}

#[cfg(target_os = "macos")]
mode_programs! {
    Search => source,
    Compact => compact_source,
    Trace => trace_source,
    Live => live_source,
}

#[cfg(target_os = "macos")]
impl ModeProgram for warpspec_lir::admission::Simulate {
    type Options = StepRule;

    fn source(model: &Model, rule: StepRule) -> Result<String, Blocker> {
        model.sim_source(rule)
    }
}

/// Compiles the program of the admitted model for the mode it is admitted to, or takes its
/// pipelines from the model's cache: the one way a model's kernels reach the GPU. No caller
/// gives the text, so the kernels are always those of the model that was checked, and the
/// cache names its archive by that text
#[cfg(target_os = "macos")]
fn load<M: ModeProgram>(
    gpu: &runtime::Gpu,
    admitted: Admitted<'_, M, Model>,
    options: M::Options,
) -> eyre::Result<runtime::Library> {
    let model = admitted.program();
    let source = M::source(model, options).map_err(|b| eyre::eyre!("{b}"))?;
    gpu.compile_cached(&source, model.pipeline_cache())
}

impl Model {
    /// Build a Metal model from a sealed verdict-ready GPU artifact, refusing any other dialect
    pub fn from_runnable(
        gpu: &warpspec_lir::RunnableGpu,
    ) -> Result<Self, warpspec_lir::DialectMismatch> {
        gpu.require_dialect(warpspec_lir::Dialect::Msl)?;
        Ok(Self {
            inner: ModelInner::Runnable(Box::new(gpu.clone())),
            pipeline_cache: None,
        })
    }

    /// Build the checked-in hand-ported EWD998 golden model for `1..=5` nodes (the 64-bit
    /// state layout allocates 5 bits each for active/color masks, 5×5 bits for counters, and
    /// 5×3 bits for pending counts)
    pub fn golden_ewd998(n: u32) -> Result<Self, String> {
        const MAX_NODES: u32 = 5;
        if !(1..=MAX_NODES).contains(&n) {
            return Err(format!(
                "golden_ewd998 supports 1..={MAX_NODES} nodes, got {n}"
            ));
        }
        let put = |s: u64, off: u32, width: u32, v: u64| {
            let m = ((1u64 << width) - 1) << off;
            (s & !m) | ((v << off) & m)
        };
        let mask = (1u64 << n) - 1;
        let init: Vec<u64> = (0..(1u64 << n) * (1u64 << n) * u64::from(n))
            .map(|k| {
                let mut s = (k & mask) | (((k >> n) & mask) << 5);
                for i in 0..n {
                    s = put(s, 10 + 5 * i, 5, 16);
                }
                s = put(s, 50, 3, k >> (2 * n));
                s = put(s, 53, 7, 64);
                put(s, 60, 1, 1)
            })
            .collect();
        let meta = ModelMeta {
            checks: warpspec_lir::CheckCoverage::UNPRUNED,
            name: format!("golden_ewd998_n{n}"),
            words: 1,
            init_generated: init.len() as u64,
            init,
            check_deadlock: false,
            invariant_names: vec!["Inv".into()],
            inv_eval_error: 1 << 30,
            inv_overflow: 1 << 29,
            liveness: None,
            runtime: None,
            uses_intern: false,
            invariant_failed: false,
            init_at: Vec::new(),
            tlc_action_ids: Vec::new(),
            cursor_words: 1,
            symmetry: false,
            view: false,
            view_init_error: false,
            inv_one_code: false,
            dense_key_bits: 0,
            int_bits: 64,
        };
        Ok(Self {
            inner: ModelInner::GoldenEwd998 {
                meta: Box::new(meta),
                n,
            },
            pipeline_cache: None,
        })
    }

    #[cfg(test)]
    pub(crate) fn raw_for_test(meta: ModelMeta, msl: String) -> Self {
        Self {
            inner: ModelInner::Raw {
                meta: Box::new(meta),
                msl,
            },
            pipeline_cache: None,
        }
    }

    /// The verified GPU artifact this model was sealed from, None for the checked-in golden
    /// fixture, which no compiler verified and so settles no verdict
    pub fn sealed(&self) -> Option<&warpspec_lir::RunnableGpu> {
        match &self.inner {
            ModelInner::Runnable(gpu) => Some(gpu),
            ModelInner::GoldenEwd998 { .. } => None,
            #[cfg(test)]
            ModelInner::Raw { .. } => None,
        }
    }

    /// Host tables bound to this sealed model
    pub fn meta(&self) -> &ModelMeta {
        match &self.inner {
            ModelInner::Runnable(gpu) => gpu.meta(),
            ModelInner::GoldenEwd998 { meta, .. } => meta,
            #[cfg(test)]
            ModelInner::Raw { meta, .. } => meta,
        }
    }

    /// Metal Shading Language source bound to this sealed model
    pub fn msl(&self) -> &str {
        match &self.inner {
            ModelInner::Runnable(gpu) => gpu.code(),
            ModelInner::GoldenEwd998 { .. } => GOLDEN_EWD998,
            #[cfg(test)]
            ModelInner::Raw { msl, .. } => msl,
        }
    }

    /// Configure the optional binary-archive cache directory for compiled pipelines
    pub fn set_pipeline_cache(&mut self, cache: Option<CacheDir>) {
        self.pipeline_cache = cache;
    }

    /// Return the configured binary-archive cache directory, if any
    pub fn pipeline_cache(&self) -> Option<&CacheDir> {
        self.pipeline_cache.as_ref()
    }

    pub fn init_states(&self) -> usize {
        let meta = self.meta();
        meta.init.len() / meta.words.max(1)
    }

    /// The liveness tables, when the model's PROPERTIES need the pass and its atoms lowered
    pub fn live_meta(&self) -> Option<&LiveMeta> {
        match &self.meta().liveness {
            Some(Liveness::Lowered(m)) => Some(m),
            _ => None,
        }
    }

    /// The whole MSL program: defines, prelude, model, kernels
    pub fn source(&self) -> String {
        self.program("", KERNELS)
    }

    /// The program of the counterexample kernels, which need the generator's
    /// `traced_successors`
    pub fn trace_source(&self) -> String {
        self.program("", TRACE_KERNELS)
    }

    /// The program of the random-walk kernels, which need no visited set, taking steps by
    /// `rule` alone; refused where they have no room for it
    pub fn sim_source(&self, rule: StepRule) -> Result<String, Blocker> {
        let rule = step_rule_source(rule, &self.meta().tlc_action_ids, Dialect::Msl)?;
        Ok(self.program(&rule, SIM_KERNELS))
    }

    /// `rule` holds what the kernels read after the model
    fn program(&self, rule: &str, kernels: &str) -> String {
        let mut s = format!("#define WS_W {}\n", self.meta().words);
        if let ModelInner::GoldenEwd998 { n, .. } = &self.inner {
            s.push_str(&format!("#define EWD_N {n}\n"));
        }
        s.push_str(PRELUDE);
        s.push('\n');
        s.push_str(self.msl());
        s.push('\n');
        s.push_str(rule);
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

#[cfg(test)]
mod tests {
    use super::*;

    use warpspec_lir::admission::{
        Admitted, Compact, KernelMode, Live, Refusal, Search, Simulate, Trace,
    };
    use warpspec_lir::meta::{CheckCoverage, ChecksRefusal, MissingChecks, PrunedChecks, ViewMode};

    fn refused<M: KernelMode>(change: fn(&mut ModelMeta)) -> Option<Refusal> {
        let mut meta = Model::golden_ewd998(3).expect("golden").meta().clone();
        change(&mut meta);
        let model = Model::raw_for_test(meta, String::new());
        Admitted::<M, _>::check(&model).err()
    }

    /// What each mode's admission says of the golden model after `change`
    fn refusals(change: fn(&mut ModelMeta)) -> [Option<Refusal>; 5] {
        [
            refused::<Search>(change),
            refused::<Compact>(change),
            refused::<Simulate>(change),
            refused::<Trace>(change),
            refused::<Live>(change),
        ]
    }

    #[test]
    fn models_are_admitted_only_with_every_check_and_outside_a_view_that_breaks_them() {
        let no_liveness = Some(Refusal::Checks(ChecksRefusal::NoLiveness));
        assert_eq!(
            refusals(|_| ()),
            [None, None, None, None, no_liveness.clone()]
        );
        assert_eq!(
            refusals(|meta| meta.view = true),
            [
                None,
                Some(Refusal::View(ViewMode::Compact)),
                Some(Refusal::View(ViewMode::Simulate)),
                None,
                no_liveness,
            ]
        );
        assert_eq!(
            refusals(|meta| {
                let dropped = MissingChecks::Configured(PrunedChecks::NotNeeded);
                meta.checks = CheckCoverage::Incomplete(dropped);
            }),
            [const { Some(Refusal::Checks(ChecksRefusal::DroppedChecks)) }; 5]
        );
        assert_eq!(
            refusals(|meta| meta.checks = CheckCoverage::Incomplete(MissingChecks::Pruned)),
            [const { Some(Refusal::Checks(ChecksRefusal::SkippedPruned)) }; 5]
        );
    }

    #[test]
    fn dispatch_limits() {
        assert!(NonZeroUsize::new(0).is_none());
        assert_eq!(threadgroups(0, DEFAULT_GROUP), 1);
        assert_eq!(threadgroups(256, DEFAULT_GROUP), 1);
        assert_eq!(threadgroups(257, DEFAULT_GROUP), 2);
        assert_eq!(level_depth(u32::MAX - 1), Some(4294967294));
        assert_eq!(level_depth(u32::MAX), None);
    }

    #[test]
    fn live_slots_log2_rejects_out_of_range_exponents() {
        for bad in [0, 1, 17, 33, 64, u32::MAX] {
            let err = check_live_slots_log2(bad).expect_err("out-of-range slots_log2 must fail");
            assert!(err.contains(&format!("2^{bad}")), "{err}");
        }
        for good in [MIN_SLOTS_LOG2, 20, MAX_SLOTS_LOG2] {
            assert_eq!(check_live_slots_log2(good), Ok(()));
        }
    }

    #[test]
    fn metal_kernels_match_warpspec_abi_constants() {
        for (name, v) in [
            ("ERR_INVARIANT", warpspec_abi::ERR_INVARIANT),
            ("ERR_FRONTIER_FULL", warpspec_abi::ERR_FRONTIER_FULL),
            ("ERR_TABLE_FULL", warpspec_abi::ERR_TABLE_FULL),
            ("ERR_DEADLOCK", warpspec_abi::ERR_DEADLOCK),
        ] {
            assert!(
                KERNELS.contains(&format!("constant uint {name} = {v};")),
                "bfs.metal missing {name} = {v}"
            );
        }
        for (name, v) in [
            ("ERR_ENCODING", warpspec_abi::ERR_ENCODING),
            ("WS_INV_TRAPPED", warpspec_abi::INV_OVERFLOW.into()),
        ] {
            assert!(
                PRELUDE.contains(&format!("constant uint {name} = {v};")),
                "prelude.metal missing {name} = {v}"
            );
        }
        for (name, v) in [
            ("SIM_ERR_INVARIANT", warpspec_abi::ERR_INVARIANT),
            ("SIM_ERR_ENCODING", warpspec_abi::ERR_ENCODING),
            ("SIM_ERR_DEADLOCK", warpspec_abi::ERR_DEADLOCK),
        ] {
            assert!(
                SIM_KERNELS.contains(&format!("constant uint {name} = {v};")),
                "sim.metal missing {name} = {v}"
            );
        }
        for (name, v) in [
            ("LV_ERR_STATES_FULL", warpspec_abi::ERR_STATES_FULL),
            ("LV_ERR_EDGES_FULL", warpspec_abi::ERR_EDGES_FULL),
            ("LV_ERR_INIT", warpspec_abi::ERR_INIT),
            ("NEED_DISABLED", warpspec_abi::NEED_DISABLED),
        ] {
            assert!(
                LIVE_KERNELS.contains(&format!("constant uint {name} = {v};")),
                "live.metal missing {name} = {v}"
            );
        }
    }

    /// A kernel that read a key itself could look up what stands in for a trapped one
    #[test]
    fn kernels_read_keys_through_the_prelude() {
        let calls = |s: &str| {
            s.lines()
                .map(|l| l.split("//").next().unwrap_or_default())
                .filter(|l| l.contains("fingerprint("))
                .count()
        };
        // the declaration, ws_key and ws_key_and_code
        assert_eq!(calls(PRELUDE), 3);
        for (name, kernels) in [
            ("bfs", KERNELS),
            ("compact", COMPACT_KERNELS),
            ("live", LIVE_KERNELS),
            ("trace", TRACE_KERNELS),
            ("sim", SIM_KERNELS),
        ] {
            assert_eq!(calls(kernels), 0, "{name}.metal");
        }
    }

    #[test]
    fn golden_ewd998_rejects_out_of_range_node_counts() {
        assert!(Model::golden_ewd998(0).is_err());
        assert!(Model::golden_ewd998(6).is_err());
        let m = Model::golden_ewd998(5).expect("5 nodes fit in the 64-bit layout");
        let unique: std::collections::HashSet<u64> = m.meta().init.iter().copied().collect();
        assert_eq!(unique.len(), m.meta().init.len());
    }

    #[test]
    fn runnable_artifact_requires_metal_dialect() {
        let metal_runnable = warpspec_lir::lower_module(
            warpspec_gen::fixtures::width(1),
            "width1",
            warpspec_lir::Dialect::Msl,
        )
        .expect("Metal lower")
        .into_runnable();
        let model = Model::from_runnable(&metal_runnable).expect("Metal runnable artifact");
        assert_eq!(model.meta().name, "width1");
        assert_eq!(model.msl(), metal_runnable.code());

        let cuda_runnable = warpspec_lir::lower_module(
            warpspec_gen::fixtures::width(1),
            "width1",
            warpspec_lir::Dialect::Cuda,
        )
        .expect("CUDA lower")
        .into_runnable();
        let err = Model::from_runnable(&cuda_runnable).expect_err("CUDA artifact rejected");
        assert_eq!(
            err,
            warpspec_lir::DialectMismatch {
                expected: warpspec_lir::Dialect::Msl,
                actual: warpspec_lir::Dialect::Cuda,
            }
        );
    }

    /// `DevSink::ws_flush` and `LiveSink::lv_flush` preserve 64-bit counter totals on both the
    /// fast `simd_sum` path and the `>= (1ul << 26)` `ws_add64_u64` fallback path without
    /// silently wrapping at 32 bits
    #[cfg(target_os = "macos")]
    #[test]
    fn metal_flush_counters_do_not_wrap_past_32_bits() {
        use crate::runtime::{Arg, Gpu};

        let gpu = Gpu::new().expect("Metal device");
        let dummy_model = r#"
constant uint PRUNED_TRUNCATED = 0u;
constant uint PRUNED_PROPERTY = 0u;
constant uint LIVE_SW = 1u;
constant uint LIVE_EW = 1u;
inline bool fingerprint(thread const State& s, thread ulong& key) { key = s[0]; return true; }
inline uint invariants_hold(thread const State&) { return 0u; }
template <typename S> inline uint successors(thread const State&, thread S&) { return 0u; }
inline uint live_state(thread const State&, bool, thread array<ulong, LIVE_SW>&) { return 0u; }
inline uint live_step(thread const State&, thread const State&, bool, thread array<ulong, LIVE_EW>&) { return 0u; }
"#;
        let test_kernels = r#"
struct FlushCase {
    ulong gen_all;
    ulong gen_in;
    ulong added;
    uint threads;
    uint pad;
};

kernel void test_dev_flush(
    device atomic_uint* stats [[buffer(0)]],
    constant FlushCase& c [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    DevSink s;
    s.gen_all = tid < c.threads ? c.gen_all + ulong(tid) : 0ul;
    s.gen_in = tid < c.threads ? c.gen_in + ulong(tid) : 0ul;
    s.added = tid < c.threads ? c.added + ulong(tid) : 0ul;
    s.err = 0u;
    s.inv = 0u;
    ws_flush(stats, s);
}

kernel void test_live_flush(
    device atomic_uint* ctl [[buffer(0)]],
    constant FlushCase& c [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    LiveSink s;
    s.gen_all = tid < c.threads ? c.gen_all + ulong(tid) : 0ul;
    s.gen_in = tid < c.threads ? c.gen_in + ulong(tid) : 0ul;
    s.err = 0u;
    s.inv = 0u;
    s.act_min = 0xffffffffu;
    s.act_max = 0u;
    s.step_min = 0xffffffffu;
    s.step_max = 0u;
    s.state_min = 0xffffffffu;
    s.state_max = 0u;
    lv_flush(ctl, s);
}
"#;
        let source = format!(
            "#define WS_W 1\n{PRELUDE}\n{dummy_model}\n{KERNELS}\n{LIVE_KERNELS}\n{test_kernels}"
        );
        let lib = gpu.compile(&source).expect("compile MSL flush test");
        let dev_k = gpu.kernel(&lib, "test_dev_flush").expect("test_dev_flush");
        let live_k = gpu
            .kernel(&lib, "test_live_flush")
            .expect("test_live_flush");

        let encode_case = |gen_all: u64, gen_in: u64, added: u64, threads: u32| -> [u8; 32] {
            let mut bytes = [0u8; 32];
            bytes[0..8].copy_from_slice(&gen_all.to_le_bytes());
            bytes[8..16].copy_from_slice(&gen_in.to_le_bytes());
            bytes[16..24].copy_from_slice(&added.to_le_bytes());
            bytes[24..28].copy_from_slice(&threads.to_le_bytes());
            bytes
        };

        let read_u64 = |words: &[u32], lo: usize| -> u64 {
            u64::from(words[lo]) | (u64::from(words[lo + 1]) << 32)
        };
        let threads = 64u32;
        let tri = u64::from(threads) * u64::from(threads - 1) / 2;

        for (label, gen_all, gen_in, added) in [
            ("fast_simd_sum", 1000u64, 500u64, 250u64),
            (
                "fallback_above_2_pow_26",
                (1u64 << 26) + 17,
                (1u64 << 26) + 9,
                1u64 << 26,
            ),
            (
                "fallback_above_u32_max",
                (1u64 << 32) + 123,
                (1u64 << 31) + 456,
                (1u64 << 27) + 789,
            ),
        ] {
            let case = encode_case(gen_all, gen_in, added, threads);
            let stats = gpu.buffer(8 * 4, "stats").expect("stats buffer");
            let ctl = gpu.buffer(16 * 4, "ctl").expect("ctl buffer");
            let mut batch = gpu.batch().expect("batch");
            batch.dispatch(
                &dev_k,
                &[Arg::Buf(&stats), Arg::Bytes(&case)],
                u64::from(threads),
                NonZeroUsize::new(32).unwrap(),
            );
            batch.dispatch(
                &live_k,
                &[Arg::Buf(&ctl), Arg::Bytes(&case)],
                u64::from(threads),
                NonZeroUsize::new(32).unwrap(),
            );
            batch.finish().expect("finish batch");

            // SAFETY: `batch.finish()` completed all queued GPU work touching `stats` and `ctl`,
            // and both buffers were allocated with at least 8 and 16 `u32` words respectively
            let sw = unsafe { stats.slice::<u32>(8) };
            assert_eq!(
                read_u64(sw, 0),
                gen_all * u64::from(threads) + tri,
                "{label} DevSink gen_all"
            );
            assert_eq!(
                read_u64(sw, 2),
                gen_in * u64::from(threads) + tri,
                "{label} DevSink gen_in"
            );
            assert_eq!(
                read_u64(sw, 4),
                added * u64::from(threads) + tri,
                "{label} DevSink added"
            );

            // SAFETY: see above
            let cw = unsafe { ctl.slice::<u32>(16) };
            assert_eq!(
                read_u64(cw, 2),
                gen_all * u64::from(threads) + tri,
                "{label} LiveSink gen_all"
            );
            assert_eq!(
                read_u64(cw, 4),
                gen_in * u64::from(threads) + tri,
                "{label} LiveSink gen_in"
            );
        }
    }
}
