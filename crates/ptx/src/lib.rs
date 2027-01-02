//! warpspec-ptx: the CUDA backend's kernels written straight to PTX, with no compiler
//!
//! The CUDA backend's default compiler, which needs only the NVIDIA driver: this crate writes
//! the kernels of the model's CUDA C++ lowering as PTX text from the model's
//! verified [`warpspec_lir::GpuModule`], which the driver's own JIT compiles when it loads the module.
//! NVRTC compiles the CUDA C++ for what this crate refuses.
//! The kernels keep cu/bfs.cuh's names, parameters, counters and table layouts, so the host
//! search runs them unchanged ([`kernels`] has the details), its counterexample kernels
//! included; [`emit_simulation`] writes cu/sim.cuh's simulation kernels the same way. A model
//! that checks the states its CONSTRAINT prunes needs the lowering that keeps those checks.
//! The kernels report failures as TLC does. [`emit_live`]
//! writes the liveness pass's kernels ([`live`]), which check the cfg's temporal PROPERTIES
//! on the state graph they record
//!
//! The PTX is generated as an instruction list ([`isa`]) and printed, with large or recursive
//! value helpers emitted as device functions ([`lower`]). Integers keep Rust's release semantics. Where a
//! release build panics, the code branches to the end of its kernel helper, which reports the
//! state as one it cannot encode, so no launch ends in a trap. A 128-bit integer is a pair of
//! 64-bit registers ([`wide`]).
//! What the translation does not cover fails with a [`Blocker`] before anything runs

#![warn(clippy::dbg_macro, clippy::todo, clippy::fn_params_excessive_bools)]

mod isa;
mod kernels;
pub mod live;
mod lower;
mod sim;
mod trace;
mod wide;

#[cfg(feature = "host")]
pub mod host;
#[cfg(any(test, feature = "host"))]
mod test_support;
#[cfg(test)]
mod tests;

use std::fmt;

use warpspec_abi::walk::StepRule;
use warpspec_lir::gpu::Blocker;
use warpspec_lir::{GpuModule, Probe, Purpose, VerdictReady};

/// The backend's name in blockers and notes
pub const BACKEND: &str = "direct PTX";

/// A hash of the emitter's sources and warpspec-lir's, which decide the PTX a model's Rust
/// gets: a cache of emitted PTX keys on it with the model, so a new emitter writes its own
pub const SOURCES: &str = include_str!(concat!(env!("OUT_DIR"), "/sources.txt"));

/// The GPU architecture the PTX targets, such as `sm_89`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Target {
    sm: u32,
    version: (u32, u32),
}

/// The architectures with PTX's first ISA version for each; a newer GPU runs PTX for the
/// highest of them below it
const TARGETS: &[(u32, (u32, u32))] = &[
    (70, (6, 0)),
    (72, (6, 1)),
    (75, (6, 3)),
    (80, (7, 0)),
    (86, (7, 1)),
    (87, (7, 4)),
    (89, (7, 8)),
    (90, (7, 8)),
    (100, (8, 6)),
    (103, (8, 8)),
    (110, (9, 0)),
    (120, (8, 7)),
    (121, (8, 8)),
];

/// The oldest architecture the kernels support: they use `shfl.sync`, relaxed loads and
/// `brx.idx`
pub const MIN_SM: u32 = 70;

impl Target {
    /// The target for compute capability `sm` (89 for `sm_89`): the highest known
    /// architecture not newer than it, as the driver runs PTX for an older architecture on a
    /// newer GPU; `None` below [`MIN_SM`]
    pub fn new(sm: u32) -> Option<Self> {
        TARGETS
            .iter()
            .rev()
            .find(|(s, _)| *s <= sm)
            .map(|&(sm, version)| Target { sm, version })
    }

    /// The target an arch name such as `sm_89`, `sm_90a` or `compute_120` names
    pub fn parse(arch: &str) -> Option<Self> {
        let rest = arch
            .strip_prefix("sm_")
            .or_else(|| arch.strip_prefix("compute_"))?;
        let digits = rest.trim_end_matches(|c: char| c.is_ascii_alphabetic());
        Self::new(digits.parse().ok()?)
    }

    /// The compute capability, 89 for `sm_89`
    pub fn sm(self) -> u32 {
        self.sm
    }

    /// The `.version` of the PTX, as (major, minor)
    pub fn ptx_version(self) -> (u32, u32) {
        self.version
    }
}

impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sm_{}", self.sm)
    }
}

/// The PTX module of the model `m` for `target`: the search's kernels `ws_seed`,
/// `ws_expand`, `ws_step`, `ws_rehash`, `ws_fingerprints`, `ws_filter` and `ws_vinsert`, and
/// the counterexample kernels `ws_tr_eval`, `ws_tr_count`, `ws_tr_emit` and `ws_tr_ordered`, or the blocker that
/// keeps the model off this backend. The module goes through [`warpspec_lir::opt::optimize`]
/// first, as for Cranelift, since the driver's JIT does less of that folding than NVVM.
/// Liveness is not checked here, so `m.live` is ignored. A verified model that checks the
/// states CONSTRAINT or ACTION_CONSTRAINT prunes comes lowered with those checks, and the
/// kernels fold their failures into the error bits as a kept state's. Trace kernels
/// consume the [walks](warpspec_lir::traced::walks) installed by verification
pub fn emit(m: &GpuModule<VerdictReady>, target: Target) -> Result<String, Blocker> {
    search_kernels(m, target)
}

/// [`emit`] for a model that may check pruned states, whether or not its lowering kept those
/// checks: for a caller that only assembles or counts what the kernels keep, and never
/// reports a verdict on a model lowered without them
pub fn emit_skipping_pruned_checks(
    m: &GpuModule<Probe>,
    target: Target,
) -> Result<String, Blocker> {
    search_kernels(m, target)
}

fn search_kernels<P: Purpose>(m: &GpuModule<P>, target: Target) -> Result<String, Blocker> {
    let ptx = kernels::module(m, target).map_err(|why| Blocker::construct(BACKEND, why))?;
    Ok(ptx.print())
}

/// The simulation's PTX module of the model `m` for `target` (`--simulate`): cu/sim.cuh's
/// kernels `ws_sim_start`, `ws_sim_walk`, `ws_sim_replay` and `ws_sim_init` (ptx/src/sim.rs has the
/// details), or the blocker that keeps the model off this backend. A verified model that
/// checks pruned states comes lowered with those checks, as for [`emit`]. The kernels take
/// steps by `rule` alone, and a rule they have no room for is a blocker
pub fn emit_simulation(
    m: &GpuModule<VerdictReady>,
    rule: StepRule,
    target: Target,
) -> Result<String, Blocker> {
    rule.device_check(&m.meta.tlc_action_ids)
        .map_err(warpspec_lir::gpu::step_rule_blocker)?;
    let ptx = sim::module(&warpspec_lir::opt::optimize(m), rule, target)
        .map_err(|why| Blocker::construct(BACKEND, why))?;
    Ok(ptx.print())
}

/// Validates and builds the liveness PTX module of `m` for `target`
pub(crate) fn build_live(
    m: &GpuModule<VerdictReady>,
    target: Target,
) -> Result<isa::Module, Blocker> {
    warpspec_lir::meta::check_liveness_module(m).map_err(|e| e.into_blocker(BACKEND))?;
    live::module(m, target).map_err(|why| Blocker::construct(BACKEND, why))
}

/// The liveness module of the model `m` for `target`: the kernels [`live`] describes, which
/// record the state graph and check each of the cfg's temporal PROPERTIES on it, as Metal's
/// liveness pass does. A model whose liveness atoms did not lower, that has a SYMMETRY, or
/// that checks pruned states is refused, as is a tableau too large to unroll
pub fn emit_live(m: &GpuModule<VerdictReady>, target: Target) -> Result<String, Blocker> {
    Ok(build_live(m, target)?.print())
}
