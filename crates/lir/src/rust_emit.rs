//! Rust source emitter from a verified [`crate::ir::Module`], mirroring [`crate::c`].
//!
//! Emits clean, warning-free Rust (`rustc --edition 2024 -D warnings`) whose integer
//! operations always use explicit wrapping methods (`wrapping_add`, `wrapping_sub`,
//! `wrapping_mul`, `wrapping_neg`, `wrapping_shl`, `wrapping_shr`, `wrapping_abs`), so the
//! emitted code matches [`crate::interp`] and [`crate::c`] identically under both debug and
//! release compiler flags.
//!
//! All emitted features (sink usage, liveness, runtime host calls, interned-arena calls,
//! visitor calls, widest integer width) are recorded in typed sets ([`EmittedFeatures`]) as
//! nodes are emitted rather than by scanning emitted text.

mod borrow;
mod expr;
mod function;
mod inline;
mod literal;
mod liveness;
mod metadata;
mod module;
mod place;
mod pruned;
mod scope;

#[cfg(feature = "runner")]
mod decode;
#[cfg(feature = "runner")]
mod runner;

pub use literal::rust_str_lit;
#[cfg(feature = "runner")]
pub use runner::{RunnerSource, emit_runner};

pub(crate) use borrow::check_call_arg_borrows;

use std::collections::BTreeSet;

use crate::gpu::Blocker;
use crate::ir::{ArenaFn, HostFn};
use crate::verify::{Purpose, Verified};
use module::emit_module;

type R<T> = Result<T, String>;

/// Name of the sink parameter in emitted functions that take a sink.
const SINK_PARAM: &str = "ws_sink";

/// Name of the visitor parameter in emitted pruned-state trace decoder functions.
const VISIT_PARAM: &str = "ws_v";

/// Where to emit the variable decoders for pruned states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrunedTraceMode {
    Omit,
    Inline,
    /// Return the decoders for a runner that supplies its own trace module
    Detached,
}

/// Configuration controlling what surrounding module items [`emit_rust_with`] emits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustOptions {
    /// Emit crate-level `#![allow(...)]` attributes for generated code.
    pub crate_attrs: bool,
    /// Emit `State` alias and metadata constants (`W`, `INIT`, `INIT_GENERATED`,
    /// `CHECK_DEADLOCK`, `INVARIANT_NAMES`, etc.) when not already present in `Module::consts`.
    pub emit_meta_consts: bool,
    /// Emit `pub trait Sink` when any emitted function takes a sink.
    pub emit_sink_trait: bool,
    /// Emit `pub mod live { ... }` when `Module::live` is [`Liveness::Lowered`](crate::ir::Liveness::Lowered), and refuse
    /// [`Liveness::Unsupported`](crate::ir::Liveness::Unsupported) unless disabled for intentional safety-only emission.
    pub emit_live_module: bool,
    /// Emit `pub mod trace { ... }` when `Module::pruned_trace` is `Some(Ok(..))`, and refuse
    /// `Some(Err(..))` unless disabled.
    pub emit_pruned_trace: bool,
    /// With `emit_pruned_trace`, return the pruned trace decoders apart, in
    /// [`EmittedRust::pruned_trace`], for a caller that writes the `trace` module around them
    pub detach_pruned_trace: bool,
    /// Allow emitting a module carrying `Module::intern` seed/lazy/permutation data without
    /// serializing that arena initializer. Defaults to `false` so interned arena data is never
    /// silently dropped.
    pub allow_omitted_intern: bool,
    /// Emit raw-pointer `load` / `store` and `slot_of` runner helpers when `meta.words > 0`.
    pub emit_abi_helpers: bool,
    /// Module path prefix for runtime [`HostFn`] calls (default `"rt"`).
    pub host_module: String,
    /// Module path prefix for [`ArenaFn`] calls (default `"gm"`).
    pub arena_module: String,
    /// Optional module path prefix for trace-decoder visitor [`HostFn`] calls (`HostFn::is_visit`)
    /// outside `pub mod trace`. When `None`, standalone visitor calls are rejected with an error.
    pub visit_module: Option<String>,
}

impl Default for RustOptions {
    fn default() -> Self {
        Self {
            crate_attrs: true,
            emit_meta_consts: true,
            emit_sink_trait: true,
            emit_live_module: true,
            emit_pruned_trace: true,
            detach_pruned_trace: false,
            allow_omitted_intern: false,
            emit_abi_helpers: false,
            host_module: "rt".into(),
            arena_module: "gm".into(),
            visit_module: None,
        }
    }
}

impl RustOptions {
    fn pruned_trace_mode(&self) -> PrunedTraceMode {
        match (self.emit_pruned_trace, self.detach_pruned_trace) {
            (false, _) => PrunedTraceMode::Omit,
            (true, false) => PrunedTraceMode::Inline,
            (true, true) => PrunedTraceMode::Detached,
        }
    }
}

/// Typed summary of every feature used by an emitted module (recorded during AST emission).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EmittedFeatures {
    pub uses_sink: bool,
    /// Whether a function takes a trace walk's sink, the emitted `TraceSink`
    pub uses_trace_sink: bool,
    pub uses_live: bool,
    pub uses_pruned_trace: bool,
    pub host_fns: BTreeSet<HostFn>,
    pub arena_fns: BTreeSet<ArenaFn>,
    pub visit_fns: BTreeSet<HostFn>,
    pub widest_int: u32,
}

/// Result of [`emit_rust_with`]: emitted Rust text and its typed feature summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmittedRust {
    pub code: String,
    pub features: EmittedFeatures,
    /// The pruned trace decoders, when [`RustOptions::detach_pruned_trace`] asked for them apart
    pub pruned_trace: Option<PrunedDecoders>,
}

/// A model's pruned-state trace decoders written apart from the `trace` module: functions
/// `pruned_var` and `init_pruned_var` and the helpers they call, which name `Kind` and `Visit`
/// and the model's items as the module around them brings them into scope
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrunedDecoders {
    pub code: String,
    /// Whether a decoder visits an interned value by its handle (`Visit::handle`)
    pub uses_handle: bool,
}

/// Emits `m` as standalone Rust source with default [`RustOptions`]: its trace walks too. A
/// verdict module that checks pruned states comes lowered with those checks; a probe may not
pub fn emit_rust<P: Purpose>(m: &Verified<P>) -> Result<String, Blocker> {
    emit_rust_with(m, &RustOptions::default()).map(|emitted| emitted.code)
}

/// Emits `m` as Rust source under `opts`, returning both the source and typed [`EmittedFeatures`].
pub fn emit_rust_with<P: Purpose>(
    m: &Verified<P>,
    opts: &RustOptions,
) -> Result<EmittedRust, Blocker> {
    emit_module(m.module(), opts).map_err(|why| Blocker::construct("Rust", why))
}
