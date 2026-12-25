//! What the compiler made of a check, for the report of a compiled search
use std::time::Duration;
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::ir::Liveness;

/// The model the compiler generated and what making it runnable took
pub(super) struct Model {
    pub(super) summary: String,
    pub(super) generate: Duration,
    /// Building its native code, zero where the cache held it
    pub(super) build: Duration,
}

/// Whether the search checks for deadlock, and what turned the check off
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Deadlock {
    Checked,
    /// By the cfg
    Unchecked,
    /// By `--no-deadlock`
    Skipped,
}

impl std::fmt::Display for Deadlock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Checked => "true",
            Self::Unchecked => "false",
            Self::Skipped => "false (--no-deadlock)",
        })
    }
}

impl Model {
    /// `package`, generated in `generate`; none for a probe, which no search runs
    pub(super) fn of(
        package: &CompiledPackage,
        no_deadlock: bool,
        generate: Duration,
    ) -> Option<Self> {
        let lir = package.lir()?;
        let meta = &lir.meta;
        let deadlock = match (meta.check_deadlock, no_deadlock) {
            (_, true) => Deadlock::Skipped,
            (true, false) => Deadlock::Checked,
            (false, false) => Deadlock::Unchecked,
        };
        let initial = meta.init.len() as u64 / meta.words.max(1) + meta.unkeyed_init.len() as u64;
        let live = match &lir.live {
            Liveness::Lowered(live) => live.meta().map_or(0, |m| m.checks.len()),
            Liveness::Off | Liveness::Unsupported(_) => 0,
        };
        let (words, slots) = (meta.words, meta.tlc_action_ids.len());
        Some(Self {
            summary: format!(
                "{words} words, {slots} slots, {initial} initial states, \
                 deadlock check {deadlock}, {live} liveness checks"
            ),
            generate,
            build: Duration::ZERO,
        })
    }

    /// `meta`, loaded from the warm JIT cache in `generate`
    pub(super) fn of_meta(
        meta: &warpspec_lir::meta::ModelMeta,
        unkeyed_init: usize,
        no_deadlock: bool,
        generate: Duration,
    ) -> Self {
        let deadlock = match (meta.check_deadlock, no_deadlock) {
            (_, true) => Deadlock::Skipped,
            (true, false) => Deadlock::Checked,
            (false, false) => Deadlock::Unchecked,
        };
        let words = meta.words as u64;
        let initial = meta.init.len() as u64 / words.max(1) + unkeyed_init as u64;
        let live = match &meta.liveness {
            Some(warpspec_lir::meta::Liveness::Lowered(live)) => live.checks.len(),
            Some(warpspec_lir::meta::Liveness::Unsupported(_)) | None => 0,
        };
        let slots = meta.tlc_action_ids.len();
        Self {
            summary: format!(
                "{words} words, {slots} slots, {initial} initial states, \
                 deadlock check {deadlock}, {live} liveness checks"
            ),
            generate,
            build: Duration::ZERO,
        }
    }
}
