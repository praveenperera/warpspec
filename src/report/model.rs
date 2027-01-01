//! What the compiler made of a check, for the report of a compiled search
use serde::Serialize;
use std::time::Duration;
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::ir::Liveness;
use warpspec_trace::layout::Layout;

#[derive(Serialize)]
pub(super) struct State {
    words: usize,
    bits: u64,
    actions: usize,
    variables: Vec<Variable>,
}

#[derive(Serialize)]
struct Variable {
    name: String,
    bits: u64,
}

impl State {
    fn of(layout: &Layout, actions: usize) -> Self {
        let variables: Vec<_> = layout
            .variables()
            .iter()
            .map(|v| Variable {
                name: v.name.clone(),
                bits: v.lay.bit_width(),
            })
            .collect();
        Self {
            words: layout.words(),
            bits: variables.iter().map(|v| v.bits).sum(),
            actions,
            variables,
        }
    }
}

/// The model the compiler generated and what making it runnable took
pub(super) struct Model {
    pub(super) state: State,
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
        let initial = meta.init.len() as u64 / meta.words.max(1) + meta.unkeyed_init.len() as u64;
        let live = match &lir.live {
            Liveness::Lowered(live) => live.meta().map_or(0, |m| m.checks.len()),
            Liveness::Off | Liveness::Unsupported(_) => 0,
        };
        Some(Self::new(
            State::of(package.layout(), meta.tlc_action_ids.len()),
            meta.check_deadlock,
            no_deadlock,
            initial,
            live,
            generate,
        ))
    }

    /// The warm JIT cache carries the same placed state as the original model.
    pub(super) fn cached(cached: &crate::cache::CachedModel, no_deadlock: bool) -> Self {
        let meta = &cached.meta;
        let words = meta.words as u64;
        let initial = meta.init.len() as u64 / words.max(1) + cached.unkeyed_init.len() as u64;
        let live = match &meta.liveness {
            Some(warpspec_lir::meta::Liveness::Lowered(live)) => live.checks.len(),
            Some(warpspec_lir::meta::Liveness::Unsupported(_)) | None => 0,
        };
        Self::new(
            State::of(&cached.layout, meta.tlc_action_ids.len()),
            meta.check_deadlock,
            no_deadlock,
            initial,
            live,
            Duration::ZERO,
        )
    }

    fn new(
        state: State,
        check_deadlock: bool,
        no_deadlock: bool,
        initial: u64,
        live: usize,
        generate: Duration,
    ) -> Self {
        let deadlock = match (check_deadlock, no_deadlock) {
            (_, true) => Deadlock::Skipped,
            (true, false) => Deadlock::Checked,
            (false, false) => Deadlock::Unchecked,
        };
        let (words, slots) = (state.words, state.actions);
        Self {
            state,
            summary: format!(
                "{words} words, {slots} slots, {initial} initial states, \
                 deadlock check {deadlock}, {live} liveness checks"
            ),
            generate,
            build: Duration::ZERO,
        }
    }
}
