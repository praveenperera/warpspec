//! Startup's effects for a command that reads a model and makes no check: `--build-only` and
//! `--gpu-report`
//!
//! A CSV, JSON or CBOR write counts as made, since it gives `TRUE` whatever it writes, and
//! nothing is written. What a later read finds would depend on a write nobody made, so such a
//! read is withheld, as every process is

use super::CheckEffects;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use warpspec_abi::effect_gate::{EffectEvent, Observation, ProcessPermit, WorldWritePermit};
use warpspec_interp::{EffectObserver, ProcessGrant, StartupWrite};

/// Startup's effects without its writes and processes
#[derive(Debug)]
pub(super) struct Withheld {
    /// The option that makes none, which a refusal names
    option: &'static str,
    startup: Arc<CheckEffects>,
    /// Whether startup counts on a write nobody made
    wrote: AtomicBool,
    /// Whether startup needed an effect or a read it could not have
    asked: AtomicBool,
}

/// What startup went without, which says what its result stands for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Without {
    /// Nothing: a check's startup finds the same
    Nothing,
    /// A write taken as made. The model stands, but a verdict or an error found past it does not
    Write,
    /// A process, or a read after a write nobody made, so nothing startup found stands
    Needed,
}

impl Withheld {
    pub(super) fn new(option: &'static str, startup: &Arc<CheckEffects>) -> Arc<Self> {
        Arc::new(Self {
            option,
            startup: Arc::clone(startup),
            wrote: AtomicBool::new(false),
            asked: AtomicBool::new(false),
        })
    }

    pub(super) fn without(&self) -> Without {
        if self.asked.load(Ordering::Relaxed) {
            Without::Needed
        } else if self.wrote.load(Ordering::Relaxed) {
            Without::Write
        } else {
            Without::Nothing
        }
    }

    fn withhold(&self, what: &str) -> Result<(), String> {
        self.asked.store(true, Ordering::Relaxed);
        Err(format!("{} {what}", self.option))
    }
}

impl EffectObserver for Withheld {
    fn write(&self, _: &Path, _: &mut dyn FnMut(WorldWritePermit<'_>)) -> Result<(), String> {
        self.withhold("writes no file")
    }

    fn process(&self, _: ProcessGrant, _: &mut dyn FnMut(ProcessPermit<'_>)) -> Result<(), String> {
        self.withhold("runs no process")
    }

    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        // the compiler reads whether startup printed, so the line stays on the machine and only
        // what the command shows leaves it out
        self.startup.print(startup, output, line)
    }

    fn startup_write(&self, _: &Path) -> StartupWrite {
        self.wrote.store(true, Ordering::Relaxed);
        StartupWrite::Committed
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if event == EffectEvent::Observe(Observation::World) && self.wrote.load(Ordering::Relaxed) {
            return self.withhold("made no write for this to read");
        }
        self.startup.record(event, startup)
    }

    fn permit_output(&self, _: &Path) -> Result<(), String> {
        self.withhold("writes no file")
    }
}
