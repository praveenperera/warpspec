//! Startup's effects for a command that reads a model and makes no check: `--build-only` and
//! `--gpu-report`
//!
//! A CSV, JSON or CBOR write gives what it gives the check, as the command tries whether its file
//! opens, and nothing is written. What a later read finds would depend on a write nobody made, so
//! such a read is withheld, as every process is

use super::CheckEffects;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use warpspec_abi::effect_gate::{EffectEvent, Observation, ProcessPermit, WorldWritePermit};
use warpspec_interp::{EffectObserver, ProcessGrant, StartupWrite};

/// Startup's effects without its writes and processes
#[derive(Debug)]
pub(super) struct Withheld {
    /// The option that makes none, which a refusal names
    option: &'static str,
    startup: Arc<CheckEffects>,
    /// The files of the writes nobody made
    skipped: Mutex<Vec<PathBuf>>,
    /// Whether startup needed an effect or a read it could not have, so what it found stands for
    /// no check
    asked: AtomicBool,
}

impl Withheld {
    pub(super) fn new(option: &'static str, startup: &Arc<CheckEffects>) -> Arc<Self> {
        Arc::new(Self {
            option,
            startup: Arc::clone(startup),
            skipped: Mutex::new(Vec::new()),
            asked: AtomicBool::new(false),
        })
    }

    /// Whether startup needed what only a check does: a process, or a read or directory that may
    /// depend on a write nobody made
    pub(super) fn needed(&self) -> bool {
        self.asked.load(Ordering::Relaxed)
    }

    fn skipped(&self) -> MutexGuard<'_, Vec<PathBuf>> {
        self.skipped.lock().unwrap_or_else(PoisonError::into_inner)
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

    fn startup_write(&self, path: &Path) -> StartupWrite {
        let mut skipped = self.skipped();
        // a JSON or CBOR write makes the directories its path names, which this one may need
        let makes = |at: &Path| skipped.iter().any(|w| w != at && w.starts_with(at));
        if path.ancestors().any(|at| makes(at) && !at.exists()) {
            self.asked.store(true, Ordering::Relaxed);
        }
        skipped.push(path.to_owned());
        StartupWrite::Withheld
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if event == EffectEvent::Observe(Observation::World) && !self.skipped().is_empty() {
            return self.withhold("made no write for this to read");
        }
        self.startup.record(event, startup)
    }

    fn permit_output(&self, _: &Path) -> Result<(), String> {
        self.withhold("writes no file")
    }
}
