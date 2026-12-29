use std::cell::Cell;
use std::time::Duration;

use warpspec_value::clock::Timer;

use crate::check::Limits;
use crate::value::Cutoff;

/// The native deadline also reaches the TLC value budget. For an injected clock,
/// the interpreter polls at evaluation and search boundaries.
#[derive(Default)]
pub(crate) struct EvalCutoff<'a> {
    pub(crate) values: Cutoff,
    injected: Cell<Option<(Timer<'a>, Duration)>>,
}

impl<'a> EvalCutoff<'a> {
    pub(crate) fn new(start: Timer<'a>, limits: &Limits) -> Self {
        let cutoff = Self::from(Cutoff {
            cancel: limits.cancel.clone(),
            ..Cutoff::default()
        });
        if let Some(duration) = limits.max_elapsed {
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(start) = start.native_start() {
                cutoff.values.deadline.set(Some(start + duration));
                return cutoff;
            }
            cutoff.injected.set(Some((start, duration)));
        }
        cutoff
    }

    pub(crate) fn injected(&self) -> bool {
        self.injected.get().is_some()
    }

    pub(crate) fn passed(&self) -> bool {
        let injected = self
            .injected
            .get()
            .is_some_and(|(start, d)| start.elapsed() > d);
        #[cfg(not(target_arch = "wasm32"))]
        let passed = self.values.passed();
        #[cfg(target_arch = "wasm32")]
        let passed = self
            .values
            .cancel
            .as_ref()
            .is_some_and(crate::Cancel::cancelled);
        injected || passed
    }

    pub(crate) fn untimed<T>(&self, f: impl FnOnce() -> T) -> T {
        let deadline = self.values.deadline.take();
        let injected = self.injected.take();
        let result = f();
        self.injected.set(injected);
        self.values.deadline.set(deadline);
        result
    }
}

impl From<Cutoff> for EvalCutoff<'_> {
    fn from(values: Cutoff) -> Self {
        Self {
            values,
            injected: Cell::new(None),
        }
    }
}
