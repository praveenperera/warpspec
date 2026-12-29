//! Monotonic time for native runs and hosts that supply a clock.

use std::fmt;
use std::sync::Arc;
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

/// A native monotonic clock, or a host callback measured in milliseconds.
///
/// On wasm32 the default clock is stationary. Use [Self::from_millis] with a
/// callback that converts the browser's performance.now() to milliseconds.
#[derive(Clone, Default)]
pub struct MonotonicClock(Option<Arc<dyn Fn() -> u64 + Send + Sync>>);

impl fmt::Debug for MonotonicClock {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MonotonicClock")
            .field("injected", &self.is_injected())
            .finish()
    }
}

impl MonotonicClock {
    /// The callback must return nondecreasing readings.
    pub fn from_millis(now: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        Self(Some(Arc::new(now)))
    }

    /// Whether this clock uses the caller's callback.
    pub fn is_injected(&self) -> bool {
        self.0.is_some()
    }

    /// Starts measuring elapsed time on this clock.
    pub fn start(&self) -> Timer<'_> {
        let start = match &self.0 {
            Some(now) => Reading::Millis(now()),
            #[cfg(not(target_arch = "wasm32"))]
            None => Reading::Native(Instant::now()),
            #[cfg(target_arch = "wasm32")]
            None => Reading::Millis(0),
        };
        Timer { clock: self, start }
    }
}

#[derive(Clone, Copy)]
enum Reading {
    #[cfg(not(target_arch = "wasm32"))]
    Native(Instant),
    Millis(u64),
}

/// A starting point on a monotonic clock.
#[derive(Clone, Copy)]
pub struct Timer<'a> {
    clock: &'a MonotonicClock,
    start: Reading,
}

impl Timer<'_> {
    /// Time since this timer started.
    pub fn elapsed(self) -> Duration {
        match self.start {
            #[cfg(not(target_arch = "wasm32"))]
            Reading::Native(start) => start.elapsed(),
            Reading::Millis(start) => {
                let now = self.clock.0.as_ref().map_or(0, |now| now());
                Duration::from_millis(now.saturating_sub(start))
            }
        }
    }

    /// The starting instant when using the native system clock.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn native_start(self) -> Option<Instant> {
        match self.start {
            Reading::Native(start) => Some(start),
            Reading::Millis(_) => None,
        }
    }
}
