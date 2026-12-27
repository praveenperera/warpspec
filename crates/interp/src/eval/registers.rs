//! TLC's registers, the accesses a liveness row logs, and random draws

use warpspec_abi::effect_gate::EffectCount;
use warpspec_sema::hir::ExprId;
use warpspec_tlc_value::draw::{DrawCall, DrawRecorder, Input, StartupDraw};

use crate::error::R;
use crate::eval::Machine;
use crate::eval::state::Stage;
use crate::value::{self, Atom, Value};

/// A TLC register: one `TLCSet` numbers, or one it names with a string starting `s:`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Register {
    Index(i64),
    Named(Atom),
}

impl Register {
    /// The register key `k` names, if it names one: a nonnegative integer or a string
    /// starting `s:`, which TLC keeps apart from its counters and settings
    pub(crate) fn of(k: &Value) -> Option<Self> {
        match k {
            Value::Int(i) if *i >= 0 => Some(Self::Index(*i)),
            Value::Str(s) if s.as_str().starts_with(NAMED_PREFIX) => Some(Self::Named(s.clone())),
            _ => None,
        }
    }
}

/// An access to shared state or the evaluation level in a liveness row
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Shared {
    Level,
    FileRead,
    /// A read of one register, or of every register where `None`
    Read(Option<Register>),
    Write(Register),
    /// A value TLC keeps for the run found
    CacheHit(CacheKey),
    /// A value TLC keeps for the run filled
    CacheFill(CacheKey),
}

/// What starts the name of a register TLC names rather than numbers
pub(crate) const NAMED_PREFIX: &str = "s:";

/// What names a value TLC computes once for the run
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CacheKey {
    /// `TLCExt!TLCCache(expression, closure)` of a constant expression, by the closure's value
    Closure(ExprId, Value),
    /// `TLCEval(expression)` where TLC takes the expression for a constant
    /// ([`crate::tlc_eval`])
    Eval(ExprId),
}

/// Startup's random calls in evaluation order, the one owner of how many it recorded
pub(super) struct StartupDraws {
    /// `Err` with why once a call could not be recorded, after which none is
    record: Result<DrawRecorder, String>,
    /// Calls the record holds; it stays where the record stopped once recording fails
    position: EffectCount,
}

impl Default for StartupDraws {
    fn default() -> Self {
        Self {
            record: Ok(DrawRecorder::default()),
            position: EffectCount::ZERO,
        }
    }
}

impl StartupDraws {
    fn recording(&self) -> bool {
        self.record.is_ok()
    }

    pub(super) fn push(&mut self, draw: Result<StartupDraw, String>) {
        match (&mut self.record, draw) {
            (Ok(draws), Ok(draw)) => {
                draws.push(draw);
                self.position = self.position.incremented();
            }
            (Ok(_), Err(why)) => self.record = Err(why),
            (Err(_), _) => {}
        }
    }
}

/// Choices that can make a second run differ from the first
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Draws {
    /// No independent choices
    #[default]
    None,
    /// An unspecified fingerprint polynomial or a draw during the search
    Other,
    /// At least one random value from startup, which a fresh evaluator cannot recover
    Startup,
}

impl<'p> Machine<'p> {
    /// Level of the next state (`s1`), defaulting to `level + 1` unless overridden by
    /// `ENABLED` or action composition (`\cdot`)
    pub(crate) fn next_state_level(&self) -> u64 {
        self.search
            .next_level
            .get()
            .unwrap_or_else(|| self.search.level.get() + 1)
    }

    /// Runs `f` with `(level, next_level)` temporarily set to `(cur, next)` and restores both
    pub(crate) fn with_levels<T>(&self, cur: u64, next: Option<u64>, f: impl FnOnce() -> T) -> T {
        let prev_cur = self.search.level.replace(cur);
        let prev_next = self.search.next_level.replace(next);
        let r = f();
        self.search.level.set(prev_cur);
        self.search.next_level.set(prev_next);
        r
    }

    /// Reseeds `rng` deterministically from this run's base seed and `state`'s hash, so
    /// re-expanding the same state during trace recovery yields the exact same random draws
    pub(crate) fn seed_state_rng(&self, state: &[Value]) {
        let h = Value::seq_hash(state.iter());
        let mut z = self.random.run_seed ^ h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        self.random.rng.set(z ^ (z >> 31));
    }

    pub(crate) fn rng_state(&self) -> u64 {
        self.random.rng.get()
    }

    pub(crate) fn set_rng_state(&self, state: u64) {
        self.random.rng.set(state);
    }

    /// Records `access` where a liveness row is recording
    pub(crate) fn log_shared(&self, access: impl FnOnce() -> Shared) {
        if let Some(log) = self.registers.shared_log.borrow_mut().as_mut() {
            log.push(access());
        }
    }

    pub(crate) fn record_draw(&self, call: DrawCall<&Value>, value: Value) -> R<Value> {
        use warpspec_abi::effect_gate::{EffectEvent, Observation};
        // a recording failure belongs to replay, never to the spec's ASSUME
        let draw = (self.stage.get() == Stage::Startup
            && self.random.startup_draws.borrow().recording())
        .then(|| {
            call.try_map(|v| Input::new(v, self.budget()))
                .and_then(|call| {
                    value::check_replay_text(&value)?;
                    value
                        .to_tla_string(self.budget())
                        .map(|result| StartupDraw { call, result })
                })
                .map_err(|e| format!("cannot record startup draw {}: {e}", call.name()))
        });
        let observation = match draw {
            Some(Ok(_)) => Observation::RecordedDraw,
            Some(Err(_)) | None => Observation::Nondeterministic,
        };
        // a refused draw returns no value, so the record never holds it
        self.observe(EffectEvent::Observe(observation))?;
        if let Some(draw) = draw {
            self.random.startup_draws.borrow_mut().push(draw);
        }
        Ok(value)
    }

    /// Startup's recorded draws: the calls a replay checks by position, including seeded
    /// ones that do not make the run random
    pub(crate) fn draw_position(&self) -> EffectCount {
        self.random.startup_draws.borrow().position
    }

    pub(crate) fn take_replay_inputs(&self) -> Result<crate::ReplayInputs, String> {
        let draws = self.random.startup_draws.take().record?.finish();
        for (key, v) in self.registers.values.borrow().iter() {
            if matches!(key, Register::Index(_)) {
                value::check_replay_text(v).map_err(|e| e.to_string())?;
            }
        }
        let interner = &self.prog.interner;
        let end = self
            .stage
            .startup_end
            .get()
            .map_or_else(|| interner.ranked(), |end| end.interned);
        let names = interner.names_in(self.prog.interned_at_load..end.min(interner.known_prefix()));
        Ok(crate::ReplayInputs { draws, names })
    }

    /// A later search choice must not hide an earlier startup draw
    pub(crate) fn record_choice(&self, choice: Draws) {
        self.random.draws.set(self.random.draws.get().max(choice));
    }

    /// Next raw 64-bit pseudo-random word from `rng`, recording unseeded draws
    pub(crate) fn draw_u64(&self) -> u64 {
        if self.prog.seed.is_none() {
            self.record_choice(match self.stage.get() {
                Stage::Startup => Draws::Startup,
                Stage::Init | Stage::Ordered | Stage::Search => Draws::Other,
            });
        }
        // SplitMix64, as simulation draws
        let s = self.random.rng.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.random.rng.set(s);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number drawn uniformly below `n`, which is not zero, from `rng`
    pub(crate) fn draw_below(&self, n: u64) -> u64 {
        let threshold = n.wrapping_neg() % n;
        loop {
            let r = self.draw_u64();
            if r >= threshold {
                return r % n;
            }
        }
    }

    /// A 128-bit number drawn uniformly below `n`, which is not zero, from `rng`
    pub(crate) fn draw_below_u128(&self, n: u128) -> u128 {
        if n <= u128::from(u64::MAX) {
            return u128::from(self.draw_below(n as u64));
        }
        // Unbiased rejection sampling over 128 bits.
        let threshold = n.wrapping_neg() % n;
        loop {
            let hi = u128::from(self.draw_u64());
            let lo = u128::from(self.draw_u64());
            let r = (hi << 64) | lo;
            if r >= threshold {
                return r % n;
            }
        }
    }

    /// A uniform double in `[0.0, 1.0)` drawn from `rng`
    pub(crate) fn draw_f64(&self) -> f64 {
        ((self.draw_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}
