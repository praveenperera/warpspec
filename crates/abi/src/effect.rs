//! Events denied by a probe and how the runtime numbers effects Init records, the one owner of
//! the bit that sets a CONSTRAINT's effect on an initial state apart from Init's own
//!
//! TLC's breadth-first search does Init's own effects and those the CONSTRAINT makes on each
//! initial state in Init's order, while its `-dfid` computes all of Init, doing Init's own,
//! before it checks any state. A recorded effect's number is its place in Init's order (how
//! many initial states Init generated before it), with [`CHECK_EFFECT`] set for a
//! CONSTRAINT's: the generator writes it, the runtime reads it, and neither restates the bit

use crate::effect_gate::{EffectEvent, ExternalEffect, Observation};

/// What a probe could not do. A request for host access can be denied before the evaluator
/// knows the destination of a write or the arguments to a process
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeniedEffect {
    /// A line that would have been printed
    Print,
    /// A file write or process launch
    HostChange,
    /// A register or queue mutation
    RegisterWrite,
    /// A read or draw whose value cannot be used by the probe
    Observation(Observation),
}

impl From<EffectEvent> for DeniedEffect {
    fn from(event: EffectEvent) -> Self {
        match event {
            EffectEvent::External(ExternalEffect::Print) => Self::Print,
            EffectEvent::External(ExternalEffect::World(_)) => Self::HostChange,
            EffectEvent::RegisterWrite => Self::RegisterWrite,
            EffectEvent::Observe(read) => Self::Observation(read),
        }
    }
}

/// Set in the number of an effect the CONSTRAINT made on an initial state, beside the state's
/// place in Init's order; every other effect number stays below it
pub const CHECK_EFFECT: u64 = 1 << 32;

/// Where one of Init's recorded effects falls: Init's own evaluation, or a CONSTRAINT on an
/// initial state, each at its place in Init's order, which stays below [`CHECK_EFFECT`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitEffect {
    /// Init's own evaluation, after `place` initial states
    Own(u32),
    /// The CONSTRAINT on the initial state at `place`
    Check(u32),
}

impl InitEffect {
    /// The effect at `place` in Init's order, none where the place passes the numbers the
    /// runtime tells apart from [`CHECK_EFFECT`]
    pub const fn at(place: u64, check: bool) -> Option<Self> {
        if place >= CHECK_EFFECT {
            return None;
        }
        // `place` is below 2^32, so it fits
        let place = place as u32;
        Some(match check {
            true => Self::Check(place),
            false => Self::Own(place),
        })
    }

    /// The number the runtime records the effect under
    pub const fn number(self) -> u64 {
        match self {
            Self::Own(place) => place as u64,
            Self::Check(place) => place as u64 | CHECK_EFFECT,
        }
    }

    /// The effect a recorded `number` stands for, none for a number with bits above
    /// [`CHECK_EFFECT`]
    pub const fn of_number(number: u64) -> Option<Self> {
        if number >> 33 != 0 {
            return None;
        }
        Self::at(number & !CHECK_EFFECT, number & CHECK_EFFECT != 0)
    }

    /// Its place in Init's order
    pub const fn place(self) -> u64 {
        match self {
            Self::Own(place) | Self::Check(place) => place as u64,
        }
    }

    /// Whether a CONSTRAINT on an initial state made it
    pub const fn is_check(self) -> bool {
        matches!(self, Self::Check(_))
    }
}

#[cfg(test)]
mod tests {
    use super::{CHECK_EFFECT, InitEffect};

    #[test]
    fn an_init_effect_number_round_trips_and_keeps_checks_apart() {
        for (place, check) in [(0, false), (0, true), (7, false), (7, true)] {
            let e = InitEffect::at(place, check).expect("a place below the bit");
            assert_eq!(e.place(), place);
            assert_eq!(e.is_check(), check);
            assert_eq!(InitEffect::of_number(e.number()), Some(e));
            assert_eq!(e.number() & CHECK_EFFECT != 0, check);
        }
        let last = CHECK_EFFECT - 1;
        assert_eq!(
            InitEffect::at(last, true).map(InitEffect::place),
            Some(last)
        );
        // a place that would set the bit itself is no place the runtime tells apart
        assert_eq!(InitEffect::at(CHECK_EFFECT, false), None);
        assert_eq!(InitEffect::of_number(CHECK_EFFECT << 1), None);
        assert_eq!(InitEffect::of_number(u64::MAX), None);
    }
}
