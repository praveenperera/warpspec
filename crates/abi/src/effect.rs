//! Events denied by a probe and how the runtime numbers effects, the one owner of the bit that
//! sets a CONSTRAINT's effect apart from Init's own or Next's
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

/// Set in the number of an effect a CONSTRAINT made: on an initial state beside the state's place
/// in Init's order, and on a successor beside its number in Next's walk order. Every number
/// itself stays below it
pub const CHECK_EFFECT: u64 = 1 << 32;

/// A register of a compiled search. Its runtime keeps every kind in one file, by [`Self::key`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RunRegister {
    /// The register `TLCSet` and `TLCGet` name by this number
    Index(u32),
    /// How often the `_POSSIBLE` predicate at this place in the cfg held, which TLC keeps in its
    /// register `"s:_possible"`. It is unset until TLC evaluates the predicate
    Witnesses(u32),
}

impl RunRegister {
    /// The number the runtime keeps it under
    pub const fn key(self) -> i64 {
        match self {
            Self::Index(i) => i as i64,
            Self::Witnesses(place) => !(place as i64),
        }
    }

    /// The register kept under `key`, none where no register is
    pub fn of(key: i64) -> Option<Self> {
        match u32::try_from(key) {
            Ok(i) => Some(Self::Index(i)),
            Err(_) => u32::try_from(!key).ok().map(Self::Witnesses),
        }
    }
}

/// Why no engine uses a register under `-dfid` before the search expands a state: TLC creates the
/// worker that holds the registers only once it has checked the initial states, and raises a
/// `NullPointerException` where one of them needs it
pub const NO_DFID_WORKER: &str = "TLC cannot access worker registers before the DFID worker starts";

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

    /// Its place in Init's order
    pub const fn place(self) -> u64 {
        match self {
            Self::Own(place) | Self::Check(place) => place as u64,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CHECK_EFFECT, InitEffect, RunRegister};

    #[test]
    fn a_count_of_witnesses_shares_no_key_with_a_numbered_register() {
        for (register, key) in [
            (RunRegister::Index(0), 0),
            (RunRegister::Index(u32::MAX), 0xffff_ffff),
            (RunRegister::Witnesses(0), -1),
            (RunRegister::Witnesses(u32::MAX), -0x1_0000_0000),
        ] {
            assert_eq!(register.key(), key);
            assert_eq!(RunRegister::of(key), Some(register));
        }
        for key in [0x1_0000_0000, -0x1_0000_0001, i64::MIN, i64::MAX] {
            assert_eq!(RunRegister::of(key), None);
        }
    }

    #[test]
    fn an_init_effect_number_keeps_its_place_and_sets_checks_apart() {
        for (place, check) in [(0, false), (0, true), (7, false), (7, true)] {
            let e = InitEffect::at(place, check).expect("a place below the bit");
            assert_eq!(e.place(), place);
            let bit = if check { CHECK_EFFECT } else { 0 };
            assert_eq!(e.number(), place | bit);
        }
        let last = CHECK_EFFECT - 1;
        assert_eq!(
            InitEffect::at(last, true).map(InitEffect::place),
            Some(last)
        );
        // a place that would set the bit itself is no place the runtime tells apart
        assert_eq!(InitEffect::at(CHECK_EFFECT, false), None);
    }
}
