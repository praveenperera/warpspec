//! A module's metadata, parsed against the functions it describes
//!
//! [`Facts::parse`] is what makes a [`CheckedMeta`], and only verification calls it, so an
//! index read through one names something in the module: whole initial rows, a slot with its
//! action, an invariant with its name, a temporal atom with its bit

use std::marker::PhantomData;
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

use super::{MODULE, Purpose, Verified, VerifyError, malformed};
use crate::ir::{self, Live, Meta, Module};
use crate::meta::{LiveEntry, LiveMeta, Liveness};
use crate::traced::SlotShape;

/// One executable slot, a bit of `enabled`'s mask
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotId(u32);

impl SlotId {
    pub fn get(self) -> u32 {
        self.0
    }
}

/// TLC's index of the action a slot belongs to, shared by the slots an action splits into
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActionId(u32);

impl ActionId {
    pub fn get(self) -> u32 {
        self.0
    }
}

/// An invariant by the code `invariants_hold` fails with, from 1
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InvariantId(NonZeroU32);

impl InvariantId {
    pub fn code(self) -> u32 {
        self.0.get()
    }
}

/// What parsing the metadata found, kept with the module it was read from
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Facts {
    stride: Option<NonZeroUsize>,
    cursor: NonZeroU64,
    liveness: Option<Liveness>,
}

impl Facts {
    /// Refuses what no purpose allows in `meta`, before anything reads the functions
    pub(super) fn admit<P: Purpose>(meta: &Meta) -> Result<(), VerifyError> {
        let err = malformed(MODULE);
        if P::VERDICT && meta.pruned_checks && !meta.pruned_lowered {
            return Err(VerifyError::DroppedPrunedChecks);
        }
        if P::VERDICT && meta.dropped_checks {
            return Err(VerifyError::DroppedChecks);
        }
        if meta.pruned_lowered && !meta.pruned_checks {
            return Err(err("meta.pruned_lowered without meta.pruned_checks".into()));
        }
        if meta
            .sites
            .iter()
            .enumerate()
            .any(|(i, site)| site.id as usize != i)
        {
            return Err(err(
                "fault site index disagrees with its table position".into()
            ));
        }
        if meta.words > 0 && !(meta.init.len() as u64).is_multiple_of(meta.words) {
            return Err(err(format!(
                "meta.init holds {} words, not whole states of {}",
                meta.init.len(),
                meta.words
            )));
        }
        Ok(())
    }

    /// Reads `m`'s metadata against `shape`, its slot functions' when it has them
    pub(super) fn parse(m: &Module, shape: Option<&SlotShape>) -> Result<Self, VerifyError> {
        let err = malformed(MODULE);
        let meta = &m.meta;
        let stride = usize::try_from(meta.words)
            .map_err(|_| err("meta.words exceeds usize".into()))
            .map(NonZeroUsize::new)?;
        if stride.is_none() && !meta.init.is_empty() {
            return Err(err(format!(
                "meta.init holds {} words for states of no words",
                meta.init.len()
            )));
        }
        let cursor = NonZeroU64::new(shape.map_or(1, |s| s.famw))
            .ok_or_else(|| err("a cursor of no words".into()))?;
        actions(meta, shape).map_err(&err)?;
        codes(meta).map_err(&err)?;
        let liveness = Liveness::of_module(&m.live);
        if let ir::Liveness::Lowered(live) = &m.live {
            entries(live, meta.words)?;
            if let Some(Liveness::Unsupported(why)) = &liveness
                && LiveEntry::ALL.iter().all(|entry| entry.of(live).is_some())
            {
                return Err(err(why.clone()));
            }
        }
        Ok(Self {
            stride,
            cursor,
            liveness,
        })
    }

    pub(super) fn drop_liveness(&mut self, why: String) {
        self.liveness = Some(Liveness::Unsupported(why));
    }
}

/// Whether every slot of the action map has a bit in the mask and an action a trace can name
fn actions(meta: &Meta, shape: Option<&SlotShape>) -> Result<(), String> {
    let ids = &meta.tlc_action_ids;
    if ids.last() == Some(&warpspec_abi::NO_SLOT) {
        return Err("a slot of no action".into());
    }
    match shape {
        Some(shape) if ids.len() as u64 > shape.mask_words.saturating_mul(64) => {
            Err("slot mask does not cover the action map".into())
        }
        Some(_) | None => Ok(()),
    }
}

/// Whether an invariant's code can be told from the flags set on it
fn codes(meta: &Meta) -> Result<(), String> {
    let (eval, overflow) = (meta.inv_eval_error, meta.inv_overflow);
    if eval & overflow != 0 {
        return Err("the invariant code flags share a bit".into());
    }
    let flags = eval | overflow;
    if flags != 0 && meta.invariant_names.len() as u64 >= 1 << flags.trailing_zeros() {
        return Err(format!(
            "{} invariants, whose codes reach the flags {flags:#x}",
            meta.invariant_names.len()
        ));
    }
    if meta.dense_key_bits > 0 && (meta.words != 1 || meta.dense_key_bits > 64) {
        return Err(format!(
            "a dense key of {} bits in states of {} words",
            meta.dense_key_bits, meta.words
        ));
    }
    Ok(())
}

/// Whether the atom functions present have the signatures the liveness runners call. A pass
/// without one still verifies, as a safety search never reads it, and is refused as
/// [`Liveness::Unsupported`] where a backend needs it
fn entries(live: &Live, words: u64) -> Result<(), VerifyError> {
    for entry in LiveEntry::ALL {
        if let Some(f) = entry.of(live)
            && !entry.matches(f, live, words)
        {
            return Err(malformed(entry.name())(
                "not the signature the liveness runners call".into(),
            ));
        }
    }
    Ok(())
}

/// The metadata of a [`Verified`] module, whose indices all name something in that module
#[derive(Clone, Copy, Debug)]
pub struct CheckedMeta<'m, P: Purpose> {
    meta: &'m Meta,
    facts: &'m Facts,
    purpose: PhantomData<P>,
}

impl<P: Purpose> Verified<P> {
    /// The metadata as verification parsed it
    pub fn checked(&self) -> CheckedMeta<'_, P> {
        CheckedMeta {
            meta: &self.module.meta,
            facts: &self.facts,
            purpose: PhantomData,
        }
    }
}

impl<'m, P: Purpose> CheckedMeta<'m, P> {
    /// u64 words per state, none for a library of functions over no state
    pub fn state_words(self) -> Option<NonZeroUsize> {
        self.facts.stride
    }

    /// Init's states that satisfy the CONSTRAINT, one row each
    pub fn initial_rows(self) -> impl ExactSizeIterator<Item = &'m [u64]> {
        let stride = self.facts.stride.map_or(1, NonZeroUsize::get);
        self.meta.init.chunks_exact(stride)
    }

    /// u64 words of the cursor every trace record carries
    pub fn cursor_words(self) -> NonZeroU64 {
        self.facts.cursor
    }

    /// Each slot with its TLC action, in slot order, for a model that maps them
    pub fn actions(self) -> impl ExactSizeIterator<Item = (SlotId, ActionId)> {
        self.meta
            .tlc_action_ids
            .iter()
            .enumerate()
            .map(|(slot, &action)| (SlotId(slot as u32), ActionId(action)))
    }

    /// The TLC action of slot `slot`, when the model maps it
    pub fn action(self, slot: u32) -> Option<(SlotId, ActionId)> {
        let action = self.meta.tlc_action_ids.get(slot as usize)?;
        Some((SlotId(slot), ActionId(*action)))
    }

    /// Each invariant with its name, in the order `invariants_hold` checks them
    pub fn invariants(self) -> impl ExactSizeIterator<Item = (InvariantId, &'m str)> {
        self.meta
            .invariant_names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                let id = NonZeroU32::MIN.saturating_add(i as u32);
                (InvariantId(id), name.as_str())
            })
    }

    /// The liveness pass the PROPERTIES need, none when they need none
    pub fn liveness(self) -> Option<&'m Liveness> {
        self.facts.liveness.as_ref()
    }

    /// The tables of a liveness pass a backend can run, every atom index in range
    pub fn temporal(self) -> Option<&'m LiveMeta> {
        match self.facts.liveness.as_ref()? {
            Liveness::Lowered(tables) => Some(tables),
            Liveness::Unsupported(_) => None,
        }
    }
}
