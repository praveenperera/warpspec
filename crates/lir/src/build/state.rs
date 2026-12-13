//! Packed state leaves: where one scalar of a `[u64; W]` state lives, and how to read, write
//! and pack it
//!
//! A leaf lies inside one word (`off + width <= 64`), as the generator places every scalar
//! leaf (`Pos { w, off, width }`), and a [`Leaf`] is checked against the state width it was
//! made for, so a leaf of a 12-word state cannot index an 18-word one, and a state has at
//! most [`MAX_WORDS`] words. Writes mask the raw value to the leaf's width before shifting it
//! in, so a value too wide for its leaf can never spill into a neighbor; [`pack`] refuses two
//! leaves that share a bit.
//!
//! That mask cuts a value silently, as the generator's own packing does: a lowering checks
//! that a value fits its leaf (the generator's overflow and range faults) before it writes

use std::collections::BTreeMap;

use super::words::{MAX_WORDS, mask};
use super::{BlockBuilder, BuildError, BuildResult, StagedPlace, StagedVal, all_pure};
use crate::ir::{Int, Ty};

/// Where one scalar leaf lives in a state of `words` words: word, bit offset and width
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Leaf {
    words: u64,
    word: u64,
    off: u32,
    width: u32,
}

impl Leaf {
    /// The leaf of `width` bits at bit `off` of word `word` in a state of `words` words:
    /// `words <= MAX_WORDS`, `word < words`, `1 <= width <= 64` and `off + width <= 64`
    pub fn new(words: u64, word: u64, off: u32, width: u32) -> BuildResult<Self> {
        check_words(words)?;
        if word >= words {
            return Err(BuildError::InvalidLayout(format!(
                "leaf word {word} is outside a {words}-word state"
            )));
        }
        if width == 0 || width > 64 {
            return Err(BuildError::InvalidLayout(format!(
                "a leaf width of {width} bits is outside 1..=64"
            )));
        }
        if off.checked_add(width).is_none_or(|end| end > 64) {
            return Err(BuildError::InvalidLayout(format!(
                "a {width}-bit leaf at bit {off} runs past its word"
            )));
        }
        Ok(Self {
            words,
            word,
            off,
            width,
        })
    }

    /// The width of the state it lives in, in words
    pub fn state_words(self) -> u64 {
        self.words
    }

    /// The word it lives in
    pub fn word(self) -> u64 {
        self.word
    }

    /// Its lowest bit within its word
    pub fn off(self) -> u32 {
        self.off
    }

    /// Its width in bits
    pub fn width(self) -> u32 {
        self.width
    }

    /// Its bits within its word
    pub fn bits(self) -> u64 {
        mask(self.width) << self.off
    }

    fn state_ty(self) -> Ty {
        Ty::Array(Box::new(Ty::Int(Int::U64)), self.words)
    }

    fn check_state(self, context: &'static str, found: &Ty) -> BuildResult<()> {
        let want = self.state_ty();
        if found != &want {
            return Err(BuildError::TypeMismatch {
                context,
                expected: format!("{want:?}"),
                found: found.clone(),
            });
        }
        Ok(())
    }
}

/// Refuses a state of no words or of more than [`MAX_WORDS`]
fn check_words(words: u64) -> BuildResult<()> {
    if words == 0 || words > u64::from(MAX_WORDS) {
        return Err(BuildError::InvalidLayout(format!(
            "a state needs 1 to {MAX_WORDS} words, not {words}"
        )));
    }
    Ok(())
}

/// The value of `leaf` in `state`, a `[u64; W]` value, as a `u64`: `(s[w] >> off) & mask`
pub fn read(state: impl Into<StagedVal>, leaf: Leaf) -> BuildResult<StagedVal> {
    let state = state.into();
    leaf.check_state("state leaf read", state.ty())?;
    let w = state.index(StagedVal::u64(leaf.word))?;
    let w = if leaf.off == 0 {
        w
    } else {
        w.shift_right(StagedVal::u32(leaf.off))?
    };
    if leaf.width == 64 {
        Ok(w)
    } else {
        w.bit_and(StagedVal::u64(mask(leaf.width)))
    }
}

/// The raw bits of a scalar as a leaf stores them: a bool as 0 or 1, an integer's two's
/// complement bits, masked to `width`
fn raw_bits(raw: StagedVal, width: u32) -> BuildResult<StagedVal> {
    if !raw.ty().is_scalar() {
        return Err(BuildError::TypeMismatch {
            context: "state leaf value",
            expected: "Bool or integer".into(),
            found: raw.ty().clone(),
        });
    }
    let raw = raw.cast(Int::U64)?;
    if width == 64 {
        Ok(raw)
    } else {
        raw.bit_and(StagedVal::u64(mask(width)))
    }
}

/// Stores `raw` in `leaf` of the state at `place`, leaving every other bit of its word:
/// `t[w] = (t[w] & !(mask << off)) | ((raw & mask) << off)`. The place's index expressions
/// run once for the read and once for the write, so they may not call. Bits of `raw` past
/// the leaf's width are dropped, so check that it fits first
pub fn write(
    b: &mut BlockBuilder<'_, '_>,
    place: StagedPlace,
    leaf: Leaf,
    raw: impl Into<StagedVal>,
) -> BuildResult<()> {
    leaf.check_state("state leaf write", place.ty())?;
    if place.place.any(&|e| e.has_call()) {
        return Err(BuildError::InvalidLayout(
            "a state place written by leaf must not call in its indices".into(),
        ));
    }
    let raw = raw_bits(raw.into(), leaf.width)?;
    let slot = place.index(StagedVal::u64(leaf.word))?;
    let shifted = if leaf.off == 0 {
        raw
    } else {
        raw.shift_left(StagedVal::u32(leaf.off))?
    };
    let value = if leaf.width == 64 {
        shifted
    } else {
        slot.get()
            .bit_and(StagedVal::u64(!leaf.bits()))?
            .bit_or(shifted)?
    };
    b.assign(slot, value)
}

/// A state of `words` words built from scratch out of `leaves`, every other bit zero: each
/// word ORs its leaves' masked, shifted values. The values run once each in the order given:
/// as they stand when that is word order, else bound in that order inside a value block where
/// the state is built. Two leaves sharing a bit are refused, and as with [`write`] bits of a
/// value past its leaf's width are dropped
pub fn pack(
    b: &mut BlockBuilder<'_, '_>,
    words: u64,
    leaves: Vec<(Leaf, StagedVal)>,
) -> BuildResult<StagedVal> {
    check_words(words)?;
    let mut used: BTreeMap<u64, u64> = BTreeMap::new();
    for (leaf, raw) in &leaves {
        if leaf.words != words {
            return Err(BuildError::InvalidLayout(format!(
                "a leaf of a {}-word state packed into a {words}-word one",
                leaf.words
            )));
        }
        let used = used.entry(leaf.word).or_default();
        if *used & leaf.bits() != 0 {
            return Err(BuildError::InvalidLayout(format!(
                "leaves overlap in word {} at bits {:#x}",
                leaf.word,
                *used & leaf.bits()
            )));
        }
        *used |= leaf.bits();
        if !raw.ty().is_scalar() {
            return Err(BuildError::TypeMismatch {
                context: "state leaf value",
                expected: "Bool or integer".into(),
                found: raw.ty().clone(),
            });
        }
    }
    let in_order = leaves.windows(2).all(|p| p[0].0.word <= p[1].0.word);
    let vals: Vec<&StagedVal> = leaves.iter().map(|(_, v)| v).collect();
    let pure = in_order || all_pure(&vals);
    let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), words);
    b.in_place(ty, pure, |b| {
        if in_order {
            return assemble(words, leaves);
        }
        let mut bound = Vec::with_capacity(leaves.len());
        let mut rest = leaves.into_iter();
        while let Some((leaf, raw)) = rest.next() {
            // a later value that calls could assign a local this one reads
            let later: Vec<&StagedVal> = rest.as_slice().iter().map(|(_, v)| v).collect();
            bound.push((leaf, b.once_before("ws_leaf", raw, &later)?));
        }
        assemble(words, bound)
    })
}

/// The state of `words` words ORing each leaf's masked, shifted value into its word, word by
/// word and within a word in the order given
fn assemble(words: u64, leaves: Vec<(Leaf, StagedVal)>) -> BuildResult<StagedVal> {
    let mut by_word: BTreeMap<u64, Vec<StagedVal>> = BTreeMap::new();
    for (leaf, raw) in leaves {
        let raw = raw_bits(raw, leaf.width)?;
        by_word
            .entry(leaf.word)
            .or_default()
            .push(if leaf.off == 0 {
                raw
            } else {
                raw.shift_left(StagedVal::u32(leaf.off))?
            });
    }
    let mut ws = Vec::new();
    for w in 0..words {
        let word = match by_word.remove(&w) {
            None => StagedVal::u64(0),
            Some(parts) => {
                let mut it = parts.into_iter();
                match it.next() {
                    None => StagedVal::u64(0),
                    Some(first) => it.try_fold(first, StagedVal::bit_or)?,
                }
            }
        };
        ws.push(word);
    }
    StagedVal::array(Ty::Int(Int::U64), ws)
}
