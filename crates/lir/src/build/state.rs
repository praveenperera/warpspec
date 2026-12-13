//! Packed state leaves: where one scalar of a `[u64; W]` state lives, and how to read, write
//! and pack it
//!
//! A leaf lies inside one word (`off + width <= 64`), as the generator places every scalar
//! leaf (`Pos { w, off, width }`), and a [`Leaf`] is checked against the state width it was
//! made for, so a leaf of a 12-word state cannot index an 18-word one. Writes mask the raw
//! value to the leaf's width before shifting it in, so a value too wide for its leaf can
//! never spill into a neighbor; [`pack`] refuses two leaves that share a bit

use std::collections::BTreeMap;

use super::words::mask;
use super::{BlockBuilder, BuildError, BuildResult, StagedPlace, StagedVal};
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
    /// `word < words`, `1 <= width <= 64` and `off + width <= 64`
    pub fn new(words: u64, word: u64, off: u32, width: u32) -> BuildResult<Self> {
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

    pub fn word(self) -> u64 {
        self.word
    }

    pub fn off(self) -> u32 {
        self.off
    }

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
/// run once for the read and once for the write, so they may not call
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
/// word ORs its leaves' masked, shifted values, word by word in order and within a word in
/// the order given, so each value runs once. Two leaves sharing a bit are refused
pub fn pack(words: u64, leaves: Vec<(Leaf, StagedVal)>) -> BuildResult<StagedVal> {
    let mut by_word: BTreeMap<u64, (u64, Vec<StagedVal>)> = BTreeMap::new();
    for (leaf, raw) in leaves {
        if leaf.words != words {
            return Err(BuildError::InvalidLayout(format!(
                "a leaf of a {}-word state packed into a {words}-word one",
                leaf.words
            )));
        }
        let (used, parts) = by_word.entry(leaf.word).or_default();
        if *used & leaf.bits() != 0 {
            return Err(BuildError::InvalidLayout(format!(
                "leaves overlap in word {} at bits {:#x}",
                leaf.word,
                *used & leaf.bits()
            )));
        }
        *used |= leaf.bits();
        let raw = raw_bits(raw, leaf.width)?;
        parts.push(if leaf.off == 0 {
            raw
        } else {
            raw.shift_left(StagedVal::u32(leaf.off))?
        });
    }
    let len = usize::try_from(words)
        .map_err(|_| BuildError::InvalidLayout(format!("{words} words exceed usize")))?;
    let mut ws = Vec::with_capacity(len);
    for w in 0..words {
        let word = match by_word.remove(&w) {
            None => StagedVal::u64(0),
            Some((_, parts)) => {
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
