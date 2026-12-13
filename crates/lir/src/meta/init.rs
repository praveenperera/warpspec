//! Checked initial states in TLC generation order

use super::{InitCutoff, InitItem, InitStop, ModelMeta, Stop, first_failure};
use std::collections::HashSet;
use warpspec_abi::{self as abi, DecodedPrunedCode, PrunedCodes};

/// Incomplete or invalid evidence from a model or its seed kernel
#[derive(Debug, PartialEq, Eq)]
pub enum InitError {
    /// A table must have exactly one entry per state it describes
    Length {
        table: &'static str,
        expected: usize,
        actual: usize,
    },
    /// The packed states do not have the declared width
    Width,
    /// An implicit generation position does not fit in the ABI
    Position,
    /// A check failed without a valid ABI code
    Code { item: InitItem, code: u32 },
}

impl std::fmt::Display for InitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Length {
                table,
                expected,
                actual,
            } => write!(f, "Init {table} has {actual} entries, expected {expected}"),
            Self::Width => f.write_str("invalid packed Init state width"),
            Self::Position => f.write_str("Init position exceeds u32"),
            Self::Code { item, code } => write!(f, "invalid Init code {code:#x} for {item:?}"),
        }
    }
}

impl std::error::Error for InitError {}

fn length(table: &'static str, expected: usize, actual: usize) -> Result<(), InitError> {
    if actual != expected {
        return Err(InitError::Length {
            table,
            expected,
            actual,
        });
    }
    Ok(())
}

/// A checked failure on a state excluded by the constraint
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedFail {
    /// An invariant failure with its original ABI code
    Invariant(u32),
    /// A property checked by the liveness pass
    Property { index: usize, error: bool },
    /// A sequence exceeded its capacity
    Truncated,
}

/// Complete generation order and decoded pruned checks for a model
pub struct InitEvidence {
    order: Vec<(u32, InitItem)>,
    pruned: Vec<PrunedFail>,
    kept: usize,
    flags: PrunedCodes,
    invariants: usize,
}

impl InitEvidence {
    pub(crate) fn parse(
        kept: usize,
        positions: Option<&[u32]>,
        codes: &[u32],
        flags: PrunedCodes,
        invariants: usize,
    ) -> Result<Self, InitError> {
        let total = kept.checked_add(codes.len()).ok_or(InitError::Position)?;
        if let Some(at) = positions {
            length("order", total, at.len())?;
        }
        let pruned = codes
            .iter()
            .enumerate()
            .map(|(j, &code)| {
                let invalid = InitError::Code {
                    item: InitItem::Pruned(j),
                    code,
                };
                match flags.decode_pruned(code) {
                    Some(DecodedPrunedCode::Invariant(inv)) if inv.index < invariants => {
                        Ok(PrunedFail::Invariant(code))
                    }
                    Some(DecodedPrunedCode::Property {
                        index,
                        eval_error,
                        overflow,
                    }) => Ok(PrunedFail::Property {
                        index,
                        error: eval_error || overflow,
                    }),
                    Some(DecodedPrunedCode::Truncated) => Ok(PrunedFail::Truncated),
                    _ => Err(invalid),
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut order = Vec::with_capacity(total);
        for (i, item) in (0..kept)
            .map(InitItem::Kept)
            .chain((0..pruned.len()).map(InitItem::Pruned))
            .enumerate()
        {
            let at = match positions {
                Some(at) => at[i],
                None => u32::try_from(i).map_err(|_| InitError::Position)?,
            };
            order.push((at, item));
        }
        order.sort_by_key(|&(at, _)| at);
        Ok(Self {
            order,
            pruned,
            kept,
            flags,
            invariants,
        })
    }

    /// Initial states in generation order, preserving ties in slice order
    pub fn items(&self) -> impl Iterator<Item = (u32, InitItem)> + '_ {
        self.order.iter().copied()
    }

    /// Failures in the model's pruned table order
    pub fn pruned(&self) -> &[PrunedFail] {
        &self.pruned
    }

    /// Error bits and lowest invariant code for seeding a search
    pub fn pruned_stop(&self) -> Stop {
        let mut stop = Stop::new(0, 0);
        for &failure in &self.pruned {
            match failure {
                PrunedFail::Invariant(code) => {
                    stop.err |= abi::ERR_INVARIANT;
                    stop.inv = first_failure(stop.inv, code);
                }
                PrunedFail::Truncated => stop.err |= abi::ERR_ENCODING,
                PrunedFail::Property { .. } => {}
            }
        }
        stop
    }

    /// Attach one fingerprint and one invariant result per kept state
    pub fn seed<'a>(&'a self, codes: &'a [u32], fps: &'a [u64]) -> Result<Seed<'a>, InitError> {
        length("fingerprints", self.kept, fps.len())?;
        Ok(Seed {
            init: self,
            codes: self.invariants(codes)?,
            fps,
        })
    }

    /// Parse all invariant results, including duplicates and later states
    pub fn invariants<'a>(&self, codes: &'a [u32]) -> Result<&'a [u32], InitError> {
        length("invariants", self.kept, codes.len())?;
        for (i, &code) in codes.iter().enumerate() {
            if code != 0
                && self
                    .flags
                    .decode_inv(code)
                    .is_none_or(|inv| inv.index >= self.invariants)
            {
                return Err(InitError::Code {
                    item: InitItem::Kept(i),
                    code,
                });
            }
        }
        Ok(codes)
    }
}

/// A complete seed evaluation bound to its model's initial states
pub struct Seed<'a> {
    init: &'a InitEvidence,
    codes: &'a [u32],
    fps: &'a [u64],
}

impl ModelMeta {
    /// Parse the order and all pruned failures before a backend uses them
    pub fn init_evidence(&self) -> Result<InitEvidence, InitError> {
        self.parse_init((!self.init_at.is_empty()).then_some(&self.init_at))
    }

    pub(super) fn parse_init(&self, positions: Option<&[u32]>) -> Result<InitEvidence, InitError> {
        if self.words == 0 || !self.init.len().is_multiple_of(self.words) {
            return Err(InitError::Width);
        }
        let p = self.pruned.codes();
        InitEvidence::parse(
            self.init_states(),
            positions,
            p.map_or(&[], |c| c.init.as_slice()),
            self.check_flags(),
            self.invariant_names.len(),
        )
    }

    /// ABI masks used by this model's invariant and pruned checks
    pub fn check_flags(&self) -> PrunedCodes {
        let p = self.pruned.codes();
        PrunedCodes {
            property: p.map_or(abi::PRUNED_PROPERTY, |c| c.property),
            truncated: p.map_or(abi::PRUNED_TRUNCATED, |c| c.truncated),
            eval_error: self.inv_eval_error,
            overflow: self.inv_overflow,
        }
    }

    /// First safety failure after fingerprint deduplication in TLC generation order
    pub fn first_init_failure(
        &self,
        codes: &[u32],
        fps: &[u64],
    ) -> Result<Option<InitStop>, InitError> {
        Ok(self
            .init_evidence()?
            .seed(codes, fps)?
            .first_failure(self.init_generated))
    }
}

impl Seed<'_> {
    fn first_failure(&self, generated: u64) -> Option<InitStop> {
        let mut seen = HashSet::with_capacity(self.fps.len());
        for (at, item) in self.init.items() {
            let (err, inv) = match item {
                InitItem::Kept(i) => {
                    if !seen.insert(self.fps[i]) || self.codes[i] == 0 {
                        continue;
                    }
                    (abi::ERR_INVARIANT, self.codes[i])
                }
                InitItem::Pruned(j) => match self.init.pruned[j] {
                    PrunedFail::Invariant(code) => (abi::ERR_INVARIANT, code),
                    PrunedFail::Truncated => (abi::ERR_ENCODING, 0),
                    PrunedFail::Property { .. } => continue,
                },
            };
            let cutoff = InitCutoff {
                generated: (u64::from(at) + 1).min(generated),
                distinct: seen.len() as u64,
            };
            return Some(InitStop {
                at,
                item,
                stop: Stop::in_init(err, inv, cutoff),
            });
        }
        None
    }
}
