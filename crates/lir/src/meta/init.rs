//! Checked initial states in TLC generation order
//!
//! [`InitEvidence`] is the one parsed view of a model's initial states every backend reads:
//! each kept state and each pruned state a check fails on, at its ordinal in Init's order,
//! and whether Init generated any state at all ([`InitEmission`]). A model whose Init
//! generated nothing is never read as one whose state happens to be all zero words, and a
//! table of ordinals that repeats one, or names one past the states Init generated, is refused

use super::{InitCutoff, InitItem, InitStop, ModelMeta, Stop, first_failure};
use std::collections::HashSet;
use std::num::NonZeroU64;
use warpspec_abi::wire::claim::UnkeyedInit;
use warpspec_abi::{self as abi, DecodedPrunedCode, PrunedCodes};

/// Incomplete or invalid evidence from a model or its seed kernel
#[derive(Clone, Debug, PartialEq, Eq)]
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
    /// Two initial states claim the same ordinal in Init's order
    Repeated { at: u32 },
    /// An ordinal past the states Init generated
    Beyond { at: u32, generated: u64 },
    /// Fewer states generated than the kept and pruned ones the tables list
    Generated { generated: u64, listed: usize },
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
            Self::Repeated { at } => write!(f, "two initial states at Init position {at}"),
            Self::Beyond { at, generated } => write!(
                f,
                "Init position {at} is past the {generated} initial states generated"
            ),
            Self::Generated { generated, listed } => write!(
                f,
                "{generated} initial states generated, fewer than the {listed} listed"
            ),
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

/// Whether Init generated any state, which TLC counts whether or not the CONSTRAINT keeps it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitEmission {
    /// Init generated no state: the search checks nothing and reports no state generated
    Empty,
    /// Init generated `generated` states, kept, pruned and repeated ones alike
    Emitted { generated: NonZeroU64 },
}

impl InitEmission {
    /// The emission of an Init that generated `generated` states
    pub fn of(generated: u64) -> Self {
        match NonZeroU64::new(generated) {
            None => Self::Empty,
            Some(generated) => Self::Emitted { generated },
        }
    }

    /// The states Init generated, as TLC counts them
    pub fn generated(self) -> u64 {
        match self {
            Self::Empty => 0,
            Self::Emitted { generated } => generated.get(),
        }
    }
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
                    Some(DecodedPrunedCode::Property { index, error }) => {
                        Ok(PrunedFail::Property {
                            index,
                            error: error.is_some(),
                        })
                    }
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
        if let Some(w) = order.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(InitError::Repeated { at: w[0].0 });
        }
        Ok(Self {
            order,
            pruned,
            kept,
            flags,
            invariants,
        })
    }

    /// Binds the evidence to the `generated` states Init generated: every ordinal must name
    /// one of them, and none may be left out of the count
    pub fn emitted(&self, generated: u64) -> Result<InitEmission, InitError> {
        let listed = self.order.len();
        if (listed as u64) > generated {
            return Err(InitError::Generated { generated, listed });
        }
        if let Some(&(at, _)) = self.order.last()
            && u64::from(at) >= generated
        {
            return Err(InitError::Beyond { at, generated });
        }
        Ok(InitEmission::of(generated))
    }

    /// The kept initial states, repeats included, as Init generated them
    pub fn kept(&self) -> usize {
        self.kept
    }

    /// Initial states in generation order, each at its own ordinal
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

/// One state Init generated, at its index in Init's order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitRow<'a> {
    /// The kept state at this index of the model's table
    Kept(usize),
    /// A state the constraints prune, with the code of the check it fails or 0
    Pruned { state: &'a [u64], code: u32 },
}

impl ModelMeta {
    /// Every state Init generated, in its order, or None where the model does not record the
    /// words of one the constraints prune
    pub fn init_rows(&self) -> Result<Option<Vec<InitRow<'_>>>, InitError> {
        let evidence = self.init_evidence()?;
        let codes = self.pruned.codes().map_or(&[][..], |c| &c.init);
        let pruned = self.unkeyed_init.iter().filter_map(|row| match row {
            UnkeyedInit::Pruned { at, state } => Some((*at, state.as_slice())),
            UnkeyedInit::Constraint { .. } | UnkeyedInit::View { .. } => None,
        });
        let listed = self.init_states() + pruned.clone().count();
        if listed as u64 != self.init_generated {
            return Ok(None);
        }
        let mut rows = vec![None; listed];
        for (at, state) in pruned {
            if state.len() != self.words {
                return Err(InitError::Width);
            }
            let row = rows.get_mut(at as usize).ok_or(InitError::Beyond {
                at,
                generated: self.init_generated,
            })?;
            if row.replace(InitRow::Pruned { state, code: 0 }).is_some() {
                return Err(InitError::Repeated { at });
            }
        }
        for (at, item) in evidence.items() {
            // the evidence bounds every place by the generated count
            let row = &mut rows[at as usize];
            match (item, row) {
                (InitItem::Kept(i), row @ None) => *row = Some(InitRow::Kept(i)),
                (InitItem::Pruned(j), Some(InitRow::Pruned { code, .. })) => *code = codes[j],
                (InitItem::Kept(_), Some(_)) => return Err(InitError::Repeated { at }),
                (InitItem::Pruned(_), None | Some(InitRow::Kept(_))) => return Ok(None),
            }
        }
        Ok(rows.into_iter().collect())
    }

    /// Parse the order and all pruned failures before a backend uses them
    pub fn init_evidence(&self) -> Result<InitEvidence, InitError> {
        self.parse_init((!self.init_at.is_empty()).then_some(&self.init_at))
    }

    /// Whether Init generated any state, checked against the order and pruned tables
    pub fn init_emission(&self) -> Result<InitEmission, InitError> {
        self.init_evidence()?.emitted(self.init_generated)
    }

    pub(super) fn parse_init(&self, positions: Option<&[u32]>) -> Result<InitEvidence, InitError> {
        if self.words == 0 || !self.init.len().is_multiple_of(self.words) {
            return Err(InitError::Width);
        }
        let p = self.pruned.codes();
        let evidence = InitEvidence::parse(
            self.init_states(),
            positions,
            p.map_or(&[], |c| c.init.as_slice()),
            self.check_flags(),
            self.invariant_names.len(),
        )?;
        evidence.emitted(self.init_generated)?;
        Ok(evidence)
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
    /// The kept initial states once fingerprint repeats are dropped, as TLC counts them distinct
    pub fn distinct(&self) -> usize {
        self.fps.iter().collect::<HashSet<_>>().len()
    }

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
