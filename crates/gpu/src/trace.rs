//! Shared GPU counterexample trace reconstruction orchestration (`warpspec_trace::Expand`).
//!
//! Both CUDA (`ws_tr_*`) and Metal (`msl/trace.metal`) expand a run of states in two passes
//! (`warpspec_trace::twopass`): count successors/pruned records/overflows, turn counts into
//! prefix offsets on the host, then emit successors and pruned records at those offsets.
//! The ordered trace runs the same count pass, then `ws_tr_ordered` writes one record per
//! counted copy of every enabled build, which [`OrderedRecords::rows`] alone decodes.

use std::fmt;
use std::ops::Range;

use warpspec_abi::trace_recovery::TraceSlots;
use warpspec_abi::{FaultKind, PrunedCodes, SiteRef, TRUNCATED_SITE, classify_site};
use warpspec_lir::meta::{InitEvidence, InitItem, ModelMeta, PrunedFail};
use warpspec_lir::traced::Outcome;
use warpspec_trace::search::RecoveryCounts;
use warpspec_trace::twopass::{
    Counted, Emitted, NO_SITE, NO_SLOT, Offsets, OrderedOffsets, SATURATED,
};
use warpspec_trace::{Build, Candidate, Expand, Expansion, Row, States};

/// Maximum states one trace expansion takes.
pub const MAX_RUN: usize = 1 << 18;
/// Maximum bytes of successors and pruned records one expansion holds; a run needing more is
/// expanded in parts.
pub const KIDS_BYTES: u64 = 256 << 20;

/// Per-parent counts returned by the `ws_tr_count` pass.
#[derive(Clone, Debug)]
pub struct TraceCounts {
    pub kids: Vec<u32>,
    pub generated: Vec<u32>,
    pub over: Vec<u32>,
    pub site: Vec<u64>,
    pub npruned: Vec<u32>,
}

impl TraceCounts {
    /// Whether `row` is what the count pass counted of state `i`, or its records up to the
    /// failing build the row was cut at
    fn agrees(&self, i: usize, row: &[Build], flags: PrunedCodes) -> bool {
        if row.first().is_some_and(|b| b.copy != 0) {
            return false;
        }
        let generated = self.generated[i] as usize;
        let cut = row.len() < generated && row.last().is_some_and(ends_the_search);
        if row.len() != generated && !cut {
            return false;
        }
        let kept = row
            .iter()
            .filter(|b| matches!(b.result, Candidate::Kept { .. }))
            .count();
        // the full walk reports a failed pruned build once, where the ordered walk writes
        // each of its copies
        let failed_prunes = row
            .iter()
            .filter(|b| b.copy == 0)
            .filter(|b| match b.result {
                Candidate::Pruned { code, .. } => counted_prune(flags, code),
                _ => false,
            })
            .count();
        // the full walk counts a fork's copy as kept and checks it when pruned, where the
        // ordered walk reports the fork alone
        let forks = row
            .iter()
            .filter(|b| match b.result {
                Candidate::Overflow { site, .. } => site == TraceSlots::FORK_SITE,
                _ => false,
            })
            .count();
        let failure = row.iter().find_map(|b| match b.result {
            Candidate::Overflow { site, .. }
            | Candidate::Fault { site, .. }
            | Candidate::BeforeInsertion { site, .. } => Some((b.slot, site)),
            Candidate::Pruned { code, .. } if cut_short(flags, code) => {
                Some((b.slot, TRUNCATED_SITE))
            }
            Candidate::Kept { .. } | Candidate::Pruned { .. } | Candidate::Incomplete(_) => None,
        });
        // one fork can hide a kept copy or a failed prune, never both, and a cut row leaves
        // out whatever follows its failure
        let hidden = (self.kids[i] as usize)
            .checked_sub(kept)
            .and_then(|k| k.checked_add((self.npruned[i] as usize).checked_sub(failed_prunes)?));
        hidden.is_some_and(|n| cut || n <= forks)
            && failure.unwrap_or((NO_SLOT, NO_SITE)) == (self.over[i], self.site[i])
    }
}

/// Whether a serial search stops at `b` whatever states it has met, so nothing after it is
/// ever read. A failed check on a kept or pruned successor stops only some searches
fn ends_the_search(b: &Build) -> bool {
    match b.result {
        Candidate::Overflow { .. }
        | Candidate::Fault { .. }
        | Candidate::BeforeInsertion { .. } => true,
        Candidate::Kept { .. } | Candidate::Pruned { .. } | Candidate::Incomplete(_) => false,
    }
}

/// Backend adapter for the shared two-pass GPU tracer ([`Tracer`]).
pub trait TraceDevice {
    /// Holds the uploaded parent states buffer from [`Self::count`] so [`Self::emit`] reuses
    /// it without a second upload.
    type Uploaded;
    type Error: std::fmt::Display + From<OrderedRecordError>;

    fn stopped_error(msg: String) -> Self::Error;

    /// True when the model uses 128-bit fingerprints and eval cannot supply its keys
    fn wide_keys(&self) -> bool;

    /// Complete Init in generation order when metadata omits pruned words or keys are wide,
    /// None to reconstruct from kept words and [`Self::eval`] where possible
    fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error>;

    /// The rows of the first `offsets.ends().len()` states of `uploaded`, one record per
    /// counted build copy, including prunes and failures, each with `words` state words and
    /// `cursor_words` cursor words. A device that reads records back returns
    /// [`OrderedRecords::rows`], which may stop early. Size buffers for at least one whole
    /// parent, even if it exceeds the byte budget
    fn emit_ordered(
        &mut self,
        uploaded: &Self::Uploaded,
        offsets: &OrderedOffsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Vec<Row>, Self::Error>;

    /// Evaluates fingerprints and invariant codes on `n` states via `ws_tr_eval`.
    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;

    /// Uploads `states` (`n` states) and runs `ws_tr_count`.
    fn count(
        &mut self,
        states: &[u64],
        n: usize,
    ) -> Result<(Self::Uploaded, TraceCounts), Self::Error>;

    /// Runs `ws_tr_emit` over the first `o.done` states of `uploaded` into freshly sized
    /// output buffers and reads back the emitted successors and pruned records.
    fn emit(
        &mut self,
        uploaded: &Self::Uploaded,
        o: &Offsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Emitted, Self::Error>;
}

/// What `ws_tr_ordered` writes for one launch, read back as one column per field with one
/// entry per counted copy of each build in the walk's order: the one form a device hands its
/// ordered records over in, so [`Self::rows`] is their only decoder
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OrderedRecords {
    /// The physical slot that made the build
    pub slot: Vec<u32>,
    /// The copy's index within its build
    pub copy: Vec<u32>,
    /// The build's `TracedBuild` outcome on the wire
    pub outcome: Vec<u32>,
    /// A pruned successor's check code or a failed build's fault code, else 0
    pub code: Vec<u32>,
    /// A failed build's overflow site or a fork's `FORK_SITE`, else `NO_SITE`
    pub site: Vec<u64>,
    /// `cursor_words` words per record: the slot's cursor before the build
    pub cursor: Vec<u64>,
    /// `words` words per record: the successor, partial for a failed build or a fork
    pub words: Vec<u64>,
    /// A kept successor's fingerprint, else 0
    pub key: Vec<u64>,
    /// A kept successor's invariant code, else 0
    pub inv: Vec<u32>,
}

/// Why a device's ordered records are not builds a trace search can read
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedRecordError {
    /// The device retains kept Init words only, and a constraint pruned at least one state
    PrunedInit,
    /// A column is not as long as the records it holds
    Length,
    /// The record at `at` names an outcome no walk writes, or one its code or site contradicts
    Outcome { at: usize },
    /// The record at `at` is a copy that does not follow the copy before it in the same build
    Copy { at: usize },
    /// The record at `at` is a failed build whose code names no fault
    Fault { at: usize, code: u32 },
    /// The record at `at` is a CONSTRAINT or ACTION_CONSTRAINT that raised, which its record
    /// does not say which
    Constraint { at: usize },
    /// The record at `at` is a successor that left a variable unassigned, which its words do
    /// not show
    Unassigned { at: usize },
    /// The record at `at` raised a TLC error at a site that is no error Next raises before
    /// the successor is generated: an error after generation (such as a VIEW raising), or a
    /// sentinel only another outcome carries
    Site { at: usize, site: SiteRef },
    /// The record at `at` is a value past the state encoding whose site is neither a table
    /// site nor `NO_SITE`, the only ones the lowering gives an encoding limit
    Limit { at: usize, site: SiteRef },
}

impl OrderedRecordError {
    /// Whether this record describes a valid TLC failure whose details the GPU's ordered
    /// trace format cannot carry, rather than malformed or contradictory device output
    pub const fn is_unsupported(self) -> bool {
        match self {
            Self::PrunedInit
            | Self::Constraint { .. }
            | Self::Unassigned { .. }
            | Self::Site {
                site: SiteRef::Generated,
                ..
            } => true,
            Self::Length
            | Self::Outcome { .. }
            | Self::Copy { .. }
            | Self::Fault { .. }
            | Self::Limit { .. }
            | Self::Site {
                site:
                    SiteRef::Table(_)
                    | SiteRef::EvalError
                    | SiteRef::Composed
                    | SiteRef::None
                    | SiteRef::Fork
                    | SiteRef::Truncated
                    | SiteRef::Incomplete,
                ..
            } => false,
        }
    }
}

impl std::error::Error for OrderedRecordError {}

impl fmt::Display for OrderedRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::PrunedInit => {
                f.write_str("the GPU does not retain constraint-pruned initial states")
            }
            Self::Length => f.write_str("ordered records of unequal lengths"),
            Self::Outcome { at } => write!(f, "ordered record {at} has no valid outcome"),
            Self::Copy { at } => write!(f, "ordered record {at} breaks its build's copies"),
            Self::Fault { at, code } => {
                write!(
                    f,
                    "ordered record {at} failed with no fault (code {code:#x})"
                )
            }
            Self::Constraint { at } => write!(
                f,
                "ordered record {at} raised in a constraint the device does not name"
            ),
            Self::Unassigned { at } => write!(
                f,
                "ordered record {at} left a variable unassigned that its words do not show"
            ),
            Self::Site { at, site } => write!(
                f,
                "ordered record {at} failed at {site:?}, which no error in Next names"
            ),
            Self::Limit { at, site } => write!(
                f,
                "ordered record {at} is past the encoding at {site:?}, which no encoding limit names"
            ),
        }
    }
}

impl OrderedRecords {
    /// Room for `n` records of `words` state words and `cursor_words` cursor words, zeroed
    pub fn zeroed(n: usize, words: usize, cursor_words: usize) -> Self {
        Self {
            slot: vec![0; n],
            copy: vec![0; n],
            outcome: vec![0; n],
            code: vec![0; n],
            site: vec![0; n],
            cursor: vec![0; n.saturating_mul(cursor_words)],
            words: vec![0; n.saturating_mul(words)],
            key: vec![0; n],
            inv: vec![0; n],
        }
    }

    /// Each parent's builds in order, up to the first build every serial search stops at:
    /// its row ends there and no parent after it has one, since the search reads neither.
    ///
    /// A record that is malformed, or a failure that does not name what TLC reports of it,
    /// refuses the rows only from its own parent on, so the parents before it can still end
    /// the search. The next expansion starts at that parent and gets the error
    pub fn rows(
        &self,
        offsets: &OrderedOffsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Vec<Row>, OrderedRecordError> {
        self.check_lengths(offsets.total(), words, cursor_words)?;
        let mut rows = Vec::with_capacity(offsets.ends().len());
        let mut start = 0;
        for &end in offsets.ends() {
            let row = match self.row(start..end, words, cursor_words) {
                Ok(row) => row,
                Err(_) if !rows.is_empty() => break,
                Err(e) => return Err(e),
            };
            let stops = row.last().is_some_and(ends_the_search);
            rows.push(row);
            if stops {
                break;
            }
            start = end;
        }
        Ok(rows)
    }

    /// Refuses columns that do not hold `n` whole records
    fn check_lengths(
        &self,
        n: usize,
        words: usize,
        cursor_words: usize,
    ) -> Result<(), OrderedRecordError> {
        if [
            self.slot.len(),
            self.copy.len(),
            self.outcome.len(),
            self.code.len(),
            self.site.len(),
            self.key.len(),
            self.inv.len(),
        ]
        .into_iter()
        .any(|len| len != n)
            || Some(self.cursor.len()) != n.checked_mul(cursor_words)
            || Some(self.words.len()) != n.checked_mul(words)
        {
            return Err(OrderedRecordError::Length);
        }
        Ok(())
    }

    /// The builds of the one parent whose records are `records`, cut after the first that
    /// ends the search. The columns must already have passed [`Self::check_lengths`]
    fn row(
        &self,
        records: Range<usize>,
        words: usize,
        cursor_words: usize,
    ) -> Result<Row, OrderedRecordError> {
        let first = records.start;
        let mut out: Row = Vec::with_capacity(records.len());
        for at in records {
            let cursor = self.cursor[at * cursor_words..(at + 1) * cursor_words].to_vec();
            let (slot, copy) = (self.slot[at], self.copy[at]);
            // copies of one build are consecutive, numbered from 0, from the same cursor
            let follows = at > first && {
                let before = at - 1;
                self.slot[before] == slot
                    && self.copy[before].checked_add(1) == Some(copy)
                    && self.outcome[before] == self.outcome[at]
                    && out.last().is_some_and(|b: &Build| b.cursor == cursor)
            };
            if copy != 0 && !follows {
                return Err(OrderedRecordError::Copy { at });
            }
            let state = self.words[at * words..(at + 1) * words].to_vec();
            let outcome = Outcome::of_event(self.outcome[at], self.code[at], self.site[at])
                .ok_or(OrderedRecordError::Outcome { at })?;
            let result = match outcome {
                Outcome::Kept => Candidate::Kept {
                    state,
                    key: self.key[at].into(),
                    code: self.inv[at],
                },
                Outcome::Pruned { code } => Candidate::Pruned { state, code },
                Outcome::Fork => Candidate::Overflow {
                    state: vec![None; words],
                    site: self.site[at],
                    reason: None,
                },
                Outcome::Failed { fault, site } => failed(at, fault, site, words)?,
            };
            out.push(Build {
                slot,
                cursor,
                copy,
                result,
            });
            if out.last().is_some_and(ends_the_search) {
                break;
            }
        }
        Ok(out)
    }
}

/// A failed build's candidate: an encoding limit or compiled trap stops without a TLC answer,
/// and a TLC error raises in Next, with no word of the successor known
fn failed(at: usize, fault: u32, site: u64, words: usize) -> Result<Candidate, OrderedRecordError> {
    let kind = FaultKind::from_code(fault).ok_or(OrderedRecordError::Fault { at, code: fault })?;
    if kind.is_pruning() && kind.raised().is_some() {
        return Err(OrderedRecordError::Constraint { at });
    }
    let classified = classify_site(site);
    if matches!(classified, SiteRef::Incomplete) {
        return Err(OrderedRecordError::Unassigned { at });
    }
    let state = vec![None; words];
    match kind.raised() {
        None => match classified {
            SiteRef::Table(_) | SiteRef::None => Ok(Candidate::Overflow {
                state,
                site,
                reason: kind.trap_reason(),
            }),
            // encoding limits carry a table site or NO_SITE; EvalError, Composed and other
            // sentinels belong to raised faults, forks or pruned records
            site @ (SiteRef::EvalError
            | SiteRef::Composed
            | SiteRef::Generated
            | SiteRef::Fork
            | SiteRef::Truncated
            | SiteRef::Incomplete) => Err(OrderedRecordError::Limit { at, site }),
        },
        Some(raised) => match classified {
            SiteRef::EvalError | SiteRef::Table(_) | SiteRef::Composed => Ok(Candidate::Fault {
                state,
                site,
                raised,
            }),
            // an error on a successor already generated counts it, which a fault before
            // generation does not; NO_SITE, fork and truncated belong to encoding limits or
            // other records
            site @ (SiteRef::Generated
            | SiteRef::None
            | SiteRef::Fork
            | SiteRef::Truncated
            | SiteRef::Incomplete) => Err(OrderedRecordError::Site { at, site }),
        },
    }
}

/// Whether the count pass counts a pruned successor's `code` among its failed ones: an
/// invariant, not a sequence cut short nor a property, as `ws_tr_pruned_inv` decides
fn counted_prune(flags: PrunedCodes, code: u32) -> bool {
    code != 0 && !cut_short(flags, code) && code & flags.property == 0
}

/// Whether a pruned successor's `code` is a sequence cut short, which the count pass reads
/// as an overflow at `TRUNCATED_SITE`
fn cut_short(flags: PrunedCodes, code: u32) -> bool {
    flags.truncated != 0 && code == flags.truncated
}

// even a model without families has a one-word cursor in the trace ABI
fn cursor_width(family_words: usize) -> usize {
    family_words.max(1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceMode {
    Unordered,
    Ordered,
}

/// Layout shared by the count and emission kernels.
#[derive(Clone, Copy, Debug)]
pub struct TraceConfig {
    pub words: usize,
    pub cursor_words: usize,
    pub max_run: usize,
    pub check_deadlock: bool,
    pub flags: PrunedCodes,
    pub limits: crate::DeviceLimits,
}

impl TraceConfig {
    fn state_bytes(self) -> u64 {
        (self.words as u64).saturating_mul(8)
    }

    fn cursor_bytes(self) -> u64 {
        (cursor_width(self.cursor_words) as u64).saturating_mul(8)
    }

    fn input_capacity(self) -> usize {
        (self.buffer_limit() / self.state_bytes().max(8)) as usize
    }

    /// Maximum parents whose input and count columns can be bound.
    pub fn max_parents(self) -> usize {
        self.max_run.clamp(1, MAX_RUN).min(self.input_capacity())
    }

    fn buffer_limit(self) -> u64 {
        self.limits.storage_bytes().min(isize::MAX as u64)
    }

    fn budget(self) -> u64 {
        KIDS_BYTES.min(self.buffer_limit())
    }
}

#[derive(Debug)]
pub enum TraceAction<'a> {
    Count {
        parents: usize,
    },
    Emit {
        offsets: &'a Offsets,
        words: usize,
        cursor_words: usize,
    },
    EmitOrdered {
        offsets: &'a OrderedOffsets,
        words: usize,
        cursor_words: usize,
    },
    Finished,
}

#[derive(Debug)]
pub enum TraceEvent {
    Counted(TraceCounts),
    Emitted(Emitted),
    OrderedEmitted(Vec<Row>),
}

pub enum TraceOutput {
    Unordered(Expansion),
    Ordered(Vec<Row>),
}

pub struct TraceResult {
    pub output: TraceOutput,
    pub recovery: RecoveryCounts,
    pub elapsed: std::time::Duration,
}

enum TraceState {
    Count(usize),
    Emit {
        counted: Counted,
        offsets: Offsets,
    },
    EmitOrdered {
        counts: TraceCounts,
        offsets: OrderedOffsets,
    },
    Finished(TraceResult),
}

/// Reconstructs a prefix of one parent run. Callers keep the uploaded parent buffer until the
/// emit action completes. The resulting rows or expansion feed the shared trace search.
pub struct TraceMachine<'a, C> {
    state: TraceState,
    config: TraceConfig,
    mode: TraceMode,
    clock: &'a C,
    started: std::time::Duration,
    recovery: RecoveryCounts,
}

impl<'a, C: crate::Clock> TraceMachine<'a, C> {
    pub fn new(
        config: TraceConfig,
        mode: TraceMode,
        input_words: usize,
        clock: &'a C,
    ) -> Result<Self, crate::SearchError> {
        let parents = input_words / config.words.max(1);
        if config.words == 0
            || !input_words.is_multiple_of(config.words)
            || !(1..=config.max_parents()).contains(&parents)
        {
            return Err(trace_stop(format!(
                "invalid trace expansion of {parents} states"
            )));
        }
        Ok(Self {
            state: TraceState::Count(parents),
            config,
            mode,
            clock,
            started: clock.now(),
            recovery: RecoveryCounts::default(),
        })
    }

    pub fn action(&self) -> TraceAction<'_> {
        let words = self.config.words;
        let cursor_words = cursor_width(self.config.cursor_words);
        match &self.state {
            TraceState::Count(parents) => TraceAction::Count { parents: *parents },
            TraceState::Emit {
                offsets,
                counted: _,
            } => TraceAction::Emit {
                offsets,
                words,
                cursor_words,
            },
            TraceState::EmitOrdered { offsets, counts: _ } => TraceAction::EmitOrdered {
                offsets,
                words,
                cursor_words,
            },
            TraceState::Finished(_) => TraceAction::Finished,
        }
    }

    pub fn advance(mut self, event: TraceEvent) -> Result<Self, crate::SearchError> {
        self.state = match self.state {
            TraceState::Count(parents) => {
                let TraceEvent::Counted(counts) = event else {
                    return Err(trace_stop("trace expected count results"));
                };
                let (state, recovery) = Self::plan(self.config, self.mode, parents, counts)?;
                self.recovery = recovery;
                match state {
                    TraceState::Emit { counted, offsets }
                        if offsets.total_kids == 0 && offsets.total_pruned == 0 =>
                    {
                        TraceState::Finished(self.result(Self::emitted(
                            self.config,
                            counted,
                            &offsets,
                            Emitted::default(),
                        )?))
                    }
                    TraceState::EmitOrdered { counts, offsets } if offsets.total() == 0 => {
                        let rows = vec![Row::new(); offsets.ends().len()];
                        TraceState::Finished(self.result(Self::ordered(
                            self.config,
                            &counts,
                            &offsets,
                            rows,
                        )?))
                    }
                    state @ (TraceState::Emit { .. } | TraceState::EmitOrdered { .. }) => state,
                    TraceState::Count(_) | TraceState::Finished(_) => {
                        unreachable!("counted trace plans emission")
                    }
                }
            }
            TraceState::Emit { counted, offsets } => {
                let TraceEvent::Emitted(emitted) = event else {
                    return Err(trace_stop("trace expected emit results"));
                };
                let output = Self::emitted(self.config, counted, &offsets, emitted)?;
                TraceState::Finished(Self::finish_at(
                    self.clock,
                    self.started,
                    self.recovery,
                    output,
                ))
            }
            TraceState::EmitOrdered { counts, offsets } => {
                let TraceEvent::OrderedEmitted(rows) = event else {
                    return Err(trace_stop("trace expected ordered emit results"));
                };
                let output = Self::ordered(self.config, &counts, &offsets, rows)?;
                TraceState::Finished(Self::finish_at(
                    self.clock,
                    self.started,
                    self.recovery,
                    output,
                ))
            }
            TraceState::Finished(_) => return Err(trace_stop("trace has already finished")),
        };
        Ok(self)
    }

    pub fn finish(self) -> Result<TraceResult, crate::SearchError> {
        let TraceState::Finished(result) = self.state else {
            return Err(trace_stop("trace is awaiting device results"));
        };
        Ok(result)
    }

    fn finish_at(
        clock: &C,
        started: std::time::Duration,
        recovery: RecoveryCounts,
        output: TraceOutput,
    ) -> TraceResult {
        TraceResult {
            output,
            recovery,
            elapsed: clock.elapsed_since(started),
        }
    }

    fn result(&self, output: TraceOutput) -> TraceResult {
        Self::finish_at(self.clock, self.started, self.recovery, output)
    }

    fn plan(
        cfg: TraceConfig,
        mode: TraceMode,
        n: usize,
        c: TraceCounts,
    ) -> Result<(TraceState, RecoveryCounts), crate::SearchError> {
        if [
            c.generated.len(),
            c.kids.len(),
            c.npruned.len(),
            c.over.len(),
            c.site.len(),
        ] != [n; 5]
        {
            return Err(trace_stop("incomplete count pass"));
        }
        let mut recovery = RecoveryCounts::default();
        for (i, &generated) in c.generated.iter().enumerate() {
            let kept = c.kids[i];
            let failed_pruned = c.npruned[i];
            if [generated, kept, failed_pruned].contains(&SATURATED) {
                return Err(trace_stop(format!("saturated trace count for parent {i}")));
            }
            if kept > generated
                || failed_pruned > generated
                || (generated == 0 && c.over[i] != NO_SLOT)
            {
                return Err(trace_stop(format!(
                    "inconsistent trace count for parent {i}"
                )));
            }
            recovery.maximum = recovery.maximum.max(generated);
            recovery.pruned |= generated > kept;
            recovery.failed |= c.over[i] != NO_SLOT;
        }

        let w = cfg.state_bytes();
        let cw = cfg.cursor_bytes();
        let limit = cfg.buffer_limit();
        let state = match mode {
            TraceMode::Ordered => {
                let bytes = (size_of::<Build>() as u64)
                    .saturating_add(w.saturating_add(cw).saturating_mul(2));
                let offsets = OrderedOffsets::new(&c.generated, (cfg.budget() / bytes) as usize)
                    .map_err(|error| trace_stop(error.to_string()))?;
                if !column_fits(limit, offsets.total(), w.max(cw)) {
                    return Err(trace_stop("ordered trace buffer too large"));
                }
                TraceState::EmitOrdered { counts: c, offsets }
            }
            TraceMode::Unordered => {
                let counted = Counted::new(c.kids, c.generated, c.over, c.site, c.npruned)
                    .map_err(|error| trace_stop(error.to_string()))?;
                let offsets =
                    counted.offsets(w.saturating_add(16), cw.saturating_add(12), cfg.budget());
                if !column_fits(limit, offsets.total_kids, w)
                    || !column_fits(limit, offsets.total_pruned, cw)
                {
                    return Err(trace_stop("trace buffer too large"));
                }
                TraceState::Emit { counted, offsets }
            }
        };
        Ok((state, recovery))
    }

    fn emitted(
        cfg: TraceConfig,
        counted: Counted,
        o: &Offsets,
        e: Emitted,
    ) -> Result<TraceOutput, crate::SearchError> {
        let cw = cursor_width(cfg.cursor_words);
        if [e.kids.len(), e.kids.codes.len(), e.slots.len()] != [o.total_kids; 3]
            || o.total_kids.checked_mul(cfg.words) != Some(e.kids.words.len())
            || [
                e.pruned_codes.len(),
                e.pruned_slots.len(),
                e.pruned_after.len(),
            ] != [o.total_pruned; 3]
            || o.total_pruned.checked_mul(cw) != Some(e.pruned_its.len())
        {
            return Err(trace_stop("trace emit length differs from count"));
        }
        Ok(TraceOutput::Unordered(counted.expansion(
            o,
            cfg.check_deadlock,
            cw,
            e,
        )))
    }

    fn ordered(
        cfg: TraceConfig,
        counts: &TraceCounts,
        offsets: &OrderedOffsets,
        rows: Vec<Row>,
    ) -> Result<TraceOutput, crate::SearchError> {
        if rows.is_empty() || rows.len() > offsets.ends().len() {
            return Err(trace_stop("ordered stream has the wrong number of rows"));
        }
        for (i, row) in rows.iter().enumerate() {
            if !counts.agrees(i, row, cfg.flags) {
                return Err(trace_stop("ordered stream contradicts count pass"));
            }
        }
        Ok(TraceOutput::Ordered(rows))
    }
}

fn column_fits(limit: u64, records: usize, bytes_per_record: u64) -> bool {
    records as u64 <= limit / bytes_per_record
}

fn trace_stop(message: impl Into<String>) -> crate::SearchError {
    crate::SearchError::Stopped(message.into())
}

/// Platform-independent two-pass GPU tracer implementing [`warpspec_trace::Expand`].
pub struct Tracer<D> {
    dev: D,
    limits: crate::DeviceLimits,
    recovery: RecoveryCounts,
    words: usize,
    init: Vec<u64>,
    evidence: InitEvidence,
    actions: Vec<u32>,
    init_generated: u64,
    init_pruned: Vec<u32>,
    init_at: Vec<u32>,
    cursor_words: usize,
    check_deadlock: bool,
    max_run: usize,
    flags: PrunedCodes,
}

impl<D: TraceDevice> Tracer<D> {
    fn config(&self) -> TraceConfig {
        TraceConfig {
            words: self.words,
            cursor_words: self.cursor_words,
            max_run: self.max_run,
            check_deadlock: self.check_deadlock,
            flags: self.flags,
            limits: self.limits,
        }
    }

    fn reconstruct(&mut self, mode: TraceMode, states: &[u64]) -> Result<TraceOutput, D::Error> {
        #[cfg(not(target_arch = "wasm32"))]
        let clock = crate::SystemClock::default();
        #[cfg(target_arch = "wasm32")]
        let clock = crate::ManualClock::default();
        let mut machine = TraceMachine::new(self.config(), mode, states.len(), &clock)
            .map_err(|error| D::stopped_error(error.to_string()))?;
        let mut uploaded = None;
        loop {
            let event = match machine.action() {
                TraceAction::Count { parents } => {
                    let (buffer, counts) = self.dev.count(states, parents)?;
                    uploaded = Some(buffer);
                    TraceEvent::Counted(counts)
                }
                TraceAction::Emit {
                    offsets,
                    words,
                    cursor_words,
                } => TraceEvent::Emitted(self.dev.emit(
                    uploaded.as_ref().expect("counted parents"),
                    offsets,
                    words,
                    cursor_words,
                )?),
                TraceAction::EmitOrdered {
                    offsets,
                    words,
                    cursor_words,
                } => TraceEvent::OrderedEmitted(self.dev.emit_ordered(
                    uploaded.as_ref().expect("counted parents"),
                    offsets,
                    words,
                    cursor_words,
                )?),
                TraceAction::Finished => {
                    let result = machine
                        .finish()
                        .map_err(|error| D::stopped_error(error.to_string()))?;
                    self.recovery.maximum = self.recovery.maximum.max(result.recovery.maximum);
                    self.recovery.pruned |= result.recovery.pruned;
                    self.recovery.failed |= result.recovery.failed;
                    return Ok(result.output);
                }
            };
            machine = machine
                .advance(event)
                .map_err(|error| D::stopped_error(error.to_string()))?;
        }
    }

    /// Build a tracer only after checking model eligibility and parsing the initial state tables
    pub fn new(dev: D, meta: &ModelMeta, max_run: usize) -> Result<Self, D::Error> {
        Self::with_limits(dev, meta, max_run, crate::DeviceLimits::UNBOUNDED)
    }

    /// Bound the parent upload and every emission column to the device's binding limits.
    pub fn with_limits(
        dev: D,
        meta: &ModelMeta,
        max_run: usize,
        limits: crate::DeviceLimits,
    ) -> Result<Self, D::Error> {
        crate::search_checks(meta).map_err(|e| D::stopped_error(e.to_string()))?;
        let init = meta
            .init_evidence()
            .map_err(|e| D::stopped_error(e.to_string()))?;
        let tracer = Self {
            dev,
            limits,
            recovery: RecoveryCounts::default(),
            words: meta.words,
            init: meta.init.clone(),
            init_pruned: init
                .pruned()
                .iter()
                .map(|&failure| match failure {
                    PrunedFail::Invariant(code) => code,
                    PrunedFail::Property { .. } | PrunedFail::Truncated => 0,
                })
                .collect(),
            init_at: meta.init_at.clone(),
            evidence: init,
            actions: meta.tlc_action_ids.clone(),
            init_generated: meta.init_generated,
            // every ordered record carries the whole cursor, pruned or not
            cursor_words: cursor_width(meta.cursor_words),
            check_deadlock: meta.check_deadlock,
            max_run: max_run.clamp(1, MAX_RUN),
            flags: meta.check_flags(),
        };
        if tracer.config().max_parents() == 0 {
            return Err(D::stopped_error("trace parent does not fit".into()));
        }
        Ok(tracer)
    }

    pub fn dev(&self) -> &D {
        &self.dev
    }
}

impl<D: TraceDevice> Expand for Tracer<D> {
    type Error = D::Error;

    fn action_ids(&self) -> &[u32] {
        &self.actions
    }

    fn check_deadlock(&self) -> bool {
        self.check_deadlock
    }

    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error> {
        self.recovery = RecoveryCounts::default();
        if let Some(stream) = self.dev.initial_stream()? {
            if stream.len() as u64 != self.init_generated {
                return Err(D::stopped_error("incomplete Init stream".into()));
            }
            return Ok(Some(stream));
        }
        if self.dev.wide_keys() {
            return Err(D::stopped_error(
                "wide keys require an ordered Init stream".into(),
            ));
        }
        // construction checked the ordinals against the generated count, and init checks both device columns
        let states = self.init()?;
        if (self.evidence.kept() as u64) < self.init_generated {
            return Err(OrderedRecordError::PrunedInit.into());
        }
        let mut roots = Vec::with_capacity(states.len());
        for (at, item) in self.evidence.items() {
            let InitItem::Kept(i) = item else {
                return Err(OrderedRecordError::PrunedInit.into());
            };
            if at as usize != roots.len() {
                return Err(D::stopped_error("invalid Init ordinal".into()));
            }
            roots.push(Candidate::Kept {
                state: states.words[i * self.words..(i + 1) * self.words].to_vec(),
                key: states.fingerprints[i],
                code: states.codes[i],
            });
        }
        Ok(Some(roots))
    }

    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, Self::Error> {
        let TraceOutput::Ordered(rows) = self.reconstruct(TraceMode::Ordered, states)? else {
            unreachable!("ordered expansion returns rows");
        };
        Ok(Some(rows))
    }

    fn recovery_counts(&self) -> Option<RecoveryCounts> {
        Some(self.recovery)
    }

    fn words(&self) -> usize {
        self.words
    }

    fn max_run(&self) -> usize {
        self.config().max_parents()
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.init_at
    }

    fn init(&mut self) -> Result<States, Self::Error> {
        self.recovery = RecoveryCounts::default();
        let width = self.words.max(1);
        let n = self.init.len() / width;
        let capacity = self.config().input_capacity();
        let (fingerprints, codes) = if n <= capacity {
            self.dev.eval(&self.init, n)?
        } else {
            let mut fingerprints = Vec::with_capacity(n);
            let mut codes = Vec::with_capacity(n);
            for chunk in self.init.chunks(capacity * width) {
                let count = chunk.len() / width;
                let (keys, checks) = self.dev.eval(chunk, count)?;
                if keys.len() != count || checks.len() != count {
                    return Err(D::stopped_error("incomplete Init evaluation".into()));
                }
                fingerprints.extend(keys);
                codes.extend(checks);
            }
            (fingerprints, codes)
        };
        self.evidence
            .seed(&codes, &fingerprints)
            .map_err(|e| D::stopped_error(e.to_string()))?;
        Ok(States {
            words: self.init.clone(),
            fingerprints: fingerprints.into_iter().map(u128::from).collect(),
            codes,
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, Self::Error> {
        let TraceOutput::Unordered(expansion) = self.reconstruct(TraceMode::Unordered, states)?
        else {
            unreachable!("unordered expansion returns counts and successors");
        };
        Ok(expansion)
    }
}

#[cfg(kani)]
#[path = "kani_trace.rs"]
mod kani_trace;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SearchError;
    use crate::mock::base_meta;
    use warpspec_abi::search_counts::WorkerStop;
    use warpspec_trace::{Admission, Edge, OrderedEnd, reconstruct_ordered};

    struct Device<const WIDE: bool, const MISMATCH: bool>;
    impl<const WIDE: bool, const MISMATCH: bool> TraceDevice for Device<WIDE, MISMATCH> {
        fn wide_keys(&self) -> bool {
            WIDE
        }
        fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
            Ok(None)
        }
        type Uploaded = Vec<u64>;
        type Error = SearchError;
        fn stopped_error(msg: String) -> SearchError {
            SearchError::Stopped(msg)
        }
        fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
            Ok((states.to_vec(), vec![0; n]))
        }
        fn count(
            &mut self,
            states: &[u64],
            n: usize,
        ) -> Result<(Vec<u64>, TraceCounts), SearchError> {
            Ok((
                states.to_vec(),
                TraceCounts {
                    generated: states.iter().map(|&s| if s == 3 { 1 } else { 2 }).collect(),
                    kids: states.iter().map(|&s| u32::from(s != 3)).collect(),
                    over: vec![NO_SLOT; n],
                    site: vec![NO_SITE; n],
                    npruned: states
                        .iter()
                        .map(|&s| u32::from((s == 3) ^ MISMATCH))
                        .collect(),
                },
            ))
        }
        fn emit(
            &mut self,
            _: &Vec<u64>,
            _: &Offsets,
            _: usize,
            _: usize,
        ) -> Result<Emitted, SearchError> {
            Err(SearchError::Stopped("display-only buffers".into()))
        }
        fn emit_ordered(
            &mut self,
            states: &Vec<u64>,
            o: &OrderedOffsets,
            _: usize,
            _: usize,
        ) -> Result<Vec<Row>, SearchError> {
            let mut builds = Vec::new();
            for (&s, &end) in states.iter().zip(o.ends()) {
                builds.push(Build {
                    slot: 0,
                    cursor: vec![s, 9],
                    copy: 0,
                    result: Candidate::Pruned {
                        state: vec![40 + s],
                        code: u32::from(s == 3),
                    },
                });
                if s != 3 {
                    let next = if s == 1 { 3 } else { s };
                    builds.push(Build {
                        slot: 1,
                        cursor: vec![s, 10],
                        copy: 0,
                        result: Candidate::Kept {
                            state: vec![next],
                            key: next.into(),
                            code: 0,
                        },
                    });
                }
                assert_eq!(builds.len(), end);
            }
            o.rows(builds).map_err(|e| SearchError::Stopped(e.into()))
        }
    }

    #[test]
    fn limited_tracer_keeps_init_order_and_splits_emission() {
        let meta = base_meta(vec![1, 2, 3], vec![]);
        let limits = crate::DeviceLimits {
            max_buffer_size: 16,
            ..Default::default()
        };
        let mut tracer = Tracer::with_limits(Device::<false, false>, &meta, 32, limits).unwrap();
        assert_eq!(tracer.max_run(), 2);
        let init = tracer.init().unwrap();
        assert_eq!(init.fingerprints, [1, 2, 3]);
        assert_eq!(init.codes, [0; 3]);
        let rows = tracer.ordered_expand(&[1, 2]).unwrap().unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].len(), 2);
        let tiny = crate::DeviceLimits {
            max_buffer_size: 7,
            ..limits
        };
        assert!(Tracer::with_limits(Device::<false, false>, &meta, 32, tiny).is_err());
    }

    #[test]
    fn wide_init_requires_full_keys() {
        let meta = base_meta(vec![0], vec![]);
        let mut tracer = Tracer::new(Device::<true, false>, &meta, 1).unwrap();
        assert!(tracer.ordered_init().is_err());
    }
    #[test]
    fn pruned_counts_must_match_each_parent() {
        let meta = base_meta(vec![0, 3], vec!["Inv"]);
        let mut tracer = Tracer::new(Device::<false, true>, &meta, 2).unwrap();
        assert!(tracer.ordered_expand(&[0, 3]).is_err());
    }
    #[test]
    fn chunked_replay_keeps_physical_builds_and_action_positions() {
        let mut meta = base_meta(vec![0, 1, 2], vec!["Inv"]);
        meta.tlc_action_ids = vec![7, 7];
        meta.init_at = vec![2, 1, 0];
        let run = |chunk| {
            reconstruct_ordered(
                &mut Tracer::new(Device::<false, false>, &meta, chunk).unwrap(),
                100,
            )
            .unwrap()
        };
        let p = run(1);
        assert_eq!(
            p.roots()[0].result,
            Candidate::Kept {
                state: vec![2],
                key: Admission::New,
                code: 0
            }
        );
        assert_eq!(
            (p.initial(), p.end, p.steps()),
            (1, OrderedEnd::Successor, &[(1, 1), (3, 0)][..])
        );
        assert_eq!(
            p.edges().cloned().collect::<Vec<_>>(),
            [
                Edge {
                    parent: 1,
                    occurrence: 1,
                    action: 7,
                    action_index: 1,
                    slot: 1,
                    cursor: vec![1, 10],
                    copy: 0,
                    result: Candidate::Kept {
                        state: vec![3],
                        key: Admission::New,
                        code: 0
                    }
                },
                Edge {
                    parent: 3,
                    occurrence: 0,
                    action: 7,
                    action_index: 0,
                    slot: 0,
                    cursor: vec![3, 9],
                    copy: 0,
                    result: Candidate::Pruned {
                        state: vec![43],
                        code: 1
                    }
                },
            ]
        );
        assert_eq!(
            p.counts,
            WorkerStop {
                initial: 3,
                generated: 10,
                distinct: 4,
                queue: 0,
                diameter: 2
            }
        );
        assert_eq!(run(2), p);
        assert_eq!(run(MAX_RUN), p);
    }

    /// One record of each outcome, a two-copy kept build among them, in two-word states
    /// with one cursor word
    fn records() -> OrderedRecords {
        use warpspec_abi::TracedBuild;
        let fault = FaultKind::AssertFalse.to_code();
        let limit = FaultKind::EncodingLimit.to_code();
        let rows: [(u32, u32, TracedBuild, u32, u64); 6] = [
            (0, 0, TracedBuild::Kept, 0, NO_SITE),
            (0, 1, TracedBuild::Kept, 0, NO_SITE),
            (1, 0, TracedBuild::Pruned, 0, NO_SITE),
            (1, 0, TracedBuild::Pruned, 3, NO_SITE),
            (2, 0, TracedBuild::Failed, fault, 5),
            (3, 0, TracedBuild::Failed, limit, 6),
        ];
        let mut r = OrderedRecords::zeroed(rows.len() + 1, 2, 1);
        for (at, (slot, copy, outcome, code, site)) in rows.into_iter().enumerate() {
            r.slot[at] = slot;
            r.copy[at] = copy;
            r.outcome[at] = outcome.as_wire();
            r.code[at] = code;
            r.site[at] = site;
            r.cursor[at] = at as u64 / 2;
            r.words[2 * at..2 * at + 2].copy_from_slice(&[at as u64, 10 + at as u64]);
        }
        r.key[..2].copy_from_slice(&[77, 77]);
        r.inv[..2].copy_from_slice(&[1, 1]);
        let fork = rows.len();
        r.slot[fork] = 4;
        r.outcome[fork] = TracedBuild::Fork.as_wire();
        r.site[fork] = TraceSlots::FORK_SITE;
        r.cursor[fork] = 9;
        r
    }

    /// Each build of [`records`] decoded as its own parent's row, so none is cut by the
    /// failure before it
    fn decode(r: &OrderedRecords) -> Result<Vec<Build>, OrderedRecordError> {
        r.check_lengths(7, 2, 1)?;
        let mut out = Vec::new();
        for records in [0..2, 2..3, 3..4, 4..5, 5..6, 6..7] {
            out.extend(r.row(records, 2, 1)?);
        }
        Ok(out)
    }

    #[test]
    fn copies_cannot_cross_parents_and_a_fork_ends_its_row() {
        let mut r = records();
        let builds = decode(&r).unwrap();
        let mut c = TraceCounts {
            kids: vec![1],
            generated: vec![1],
            npruned: vec![0],
            over: vec![NO_SLOT],
            site: vec![NO_SITE],
        };
        let flags = PrunedCodes::CANONICAL;
        assert!(c.agrees(0, &builds[..1], flags));
        assert!(!c.agrees(0, &builds[1..2], flags));
        c.over[0] = 4;
        c.site[0] = TraceSlots::FORK_SITE;
        assert!(c.agrees(0, &builds[6..], flags));
        c.npruned[0] = 1;
        assert!(!c.agrees(0, &builds[6..], flags));
        r.outcome[..2].fill(TracedBuild::Fork.as_wire());
        r.site[..2].fill(TraceSlots::FORK_SITE);
        assert_eq!(r.row(0..2, 2, 1).unwrap().len(), 1);
        // a row cannot open with a copy of the parent before it
        assert_eq!(
            records().row(1..2, 2, 1),
            Err(OrderedRecordError::Copy { at: 1 })
        );
    }

    #[test]
    fn rows_end_at_the_first_failure_whatever_follows_it() {
        let offsets = |counts: &[u32]| OrderedOffsets::new(counts, usize::MAX).unwrap();
        let shape = |r: &OrderedRecords, counts: &[u32]| {
            r.rows(&offsets(counts), 2, 1)
                .map(|rows| rows.iter().map(Vec::len).collect::<Vec<_>>())
        };
        // records 4, 5 and 6 fail, so the search never reads past record 4
        assert_eq!(shape(&records(), &[4, 0, 3]), Ok(vec![4, 0, 1]));
        assert_eq!(shape(&records(), &[2, 3, 1, 1]), Ok(vec![2, 3]));
        let mut r = records();
        r.outcome[5] = 9;
        r.code[6] = 1;
        assert_eq!(shape(&r, &[4, 0, 3]), Ok(vec![4, 0, 1]));
        assert_eq!(shape(&r, &[2, 3, 1, 1]), Ok(vec![2, 3]));
        // a record no search can read holds back its own parent and the ones after it, and
        // stops the expansion only once the search reaches that parent
        r.outcome[3] = 9;
        assert_eq!(shape(&r, &[2, 0, 2, 3]), Ok(vec![2, 0]));
        assert_eq!(
            shape(&r, &[4, 3]),
            Err(OrderedRecordError::Outcome { at: 3 })
        );
        assert_eq!(shape(&r, &[4, 2]), Err(OrderedRecordError::Length));
    }

    #[test]
    fn a_cut_row_must_still_agree_with_its_counts() {
        let flags = PrunedCodes::CANONICAL;
        // a kept build in two copies, two prunes one of which fails, then the failure at slot 2
        let row = records().row(0..7, 2, 1).unwrap();
        assert_eq!(row.len(), 5);
        let counts = |kids, npruned, over, site| TraceCounts {
            kids: vec![kids],
            generated: vec![7],
            npruned: vec![npruned],
            over: vec![over],
            site: vec![site],
        };
        assert!(counts(2, 1, 2, 5).agrees(0, &row, flags));
        // what the row leaves out may only add to its counts
        assert!(counts(3, 2, 2, 5).agrees(0, &row, flags));
        assert!(!counts(1, 1, 2, 5).agrees(0, &row, flags));
        assert!(!counts(2, 0, 2, 5).agrees(0, &row, flags));
        // the count pass names the same first failure, site included
        assert!(!counts(2, 1, 3, 5).agrees(0, &row, flags));
        assert!(!counts(2, 1, 2, NO_SITE).agrees(0, &row, flags));
        // a row short of its count with no failure to end it is incomplete
        assert!(!counts(2, 1, NO_SLOT, NO_SITE).agrees(0, &row[..4], flags));
        // a site with no failure belongs to no build
        let mut c = counts(2, 1, NO_SLOT, NO_SITE);
        c.generated[0] = 4;
        assert!(c.agrees(0, &row[..4], flags));
        c.site[0] = 5;
        assert!(!c.agrees(0, &row[..4], flags));
    }

    #[test]
    fn ordered_records_decode_every_outcome_with_its_copies() {
        let raised = FaultKind::AssertFalse.raised().unwrap();
        let build = |slot, cursor, copy, result| Build {
            slot,
            cursor: vec![cursor],
            copy,
            result,
        };
        assert_eq!(
            decode(&records()).unwrap(),
            [
                build(
                    0,
                    0,
                    0,
                    Candidate::Kept {
                        state: vec![0, 10],
                        key: 77,
                        code: 1
                    }
                ),
                build(
                    0,
                    0,
                    1,
                    Candidate::Kept {
                        state: vec![1, 11],
                        key: 77,
                        code: 1
                    }
                ),
                build(
                    1,
                    1,
                    0,
                    Candidate::Pruned {
                        state: vec![2, 12],
                        code: 0
                    }
                ),
                build(
                    1,
                    1,
                    0,
                    Candidate::Pruned {
                        state: vec![3, 13],
                        code: 3
                    }
                ),
                build(
                    2,
                    2,
                    0,
                    Candidate::Fault {
                        state: vec![None; 2],
                        site: 5,
                        raised
                    }
                ),
                build(
                    3,
                    2,
                    0,
                    Candidate::Overflow {
                        state: vec![None; 2],
                        site: 6,
                        reason: None,
                    }
                ),
                build(
                    4,
                    9,
                    0,
                    Candidate::Overflow {
                        state: vec![None; 2],
                        site: TraceSlots::FORK_SITE,
                        reason: None,
                    }
                ),
            ]
        );
    }

    #[test]
    fn ordered_records_refuse_what_they_cannot_name() {
        let with = |f: fn(&mut OrderedRecords)| {
            let mut r = records();
            f(&mut r);
            decode(&r).unwrap_err()
        };
        assert_eq!(with(|r| r.inv.truncate(1)), OrderedRecordError::Length);
        // a second copy whose cursor moved is no copy of the build before it
        assert_eq!(
            with(|r| r.cursor[1] = 5),
            OrderedRecordError::Copy { at: 1 }
        );
        assert_eq!(
            with(|r| r.outcome[2] = 9),
            OrderedRecordError::Outcome { at: 2 }
        );
        assert_eq!(
            with(|r| r.code[4] = 0),
            OrderedRecordError::Fault { at: 4, code: 0 }
        );
        assert_eq!(
            with(|r| r.code[4] =
                FaultKind::ConstraintError(warpspec_abi::FaultCause::EvalError).to_code()),
            OrderedRecordError::Constraint { at: 4 }
        );
        assert_eq!(
            with(|r| r.site[5] = warpspec_abi::INCOMPLETE_SITE),
            OrderedRecordError::Unassigned { at: 5 }
        );
    }

    #[test]
    fn ordered_records_preserve_trap_reasons() {
        use warpspec_abi::{FaultCause, TrapReason};
        for (code, expected) in [
            (FaultKind::EncodingLimit.to_code(), None),
            (
                FaultKind::Trap(TrapReason::Capacity).to_code(),
                Some(TrapReason::Capacity),
            ),
            (
                FaultKind::Trap(TrapReason::Unsupported).to_code(),
                Some(TrapReason::Unsupported),
            ),
            (
                FaultKind::Trap(TrapReason::SetOrder).to_code(),
                Some(TrapReason::SetOrder),
            ),
            (
                FaultKind::Trap(TrapReason::MixedKinds).to_code(),
                Some(TrapReason::MixedKinds),
            ),
            (
                FaultKind::ConstraintError(FaultCause::Trap(TrapReason::Unsupported)).to_code(),
                Some(TrapReason::Unsupported),
            ),
        ] {
            let mut r = records();
            r.code[5] = code;
            let row = decode(&r).unwrap();
            assert_eq!(
                row[5].result,
                Candidate::Overflow {
                    state: vec![None; 2],
                    site: 6,
                    reason: expected,
                }
            );
        }
    }

    #[test]
    fn ordered_records_refuse_failures_outside_next() {
        // a raised fault in Next accepts EvalError, a table site, or Composed, and refuses
        // post-generation (VIEW) and non-Next sentinels including NO_SITE
        for (site, named) in [
            (warpspec_abi::GENERATED_SITE, SiteRef::Generated),
            (warpspec_abi::NO_SITE, SiteRef::None),
            (TraceSlots::FORK_SITE, SiteRef::Fork),
            (TRUNCATED_SITE, SiteRef::Truncated),
        ] {
            let mut r = records();
            r.site[4] = site;
            assert_eq!(
                decode(&r).unwrap_err(),
                OrderedRecordError::Site { at: 4, site: named },
                "raised fault {named:?}"
            );
        }
        for site in [0, 7, warpspec_abi::COMPOSED_SITE] {
            let mut r = records();
            r.site[4] = site;
            assert!(matches!(
                decode(&r).unwrap()[4].result,
                Candidate::Fault { site: s, .. } if s == site
            ));
        }
        // an encoding limit accepts a table site or NO_SITE (what the lowerer writes) and
        // refuses EvalError, Composed and unrelated sentinels
        for (site, named) in [
            (0, SiteRef::EvalError),
            (warpspec_abi::COMPOSED_SITE, SiteRef::Composed),
            (warpspec_abi::GENERATED_SITE, SiteRef::Generated),
            (TraceSlots::FORK_SITE, SiteRef::Fork),
            (TRUNCATED_SITE, SiteRef::Truncated),
        ] {
            let mut r = records();
            r.site[5] = site;
            assert_eq!(
                decode(&r).unwrap_err(),
                OrderedRecordError::Limit { at: 5, site: named },
                "encoding limit {named:?}"
            );
        }
        for site in [7, warpspec_abi::NO_SITE] {
            let mut r = records();
            r.site[5] = site;
            assert!(matches!(
                decode(&r).unwrap()[5].result,
                Candidate::Overflow { site: s, .. } if s == site
            ));
        }
    }

    use warpspec_abi::TracedBuild;

    /// One build a [`Kernel`] makes of a parent: its slot, copies, outcome and code
    type Script = fn(u64) -> Vec<(u32, u32, TracedBuild, u32)>;

    /// A device that lays its records out as `ws_tr_ordered` does: every record carries the
    /// whole `fam`-word cursor whatever the model prunes, and the count pass counts a failed
    /// pruned build once as the full walk reports it
    struct Kernel {
        fam: usize,
        script: Script,
    }

    impl TraceDevice for Kernel {
        type Uploaded = Vec<u64>;
        type Error = SearchError;
        fn stopped_error(msg: String) -> SearchError {
            SearchError::Stopped(msg)
        }
        fn wide_keys(&self) -> bool {
            false
        }
        fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
            Ok(None)
        }
        fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
            Ok((states.to_vec(), vec![0; n]))
        }
        fn count(
            &mut self,
            states: &[u64],
            n: usize,
        ) -> Result<(Vec<u64>, TraceCounts), SearchError> {
            let script: Vec<_> = states.iter().map(|&s| (self.script)(s)).collect();
            let sum = |pick: fn(&(u32, u32, TracedBuild, u32)) -> u32| {
                script
                    .iter()
                    .map(|b| b.iter().map(pick).sum())
                    .collect::<Vec<u32>>()
            };
            Ok((
                states.to_vec(),
                TraceCounts {
                    generated: sum(|b| b.1),
                    kids: sum(|b| if b.2 == TracedBuild::Kept { b.1 } else { 0 }),
                    npruned: sum(|b| u32::from(b.2 == TracedBuild::Pruned && b.3 != 0)),
                    over: vec![NO_SLOT; n],
                    site: vec![NO_SITE; n],
                },
            ))
        }
        fn emit(
            &mut self,
            _: &Vec<u64>,
            _: &Offsets,
            _: usize,
            _: usize,
        ) -> Result<Emitted, SearchError> {
            Err(SearchError::Stopped("display-only buffers".into()))
        }
        fn emit_ordered(
            &mut self,
            states: &Vec<u64>,
            o: &OrderedOffsets,
            words: usize,
            cursor_words: usize,
        ) -> Result<Vec<Row>, SearchError> {
            let mut r = OrderedRecords::zeroed(o.total(), words, cursor_words);
            let mut at = 0;
            for &s in &states[..o.ends().len()] {
                for (b, (slot, copies, outcome, code)) in (self.script)(s).into_iter().enumerate() {
                    for copy in 0..copies {
                        r.slot[at] = slot;
                        r.copy[at] = copy;
                        r.outcome[at] = outcome.as_wire();
                        r.code[at] = code;
                        r.site[at] = NO_SITE;
                        // the kernel's stride is its own cursor width, not the host's
                        for i in 0..self.fam {
                            r.cursor[at * self.fam + i] = s * 100 + b as u64 * 10 + i as u64;
                        }
                        r.words[at * words] = s + 1;
                        r.key[at] = s + 1;
                        at += 1;
                    }
                }
            }
            r.rows(o, words, cursor_words)
                .map_err(SearchError::OrderedRecord)
        }
    }

    #[test]
    fn cursor_column_must_fit_in_bytes() {
        assert!(!column_fits(isize::MAX as u64, 1 << 31, 8 << 30));
        assert!(column_fits(isize::MAX as u64, 1024, 24));
    }

    #[test]
    fn unpruned_family_sizes_every_record_for_its_whole_cursor() {
        let mut meta = base_meta(vec![0], vec!["Inv"]);
        meta.cursor_words = 3;
        assert!(meta.pruned.is_none());
        let kernel = Kernel {
            fam: 3,
            script: |_| vec![(0, 1, TracedBuild::Kept, 0), (0, 2, TracedBuild::Kept, 0)],
        };
        let mut tracer = Tracer::new(kernel, &meta, 1).unwrap();
        assert_eq!(tracer.cursor_words, 3);
        let rows = tracer.ordered_expand(&[4]).unwrap().unwrap();
        assert_eq!(
            rows[0]
                .iter()
                .map(|b| (b.copy, b.cursor.clone()))
                .collect::<Vec<_>>(),
            [
                (0, vec![400, 401, 402]),
                (0, vec![410, 411, 412]),
                (1, vec![410, 411, 412]),
            ]
        );
    }

    /// State 5 deadlocks, and state 6, later in the level, raises in a constraint its
    /// record cannot name: the search stops at 5 and never needs 6's record
    #[test]
    fn an_unreadable_record_past_the_first_failure_does_not_hide_it() {
        let script: Script = |s| match s {
            5 => vec![],
            6 => {
                let raised = FaultKind::ConstraintError(warpspec_abi::FaultCause::EvalError);
                vec![(0, 1, TracedBuild::Failed, raised.to_code())]
            }
            _ => unreachable!(),
        };
        let run = |init: Vec<u64>| {
            let mut meta = base_meta(init, vec!["Inv"]);
            meta.check_deadlock = true;
            let kernel = Kernel { fam: 1, script };
            reconstruct_ordered(&mut Tracer::new(kernel, &meta, 8).unwrap(), 100)
        };
        let path = run(vec![5, 6]).unwrap();
        assert_eq!((path.initial(), path.end), (0, OrderedEnd::Deadlock));
        // the search needs the record here, so it has no answer
        assert!(matches!(
            run(vec![6, 5]),
            Err(warpspec_trace::search::Error::Expand(
                SearchError::OrderedRecord(OrderedRecordError::Constraint { at: 0 })
            ))
        ));
    }

    #[test]
    fn a_failed_pruned_build_counts_once_for_all_its_copies() {
        let meta = base_meta(vec![0], vec!["Inv"]);
        let kernel = Kernel {
            fam: 1,
            script: |_| vec![(0, 2, TracedBuild::Pruned, 1), (1, 1, TracedBuild::Kept, 0)],
        };
        let mut tracer = Tracer::new(kernel, &meta, 1).unwrap();
        let rows = tracer.ordered_expand(&[4]).unwrap().unwrap();
        assert_eq!(
            rows[0]
                .iter()
                .map(|b| (b.slot, b.copy, b.result.clone()))
                .collect::<Vec<_>>(),
            [
                (
                    0,
                    0,
                    Candidate::Pruned {
                        state: vec![5],
                        code: 1
                    }
                ),
                (
                    0,
                    1,
                    Candidate::Pruned {
                        state: vec![5],
                        code: 1
                    }
                ),
                (
                    1,
                    0,
                    Candidate::Kept {
                        state: vec![5],
                        key: 5,
                        code: 0
                    }
                ),
            ]
        );
    }

    #[test]
    fn ordered_record_error_separates_format_gaps_from_malformed_records() {
        for unsupported in [
            OrderedRecordError::PrunedInit,
            OrderedRecordError::Constraint { at: 0 },
            OrderedRecordError::Unassigned { at: 0 },
            OrderedRecordError::Site {
                at: 0,
                site: SiteRef::Generated,
            },
        ] {
            assert!(unsupported.is_unsupported(), "{unsupported:?}");
        }
        for damaged in [
            OrderedRecordError::Length,
            OrderedRecordError::Outcome { at: 0 },
            OrderedRecordError::Copy { at: 0 },
            OrderedRecordError::Fault { at: 0, code: 0 },
            OrderedRecordError::Limit {
                at: 0,
                site: SiteRef::Generated,
            },
            OrderedRecordError::Site {
                at: 0,
                site: SiteRef::None,
            },
            OrderedRecordError::Site {
                at: 0,
                site: SiteRef::Fork,
            },
            OrderedRecordError::Site {
                at: 0,
                site: SiteRef::Truncated,
            },
            OrderedRecordError::Site {
                at: 0,
                site: SiteRef::EvalError,
            },
        ] {
            assert!(!damaged.is_unsupported(), "{damaged:?}");
        }
    }
}
