//! The steps and atom values of the expansion under way

use super::Stop;
use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::list::List;
use crate::live::ahead::StepRow;
use crate::memory::BudgetedVec;
use crate::value::Value;

/// A step out of the state being expanded
pub(super) struct Pending {
    pub(super) to: u32,
    /// The action that gave it, none for the implicit stuttering step
    pub(super) label: Option<Label>,
    /// The concrete target under a VIEW or where its representation differs from the stored
    /// state's
    pub(super) reached: Option<List<Value>>,
    /// The step's atoms a worker read
    pub(super) ahead: StepRow,
}

/// The order entry of an implicit stuttering step, which Next did not generate
pub(super) const STUTTER: u32 = u32::MAX;

/// The atoms evaluated on each step of the expansion under way, in one buffer every expansion
/// reuses
#[derive(Default)]
pub(super) struct EdgeRows {
    width: usize,
    values: BudgetedVec<u64>,
    seen: BudgetedVec<u64>,
    /// The step atoms evaluated, apart from those a disabled weak action leaves false unread
    evaluated: BudgetedVec<u64>,
}

impl EdgeRows {
    /// Starts an expansion of `edges` steps, with `width` words of untested atoms each
    pub(super) fn start(&mut self, m: &Machine<'_>, edges: usize, width: usize) -> R<()> {
        self.width = width;
        for bits in [&mut self.values, &mut self.seen, &mut self.evaluated] {
            bits.clear();
            bits.resize(
                edges.saturating_mul(width),
                0,
                Some(&m.limits.memory),
                || "liveness edge rows".into(),
            )?;
        }
        Ok(())
    }

    pub(super) fn row(&self, edge: usize) -> &[u64] {
        &self.values[edge * self.width..(edge + 1) * self.width]
    }

    /// Which of edge `edge`'s atoms were evaluated, word for word with [`Self::row`]
    pub(super) fn tested(&self, edge: usize) -> &[u64] {
        &self.seen[edge * self.width..(edge + 1) * self.width]
    }

    /// The value of step atom `k` on edge `edge`, from `evaluate` unless this expansion
    /// evaluated it there and `repeats` says it can only give that value again
    pub(super) fn step(
        &mut self,
        edge: usize,
        k: usize,
        repeats: bool,
        evaluate: impl FnOnce() -> Result<bool, Stop>,
    ) -> Result<bool, Stop> {
        let word = edge * self.width + k / 64;
        let mask = 1u64 << (k % 64);
        if repeats && self.evaluated[word] & mask != 0 {
            return Ok(self.values[word] & mask != 0);
        }
        let value = evaluate()?;
        self.evaluated[word] |= mask;
        Ok(value)
    }

    pub(super) fn record(
        &mut self,
        edge: usize,
        offset: usize,
        k: usize,
        label: &str,
        value: bool,
    ) -> R<()> {
        let start = edge * self.width + offset;
        StateRow {
            values: &mut self.values[start..],
            seen: &mut self.seen[start..],
        }
        .record(k, label, value)
    }
}

/// Truth values already read for one state, with repeated reads checked during replay
pub(super) struct StateRow<'a> {
    values: &'a mut [u64],
    seen: &'a mut [u64],
}

impl<'a> StateRow<'a> {
    pub(super) fn new(id: u32, width: usize, values: &'a mut [u64], seen: &'a mut [u64]) -> Self {
        let start = id as usize * width;
        let row = start..start + width;
        Self {
            values: &mut values[row.clone()],
            seen: &mut seen[row],
        }
    }

    pub(super) fn record(&mut self, atom: usize, label: &str, value: bool) -> R<()> {
        let word = atom / 64;
        let mask = 1u64 << (atom % 64);
        if self.seen[word] & mask != 0 && (self.values[word] & mask != 0) != value {
            return Err(Fault::unsupported(format!(
                "liveness atom {label} changed value on the same state across evaluations"
            )));
        }
        self.seen[word] |= mask;
        if value {
            self.values[word] |= mask;
        }
        Ok(())
    }
}
