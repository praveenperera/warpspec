//! The file writes a check holds until its answer stands, and what it hands over to commit

use std::path::{Path, PathBuf};

use warpspec_tlc_value::file::{self, Update};

use crate::capability::HeldBy;
use crate::error::R;
use crate::eval::Machine;
use crate::host::{HeldBytes, WriteMode};

/// One write held until the final checks pass, from an ordered search whose
/// multiplicity depends on whether TLC recovers a trace, or from a finalizer
#[derive(Debug, PartialEq)]
pub(crate) struct PendingWrite {
    path: PathBuf,
    data: Vec<u8>,
    mode: WriteMode,
    create_parents: bool,
    by: HeldBy,
}

impl PendingWrite {
    pub(super) fn pending(&self) -> file::Write<'_> {
        file::Write {
            path: &self.path,
            data: &self.data,
            update: match (self.mode, self.create_parents) {
                (WriteMode::Append, _) => Update::Append,
                (WriteMode::Replace, true) => Update::ReplaceWithParents,
                (WriteMode::Replace, false) => Update::Replace,
            },
        }
    }

    fn appends(&self) -> bool {
        self.mode == WriteMode::Append
    }

    /// Whether the search made it, which TLC repeats when it rebuilds a trace
    pub(crate) fn by_search(&self) -> bool {
        self.by == HeldBy::Search
    }
}

impl<'p> Machine<'p> {
    /// Holds the write `by` made until finalization, within the search's memory budget
    pub(super) fn hold(&self, write: HeldBytes, by: HeldBy) -> R<()> {
        let w = PendingWrite {
            path: write.path,
            data: write.data,
            mode: write.mode,
            create_parents: write.create_parents,
            by,
        };
        let bytes = w.data.capacity().saturating_add(w.path.capacity()) as u64;
        let label = || "pending runtime file writes".to_string();
        self.limits.memory.admit_value_growth(bytes, label)?;
        self.output
            .pending_writes
            .borrow_mut()
            .push(w, Some(&self.limits.memory), label)?;
        self.limits.memory.record_growth(bytes);
        Ok(())
    }

    /// Runs `write` and makes every write it holds a trace dump's
    pub(super) fn holding_trace_dump<T>(&self, write: impl FnOnce() -> R<T>) -> R<T> {
        let first = self.output.pending_writes.borrow().len();
        let written = write()?;
        for w in &mut self.output.pending_writes.borrow_mut()[first..] {
            w.by = HeldBy::TraceDump;
        }
        Ok(written)
    }

    /// Checks the destinations while the search memory budget still applies
    pub(crate) fn prepare_writes(&self) -> R<PendingWrites> {
        let writes = self.output.pending_writes.take();
        if writes.is_empty() {
            return Ok(PendingWrites(writes));
        }
        let host = self.host("a runtime write", "checking where it writes")?;
        file::check_destinations(
            writes.iter().map(PendingWrite::pending),
            &self.limits.memory,
            |p| host.probe_write(p),
        )?;
        Ok(PendingWrites(writes))
    }
}

/// Ordered state writes to commit after finalization and before output
#[derive(Debug, Default, PartialEq)]
pub struct PendingWrites(crate::memory::BudgetedVec<PendingWrite>);

impl PendingWrites {
    /// Destinations in evaluation order, including repeated appends
    pub fn entries(&self) -> impl Iterator<Item = (&Path, &[u8], bool)> {
        self.0
            .iter()
            .map(|w| (w.path.as_path(), w.data.as_slice(), w.appends()))
    }

    /// Whether the check holds no write
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The writes in evaluation order, ready to commit before printing the answer
    pub fn into_writes(self) -> impl Iterator<Item = HeldWrite> {
        self.0.into_iter().map(|w| HeldWrite {
            update: match (w.by, w.mode) {
                (_, WriteMode::Append) => HeldUpdate::Append,
                (HeldBy::TraceDump, WriteMode::Replace) => HeldUpdate::ReplaceWhole,
                (HeldBy::Search | HeldBy::Finalizer, WriteMode::Replace) => HeldUpdate::Replace,
            },
            create_parents: w.create_parents,
            path: w.path,
            data: w.data,
        })
    }
}

/// How a held write changes its file once the check's answer stands
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeldUpdate {
    /// Adds to the end of the file, as the spec's own writers do
    Append,
    /// Writes over the file in place, as the spec's own writers do
    Replace,
    /// Replaces the file at once with an output of the command, which a failure of this write
    /// or of a later one leaves as it was
    ReplaceWhole,
}

/// One pending write with its destination and creation policy
#[derive(Debug, PartialEq, Eq)]
pub struct HeldWrite {
    /// The file it writes, resolved against the spec's directory
    pub path: PathBuf,
    /// The bytes it writes
    pub data: Vec<u8>,
    /// How it changes the file
    pub update: HeldUpdate,
    /// Whether it creates the file's missing directories first
    pub create_parents: bool,
}
