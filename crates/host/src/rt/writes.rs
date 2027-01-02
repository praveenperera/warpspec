//! What each row of a search wrote to TLC's registers, in a few bytes a row, so the registers
//! any row started from can be worked out once a failure needs them

use super::RegisterFile;
use crate::search::lineage::{push_uleb, read_uleb};

/// One entry for each row that wrote: how many rows after the last entry's, how many registers,
/// and each one's key beside how far its value moved
#[derive(Default)]
pub(super) struct RowWrites {
    bytes: Vec<u8>,
    /// The row of the last entry in `bytes`
    entered: u64,
    /// The row that runs now
    row: u64,
    /// The registers it wrote, each beside its value before, 0 where it had none
    now: Vec<(i64, i64)>,
}

fn zigzag(v: i64) -> u64 {
    ((v << 1) ^ (v >> 63)).cast_unsigned()
}

fn unzigzag(v: u64) -> i64 {
    (v >> 1).cast_signed() ^ -(v & 1).cast_signed()
}

impl RowWrites {
    /// The row that runs now wrote register `i`, which held `before`
    pub(super) fn wrote(&mut self, i: i64, before: Option<i64>) {
        if !self.now.iter().any(|&(key, _)| key == i) {
            self.now.push((i, before.unwrap_or(0)));
        }
    }

    /// Ends the row that runs, which left `registers`, and starts `row`
    pub(super) fn start_row(&mut self, registers: &RegisterFile, row: u64) {
        self.end_row(registers);
        self.row = row;
    }

    /// The entries so far and the row of the last one, for [`Self::load`]
    pub(super) fn save(&mut self, registers: &RegisterFile) -> (&[u8], u64) {
        self.end_row(registers);
        (&self.bytes, self.entered)
    }

    pub(super) fn load((bytes, entered): (Vec<u8>, u64)) -> Self {
        Self { bytes, entered, row: entered, now: Vec::new() }
    }

    fn end_row(&mut self, registers: &RegisterFile) {
        // one whose write the search took back may be unset again
        self.now.retain(|(key, _)| registers.contains_key(key));
        if !self.now.is_empty() {
            push_uleb(&mut self.bytes, self.row - self.entered);
            push_uleb(&mut self.bytes, self.now.len() as u64);
            for (key, before) in self.now.drain(..) {
                push_uleb(&mut self.bytes, zigzag(key));
                push_uleb(&mut self.bytes, zigzag(registers[&key].wrapping_sub(before)));
            }
            self.entered = self.row;
        }
    }

    /// The registers each of `rows`, in order, started from, where the first started from `start`
    pub(super) fn before(&self, start: &RegisterFile, rows: &[u64]) -> Vec<RegisterFile> {
        let mut registers = start.clone();
        let mut pos = 0;
        let mut next = self.entry_row(0, &mut pos);
        rows.iter()
            .map(|&row| {
                while let Some(at) = next.filter(|&at| at < row) {
                    for _ in 0..self.number(&mut pos) {
                        let key = unzigzag(self.number(&mut pos));
                        let moved = unzigzag(self.number(&mut pos));
                        let value = registers.entry(key).or_insert(0);
                        *value = value.wrapping_add(moved);
                    }
                    next = self.entry_row(at, &mut pos);
                }
                registers.clone()
            })
            .collect()
    }

    fn entry_row(&self, last: u64, pos: &mut usize) -> Option<u64> {
        (*pos < self.bytes.len()).then(|| last + self.number(pos))
    }

    fn number(&self, pos: &mut usize) -> u64 {
        read_uleb(&self.bytes, pos).expect("the log reads back what it wrote")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_row_reads_the_registers_it_started_from() {
        let start = RegisterFile::from([(1, 5)]);
        let mut registers = start.clone();
        let mut log = RowWrites::default();
        let mut set = |log: &mut RowWrites, key, value| {
            let before = registers.insert(key, value);
            log.wrote(key, before);
            registers.clone()
        };
        log.start_row(&start, 3);
        set(&mut log, 1, i64::MIN);
        let after3 = set(&mut log, 1, i64::MAX);
        log.start_row(&after3, 4);
        log.start_row(&after3, 900);
        let after900 = set(&mut log, -7, -1);
        log.start_row(&after900, 901);
        set(&mut log, 1, 0);

        assert_eq!(after3, RegisterFile::from([(1, i64::MAX)]));
        assert_eq!(after900, RegisterFile::from([(-7, -1), (1, i64::MAX)]));
        assert_eq!(log.before(&start, &[3, 4, 900, 901]), [start.clone(), after3.clone(), after3, after900]);
        assert_eq!(log.before(&start, &[2]), [start]);
    }
}
