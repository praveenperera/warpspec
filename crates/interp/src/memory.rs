//! Memory admission gate and budgeted heap containers for `warpspec-interp`.
//!
//! All unbounded heap containers in the interpreter's search, state pool, and liveness graph
//! route capacity growth through [`BudgetedVec`], [`BudgetedDeque`], and [`BudgetedTable`],
//! admitting growth against [`Gate`] and reserving fallibly so out-of-budget or OOM allocations
//! stop cleanly with [`crate::Stop::Memory`] rather than aborting the process.

use hashbrown::HashTable;

use crate::error::{Fault, R};

#[cfg(all(test, target_os = "linux"))]
pub use warpspec_tlc_value::memory::held;
pub use warpspec_tlc_value::memory::{
    BudgetedDeque, BudgetedVec, Gate, Growth, MemoryLimit, ReserveFailed,
};

/// A `hashbrown::HashTable<T>` wrapper whose every capacity growth is admitted against a
/// [`Gate`] and reserved fallibly with `try_reserve`, preventing OOM aborts.
pub struct BudgetedTable<T> {
    inner: HashTable<T>,
}

impl<T> Default for BudgetedTable<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> BudgetedTable<T> {
    #[inline]
    pub fn new() -> Self {
        Self {
            inner: HashTable::new(),
        }
    }

    #[cfg(test)]
    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[cfg(test)]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[cfg(test)]
    #[inline]
    pub fn capacity(&self) -> usize {
        self.inner.capacity()
    }

    /// Projected byte growth if `additional` entries are reserved now, or `0` if spare
    /// capacity already suffices. A hash table's buckets are a power of two (an eighth left
    /// empty), each bucket holding an entry and a 1-byte control tag.
    #[inline]
    pub fn projected_growth(&self, additional: usize) -> u64 {
        let len = self.inner.len();
        let cap = self.inner.capacity();
        if len.saturating_add(additional) <= cap {
            return 0;
        }
        let buckets = (cap.max(len.saturating_add(additional)).saturating_mul(2) + 1) * 8 / 7;
        (buckets
            .next_power_of_two()
            .saturating_mul(size_of::<T>() + 1)) as u64
    }

    /// Reserves room for `additional` more entries, admitting any growth through `gate`.
    pub fn reserve(
        &mut self,
        additional: usize,
        hasher: impl Fn(&T) -> u64,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        let growth = self.projected_growth(additional);
        if growth == 0 {
            return Ok(());
        }
        if let Some(g) = gate {
            g.admit(growth, label)?;
        }
        let old_cap = self.inner.capacity();
        self.inner.try_reserve(additional, hasher).map_err(|_| {
            let why = format!("allocating {} MiB for a hash table failed", growth >> 20);
            match gate {
                Some(g) => g.refuse(why),
                None => Fault::Unsupported(why),
            }
        })?;
        if let Some(g) = gate {
            let new_cap = self.inner.capacity();
            let delta = (new_cap.saturating_sub(old_cap) as u64)
                .saturating_mul((size_of::<T>() + 1) as u64);
            g.record_growth(delta);
        }
        Ok(())
    }

    /// Fallibly reserves room for `additional` entries after the caller has already admitted
    /// combined growth against `gate`.
    #[inline]
    pub fn try_reserve_admitted(
        &mut self,
        additional: usize,
        hasher: impl Fn(&T) -> u64,
        gate: &Gate,
    ) -> Result<(), ReserveFailed> {
        let old_cap = self.inner.capacity();
        self.inner
            .try_reserve(additional, hasher)
            .map_err(|_| ReserveFailed)?;
        let new_cap = self.inner.capacity();
        if new_cap > old_cap {
            let delta = ((new_cap - old_cap) as u64).saturating_mul((size_of::<T>() + 1) as u64);
            gate.record_growth(delta);
        }
        Ok(())
    }

    #[inline]
    pub fn find(&self, hash: u64, eq: impl FnMut(&T) -> bool) -> Option<&T> {
        self.inner.find(hash, eq)
    }

    #[inline]
    pub fn insert_unique(&mut self, hash: u64, value: T, hasher: impl Fn(&T) -> u64) {
        self.inner.insert_unique(hash, value, hasher);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budgeted_table_stops_cleanly_at_byte_cap() {
        let gate = Gate::with_byte_cap(MemoryLimit::default(), 512);
        let mut table: BudgetedTable<u64> = BudgetedTable::new();
        let mut stopped = false;
        for i in 0..1000u64 {
            if table
                .reserve(1, |&x| x, Some(&gate), || format!("{i} entries"))
                .is_err()
            {
                stopped = true;
                break;
            }
            table.insert_unique(i, i, |&x| x);
        }
        assert!(
            stopped,
            "BudgetedTable must stop once growth passes byte_cap"
        );
        assert!(!table.is_empty() && table.len() <= table.capacity());
        assert!(gate.stopped().is_some());
    }

    #[test]
    fn budgeted_vec_and_table_share_one_gate_budget() {
        let gate = Gate::with_byte_cap(MemoryLimit::default(), 512);
        let mut vec: BudgetedVec<u64> = BudgetedVec::new();
        let mut table: BudgetedTable<u64> = BudgetedTable::new();
        let mut stopped = false;
        for i in 0..200u64 {
            if vec
                .push(i, Some(&gate), || "nodes".into())
                .and_then(|()| table.reserve(1, |&x| x, Some(&gate), || "seen".into()))
                .is_err()
            {
                stopped = true;
                break;
            }
            table.insert_unique(i, i, |&x| x);
        }
        assert!(stopped);
        let why = gate.stopped().expect("stopped reason recorded");
        assert!(why.contains("budget"), "{why}");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_process_reads_what_it_holds() {
        let before = held().expect("/proc/self/status names VmSize and VmRSS");
        assert!(before.resident > 0 && before.address_space >= Some(before.resident));
        // touching 64 MiB grows the resident set by about that much
        let block = vec![1u8; 64 << 20];
        let after = held().expect("still readable");
        assert!(block.iter().all(|&b| b == 1));
        assert!(
            after.resident >= before.resident + (48 << 20),
            "{before:?} -> {after:?}"
        );
    }
}
