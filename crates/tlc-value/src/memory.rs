//! Memory admission gate and budgeted heap containers (`BudgetedVec`, `BudgetedString`).
//!
//! [`Gate`] bounds process memory (address space and resident-set growth on Linux, plus an
//! optional explicit byte cap for deterministic budgeted-container accounting) so that a search
//! or value construction that would exceed its memory budget stops cleanly with a memory fault
//! (`Fault::Unsupported`, reported as `Stop::Memory`) before an allocation fails and aborts.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, VecDeque};
use std::fmt;
#[cfg(target_os = "linux")]
use std::fs::File;
#[cfg(target_os = "linux")]
use std::io::{ErrorKind, Read};
use std::ops::{Deref, DerefMut, Index, IndexMut};

use warpspec_value::error::{Fault, R};

/// Inserts `(key, val)` into `map`, admitting worst-case hashbrown bucket-table resize growth
/// through `memory` before calling fallible `try_reserve(1)`, and recording actual growth
pub fn admit_hashmap_insert<K, V>(
    map: &mut HashMap<K, V>,
    key: K,
    val: V,
    memory: &Gate,
    what: impl FnOnce() -> String,
) -> R<()>
where
    K: Eq + std::hash::Hash,
{
    let old_cap = map.capacity();
    let entry_bytes = std::mem::size_of::<(K, V)>() + 8;
    if map.len() >= old_cap {
        // hashbrown capacities follow `2^k - 1` (0, 3, 7, 15, ...), so growing past `old_cap`
        // adds `old_cap + 1` slots (at least 4 from empty)
        let worst_delta = old_cap.saturating_add(1).max(4);
        let delta = worst_delta.saturating_mul(entry_bytes) as u64;
        memory.admit_batched(delta, what)?;
    }
    map.try_reserve(1)
        .map_err(|_| Fault::unsupported("hash table allocation failed"))?;
    let new_cap = map.capacity();
    if new_cap > old_cap {
        let actual_delta = (new_cap - old_cap).saturating_mul(entry_bytes) as u64;
        memory.record_growth(actual_delta);
    }
    map.insert(key, val);
    Ok(())
}

/// Growth below which value-construction admissions trust the eighth of each limit kept free
/// rather than read what the process holds, and the most growth [`Gate::admit_batched`] admits
/// between two such readings
pub const ADMIT_FROM: u64 = 1 << 20;

/// The memory a search may hold, checked against what the process holds as the search keeps
/// states and as evaluation builds large values (on Linux; elsewhere the search has no OS memory
/// bound), so that a search too large for it stops before an allocation fails and aborts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoryLimit {
    /// The most address space the process may hold, as `RLIMIT_AS` (`ulimit -v`) caps it.
    pub address_space: Option<u64>,
    /// The most resident memory the search may add to what the process held as it started.
    pub resident_growth: Option<u64>,
}

impl MemoryLimit {
    /// The process address-space limit shared by generation and search
    pub fn process() -> Self {
        Self {
            address_space: address_space_limit(),
            resident_growth: None,
        }
    }

    /// The growth at which a batch of small admissions takes a reading: [`ADMIT_FROM`], or
    /// less where that would pass the eighth of a limit kept free, so what no reading has seen
    /// yet always fits in that eighth
    fn batch(&self) -> u64 {
        [self.address_space, self.resident_growth]
            .into_iter()
            .flatten()
            .fold(ADMIT_FROM, |batch, max| batch.min(max / 8))
    }
}

#[cfg(unix)]
fn address_space_limit() -> Option<u64> {
    let mut lim = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: getrlimit writes the limit into the rlimit it is given
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut lim) } != 0 {
        return None;
    }
    (lim.rlim_cur != libc::RLIM_INFINITY).then_some(lim.rlim_cur)
}

#[cfg(not(unix))]
fn address_space_limit() -> Option<u64> {
    None
}

/// When an admission reads what the process holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reading {
    /// At once
    Now,
    /// Once the growth admitted since the last reading comes to a whole batch
    Batched,
}

/// The one owner of a check's memory admission: what the check may hold, and why it stopped
/// short of it, which every later admission repeats so evaluation that swallows the fault still
/// unwinds and the check reports `Stop::Memory`.
#[derive(Debug)]
pub struct Gate {
    limit: MemoryLimit,
    /// What the process held in its resident set as the check started.
    resident_base: u64,
    /// Optional explicit byte budget for budgeted containers (used for deterministic OOM-stop
    /// testing and explicit container accounting).
    byte_cap: Option<u64>,
    tracked_bytes: Cell<u64>,
    /// The growth at which batched admissions take a reading, as [`MemoryLimit::batch`] sets it
    batch: u64,
    /// Growth admitted since the last reading, always less than `batch`
    unread: Cell<u64>,
    /// How many admissions read what the process holds
    readings: Cell<u64>,
    stopped: RefCell<Option<String>>,
}

impl Gate {
    pub fn new(limit: MemoryLimit) -> Self {
        let resident_base = match limit == MemoryLimit::default() {
            true => 0,
            false => held().map_or(0, |h| h.resident),
        };
        Gate {
            limit,
            resident_base,
            byte_cap: None,
            tracked_bytes: Cell::new(0),
            batch: limit.batch(),
            unread: Cell::new(0),
            readings: Cell::new(0),
            stopped: RefCell::new(None),
        }
    }

    /// Creates a gate enforcing an explicit byte budget on budgeted container allocations
    /// (in addition to any OS limits in `limit`).
    pub fn with_byte_cap(limit: MemoryLimit, cap: u64) -> Self {
        let mut g = Self::new(limit);
        g.byte_cap = Some(cap);
        g
    }

    /// Whether this gate enforces any memory limit or byte cap.
    #[inline]
    pub fn is_bounded(&self) -> bool {
        self.limit != MemoryLimit::default() || self.byte_cap.is_some()
    }

    /// Why the check stopped short of the memory it may hold, if it did.
    pub fn stopped(&self) -> Option<String> {
        self.stopped.borrow().clone()
    }

    /// How many admissions so far read what the process holds, each a system call
    #[inline]
    pub fn readings(&self) -> u64 {
        self.readings.get()
    }

    /// Bytes currently accounted for via [`Gate::record_growth`].
    #[inline]
    pub fn tracked_bytes(&self) -> u64 {
        self.tracked_bytes.get()
    }

    /// Admits `growth` more bytes, or stops where the process, holding them too, would come
    /// within an eighth of the memory the check may hold (or exceed an explicit `byte_cap`).
    /// `held_by` describes what holds the memory for the stop message.
    ///
    /// This reads what the process holds on every call, so it also bounds memory nothing
    /// admitted. A caller admitting small growths often wants [`Gate::admit_batched`]
    pub fn admit(&self, growth: u64, held_by: impl FnOnce() -> String) -> R<()> {
        self.admit_reading(Reading::Now, growth, held_by)
    }

    /// Admits `growth` more bytes as [`Gate::admit`] does, but reads what the process holds only
    /// once the growth admitted since the last reading reaches [`ADMIT_FROM`], or an eighth of
    /// the smallest limit where that is less. An explicit `byte_cap` is still checked on every
    /// call
    #[inline]
    pub fn admit_batched(&self, growth: u64, held_by: impl FnOnce() -> String) -> R<()> {
        self.admit_reading(Reading::Batched, growth, held_by)
    }

    /// Admits `growth` bytes as [`Gate::admit_batched`] does and records them against an
    /// explicit `byte_cap`, for memory held outside the budgeted containers
    #[inline]
    pub fn charge(&self, growth: u64, held_by: impl FnOnce() -> String) -> R<()> {
        self.admit_batched(growth, held_by)?;
        self.record_growth(growth);
        Ok(())
    }

    fn admit_reading(
        &self,
        reading: Reading,
        growth: u64,
        held_by: impl FnOnce() -> String,
    ) -> R<()> {
        if let Some(why) = &*self.stopped.borrow() {
            return Err(Fault::Unsupported(why.clone()));
        }
        if let Some(cap) = self.byte_cap
            && self.tracked_bytes.get().saturating_add(growth) > cap
        {
            return Err(self.refuse(format!(
                "budgeted container allocation of {} bytes would exceed the {} byte budget, with {}",
                self.tracked_bytes.get().saturating_add(growth),
                cap,
                held_by()
            )));
        }
        if self.limit == MemoryLimit::default() {
            return Ok(());
        }
        let unread = self.unread.get().saturating_add(growth);
        if reading == Reading::Batched && unread < self.batch {
            self.unread.set(unread);
            return Ok(());
        }
        self.unread.set(0);
        self.readings.set(self.readings.get() + 1);
        let Some(held) = held() else {
            return Ok(());
        };
        let near = |used: u64, max: u64| used.saturating_add(growth) > max - max / 8;
        let mib = |b: u64| b >> 20;
        if let Some(max) = self.limit.address_space
            && near(held.address_space, max)
        {
            return Err(self.refuse(format!(
                "the process held {} MiB of address space, near its limit of {} MiB, with {}",
                mib(held.address_space),
                mib(max),
                held_by()
            )));
        }
        let grown = held.resident.saturating_sub(self.resident_base);
        if let Some(max) = self.limit.resident_growth
            && near(grown, max)
        {
            return Err(self.refuse(format!(
                "the search held {} MiB more resident memory than it started with, near the \
                 {} MiB it may add, with {}",
                mib(grown),
                mib(max),
                held_by()
            )));
        }
        Ok(())
    }

    /// Admits `growth` bytes only when either `growth >= ADMIT_FROM` or an explicit `byte_cap`
    /// is configured, so tiny transient value allocations read nothing from the system.
    #[inline]
    pub fn admit_value_growth(&self, growth: u64, held_by: impl FnOnce() -> String) -> R<()> {
        if growth >= ADMIT_FROM || self.byte_cap.is_some() || self.stopped.borrow().is_some() {
            // a batch is never past `ADMIT_FROM`, so growth that large is still read at once,
            // while a byte cap alone asks for no reading
            self.admit_batched(growth, held_by)
        } else {
            Ok(())
        }
    }

    /// Records `delta` newly reserved bytes against `tracked_bytes` (only relevant when
    /// `byte_cap` is active).
    #[inline]
    pub fn record_growth(&self, delta: u64) {
        if self.byte_cap.is_some() {
            self.tracked_bytes
                .set(self.tracked_bytes.get().saturating_add(delta));
        }
    }

    /// Stops the check for `why`, such as an allocation that failed, keeping the first reason.
    pub fn refuse(&self, why: String) -> Fault {
        let mut stopped = self.stopped.borrow_mut();
        Fault::Unsupported(stopped.get_or_insert(why).clone())
    }
}

/// Bytes the process holds now.
#[derive(Clone, Copy, Debug)]
pub struct Held {
    /// Its address space, which an address-space limit (`RLIMIT_AS`, `ulimit -v`) caps.
    pub address_space: u64,
    /// Its resident set.
    pub resident: u64,
}

#[cfg(target_os = "linux")]
impl Held {
    /// What a whole `/proc/<pid>/statm` line says, in pages of `page` bytes: its first two
    /// fields, `size` and `resident`, are the kernel counters `/proc/<pid>/status` prints as
    /// `VmSize` and `VmRSS`
    fn from_statm(line: &[u8], page: u64) -> Option<Self> {
        let line = std::str::from_utf8(line).ok()?.strip_suffix('\n')?;
        let mut fields = line.split_ascii_whitespace();
        let mut bytes = || fields.next()?.parse::<u64>().ok()?.checked_mul(page);
        Some(Held {
            address_space: bytes()?,
            resident: bytes()?,
        })
    }
}

/// What the process holds now, from `/proc/self/statm`, read without allocating
#[cfg(target_os = "linux")]
pub fn held() -> Option<Held> {
    // SAFETY: sysconf only reads a system constant
    let page = u64::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).ok()?;
    let mut file = File::open("/proc/self/statm").ok()?;
    // seven numbers of at most 20 digits, each with a separator, always fit
    let mut buf = [0u8; 256];
    let mut len = 0;
    while !buf[..len].ends_with(b"\n") {
        match file.read(&mut buf[len..]) {
            Ok(0) => return None,
            Ok(n) => len += n,
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    Held::from_statm(&buf[..len], page)
}

/// Unknown on other systems, where a search runs with no OS memory bound.
#[cfg(not(target_os = "linux"))]
pub fn held() -> Option<Held> {
    None
}

/// Returned when a fallible `try_reserve` fails after memory admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReserveFailed;

/// A `Vec<T>` wrapper whose every capacity growth goes through a memory [`Gate`] and fallible
/// `try_reserve`, so out-of-budget or OOM allocations stop cleanly with `Fault::Unsupported`
/// instead of aborting the process.
pub struct BudgetedVec<T> {
    inner: Vec<T>,
}

impl<T> Default for BudgetedVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Clone> Clone for BudgetedVec<T> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for BudgetedVec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.inner.fmt(f)
    }
}

impl<T: PartialEq> PartialEq for BudgetedVec<T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner == other.inner
    }
}

impl<T: Eq> Eq for BudgetedVec<T> {}

impl<T> BudgetedVec<T> {
    /// An empty budgeted vector with zero initial allocation.
    #[inline]
    pub const fn new() -> Self {
        Self { inner: Vec::new() }
    }

    /// Wraps an existing `Vec<T>` (for small fixed-size initial seeds such as `vec![0]`).
    #[inline]
    pub fn from_vec(inner: Vec<T>) -> Self {
        Self { inner }
    }

    /// Creates an empty vector with exact capacity `n`, admitting the allocation through `gate`.
    pub fn with_capacity(n: usize, gate: Option<&Gate>, label: impl FnOnce() -> String) -> R<Self> {
        if n == 0 {
            return Ok(Self::new());
        }
        let bytes = (n as u64).saturating_mul(size_of::<T>() as u64);
        if let Some(g) = gate {
            g.admit_batched(bytes, label)?;
        }
        let mut inner = Vec::new();
        inner.try_reserve_exact(n).map_err(|_| {
            let why = format!("allocating {} MiB for a container failed", bytes >> 20);
            match gate {
                Some(g) => g.refuse(why),
                None => Fault::Unsupported(why),
            }
        })?;
        if let Some(g) = gate {
            g.record_growth(bytes);
        }
        Ok(Self { inner })
    }

    /// Returns the projected byte growth if `additional` elements were reserved now, or `0` if
    /// existing spare capacity already suffices.
    #[inline]
    pub fn projected_growth(&self, additional: usize) -> u64 {
        let needed = self.inner.len().saturating_add(additional);
        if needed <= self.inner.capacity() {
            return 0;
        }
        let want = self.inner.capacity().max(needed).max(4).saturating_mul(2);
        (want as u64).saturating_mul(size_of::<T>() as u64)
    }

    /// Ensures room for `additional` more elements, admitting any growth through `gate` and
    /// using fallible `try_reserve`.
    #[inline]
    pub fn reserve(
        &mut self,
        additional: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        if self.inner.capacity() - self.inner.len() >= additional {
            return Ok(());
        }
        self.reserve_slow(additional, gate, label)
    }

    #[cold]
    fn reserve_slow(
        &mut self,
        additional: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        let old_cap = self.inner.capacity();
        let needed = self.inner.len().saturating_add(additional);
        let want = old_cap.saturating_mul(2).max(needed).max(8);
        let growth = (want as u64).saturating_mul(size_of::<T>() as u64);
        if let Some(g) = gate {
            g.admit_batched(growth, label)?;
        }
        self.inner.try_reserve(additional).map_err(|_| {
            let why = format!("allocating {} MiB for a container failed", growth >> 20);
            match gate {
                Some(g) => g.refuse(why),
                None => Fault::Unsupported(why),
            }
        })?;
        if let Some(g) = gate {
            let new_cap = self.inner.capacity();
            let delta =
                (new_cap.saturating_sub(old_cap) as u64).saturating_mul(size_of::<T>() as u64);
            g.record_growth(delta);
        }
        Ok(())
    }

    /// Pushes `value`, admitting any capacity growth through `gate`.
    #[inline]
    pub fn push(&mut self, value: T, gate: Option<&Gate>, label: impl FnOnce() -> String) -> R<()> {
        if self.inner.len() == self.inner.capacity() {
            self.reserve_slow(1, gate, label)?;
        }
        self.inner.push(value);
        Ok(())
    }

    /// Pushes `value` without re-checking the gate (for callers that already reserved capacity
    /// via [`BudgetedVec::reserve`]).
    #[inline]
    pub fn push_within_capacity(&mut self, value: T) {
        debug_assert!(self.inner.len() < self.inner.capacity());
        self.inner.push(value);
    }

    /// Resizes the vector to `new_len`, filling new slots with `value`, admitting any growth.
    pub fn resize(
        &mut self,
        new_len: usize,
        value: T,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()>
    where
        T: Clone,
    {
        if new_len > self.inner.len() {
            self.reserve(new_len - self.inner.len(), gate, label)?;
        }
        self.inner.resize(new_len, value);
        Ok(())
    }

    /// Move owned elements into this vector after admitting the complete growth
    pub fn append(&mut self, values: Vec<T>, gate: &Gate, label: impl FnOnce() -> String) -> R<()> {
        self.reserve(values.len(), Some(gate), label)?;
        self.inner.extend(values);
        Ok(())
    }

    /// Extends from `slice`, admitting any growth.
    pub fn extend_from_slice(
        &mut self,
        slice: &[T],
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()>
    where
        T: Clone,
    {
        self.reserve(slice.len(), gate, label)?;
        self.inner.extend_from_slice(slice);
        Ok(())
    }

    /// Reserves `additional` elements directly with fallible `try_reserve` without re-calling
    /// `gate.admit` (for batch-admitted callers that already admitted combined table growth).
    #[inline]
    pub fn try_reserve_admitted(
        &mut self,
        additional: usize,
        gate: &Gate,
    ) -> Result<(), ReserveFailed> {
        let old_cap = self.inner.capacity();
        self.inner
            .try_reserve(additional)
            .map_err(|_| ReserveFailed)?;
        let new_cap = self.inner.capacity();
        if new_cap > old_cap {
            let delta = (new_cap - old_cap) as u64 * size_of::<T>() as u64;
            gate.record_growth(delta);
        }
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.inner.capacity()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.inner.clear();
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.inner.pop()
    }

    #[inline]
    pub fn drain<R2: std::ops::RangeBounds<usize>>(&mut self, range: R2) -> std::vec::Drain<'_, T> {
        self.inner.drain(range)
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.inner
    }

    #[inline]
    pub fn dedup_by_key<F, K>(&mut self, key: F)
    where
        F: FnMut(&mut T) -> K,
        K: PartialEq,
    {
        self.inner.dedup_by_key(key);
    }

    /// Stably sorts the vector by key using only budgeted, fallible scratch buffers (no
    /// infallible stdlib sort allocation): small slices sort in-place by insertion sort, and
    /// larger slices stably merge-sort an index array through [`BudgetedVec`] and apply the
    /// permutation in place.
    pub fn sort_by_key_budgeted<K, F>(
        &mut self,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
        mut f: F,
    ) -> R<()>
    where
        F: FnMut(&T) -> K,
        K: Ord,
    {
        let n = self.inner.len();
        if n <= 1 || self.inner.windows(2).all(|w| f(&w[0]) <= f(&w[1])) {
            return Ok(());
        }
        if n <= 16 {
            for i in 1..n {
                let mut j = i;
                while j > 0 && f(&self.inner[j - 1]) > f(&self.inner[j]) {
                    self.inner.swap(j - 1, j);
                    j -= 1;
                }
            }
            return Ok(());
        }
        // Build index + scratch arrays fallibly through `BudgetedVec`.
        let label_text = label();
        let mut idx: BudgetedVec<usize> =
            BudgetedVec::with_capacity(n, gate, || label_text.clone())?;
        let mut buf: BudgetedVec<usize> =
            BudgetedVec::with_capacity(n, gate, || label_text.clone())?;
        for i in 0..n {
            idx.push_within_capacity(i);
            buf.push_within_capacity(i);
        }
        // Bottom-up stable merge sort on `idx`, breaking ties by original index.
        let mut width = 1usize;
        while width < n {
            let mut left = 0usize;
            while left < n {
                let mid = (left + width).min(n);
                let right = (mid + width).min(n);
                let (mut i, mut j, mut k) = (left, mid, left);
                while i < mid && j < right {
                    if f(&self.inner[idx[i]]) <= f(&self.inner[idx[j]]) {
                        buf[k] = idx[i];
                        i += 1;
                    } else {
                        buf[k] = idx[j];
                        j += 1;
                    }
                    k += 1;
                }
                while i < mid {
                    buf[k] = idx[i];
                    i += 1;
                    k += 1;
                }
                while j < right {
                    buf[k] = idx[j];
                    j += 1;
                    k += 1;
                }
                left = right;
            }
            idx.as_mut_slice().copy_from_slice(buf.as_slice());
            width *= 2;
        }
        drop(buf);
        // Apply permutation `idx` in place (pos i receives element originally at idx[i]).
        for i in 0..n {
            let mut cur = i;
            while idx[cur] != cur {
                let next = idx[cur];
                if next == i {
                    idx[cur] = cur;
                    break;
                }
                self.inner.swap(cur, next);
                idx[cur] = cur;
                cur = next;
            }
        }
        Ok(())
    }

    #[inline]
    pub fn into_inner(self) -> Vec<T> {
        self.inner
    }
}

impl<T> Deref for BudgetedVec<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        &self.inner
    }
}

impl<T> DerefMut for BudgetedVec<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.inner
    }
}

impl<T, I: std::slice::SliceIndex<[T]>> Index<I> for BudgetedVec<T> {
    type Output = I::Output;

    #[inline]
    fn index(&self, index: I) -> &Self::Output {
        &self.inner[index]
    }
}

impl<T, I: std::slice::SliceIndex<[T]>> IndexMut<I> for BudgetedVec<T> {
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        &mut self.inner[index]
    }
}

impl<'a, T> IntoIterator for &'a BudgetedVec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.inner.iter()
    }
}

impl<'a, T> IntoIterator for &'a mut BudgetedVec<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.inner.iter_mut()
    }
}

impl<T> IntoIterator for BudgetedVec<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.inner.into_iter()
    }
}

/// A `VecDeque<T>` wrapper whose capacity growths go through a memory [`Gate`] and fallible
/// `try_reserve`, keeping frontier memory bounded without retaining popped items.
pub struct BudgetedDeque<T> {
    inner: VecDeque<T>,
}

impl<T> Default for BudgetedDeque<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> BudgetedDeque<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            inner: VecDeque::new(),
        }
    }

    #[inline]
    pub fn push_back(
        &mut self,
        value: T,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        if self.inner.len() == self.inner.capacity() {
            self.grow_one(gate, label)?;
        }
        self.inner.push_back(value);
        Ok(())
    }

    #[inline]
    pub fn push_front(
        &mut self,
        value: T,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        if self.inner.len() == self.inner.capacity() {
            self.grow_one(gate, label)?;
        }
        self.inner.push_front(value);
        Ok(())
    }

    #[cold]
    fn grow_one(&mut self, gate: Option<&Gate>, label: impl FnOnce() -> String) -> R<()> {
        let old_cap = self.inner.capacity();
        let want = old_cap.saturating_mul(2).max(8);
        let growth = (want as u64).saturating_mul(size_of::<T>() as u64);
        if let Some(g) = gate {
            g.admit_batched(growth, label)?;
        }
        self.inner.try_reserve(1).map_err(|_| {
            let why = format!("allocating {} MiB for a queue failed", growth >> 20);
            match gate {
                Some(g) => g.refuse(why),
                None => Fault::Unsupported(why),
            }
        })?;
        if let Some(g) = gate {
            let new_cap = self.inner.capacity();
            let delta =
                (new_cap.saturating_sub(old_cap) as u64).saturating_mul(size_of::<T>() as u64);
            g.record_growth(delta);
        }
        Ok(())
    }

    #[inline]
    pub fn pop_front(&mut self) -> Option<T> {
        self.inner.pop_front()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }
}

/// A `String` wrapper whose capacity growths go through a memory [`Gate`] and fallible
/// `try_reserve_exact`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BudgetedString {
    inner: String,
}

impl BudgetedString {
    #[inline]
    pub const fn new() -> Self {
        Self {
            inner: String::new(),
        }
    }

    /// Reserves room for `n` more bytes, admitting any capacity growth through `gate`.
    pub fn reserve(
        &mut self,
        n: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        if self.inner.capacity() - self.inner.len() >= n {
            return Ok(());
        }
        let old_cap = self.inner.capacity();
        let want = old_cap
            .saturating_mul(2)
            .max(self.inner.len().saturating_add(n));
        if let Some(g) = gate {
            g.admit_value_growth(want as u64, label)?;
        }
        self.inner
            .try_reserve_exact(want - self.inner.len())
            .map_err(|_| {
                let why = format!("allocating {} MiB for a string failed", (want as u64) >> 20);
                match gate {
                    Some(g) => g.refuse(why),
                    None => Fault::Unsupported(why),
                }
            })?;
        if let Some(g) = gate {
            let new_cap = self.inner.capacity();
            g.record_growth(new_cap.saturating_sub(old_cap) as u64);
        }
        Ok(())
    }

    pub fn push_str(
        &mut self,
        s: &str,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        self.reserve(s.len(), gate, label)?;
        self.inner.push_str(s);
        Ok(())
    }

    #[inline]
    pub fn into_inner(self) -> String {
        self.inner
    }
}

impl Deref for BudgetedString {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        &self.inner
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budgeted_vec_stops_cleanly_at_byte_cap() {
        let gate = Gate::with_byte_cap(MemoryLimit::default(), 256);
        let mut v: BudgetedVec<u64> = BudgetedVec::new();
        let mut stopped = false;
        for i in 0..1000u64 {
            if v.push(i, Some(&gate), || format!("{i} items")).is_err() {
                stopped = true;
                break;
            }
        }
        assert!(stopped, "BudgetedVec must stop once growth passes byte_cap");
        assert!(gate.stopped().is_some());
    }

    #[test]
    fn budgeted_string_stops_cleanly_at_byte_cap() {
        let gate = Gate::with_byte_cap(MemoryLimit::default(), 64);
        let mut s = BudgetedString::new();
        assert!(s.push_str("hello", Some(&gate), || "str".into()).is_ok());
        assert!(
            s.push_str(&"x".repeat(128), Some(&gate), || "str".into())
                .is_err()
        );
        assert!(gate.stopped().is_some());
    }

    #[test]
    fn budgeted_stable_sort_preserves_order_and_respects_cap() {
        // Stability across >16 elements (exercises the budgeted index merge sort).
        let mut v: BudgetedVec<(u32, u32)> =
            BudgetedVec::from_vec((0..64u32).map(|i| ((i * 13) % 7, i)).collect());
        v.sort_by_key_budgeted(None, || "sort".into(), |&(k, _)| k)
            .unwrap();
        assert!(
            v.windows(2)
                .all(|w| w[0].0 < w[1].0 || (w[0].0 == w[1].0 && w[0].1 < w[1].1))
        );

        // Tight byte cap stops cleanly before allocating sort scratch.
        let gate = Gate::with_byte_cap(MemoryLimit::default(), 64);
        let mut big: BudgetedVec<u32> = BudgetedVec::from_vec((0..64u32).rev().collect());
        assert!(
            big.sort_by_key_budgeted(Some(&gate), || "sort".into(), |&x| x)
                .is_err()
        );
        assert!(gate.stopped().is_some());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_process_reads_what_it_holds() {
        let before = held().expect("/proc/self/statm gives the size and resident set");
        assert!(before.resident > 0 && before.address_space >= before.resident);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn statm_gives_the_bytes_status_prints() {
        // a process whose /proc status read `VmSize: 17652 kB` and `VmRSS: 8180 kB`
        let held = Held::from_statm(b"4413 2045 1729 1232 0 106 0\n", 4096).unwrap();
        assert_eq!(
            (held.address_space, held.resident),
            (17652 * 1024, 8180 * 1024)
        );
        for line in [&b"4413 20"[..], b"4413\n", b"4413 x 1729\n", b"\n"] {
            assert!(Held::from_statm(line, 4096).is_none(), "{line:?}");
        }
    }

    /// A limit no test process comes near
    const AMPLE: MemoryLimit = MemoryLimit {
        address_space: None,
        resident_growth: Some(1 << 40),
    };

    #[test]
    fn small_growths_share_a_reading_per_batch() {
        let gate = Gate::new(AMPLE);
        // 100,000 growths of 64 bytes are 6.1 MiB
        for _ in 0..100_000 {
            gate.admit_batched(64, || "pairs".into()).unwrap();
        }
        assert_eq!(gate.readings(), 6);
        // a growth of a whole batch is read at once, as is every plain admission
        gate.admit_batched(ADMIT_FROM, || "a table".into()).unwrap();
        assert_eq!(gate.readings(), 7);
        gate.admit(0, || "a state being evaluated".into()).unwrap();
        assert_eq!(gate.readings(), 8);
        gate.admit_value_growth(ADMIT_FROM, || "a value".into())
            .unwrap();
        assert_eq!(gate.readings(), 9);
    }

    #[test]
    fn a_batch_never_hides_growth_past_a_byte_cap() {
        let gate = Gate::with_byte_cap(AMPLE, 64 * 1000);
        for _ in 0..1000 {
            gate.charge(64, || "pairs".into()).unwrap();
        }
        assert_eq!((gate.tracked_bytes(), gate.readings()), (64_000, 0));
        assert!(gate.charge(1, || "pairs".into()).is_err());
        assert_eq!(gate.tracked_bytes(), 64_000);
        assert!(gate.stopped().is_some());
        // a value's growth is checked against the cap too, without a reading of its own
        let gate = Gate::with_byte_cap(AMPLE, 64);
        gate.admit_value_growth(64, || "a value".into()).unwrap();
        assert!(gate.admit_value_growth(65, || "a value".into()).is_err());
        assert_eq!(gate.readings(), 0);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_batch_fits_in_the_eighth_a_small_limit_keeps_free() {
        // the process holds far more than 64 KiB, so the first reading stops it
        let gate = Gate::new(MemoryLimit {
            address_space: Some(64 << 10),
            resident_growth: None,
        });
        let admitted = (0..1000)
            .take_while(|_| gate.admit_batched(64, || "pairs".into()).is_ok())
            .count();
        assert_eq!((admitted, gate.readings()), (127, 1));
        assert!(gate.stopped().unwrap().contains("address space"));
    }
}
