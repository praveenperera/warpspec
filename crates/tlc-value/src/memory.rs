//! Memory admission gate and budgeted heap containers (`BudgetedVec`, `BudgetedDeque`).
//!
//! A budgeted container owns the `Reservation` of its current allocation. Only `Gate::reserve`
//! admits one, `Reserved::grow` is the one place an allocation grows, and dropping the container
//! gives the bytes back.
//!
//! [`Gate`] bounds process memory (the growth of what the process holds, its address space on
//! Linux, plus an optional explicit byte cap for deterministic budgeted-container accounting) so that a search
//! or value construction that would exceed its memory budget stops cleanly with a memory fault
//! (`Fault::Unsupported`, reported as `Stop::Memory`) before an allocation fails and aborts.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, TryReserveError, VecDeque};
use std::fmt;
#[cfg(target_os = "linux")]
use std::fs::File;
#[cfg(target_os = "linux")]
use std::io::{ErrorKind, Read};
use std::ops::{Deref, DerefMut, Index, IndexMut};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use warpspec_value::error::{Fault, R};

/// Inserts `(key, val)` into `map`, admitting the whole table a resize allocates, since the old
/// one lives until the entries have moved. The map's bytes stay charged for the gate's life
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
    // hashbrown keeps an eighth of its power-of-two buckets free (3, 7, 14, 28, ... entries),
    // and each bucket holds an entry and a control byte
    let buckets = |capacity: usize| match capacity {
        0 => 0,
        n => n.next_power_of_two(),
    };
    let bytes = |buckets: usize| bytes_of::<(K, V)>(buckets).saturating_add(buckets as u64);
    let old = buckets(map.capacity());
    if map.len() == map.capacity() {
        let table = bytes(old.saturating_mul(2).max(4));
        memory.admit_batched(table, what)?;
        map.try_reserve(1)
            .map_err(|_| failed(Some(memory), table, "hash table"))?;
        memory.record_growth(bytes(buckets(map.capacity())).saturating_sub(bytes(old)));
    }
    map.insert(key, val);
    Ok(())
}

/// The bytes `n` values of `T` take
fn bytes_of<T>(n: usize) -> u64 {
    (n as u64).saturating_mul(size_of::<T>() as u64)
}

/// Stops the check where the allocator refused `bytes` the gate admitted
fn failed(gate: Option<&Gate>, bytes: u64, what: &str) -> Fault {
    let why = format!("allocating {} MiB for a {what} failed", bytes >> 20);
    match gate {
        Some(g) => g.refuse(why),
        None => Fault::Unsupported(why),
    }
}

/// Growth below which value-construction admissions trust the eighth of each limit kept free
/// rather than read what the process holds, and the most growth [`Gate::admit_batched`] admits
/// between two such readings
pub const ADMIT_FROM: u64 = 1 << 20;

/// The memory a search may hold, checked against what the process holds as the search keeps
/// states and as evaluation builds large values (see
/// [`held`]), so that a search too large for it stops before an allocation fails and aborts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoryLimit {
    /// The most address space the process may hold, as `RLIMIT_AS` (`ulimit -v`) caps it.
    pub address_space: Option<u64>,
    /// The most resident memory the search may add
    pub resident: Option<Growth>,
}

/// Resident memory a search may add to what the process held at one moment. Every gate under a
/// copy counts from that moment, so the threads of one search share it and none gets its own
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Growth {
    most: u64,
    from: u64,
}

impl Growth {
    /// `most` bytes on top of what the process holds now
    pub fn from_now(most: u64) -> Self {
        let from = held().map_or(0, |h| h.resident);
        Self { most, from }
    }

    /// The bytes it may add
    pub fn most(self) -> u64 {
        self.most
    }

    fn of(self, resident: u64) -> u64 {
        resident.saturating_sub(self.from)
    }

    /// Whichever of the two the process would reach first
    pub fn sooner(self, other: Self) -> Self {
        let end = |growth: Self| growth.from.saturating_add(growth.most);
        if end(other) < end(self) { other } else { self }
    }
}

impl MemoryLimit {
    /// The process address-space limit shared by generation and search
    pub fn process() -> Self {
        Self {
            address_space: address_space_limit(),
            resident: None,
        }
    }

    /// The growth at which a batch of small admissions takes a reading: [`ADMIT_FROM`], or
    /// less where that would pass the eighth of a limit kept free, so what no reading has seen
    /// yet always fits in that eighth
    fn batch(&self) -> u64 {
        [self.address_space, self.resident.map(Growth::most)]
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

/// What the containers of a check with a byte cap hold, shared with each of their charges
#[derive(Debug, Default)]
struct Ledger {
    held: AtomicU64,
    peak: AtomicU64,
}

impl Ledger {
    fn held(&self) -> u64 {
        self.held.load(Ordering::Relaxed)
    }

    fn add(&self, bytes: u64) {
        let before = self.held.fetch_add(bytes, Ordering::Relaxed);
        self.peak
            .fetch_max(before.saturating_add(bytes), Ordering::Relaxed);
    }
}

/// An explicit byte budget and what is charged to it
#[derive(Debug)]
struct ByteCap {
    max: u64,
    ledger: Arc<Ledger>,
}

/// Bytes charged to a ledger until dropped
#[derive(Debug)]
struct Charge {
    ledger: Arc<Ledger>,
    bytes: u64,
}

impl Charge {
    fn new(ledger: &Arc<Ledger>, bytes: u64) -> Self {
        ledger.add(bytes);
        Charge {
            ledger: Arc::clone(ledger),
            bytes,
        }
    }
}

impl Drop for Charge {
    fn drop(&mut self) {
        self.ledger.held.fetch_sub(self.bytes, Ordering::Relaxed);
    }
}

/// Proof that a gate admitted one allocation, whose bytes it gives back on drop. It carries a
/// charge only under a byte cap: the process limits read what the process really holds
#[derive(Debug)]
struct Reservation(Option<Charge>);

impl Reservation {
    /// For a container that has allocated nothing, or that no gate bounds
    const NONE: Self = Reservation(None);

    /// Charges `bytes` to the gate this reservation is charged to, with nothing left to refuse
    fn beside(&self, bytes: u64) -> Self {
        Reservation(
            self.0
                .as_ref()
                .map(|charge| Charge::new(&charge.ledger, bytes)),
        )
    }

    /// Leaves the bytes charged for the gate's life, for memory that outlives its container
    fn keep(mut self) {
        if let Some(charge) = &mut self.0 {
            charge.bytes = 0;
        }
    }
}

/// The one owner of a check's memory admission: what the check may hold, and why it stopped
/// short of it, which every later admission repeats so evaluation that swallows the fault still
/// unwinds and the check reports `Stop::Memory`.
#[derive(Debug)]
pub struct Gate {
    limit: Cell<MemoryLimit>,
    /// An explicit byte budget for the budgeted containers, for deterministic stops in tests
    byte_cap: Option<ByteCap>,
    /// The growth at which batched admissions take a reading, as [`MemoryLimit::batch`] sets it
    batch: Cell<u64>,
    /// Growth admitted since the last reading, always less than `batch`
    unread: Cell<u64>,
    /// How many admissions read what the process holds
    readings: Cell<u64>,
    stopped: RefCell<Option<String>>,
    /// What the process has added since [`Gate::watch`], if it was asked
    watched: Cell<Option<Watch>>,
    /// Whether an option states a limit, which a search that cannot read what the process
    /// holds could pass unseen
    stated: Cell<bool>,
    read: fn() -> Option<Held>,
}

/// Why a search with a stated limit stops where no reading shows whether it keeps to it
const UNREADABLE: &str = "the system does not tell how much memory the process holds, so the \
                          search cannot keep to the limit an option states";

/// Resident memory from one moment on
#[derive(Clone, Copy, Debug)]
struct Watch {
    from: u64,
    peak: u64,
}

impl Gate {
    pub fn new(limit: MemoryLimit) -> Self {
        Gate {
            limit: Cell::new(limit),
            byte_cap: None,
            batch: Cell::new(limit.batch()),
            unread: Cell::new(0),
            readings: Cell::new(0),
            stopped: RefCell::new(None),
            watched: Cell::new(None),
            stated: Cell::new(false),
            read: held,
        }
    }

    /// Creates a gate enforcing an explicit byte budget on budgeted container allocations
    /// (in addition to any OS limits in `limit`).
    pub fn with_byte_cap(limit: MemoryLimit, cap: u64) -> Self {
        let mut g = Self::new(limit);
        g.byte_cap = Some(ByteCap {
            max: cap,
            ledger: Arc::default(),
        });
        g
    }

    /// Bounds what the process may hold from now on by `growth` too, where that ends sooner. An
    /// option states `growth`, so the search stops where it cannot read what the process holds
    pub fn narrow(&self, growth: Growth) {
        self.stated.set(true);
        let limit = self.limit.get();
        let resident = limit.resident.map_or(growth, |held| growth.sooner(held));
        let limit = MemoryLimit {
            resident: Some(resident),
            ..limit
        };
        self.batch.set(limit.batch());
        self.limit.set(limit);
    }

    /// The process limits it enforces, which a thread of the same search makes its own gate from
    pub fn limit(&self) -> MemoryLimit {
        self.limit.get()
    }

    /// Counts from now what the process adds, for [`Gate::peak_growth`]
    pub fn watch(&self) {
        let now = (self.read)().map(|held| held.resident);
        self.watched.set(now.map(|from| Watch { from, peak: 0 }));
    }

    /// The most resident memory the process added since [`Gate::watch`], of this gate's readings
    /// and one now. None where the system tells no gate what the process holds
    pub fn peak_growth(&self) -> Option<u64> {
        self.note((self.read)()?.resident);
        self.watched.get().map(|watch| watch.peak)
    }

    fn note(&self, resident: u64) {
        if let Some(mut watch) = self.watched.get() {
            watch.peak = watch.peak.max(resident.saturating_sub(watch.from));
            self.watched.set(Some(watch));
        }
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

    /// The most bytes the check held at once against an explicit byte cap, never more than it
    #[inline]
    pub fn tracked_bytes(&self) -> u64 {
        (self.byte_cap.as_ref()).map_or(0, |cap| cap.ledger.peak.load(Ordering::Relaxed))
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
        if let Some(cap) = &self.byte_cap {
            let total = cap.ledger.held().saturating_add(growth);
            if total > cap.max {
                return Err(self.refuse(format!(
                    "budgeted container allocation of {total} bytes would exceed the {} byte \
                     budget, with {}",
                    cap.max,
                    held_by()
                )));
            }
        }
        let limit = self.limit.get();
        if limit == MemoryLimit::default() {
            return Ok(());
        }
        let unread = self.unread.get().saturating_add(growth);
        if reading == Reading::Batched && unread < self.batch.get() {
            self.unread.set(unread);
            return Ok(());
        }
        self.unread.set(0);
        self.readings.set(self.readings.get() + 1);
        let Some(held) = (self.read)() else {
            return match self.stated.get() {
                true => Err(self.refuse(UNREADABLE.into())),
                false => Ok(()),
            };
        };
        self.note(held.resident);
        let near = |used: u64, max: u64| used.saturating_add(growth) > max - max / 8;
        let mib = |b: u64| b >> 20;
        if let Some((taken, max)) = held.address_space.zip(limit.address_space)
            && near(taken, max)
        {
            return Err(self.refuse(format!(
                "the process held {} MiB of address space, near its limit of {} MiB, with {}",
                mib(taken),
                mib(max),
                held_by()
            )));
        }
        if let Some(growth) = limit.resident
            && let (grown, max) = (growth.of(held.resident), growth.most())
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

    /// Charges `delta` admitted bytes to an explicit `byte_cap` for the gate's life, for memory
    /// no budgeted container owns
    #[inline]
    pub fn record_growth(&self, delta: u64) {
        if let Some(cap) = &self.byte_cap {
            cap.ledger.add(delta);
        }
    }

    /// Admits an allocation of `bytes` and holds them until the reservation drops
    fn reserve(&self, bytes: u64, held_by: impl FnOnce() -> String) -> R<Reservation> {
        self.admit_batched(bytes, held_by)?;
        Ok(Reservation(
            (self.byte_cap.as_ref()).map(|cap| Charge::new(&cap.ledger, bytes)),
        ))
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
    /// Its address space, which an address-space limit (`RLIMIT_AS`, `ulimit -v`) caps. None
    /// where the system enforces no such limit
    pub address_space: Option<u64>,
    /// The memory it takes: its resident set on Linux, and elsewhere what the system charges
    /// the process for, compressed and swapped pages included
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
            address_space: Some(bytes()?),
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

/// What the process holds now: the physical footprint the kernel charges the task, which counts
/// the pages it compressed. macOS enforces no `RLIMIT_AS`, and its address space holds hundreds
/// of GiB of reservations, so that is left out
#[cfg(all(target_os = "macos", not(miri)))]
pub fn held() -> Option<Held> {
    /// `task_vm_info` up to `phys_footprint`, which ends its first revision
    #[repr(C)]
    #[derive(Default)]
    struct TaskVmInfo {
        virtual_size: u64,
        region_count: i32,
        page_size: i32,
        /// The resident, device, internal, external, reusable, purgeable and compressed sizes
        sizes: [u64; 16],
        phys_footprint: u64,
    }

    const TASK_VM_INFO: u32 = 22;
    /// TASK_VM_INFO_REV1_COUNT, the struct's size in 32-bit words
    const COUNT: u32 = (size_of::<TaskVmInfo>() / 4) as u32;

    unsafe extern "C" {
        fn mach_task_self() -> u32;
        fn task_info(task: u32, flavor: u32, info: *mut i32, count: *mut u32) -> i32;
    }

    let mut info = TaskVmInfo::default();
    let mut count = COUNT;
    // SAFETY: the buffer holds `count` words, and the kernel writes no more than that
    let ok = unsafe {
        task_info(
            mach_task_self(),
            TASK_VM_INFO,
            (&raw mut info).cast(),
            &mut count,
        )
    };
    (ok == 0 && count >= COUNT).then_some(Held {
        address_space: None,
        resident: info.phys_footprint,
    })
}

/// What the process holds now: its commit charge, which counts the pages Windows trimmed from
/// its working set
#[cfg(all(windows, not(miri)))]
pub fn held() -> Option<Held> {
    /// PROCESS_MEMORY_COUNTERS
    #[repr(C)]
    #[derive(Default)]
    struct ProcessMemoryCounters {
        size: u32,
        page_fault_count: u32,
        peak_working_set_size: usize,
        working_set_size: usize,
        quota_peak_paged_pool_usage: usize,
        quota_paged_pool_usage: usize,
        quota_peak_non_paged_pool_usage: usize,
        quota_non_paged_pool_usage: usize,
        pagefile_usage: usize,
        peak_pagefile_usage: usize,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> *mut core::ffi::c_void;
        fn K32GetProcessMemoryInfo(
            process: *mut core::ffi::c_void,
            counters: *mut ProcessMemoryCounters,
            size: u32,
        ) -> i32;
    }

    let size = size_of::<ProcessMemoryCounters>() as u32;
    let mut counters = ProcessMemoryCounters {
        size,
        ..Default::default()
    };
    // SAFETY: the buffer is a PROCESS_MEMORY_COUNTERS of `size` bytes, and the pseudo handle
    // needs no close
    let ok = unsafe { K32GetProcessMemoryInfo(GetCurrentProcess(), &mut counters, size) } != 0;
    ok.then_some(Held {
        address_space: None,
        resident: counters.pagefile_usage as u64,
    })
}

/// Unknown on other systems, where a search runs with no OS memory bound
#[cfg(not(any(target_os = "linux", all(any(target_os = "macos", windows), not(miri)))))]
pub fn held() -> Option<Held> {
    None
}

/// A gate refused room a caller had it admit beforehand, or the allocator failed: the gate
/// keeps why
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReserveFailed;

/// An allocation whose growth [`Reserved`] owns
trait Storage {
    type Item;
    const WHAT: &'static str;

    fn len(&self) -> usize;
    fn capacity(&self) -> usize;
    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError>;
}

impl<T> Storage for Vec<T> {
    type Item = T;
    const WHAT: &'static str = "container";

    #[inline]
    fn len(&self) -> usize {
        self.len()
    }

    #[inline]
    fn capacity(&self) -> usize {
        self.capacity()
    }

    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.try_reserve_exact(additional)
    }
}

impl<T> Storage for VecDeque<T> {
    type Item = T;
    const WHAT: &'static str = "queue";

    #[inline]
    fn len(&self) -> usize {
        self.len()
    }

    #[inline]
    fn capacity(&self) -> usize {
        self.capacity()
    }

    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.try_reserve_exact(additional)
    }
}

/// An allocation with the reservation that admitted it
struct Reserved<S> {
    items: S,
    held: Reservation,
}

impl<S: Storage> Reserved<S> {
    /// The capacity the allocation grows to for `additional` more items, none where they fit.
    /// It at least doubles, so pushes one at a time copy each item a constant number of times
    #[inline]
    fn grown(&self, additional: usize) -> Option<usize> {
        let (len, capacity) = (self.items.len(), self.items.capacity());
        let needed = len.saturating_add(additional);
        (needed > capacity).then(|| needed.max(capacity.saturating_mul(2)).max(8))
    }

    /// Makes room for `additional` more items
    #[inline]
    fn room(
        &mut self,
        additional: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        match self.grown(additional) {
            None => Ok(()),
            Some(capacity) => self.grow(capacity, gate, label),
        }
    }

    /// Moves the items to an allocation of `capacity`. The old one lives until they have moved,
    /// so the gate admits the whole new one beside it; a failure leaves both items and charge
    /// as they were
    #[cold]
    fn grow(
        &mut self,
        capacity: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        let bytes = bytes_of::<S::Item>(capacity);
        let held = match gate {
            Some(g) => g.reserve(bytes, label)?,
            None => Reservation::NONE,
        };
        self.items
            .try_reserve_exact(capacity - self.items.len())
            .map_err(|_| failed(gate, bytes, S::WHAT))?;
        self.held = held;
        Ok(())
    }
}

/// A `Vec<T>` whose every capacity growth a memory [`Gate`] admits and a fallible reservation
/// makes, so an allocation out of budget or memory stops with `Fault::Unsupported` instead of
/// aborting the process
pub struct BudgetedVec<T>(Reserved<Vec<T>>);

impl<T> Default for BudgetedVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A copy no gate can refuse, charged to the original's so its next admission counts it
impl<T: Clone> Clone for BudgetedVec<T> {
    fn clone(&self) -> Self {
        let items = self.0.items.clone();
        let held = self.0.held.beside(bytes_of::<T>(items.capacity()));
        Self(Reserved { items, held })
    }
}

impl<T: fmt::Debug> fmt::Debug for BudgetedVec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.items.fmt(f)
    }
}

impl<T: PartialEq> PartialEq for BudgetedVec<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.items == other.0.items
    }
}

impl<T: Eq> Eq for BudgetedVec<T> {}

impl<T> BudgetedVec<T> {
    /// An empty vector, which allocates nothing
    #[inline]
    pub const fn new() -> Self {
        Self(Reserved {
            items: Vec::new(),
            held: Reservation::NONE,
        })
    }

    /// Wraps a seed of less than [`ADMIT_FROM`], such as `vec![0]`, which no gate admitted
    pub fn from_vec(items: Vec<T>) -> Self {
        assert!(
            bytes_of::<T>(items.capacity()) < ADMIT_FROM,
            "a gate admits an allocation this large"
        );
        Self(Reserved {
            items,
            held: Reservation::NONE,
        })
    }

    /// An empty vector with room for exactly `n`, admitted through `gate`
    pub fn with_capacity(n: usize, gate: Option<&Gate>, label: impl FnOnce() -> String) -> R<Self> {
        let mut out = Self::new();
        if n > 0 {
            out.0.grow(n, gate, label)?;
        }
        Ok(out)
    }

    /// The bytes making room for `additional` more elements would allocate, 0 where they fit
    #[inline]
    pub fn projected_growth(&self, additional: usize) -> u64 {
        self.0.grown(additional).map_or(0, bytes_of::<T>)
    }

    /// Makes room for `additional` more elements, admitting any growth through `gate`
    #[inline]
    pub fn reserve(
        &mut self,
        additional: usize,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        self.0.room(additional, gate, label)
    }

    /// Pushes `value`, admitting any growth through `gate`
    #[inline]
    pub fn push(&mut self, value: T, gate: Option<&Gate>, label: impl FnOnce() -> String) -> R<()> {
        self.0.room(1, gate, label)?;
        self.0.items.push(value);
        Ok(())
    }

    /// Pushes `value` into room the caller reserved
    #[inline]
    pub fn push_within_capacity(&mut self, value: T) {
        assert!(
            self.0.items.len() < self.0.items.capacity(),
            "a push past the room reserved"
        );
        self.0.items.push(value);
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
        if new_len > self.0.items.len() {
            self.reserve(new_len - self.0.items.len(), gate, label)?;
        }
        self.0.items.resize(new_len, value);
        Ok(())
    }

    /// Move owned elements into this vector after admitting the complete growth
    pub fn append(&mut self, values: Vec<T>, gate: &Gate, label: impl FnOnce() -> String) -> R<()> {
        self.reserve(values.len(), Some(gate), label)?;
        self.0.items.extend(values);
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
        self.0.items.extend_from_slice(slice);
        Ok(())
    }

    /// Makes room for `additional` more elements where the caller had `gate` admit it with other
    /// containers' growth first. The gate still admits it here, so room the caller left out of
    /// that sum stops the check rather than passing its limits
    #[inline]
    pub fn try_reserve_admitted(
        &mut self,
        additional: usize,
        gate: &Gate,
    ) -> Result<(), ReserveFailed> {
        self.0
            .room(additional, Some(gate), || "room already admitted".into())
            .map_err(|_| ReserveFailed)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.items.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.0.items.capacity()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0.items.clear();
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.0.items.pop()
    }

    #[inline]
    pub fn drain<R2: std::ops::RangeBounds<usize>>(&mut self, range: R2) -> std::vec::Drain<'_, T> {
        self.0.items.drain(range)
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.0.items
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.0.items
    }

    #[inline]
    pub fn dedup_by_key<F, K>(&mut self, key: F)
    where
        F: FnMut(&mut T) -> K,
        K: PartialEq,
    {
        self.0.items.dedup_by_key(key);
    }

    /// Sorts stably by key with no allocation the gate did not admit, as std's stable sort makes:
    /// a short vector by insertion, a longer one through the sorted order of its places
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
        let n = self.0.items.len();
        if n <= 1 || self.0.items.windows(2).all(|w| f(&w[0]) <= f(&w[1])) {
            return Ok(());
        }
        if n <= 16 {
            for i in 1..n {
                let mut j = i;
                while j > 0 && f(&self.0.items[j - 1]) > f(&self.0.items[j]) {
                    self.0.items.swap(j - 1, j);
                    j -= 1;
                }
            }
            return Ok(());
        }
        let mut idx: BudgetedVec<usize> = BudgetedVec::with_capacity(n, gate, label)?;
        idx.0.items.extend(0..n);
        // the original places break ties, which keeps the sort stable
        idx.sort_unstable_by(|&a, &b| {
            f(&self.0.items[a])
                .cmp(&f(&self.0.items[b]))
                .then(a.cmp(&b))
        });
        // place i receives the element first at idx[i]
        for i in 0..n {
            let mut cur = i;
            while idx[cur] != cur {
                let next = idx[cur];
                if next == i {
                    idx[cur] = cur;
                    break;
                }
                self.0.items.swap(cur, next);
                idx[cur] = cur;
                cur = next;
            }
        }
        Ok(())
    }

    /// The plain vector, whose bytes stay charged for the gate's life
    #[inline]
    pub fn into_inner(self) -> Vec<T> {
        self.0.held.keep();
        self.0.items
    }
}

impl<T> Deref for BudgetedVec<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        &self.0.items
    }
}

impl<T> DerefMut for BudgetedVec<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0.items
    }
}

impl<T, I: std::slice::SliceIndex<[T]>> Index<I> for BudgetedVec<T> {
    type Output = I::Output;

    #[inline]
    fn index(&self, index: I) -> &Self::Output {
        &self.0.items[index]
    }
}

impl<T, I: std::slice::SliceIndex<[T]>> IndexMut<I> for BudgetedVec<T> {
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        &mut self.0.items[index]
    }
}

impl<'a, T> IntoIterator for &'a BudgetedVec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.0.items.iter()
    }
}

impl<'a, T> IntoIterator for &'a mut BudgetedVec<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.0.items.iter_mut()
    }
}

impl<T> IntoIterator for BudgetedVec<T> {
    type Item = T;
    type IntoIter = IntoIter<T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        IntoIter {
            items: self.0.items.into_iter(),
            _held: self.0.held,
        }
    }
}

/// The elements of a [`BudgetedVec`], which hold its reservation until they drop
pub struct IntoIter<T> {
    items: std::vec::IntoIter<T>,
    _held: Reservation,
}

impl<T> Iterator for IntoIter<T> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        self.items.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.items.size_hint()
    }
}

impl<T> DoubleEndedIterator for IntoIter<T> {
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        self.items.next_back()
    }
}

impl<T> ExactSizeIterator for IntoIter<T> {}

/// A `VecDeque<T>` that grows as [`BudgetedVec`] does, for a frontier that keeps no popped item
pub struct BudgetedDeque<T>(Reserved<VecDeque<T>>);

impl<T> Default for BudgetedDeque<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> BudgetedDeque<T> {
    /// An empty queue, which allocates nothing
    #[inline]
    pub const fn new() -> Self {
        Self(Reserved {
            items: VecDeque::new(),
            held: Reservation::NONE,
        })
    }

    #[inline]
    pub fn push_back(
        &mut self,
        value: T,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        self.0.room(1, gate, label)?;
        self.0.items.push_back(value);
        Ok(())
    }

    #[inline]
    pub fn push_front(
        &mut self,
        value: T,
        gate: Option<&Gate>,
        label: impl FnOnce() -> String,
    ) -> R<()> {
        self.0.room(1, gate, label)?;
        self.0.items.push_front(value);
        Ok(())
    }

    #[inline]
    pub fn pop_front(&mut self) -> Option<T> {
        self.0.items.pop_front()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.items.is_empty()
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

    /// What the containers of a gate with a byte cap hold now
    fn held_now(gate: &Gate) -> u64 {
        gate.byte_cap.as_ref().unwrap().ledger.held()
    }

    fn capped(cap: u64) -> Gate {
        Gate::with_byte_cap(MemoryLimit::default(), cap)
    }

    fn what() -> String {
        "a test".into()
    }

    const fn sent<T: Send>() {}
    const _: () = sent::<(BudgetedVec<u64>, BudgetedDeque<u64>, IntoIter<u64>)>();

    #[test]
    fn a_dropped_container_gives_back_all_it_held() {
        let gate = capped(1 << 20);
        let mut vec = BudgetedVec::new();
        let mut queue = BudgetedDeque::new();
        for i in 0..100u64 {
            vec.push(i, Some(&gate), what).unwrap();
            queue.push_back(i, Some(&gate), what).unwrap();
            if i % 2 == 0 {
                queue.pop_front();
            }
        }
        let one = vec.capacity() as u64 * 8;
        assert!(one >= 800);
        let queued = held_now(&gate) - one;
        assert!(queued >= 400, "{queued}");
        drop(queue);
        assert_eq!(held_now(&gate), one);

        let copy = vec.clone();
        assert_eq!(held_now(&gate), one + copy.capacity() as u64 * 8);
        drop(copy);
        assert_eq!(held_now(&gate), one);

        let mut left = vec.into_iter();
        assert_eq!(
            (left.next(), left.next_back(), left.len()),
            (Some(0), Some(99), 98)
        );
        assert_eq!(held_now(&gate), one);
        drop(left);
        assert_eq!(held_now(&gate), 0);
        assert!(gate.stopped().is_none() && gate.tracked_bytes() > one);
    }

    #[test]
    fn a_vector_that_leaves_its_container_stays_charged() {
        let gate = capped(1 << 10);
        let vec: BudgetedVec<u64> = BudgetedVec::with_capacity(4, Some(&gate), what).unwrap();
        assert_eq!(vec.into_inner().capacity(), 4);
        assert_eq!(held_now(&gate), 32);
    }

    #[test]
    fn growth_is_admitted_beside_the_allocation_it_replaces() {
        // 8 words grow to 16 while the 8 still live: 64 + 128 bytes
        let grow = |cap| {
            let gate = capped(cap);
            let mut vec = BudgetedVec::with_capacity(8, Some(&gate), what).unwrap();
            vec.extend_from_slice(&[7u64; 8], Some(&gate), what)
                .unwrap();
            assert_eq!(vec.projected_growth(1), 128);
            let pushed = vec.push(8, Some(&gate), what).is_ok();
            (pushed, vec.len(), vec.capacity(), held_now(&gate))
        };
        assert_eq!(grow(192), (true, 9, 16, 128));
        assert_eq!(grow(191), (false, 8, 8, 64));
    }

    #[test]
    fn room_no_gate_admitted_first_still_stops_at_the_cap() {
        let gate = capped(100);
        let mut vec: BudgetedVec<u64> = BudgetedVec::new();
        assert_eq!(vec.try_reserve_admitted(8, &gate), Ok(()));
        assert_eq!(vec.try_reserve_admitted(9, &gate), Err(ReserveFailed));
        assert_eq!((vec.capacity(), held_now(&gate)), (8, 64));
        assert!(gate.stopped().unwrap().contains("100 byte budget"));
        // the gate repeats its refusal even for room that fits
        assert!(BudgetedVec::<u8>::with_capacity(1, Some(&gate), what).is_err());
    }

    #[test]
    fn a_failed_allocation_rolls_its_charge_back() {
        let gate = capped(u64::MAX);
        let mut vec = BudgetedVec::from_vec(Vec::new());
        vec.append(vec![1u64, 2, 3], &gate, what).unwrap();
        let before = (vec.capacity(), held_now(&gate));
        // the gate admits this, and no allocator can make it
        assert_eq!(vec.try_reserve_admitted(1 << 60, &gate), Err(ReserveFailed));
        assert_eq!((vec.capacity(), held_now(&gate)), before);
        assert_eq!(vec.as_slice(), [1, 2, 3]);
        assert!(gate.stopped().unwrap().contains("for a container failed"));
    }

    #[test]
    fn each_sort_reuses_the_room_the_last_one_gave_back() {
        // the places of 64 elements take 512 bytes, so a second sort fits only after a release
        let gate = capped(600);
        for _ in 0..10 {
            let mut vec = BudgetedVec::from_vec((0..64u32).rev().collect());
            vec.sort_by_key_budgeted(Some(&gate), what, |&x| x).unwrap();
            assert!(vec.iter().copied().eq(0..64));
            assert_eq!(held_now(&gate), 0);
        }
        assert_eq!(gate.tracked_bytes(), 512);
    }

    #[test]
    fn a_map_admits_its_whole_next_table() {
        // 4 buckets of two words and a control byte grow to 8 while the 4 still live
        let (small, large) = (4 * 17, 8 * 17);
        for (cap, kept) in [(small + large, 4), (small + large - 1, 3)] {
            let gate = capped(cap);
            let mut map = HashMap::new();
            for i in 0..4u64 {
                let _ = admit_hashmap_insert(&mut map, i, i, &gate, what);
            }
            assert_eq!(map.len(), kept);
            assert_eq!(gate.stopped().is_some(), kept == 3);
            assert_eq!(held_now(&gate), if kept == 4 { large } else { small });
        }
    }

    #[test]
    #[should_panic(expected = "a gate admits an allocation this large")]
    fn a_large_vector_no_gate_admitted_is_no_seed() {
        BudgetedVec::from_vec(vec![0u8; ADMIT_FROM as usize]);
    }

    #[test]
    #[should_panic(expected = "a push past the room reserved")]
    fn a_push_past_the_room_reserved_never_grows() {
        BudgetedVec::new().push_within_capacity(1u8);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_process_reads_what_it_holds() {
        let before = held().expect("/proc/self/statm gives the size and resident set");
        assert!(before.resident > 0 && before.address_space >= Some(before.resident));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn statm_gives_the_bytes_status_prints() {
        // a process whose /proc status read `VmSize: 17652 kB` and `VmRSS: 8180 kB`
        let held = Held::from_statm(b"4413 2045 1729 1232 0 106 0\n", 4096).unwrap();
        assert_eq!(
            (held.address_space, held.resident),
            (Some(17652 * 1024), 8180 * 1024)
        );
        for line in [&b"4413 20"[..], b"4413\n", b"4413 x 1729\n", b"\n"] {
            assert!(Held::from_statm(line, 4096).is_none(), "{line:?}");
        }
    }

    /// Every system the releases run on tells what the process holds, in bytes: memory it
    /// allocates and writes shows in full
    #[test]
    #[cfg(all(any(target_os = "linux", target_os = "macos", windows), not(miri)))]
    fn a_known_allocation_shows_in_what_the_process_holds() {
        const MIB: u64 = 1 << 20;
        const BYTES: u64 = 256 * MIB;
        let gate = Gate::new(MemoryLimit::default());
        gate.watch();
        let before = held().expect("this system reports what a process holds");
        let block: Vec<u8> = (0..BYTES).map(|i| i as u8).collect();
        std::hint::black_box(&block);
        let after = held().expect("still readable").resident;
        // other tests of this process may take or return some memory beside it
        let grown = after.saturating_sub(before.resident);
        let near = BYTES - 64 * MIB..BYTES + 256 * MIB;
        assert!(near.contains(&grown), "{} MiB for 256", grown >> 20);
        let peak = gate.peak_growth().expect("watched");
        assert!(near.contains(&peak), "{} MiB for 256", peak >> 20);
    }

    /// A search that may add 64 MiB from one moment on gives each of its threads no more: four
    /// gates over the same limit, made once 48 MiB are taken, share what is left
    #[test]
    #[cfg(target_os = "linux")]
    fn the_gates_of_one_search_share_its_growth() {
        const MIB: u64 = 1 << 20;
        fn holding(resident: u64) -> Option<Held> {
            Some(Held {
                address_space: None,
                resident,
            })
        }
        let growth = Growth {
            most: 64 * MIB,
            from: 100 * MIB,
        };
        let main = Gate::new(MemoryLimit::default());
        main.narrow(growth);
        let gates: [Gate; 4] = std::array::from_fn(|_| {
            let mut gate = Gate::new(main.limit());
            gate.read = || holding(148 * MIB);
            gate
        });
        for gate in &gates {
            assert!(gate.admit(7 * MIB, what).is_ok());
            assert!(gate.admit(9 * MIB, what).is_err());
        }
    }

    /// A limit an option states stops the search where nothing tells what the process holds. One
    /// the program chose for itself does not
    #[test]
    fn a_stated_limit_needs_a_reading() {
        let mut gate = Gate::new(AMPLE);
        gate.read = || None;
        assert!(gate.admit(1, what).is_ok());
        gate.narrow(Growth::from_now(1 << 30));
        assert!(gate.admit(1, what).is_err());
        assert_eq!(gate.stopped().as_deref(), Some(UNREADABLE));
    }

    /// A limit no test process comes near
    const AMPLE: MemoryLimit = MemoryLimit {
        address_space: None,
        resident: Some(Growth {
            most: 1 << 40,
            from: 0,
        }),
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
            resident: None,
        });
        let admitted = (0..1000)
            .take_while(|_| gate.admit_batched(64, || "pairs".into()).is_ok())
            .count();
        assert_eq!((admitted, gate.readings()), (127, 1));
        assert!(gate.stopped().unwrap().contains("address space"));
    }
}
