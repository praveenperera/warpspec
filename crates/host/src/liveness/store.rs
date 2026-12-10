//! Where the liveness pass keeps its graph and the arrays of its checks: in memory while the
//! run's budget allows, else in files in a spill directory of its own. The pass's code reads
//! and writes slices either way, so a spilled run makes the same steps as one in memory and
//! reports the same verdict and counterexample
//!
//! The level loop appends to `Column`s, which write their tails to a file once the run
//! spills. The checks read the finished graph and keep their own arrays in `Arr`s, a vector
//! or a shared mapping of a file; the kernel writes a mapping's dirty pages back and reads
//! them in again as it needs, and on Linux, once the pass spills, a thread drops its mapped
//! pages from its resident set whenever that set nears the budget (`governor`), so they stay
//! in the page cache, which the kernel reclaims under pressure, rather than in the process.
//! Stacks and queues keep a window in memory and the rest in a file (`SpillStack`,
//! `SpillQueue`)

use std::borrow::Cow;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::VecDeque;
use std::fs::{File, OpenOptions};
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Result, eyre};

/// Plain data a file can hold and give back
///
/// # Safety
///
/// Every byte pattern of the type's size is a value of it, and it has no padding
pub(crate) unsafe trait Pod: Copy + Send + Sync + 'static {}

// SAFETY: integers have no padding and no invalid bit patterns
unsafe impl Pod for u8 {}
// SAFETY: as for u8
unsafe impl Pod for u16 {}
// SAFETY: as for u8
unsafe impl Pod for u32 {}
// SAFETY: as for u8
unsafe impl Pod for u64 {}
// SAFETY: an array of u64 is its elements back to back, each of which is Pod
unsafe impl<const N: usize> Pod for [u64; N] {}

fn as_bytes<T: Pod>(s: &[T]) -> &[u8] {
    // SAFETY: T is Pod, so its bytes are all initialized, and u8 has alignment 1
    unsafe { std::slice::from_raw_parts(s.as_ptr().cast(), size_of_val(s)) }
}

fn as_bytes_mut<T: Pod>(s: &mut [T]) -> &mut [u8] {
    // SAFETY: as in `as_bytes`, and every byte pattern is a T
    unsafe { std::slice::from_raw_parts_mut(s.as_mut_ptr().cast(), size_of_val(s)) }
}

#[cfg(unix)]
fn read_at(f: &File, buf: &mut [u8], at: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(f, buf, at)
}

#[cfg(unix)]
fn write_at(f: &File, buf: &[u8], at: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(f, buf, at)
}

#[cfg(windows)]
fn read_at(f: &File, mut buf: &mut [u8], mut at: u64) -> std::io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !buf.is_empty() {
        match f.seek_read(buf, at)? {
            0 => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            n => {
                buf = &mut buf[n..];
                at += n as u64;
            }
        }
    }
    Ok(())
}

#[cfg(windows)]
fn write_at(f: &File, mut buf: &[u8], mut at: u64) -> std::io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !buf.is_empty() {
        match f.seek_write(buf, at)? {
            0 => return Err(std::io::ErrorKind::WriteZero.into()),
            n => {
                buf = &buf[n..];
                at += n as u64;
            }
        }
    }
    Ok(())
}

/// Reads `out.len()` elements from element `at` of `f`
pub(super) fn read_elems<T: Pod>(f: &File, out: &mut [T], at: usize) -> Result<()> {
    read_at(f, as_bytes_mut(out), (at * size_of::<T>()) as u64).map_err(|e| eyre!("reading the liveness spill: {e}"))
}

/// Writes `data` from element `at` of `f`
pub(super) fn write_elems<T: Pod>(f: &File, data: &[T], at: usize) -> Result<()> {
    write_at(f, as_bytes(data), (at * size_of::<T>()) as u64).map_err(|e| eyre!("writing the liveness spill: {e}"))
}

/// Where and within how much memory the liveness pass runs
#[derive(Clone, Debug)]
pub struct LiveSpill {
    /// The directory the pass makes its own spill directory in
    pub dir: PathBuf,
    /// The bytes the pass may keep in memory; past them it spills
    pub ram: u64,
}

/// A directory of the run's own under the spill root, `warpspec-spill-<pid>-<nanos>` as the
/// spill tier names its own, so `warpspec check` removes it when the runner dies of a signal.
/// Each file is unlinked once created, and the directory is removed when dropped
struct SpillDir {
    path: PathBuf,
    seq: Cell<u64>,
}

impl SpillDir {
    fn new(root: &Path) -> Result<Self> {
        std::fs::create_dir_all(root).map_err(|e| eyre!("liveness spill directory {}: {e}", root.display()))?;
        // the checks' workers each make one, so the clock alone may not tell them apart
        static MADE: AtomicU64 = AtomicU64::new(0);
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let path = root.join(format!("warpspec-spill-{}-{nanos}-{}", std::process::id(), MADE.fetch_add(1, Ordering::Relaxed)));
        std::fs::create_dir(&path).map_err(|e| eyre!("liveness spill directory {}: {e}", path.display()))?;
        Ok(Self { path, seq: Cell::new(0) })
    }

    /// A new empty file, unlinked at once so nothing outlives the process
    fn file(&self) -> Result<File> {
        let path = self.path.join(format!("live-{}.bin", self.seq.get()));
        self.seq.set(self.seq.get() + 1);
        let file = OpenOptions::new().read(true).write(true).create_new(true).open(&path).map_err(|e| eyre!("{}: {e}", path.display()))?;
        std::fs::remove_file(&path).map_err(|e| eyre!("{}: {e}", path.display()))?;
        Ok(file)
    }
}

impl Drop for SpillDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// A worker's budget, the process's cap and the spill root, which its memory is made from
#[derive(Clone)]
pub(super) struct MemPlan {
    budget: u64,
    cap: u64,
    root: PathBuf,
}

/// A worker's counts: whether it spilled, the bytes it wrote to files, and the bytes of
/// arrays it asked for and allocated
#[derive(Clone, Copy)]
pub(super) struct Tally {
    spilled: bool,
    written: u64,
    requested: u64,
    allocated: u64,
}

/// Vectors of finished arrays, for later arrays to take rather than allocate
type Pool = Rc<RefCell<Vec<Vec<u64>>>>;

/// The memory of the pass, or of one worker of its checks: its budget, the process's (the
/// cap its resident set is held to), whether it has spilled, the spill directory, made when
/// it first spills, and the vectors its finished arrays leave for the next to reuse, so
/// checks one after another take the memory of the largest rather than more each time
pub(super) struct Mem {
    pub budget: u64,
    cap: u64,
    root: PathBuf,
    dir: OnceCell<SpillDir>,
    spilling: Cell<bool>,
    /// Holds the governor's thread to the cap while this memory has spilled
    watch: OnceCell<governor::Watch>,
    written: Cell<u64>,
    pool: Pool,
    requested: Cell<u64>,
    allocated: Cell<u64>,
}

impl Mem {
    pub fn new(cfg: &LiveSpill) -> Self {
        Self::with_cap(cfg.ram, cfg.ram, cfg.dir.clone())
    }

    fn with_cap(budget: u64, cap: u64, root: PathBuf) -> Self {
        Self {
            budget,
            cap,
            root,
            dir: OnceCell::new(),
            spilling: Cell::new(false),
            watch: OnceCell::new(),
            written: Cell::new(0),
            pool: Rc::default(),
            requested: Cell::new(0),
            allocated: Cell::new(0),
        }
    }

    /// What a worker's memory is made from: `budget` of its own, the process's cap and the
    /// same spill root
    pub fn plan(&self, budget: u64) -> MemPlan {
        MemPlan { budget, cap: self.cap, root: self.root.clone() }
    }

    /// A worker's memory, made on its own thread
    pub fn from_plan(plan: &MemPlan) -> Self {
        Self::with_cap(plan.budget, plan.cap, plan.root.clone())
    }

    /// What a worker's memory counted, to take into the pass's once it has finished
    pub fn tally(&self) -> Tally {
        Tally { spilled: self.spilling(), written: self.written(), requested: self.requested.get(), allocated: self.allocated.get() }
    }

    pub fn absorb(&self, t: Tally) {
        if t.spilled {
            self.start_spilling();
        }
        self.written.set(self.written.get() + t.written);
        self.requested.set(self.requested.get() + t.requested);
        self.allocated.set(self.allocated.get() + t.allocated);
    }

    /// Bytes of in-memory arrays asked for, and the bytes of them allocated rather than
    /// taken from a finished array
    pub fn array_bytes(&self) -> (u64, u64) {
        (self.requested.get(), self.allocated.get())
    }

    /// Whether new arrays and stacks go to files
    pub fn spilling(&self) -> bool {
        self.spilling.get()
    }

    pub fn start_spilling(&self) {
        self.spilling.set(true);
        self.watch.get_or_init(|| governor::watch(self.cap));
    }

    /// Bytes written to spill files so far, mapped arrays counted at their size
    pub fn written(&self) -> u64 {
        self.written.get()
    }

    pub fn count(&self, bytes: usize) {
        self.written.set(self.written.get() + bytes as u64);
    }

    /// A new file in the spill directory, made first if need be
    pub fn file(&self) -> Result<File> {
        if self.dir.get().is_none() {
            let d = SpillDir::new(&self.root)?;
            let _ = self.dir.set(d);
        }
        self.dir.get().expect("made above").file()
    }

    /// Elements a stack or queue keeps in memory once the run spills: 1/64 of the budget
    pub fn window<T>(&self) -> usize {
        if self.spilling() { ((self.budget / 64) as usize / size_of::<T>()).clamp(64, 1 << 24) } else { usize::MAX }
    }

    /// Bytes a column's tail may reach before it goes to its file once the run spills
    pub fn tail_bytes(&self) -> usize {
        ((self.budget / 64) as usize).clamp(4 << 10, 64 << 20)
    }

    /// `len` zeros: a vector, the smallest a finished array left that holds them, or a mapped
    /// file once the run spills or once a new vector would take the process's resident set
    /// past its cap
    pub fn zeroed<T: Pod>(&self, len: usize) -> Result<Arr<T>> {
        const { assert!(align_of::<T>() <= align_of::<u64>()) };
        let bytes = len * size_of::<T>();
        let words = bytes.div_ceil(8);
        if !self.spilling() {
            self.requested.set(self.requested.get() + bytes as u64);
            let mut pool = self.pool.borrow_mut();
            let fit = pool.iter().enumerate().filter(|(_, b)| b.capacity() >= words).min_by_key(|(_, b)| b.capacity()).map(|(i, _)| i);
            if let Some(i) = fit {
                let mut buf = pool.swap_remove(i);
                buf.clear();
                buf.resize(words, 0);
                return Ok(Arr::Pool(Pooled { buf, len, pool: self.pool.clone(), _t: PhantomData }));
            }
            // none is large enough, so the smaller ones a later array might take go, and the
            // memory with them
            pool.clear();
        }
        if !self.spilling() && governor::resident().is_some_and(|r| r.saturating_add(bytes as u64) > self.cap) {
            self.start_spilling();
        }
        if !self.spilling() || len == 0 {
            self.allocated.set(self.allocated.get() + (words * 8) as u64);
            return Ok(Arr::Pool(Pooled { buf: vec![0; words], len, pool: self.pool.clone(), _t: PhantomData }));
        }

        let file = self.file()?;
        reserve(&file, bytes as u64)?;
        self.count(bytes);
        Ok(Arr::Map(Mapped::new(file, len)?))
    }

}

/// Sizes `file` to `bytes` with its blocks allocated, so a full disk is an error here rather
/// than a SIGBUS when a mapped page is first written
#[cfg(target_os = "linux")]
fn reserve(file: &File, bytes: u64) -> Result<()> {
    use std::os::fd::AsRawFd;
    let len = libc::off_t::try_from(bytes).map_err(|_| eyre!("a liveness spill file of {bytes} bytes"))?;
    // SAFETY: the descriptor is the open file's
    match unsafe { libc::posix_fallocate(file.as_raw_fd(), 0, len) } {
        0 => Ok(()),
        e => Err(eyre!("allocating {bytes} bytes of liveness spill file: {}", std::io::Error::from_raw_os_error(e))),
    }
}

#[cfg(not(target_os = "linux"))]
fn reserve(file: &File, bytes: u64) -> Result<()> {
    file.set_len(bytes).map_err(|e| eyre!("sizing a liveness spill file: {e}"))
}

/// An array a check reads and writes as a slice: a vector, one its memory takes back when
/// dropped, or a mapped file
pub(super) enum Arr<T: Pod> {
    Ram(Vec<T>),
    Pool(Pooled<T>),
    Map(Mapped<T>),
}

/// `len` elements in a vector of words that goes back to its pool when dropped
pub(super) struct Pooled<T: Pod> {
    buf: Vec<u64>,
    len: usize,
    pool: Pool,
    _t: PhantomData<T>,
}

impl<T: Pod> Arr<T> {
    /// Bytes it holds in memory, not in a file
    pub fn ram_bytes(&self) -> usize {
        match self {
            Arr::Ram(v) => v.capacity() * size_of::<T>(),
            Arr::Pool(p) => p.buf.capacity() * size_of::<u64>(),
            Arr::Map(_) => 0,
        }
    }
}

impl<T: Pod> Drop for Pooled<T> {
    fn drop(&mut self) {
        self.pool.borrow_mut().push(std::mem::take(&mut self.buf));
    }
}

impl<T: Pod> Deref for Arr<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        match self {
            Arr::Ram(v) => v,
            // SAFETY: the words hold `len` elements, the word's alignment suffices for T (as
            // `zeroed` asserts), and every byte pattern is a T
            Arr::Pool(p) => unsafe { std::slice::from_raw_parts(p.buf.as_ptr().cast(), p.len) },
            Arr::Map(m) => m,
        }
    }
}

impl<T: Pod> DerefMut for Arr<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        match self {
            Arr::Ram(v) => v,
            // SAFETY: as in `deref`
            Arr::Pool(p) => unsafe { std::slice::from_raw_parts_mut(p.buf.as_mut_ptr().cast(), p.len) },
            Arr::Map(m) => m,
        }
    }
}

/// `len` elements of a file shared-mapped into memory
pub(super) struct Mapped<T: Pod> {
    map: memmap2::MmapMut,
    len: usize,
    /// Always set; taken only by [`Mapped::into_file`], which drops the mapping
    file: Option<File>,
    _t: PhantomData<T>,
}

impl<T: Pod> Mapped<T> {
    /// Maps the first `len` elements of `file`, which holds at least that many
    fn new(file: File, len: usize) -> Result<Self> {
        // SAFETY: the file is this process's own and already unlinked, so nothing else
        // maps or changes it while the mapping lives
        let map = unsafe { memmap2::MmapOptions::new().len(len * size_of::<T>()).map_mut(&file) }.map_err(|e| eyre!("mapping a liveness spill file: {e}"))?;
        governor::register(map.as_ptr() as usize, map.len());
        Ok(Self { map, len, file: Some(file), _t: PhantomData })
    }

    /// The mapped file, the mapping gone
    fn into_file(mut self) -> File {
        self.file.take().expect("a mapping keeps its file until into_file")
    }
}

impl<T: Pod> Drop for Mapped<T> {
    fn drop(&mut self) {
        governor::unregister(self.map.as_ptr() as usize);
    }
}

impl<T: Pod> Deref for Mapped<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        // SAFETY: a mapping is page-aligned, which suffices for any Pod here, and holds `len`
        // elements, each a value as T is Pod
        unsafe { std::slice::from_raw_parts(self.map.as_ptr().cast(), self.len) }
    }
}

impl<T: Pod> DerefMut for Mapped<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as in `deref`, and the mapping is writable
        unsafe { std::slice::from_raw_parts_mut(self.map.as_mut_ptr().cast(), self.len) }
    }
}

/// Bit `i` of a bitset of words
#[inline]
pub(super) fn bit(words: &[u64], i: usize) -> bool {
    words[i / 64] >> (i % 64) & 1 != 0
}

#[inline]
pub(super) fn set_bit(words: &mut [u64], i: usize) {
    words[i / 64] |= 1 << (i % 64);
}

#[inline]
pub(super) fn clear_bit(words: &mut [u64], i: usize) {
    words[i / 64] &= !(1 << (i % 64));
}

/// An array the level loop appends to: all in memory until the run spills, then a file
/// holding all but the tail
pub(super) struct Column<T: Pod> {
    tail: Vec<T>,
    file: Option<File>,
    flushed: usize,
}

impl<T: Pod> Column<T> {
    pub fn new() -> Self {
        Self { tail: Vec::new(), file: None, flushed: 0 }
    }

    pub fn len(&self) -> usize {
        self.flushed + self.tail.len()
    }

    #[inline]
    pub fn push(&mut self, v: T) {
        self.tail.push(v);
    }

    pub fn extend_from_slice(&mut self, s: &[T]) {
        self.tail.extend_from_slice(s);
    }

    /// Bytes the column holds in memory
    pub fn ram_bytes(&self) -> usize {
        self.tail.capacity() * size_of::<T>()
    }

    /// Writes the tail to the column's file, made first in `mem`'s spill directory
    pub fn flush(&mut self, mem: &Mem) -> Result<()> {
        if self.file.is_none() {
            self.file = Some(mem.file()?);
        }
        if !self.tail.is_empty() {
            write_elems(self.file.as_ref().expect("made above"), &self.tail, self.flushed)?;
            mem.count(size_of_val(self.tail.as_slice()));
            self.flushed += self.tail.len();
            self.tail.clear();
        }
        // a column that held the whole graph gives its memory back
        if self.ram_bytes() > 2 * mem.tail_bytes() {
            self.tail = Vec::new();
        }

        Ok(())
    }

    /// Flushes the tail once the run has spilled and the tail has grown past what a spilled
    /// run keeps in memory
    pub fn flush_if_full(&mut self, mem: &Mem) -> Result<()> {
        if mem.spilling() && size_of_val(self.tail.as_slice()) >= mem.tail_bytes() { self.flush(mem) } else { Ok(()) }
    }

    /// Empties the column, keeping its file to write over
    pub fn clear(&mut self) {
        self.tail.clear();
        self.flushed = 0;
    }

    /// Elements `a..b`, borrowed when they are all in memory
    pub fn range(&self, a: usize, b: usize) -> Result<Cow<'_, [T]>> {
        if a >= self.flushed {
            return Ok(Cow::Borrowed(&self.tail[a - self.flushed..b - self.flushed]));
        }

        let mut out = Vec::with_capacity(b - a);
        let on_disk = b.min(self.flushed);
        // SAFETY: T is Pod, so all-zero bytes are a value; read_elems overwrites them
        out.resize(on_disk - a, unsafe { std::mem::zeroed() });
        read_elems(self.file.as_ref().expect("flushed elements are in the file"), &mut out, a)?;
        if b > self.flushed {
            out.extend_from_slice(&self.tail[..b - self.flushed]);
        }
        Ok(Cow::Owned(out))
    }

    /// The column again from the array [`Column::finish`] made of it, to append to: its
    /// vector, or its file with nothing left in memory
    pub fn resume(a: Arr<T>) -> Self {
        match a {
            Arr::Ram(tail) => Self { tail, file: None, flushed: 0 },
            Arr::Map(m) => {
                let flushed = m.len;
                Self { tail: Vec::new(), file: Some(m.into_file()), flushed }
            }
            Arr::Pool(_) => unreachable!("a finished column is never a pooled array"),
        }
    }

    /// The whole column as an array: its vector, or its file mapped once the tail is in it
    pub fn finish(mut self, mem: &Mem) -> Result<Arr<T>> {
        if self.file.is_none() {
            return Ok(Arr::Ram(self.tail));
        }

        self.flush(mem)?;
        if self.flushed == 0 {
            return Ok(Arr::Ram(Vec::new()));
        }
        let file = self.file.take().expect("flushed above");
        Ok(Arr::Map(Mapped::new(file, self.flushed)?))
    }
}

/// A stack that keeps its top in memory and, once the run spills, the rest in a file
pub(super) struct SpillStack<T: Pod> {
    top: Vec<T>,
    cap: usize,
    file: Option<File>,
    below: usize,
}

impl<T: Pod> SpillStack<T> {
    pub fn new(mem: &Mem) -> Self {
        Self { top: Vec::new(), cap: mem.window::<T>(), file: None, below: 0 }
    }

    pub fn push(&mut self, v: T, mem: &Mem) -> Result<()> {
        if self.top.len() >= self.cap {
            // the lower half goes to the file, so the next pops and pushes stay in memory
            let half = self.cap / 2;
            if self.file.is_none() {
                self.file = Some(mem.file()?);
            }
            write_elems(self.file.as_ref().expect("made above"), &self.top[..half], self.below)?;
            mem.count(half * size_of::<T>());
            self.below += half;
            self.top.drain(..half);
        }

        self.top.push(v);
        Ok(())
    }

    /// Brings elements back from the file when the top is empty
    fn refill(&mut self) -> Result<()> {
        if self.top.is_empty() && self.below > 0 {
            let k = (self.cap / 2).clamp(1, self.below);
            // SAFETY: T is Pod, so all-zero bytes are a value; read_elems overwrites them
            self.top.resize(k, unsafe { std::mem::zeroed() });
            read_elems(self.file.as_ref().expect("spilled elements are in the file"), &mut self.top, self.below - k)?;
            self.below -= k;
        }

        Ok(())
    }

    pub fn pop(&mut self) -> Result<Option<T>> {
        self.refill()?;
        Ok(self.top.pop())
    }

    pub fn last_mut(&mut self) -> Result<Option<&mut T>> {
        self.refill()?;
        Ok(self.top.last_mut())
    }

    pub fn last(&mut self) -> Result<Option<T>> {
        Ok(self.last_mut()?.copied())
    }
}

/// A first-in first-out queue that keeps its two ends in memory and, once the run spills, its
/// middle in a file
pub(super) struct SpillQueue<T: Pod> {
    head: VecDeque<T>,
    tail: Vec<T>,
    cap: usize,
    file: Option<File>,
    rd: usize,
    wr: usize,
}

impl<T: Pod> SpillQueue<T> {
    pub fn new(mem: &Mem) -> Self {
        Self { head: VecDeque::new(), tail: Vec::new(), cap: mem.window::<T>(), file: None, rd: 0, wr: 0 }
    }

    pub fn push(&mut self, v: T, mem: &Mem) -> Result<()> {
        self.tail.push(v);
        if self.tail.len() >= self.cap {
            if self.file.is_none() {
                self.file = Some(mem.file()?);
            }
            write_elems(self.file.as_ref().expect("made above"), &self.tail, self.wr)?;
            mem.count(size_of_val(self.tail.as_slice()));
            self.wr += self.tail.len();
            self.tail.clear();
        }

        Ok(())
    }

    pub fn pop(&mut self) -> Result<Option<T>> {
        if let Some(v) = self.head.pop_front() {
            return Ok(Some(v));
        }

        if self.rd < self.wr {
            let k = self.cap.min(self.wr - self.rd);
            // SAFETY: T is Pod, so all-zero bytes are a value; read_elems overwrites them
            let mut buf = vec![unsafe { std::mem::zeroed() }; k];
            read_elems(self.file.as_ref().expect("written elements are in the file"), &mut buf, self.rd)?;
            self.rd += k;
            if self.rd == self.wr {
                // the file's elements are all in memory now, so it is written from its start again
                (self.rd, self.wr) = (0, 0);
            }
            self.head = VecDeque::from(buf);
        } else {
            self.head = VecDeque::from(std::mem::take(&mut self.tail));
        }

        Ok(self.head.pop_front())
    }
}

/// A double-ended queue for a 0-1 breadth-first search, popped at the front only: elements
/// pushed at the front come out in the reverse of their order, before those pushed at the
/// back, which come out in theirs, as a `VecDeque` gives them
pub(super) struct SpillDeque<T: Pod> {
    front: SpillStack<T>,
    back: SpillQueue<T>,
}

impl<T: Pod> SpillDeque<T> {
    pub fn new(mem: &Mem) -> Self {
        Self { front: SpillStack::new(mem), back: SpillQueue::new(mem) }
    }

    pub fn push_front(&mut self, v: T, mem: &Mem) -> Result<()> {
        self.front.push(v, mem)
    }

    pub fn push_back(&mut self, v: T, mem: &Mem) -> Result<()> {
        self.back.push(v, mem)
    }

    pub fn pop_front(&mut self) -> Result<Option<T>> {
        match self.front.pop()? {
            Some(v) => Ok(Some(v)),
            None => self.back.pop(),
        }
    }
}

/// Keeps the spilled run's resident set near its budget by dropping the pages of its file
/// mappings from the process; the page cache keeps them, dirty ones until written back, so a
/// later read faults them in again without reading the disk while memory allows
#[cfg(target_os = "linux")]
mod governor {
    use std::sync::Mutex;
    use std::time::Duration;

    /// The live mappings: (address, bytes)
    static MAPS: Mutex<Vec<(usize, usize)>> = Mutex::new(Vec::new());

    /// The memories that have spilled, the least of their caps, and whether the thread that
    /// holds the process to it runs
    struct Watched {
        users: usize,
        cap: u64,
        running: bool,
    }

    static WATCHED: Mutex<Watched> = Mutex::new(Watched { users: 0, cap: u64::MAX, running: false });

    /// How often the thread reads the resident set. Faulting pages in from the page cache
    /// takes at most a few hundred MB in that time, which the 1/16 margin below the cap
    /// leaves room for at budgets of a few GiB and more
    const EVERY: Duration = Duration::from_millis(10);

    /// Keeps the process's resident set near `cap` while it lives: a thread, the first
    /// starts, drops the mapped pages every time the set passes 15/16 of it, whatever the
    /// pass is doing, and ends once no memory that has spilled is left
    pub struct Watch;

    pub fn watch(cap: u64) -> Watch {
        let mut w = WATCHED.lock().unwrap_or_else(|e| e.into_inner());
        w.users += 1;
        w.cap = w.cap.min(cap);
        if !w.running {
            // without the thread the kernel alone decides what stays resident, as elsewhere
            w.running = std::thread::Builder::new().name("live-rss".into()).spawn(run).is_ok();
        }
        Watch
    }

    impl Drop for Watch {
        fn drop(&mut self) {
            let mut w = WATCHED.lock().unwrap_or_else(|e| e.into_inner());
            w.users -= 1;
            if w.users == 0 {
                w.cap = u64::MAX;
            }
        }
    }

    fn run() {
        loop {
            std::thread::sleep(EVERY);
            let cap = {
                let mut w = WATCHED.lock().unwrap_or_else(|e| e.into_inner());
                if w.users == 0 {
                    w.running = false;
                    return;
                }
                w.cap
            };
            trim(cap - cap / 16);
        }
    }

    pub fn register(at: usize, len: usize) {
        MAPS.lock().unwrap_or_else(|e| e.into_inner()).push((at, len));
    }

    pub fn unregister(at: usize) {
        MAPS.lock().unwrap_or_else(|e| e.into_inner()).retain(|&(a, _)| a != at);
    }

    /// The process's resident set in bytes, from `/proc/self/statm`
    pub fn resident() -> Option<u64> {
        let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
        let pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
        // SAFETY: sysconf reads a constant
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        Some(pages * u64::try_from(page).ok()?)
    }

    fn trim(budget: u64) {
        if resident().is_none_or(|r| r <= budget) {
            return;
        }

        // the lock keeps each mapping alive while it is trimmed: a mapping unregisters,
        // under the lock, before it is unmapped
        for &(at, len) in MAPS.lock().unwrap_or_else(|e| e.into_inner()).iter() {
            // SAFETY: each range is a live shared mapping of a file; MADV_DONTNEED on one
            // only unmaps its pages from the process, whose contents the page cache and the
            // file keep, so a thread reading or writing it meanwhile faults them back in
            unsafe { libc::madvise(at as *mut libc::c_void, len, libc::MADV_DONTNEED) };
        }
    }
}

/// Elsewhere the kernel alone decides which mapped pages stay resident
#[cfg(not(target_os = "linux"))]
mod governor {
    pub fn register(_: usize, _: usize) {}

    pub fn unregister(_: usize) {}

    pub fn resident() -> Option<u64> {
        None
    }

    pub struct Watch;

    pub fn watch(_: u64) -> Watch {
        Watch
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spilled(budget: u64) -> (Mem, PathBuf) {
        let root = std::env::temp_dir().join(format!("warpspec-live-store-test-{}-{budget}", std::process::id()));
        let mem = Mem::new(&LiveSpill { dir: root.clone(), ram: budget });
        mem.start_spilling();
        (mem, root)
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn an_array_past_the_budget_goes_to_a_file() {
        // the test process's resident set is past one byte already
        let root = std::env::temp_dir().join(format!("warpspec-live-store-test-{}-resident", std::process::id()));
        let mem = Mem::new(&LiveSpill { dir: root.clone(), ram: 1 });
        assert!(!mem.spilling());
        let mut a = mem.zeroed::<u32>(4096).unwrap();
        assert!(mem.spilling() && matches!(a, Arr::Map(_)));
        a[4095] = 7;
        assert_eq!((a[0], a[4095], mem.written()), (0, 7, 4096 * 4));
        drop(a);
        drop(mem);
        assert!(!root.exists() || std::fs::read_dir(&root).unwrap().count() == 0);
    }

    #[test]
    fn spilled_stack_queue_and_deque_keep_their_order() {
        // a 0-byte budget keeps a window of 64 elements, so a few thousand go through the file
        let (mem, root) = spilled(0);
        let mut s = SpillStack::<u32>::new(&mem);
        for i in 0..5000 {
            s.push(i, &mem).unwrap();
        }
        for i in (0..5000).rev() {
            assert_eq!(s.pop().unwrap(), Some(i));
        }
        assert_eq!(s.pop().unwrap(), None);

        let mut q = SpillQueue::<u64>::new(&mem);
        let mut want = VecDeque::new();
        // pushes and pops interleaved, so the file is read while it is written
        for i in 0..20_000u64 {
            q.push(i, &mem).unwrap();
            want.push_back(i);
            if i % 3 == 0 {
                assert_eq!(q.pop().unwrap(), want.pop_front());
            }
        }
        while let Some(w) = want.pop_front() {
            assert_eq!(q.pop().unwrap(), Some(w));
        }
        assert_eq!(q.pop().unwrap(), None);

        let mut d = SpillDeque::<u32>::new(&mem);
        let mut want = VecDeque::new();
        for i in 0..10_000u32 {
            if i % 5 == 0 {
                d.push_front(i, &mem).unwrap();
                want.push_front(i);
            } else {
                d.push_back(i, &mem).unwrap();
                want.push_back(i);
            }
            if i % 7 == 0 {
                assert_eq!(d.pop_front().unwrap(), want.pop_front());
            }
        }
        while let Some(w) = want.pop_front() {
            assert_eq!(d.pop_front().unwrap(), Some(w));
        }
        assert!(mem.written() > 0);

        let mut c = Column::<u64>::new();
        for i in 0..1000 {
            c.push(i);
            if i == 500 {
                c.flush(&mem).unwrap();
            }
        }
        assert_eq!(c.range(490, 510).unwrap().as_ref(), (490..510).collect::<Vec<_>>());
        assert_eq!(c.range(999, 1000).unwrap().as_ref(), [999]);
        let a = c.finish(&mem).unwrap();
        assert!(matches!(a, Arr::Map(_)));
        assert_eq!(&a[..], (0..1000).collect::<Vec<_>>());
        let mut z = mem.zeroed::<u32>(10_000).unwrap();
        z[9_999] = 7;
        assert_eq!(z.iter().map(|&x| u64::from(x)).sum::<u64>(), 7);

        // every file is unlinked once made, and the directory goes with the run
        let dir = std::fs::read_dir(&root).unwrap().next().unwrap().unwrap().path();
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);
        drop((s, q, d, a, z));
        drop(mem);
        assert_eq!(std::fs::read_dir(&root).unwrap().count(), 0);
        std::fs::remove_dir(&root).unwrap();
    }
}
