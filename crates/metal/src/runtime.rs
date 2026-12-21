//! A thin Metal layer: the system GPU and one command queue, MSL compiled from source at run
//! time, shared-storage buffers and command buffers whose status is checked before their
//! results are read
//!
//! A program compiled with a pipeline cache directory keeps its compute pipelines' GPU code in
//! an `MTLBinaryArchive` there, one file per program, device and OS build, so a later run
//! loads them instead of compiling them again even when the OS's own shader cache has dropped
//! them. The archive is only ever a cache: one that fails to load, misses or cannot be written
//! leaves the pipeline compiled from the library as before
//!
//! Apple silicon memory is unified, so every buffer uses shared storage: the host reads and
//! writes a buffer's contents directly, and only ever while no queued command can touch it

use std::cell::Cell;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use eyre::{Result, bail, eyre};
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_foundation::{NSArray, NSOperatingSystemVersion, NSProcessInfo, NSString, NSURL};
use objc2_metal::{
    MTLBinaryArchive, MTLBinaryArchiveDescriptor, MTLBuffer, MTLCommandBuffer,
    MTLCommandBufferStatus, MTLCommandEncoder, MTLCommandQueue, MTLCompileOptions,
    MTLComputeCommandEncoder, MTLComputePipelineDescriptor, MTLComputePipelineState,
    MTLCreateSystemDefaultDevice, MTLDevice, MTLGPUFamily, MTLLanguageVersion, MTLLibrary,
    MTLMathMode, MTLPipelineOption, MTLResourceOptions, MTLSize,
};
use sha2::{Digest, Sha256};

/// Metal refused to compile the MSL or to build a kernel's pipeline from it, a failure of
/// the lowering or of Metal's compiler rather than of the search, which a caller can route to
/// the CPU
#[derive(Debug)]
pub struct CompileError(pub String);

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CompileError {}

/// A buffer Metal could not give: past its one-buffer limit, or more than the device would
/// allocate. A limit of the machine rather than of the model, which a caller can route to
/// the CPU
#[derive(Debug)]
pub struct AllocError(pub String);

impl std::fmt::Display for AllocError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for AllocError {}

/// Numbers this process's `Gpu` queues so every `Buffer` and `Batch` enforces single-queue ownership.
static NEXT_QUEUE_ID: AtomicU64 = AtomicU64::new(1);

/// The system GPU and the queue every command buffer goes through
pub struct Gpu {
    pub device: Retained<ProtocolObject<dyn MTLDevice>>,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    queue_id: u64,
}

/// A compiled MSL library and how long compiling it took
pub struct Library {
    lib: Retained<ProtocolObject<dyn MTLLibrary>>,
    pub compile_s: f64,
    /// The binary archive its pipelines come from and go to, when compiled with a cache
    archive: Option<Archive>,
}

impl Library {
    /// Writes back the pipelines the binary archive gained, as dropping the library does,
    /// and gives how the archive served them
    pub fn finish(self) -> ArchiveUse {
        let Some(a) = &self.archive else {
            return ArchiveUse::Off;
        };
        if a.status.get() == Status::Unsaved {
            a.save();
        }
        ArchiveUse::On {
            loaded: a.loaded,
            hits: a.hits.get(),
            misses: a.misses.get(),
            stored: a.status.get() == Status::Saved,
        }
    }
}

/// How a library's binary archive served its pipelines
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArchiveUse {
    /// Compiled without a pipeline cache directory
    Off,
    On {
        /// An archive from an earlier run was there and loaded
        loaded: bool,
        /// Pipelines the archive held
        hits: u32,
        /// Pipelines compiled and added to it
        misses: u32,
        /// The archive file holds every pipeline the library built, so the next run with
        /// the same program loads them all
        stored: bool,
    },
}

impl ArchiveUse {
    /// `off`, `warm` when every pipeline came from the archive, else `cold`
    pub fn as_str(self) -> &'static str {
        match self {
            ArchiveUse::Off => "off",
            ArchiveUse::On {
                misses: 0, hits, ..
            } if hits > 0 => "warm",
            ArchiveUse::On { .. } => "cold",
        }
    }
}

/// What a library still does with its binary archive
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    /// The file holds every pipeline the archive does
    Saved,
    /// The archive holds pipelines the file lacks, written when the library is dropped
    Unsaved,
    /// Adding to the archive or writing it failed, so it is only read from
    ReadOnly,
    /// A pipeline build that read the archive failed, so it is left out of every later one
    Off,
}

/// A program's binary archive and the file it lives in
struct Archive {
    raw: Retained<ProtocolObject<dyn MTLBinaryArchive>>,
    dir: warpspec_cachefile::CacheDir,
    name: String,
    loaded: bool,
    hits: Cell<u32>,
    misses: Cell<u32>,
    status: Cell<Status>,
}

/// The extension of a binary archive in a pipeline cache directory
const ARCHIVE_EXT: &str = "metalarchive";

/// A pipeline that took this long to compile is written back at once, so a run stopped
/// before its library is dropped keeps it; quicker ones are written together at the drop,
/// as rewriting the growing archive after each costs more than compiling them
const SAVE_NOW_S: f64 = 0.1;

/// Numbers this process's temporary archive files, so two libraries never share one
static WRITES: AtomicU64 = AtomicU64::new(0);

/// Counts successful binary-archive writes in this process so callers can tell the cache
/// session it wrote only when an archive file was actually written, with no directory listing
static SAVED_WRITES: AtomicU64 = AtomicU64::new(0);

/// How many binary-archive files this process has written into a pipeline cache
pub fn archive_writes() -> u64 {
    SAVED_WRITES.load(Ordering::Acquire)
}

impl Drop for Library {
    fn drop(&mut self) {
        if let Some(a) = &self.archive
            && a.status.get() == Status::Unsaved
        {
            a.save();
        }
    }
}

/// What the compiled code depends on besides the source: the GPU and its architecture, the
/// OS build (which ships the Metal compiler and the GPU driver), and the compile options, as a
/// hex prefix every archive file of this machine shares
fn environment_key(device: &ProtocolObject<dyn MTLDevice>) -> String {
    let os = NSProcessInfo::processInfo()
        .operatingSystemVersionString()
        .to_string();
    let key = hex(&[
        device.name().to_string().as_bytes(),
        device.architecture().name().to_string().as_bytes(),
        os.as_bytes(),
        COMPILE_OPTIONS.as_bytes(),
    ]);
    key[..16].to_string()
}

/// The options every program compiles with, folded into the archive key
const COMPILE_OPTIONS: &str = "msl-3.2 math-safe";

/// Lowercase hex SHA-256 of `parts`, each length-prefixed so no two lists collide
fn hex(parts: &[&[u8]]) -> String {
    let mut h = Sha256::new();
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// The archive filename for `source` on this machine
fn archive_name(device: &ProtocolObject<dyn MTLDevice>, source: &str) -> String {
    let prog = hex(&[source.as_bytes()]);
    format!("{}-{}.{ARCHIVE_EXT}", environment_key(device), &prog[..24])
}

/// The archive file for `source` under `dir` on this machine
pub fn archive_path(device: &ProtocolObject<dyn MTLDevice>, dir: &Path, source: &str) -> PathBuf {
    dir.join(archive_name(device, source))
}

impl Archive {
    /// The archive for `source` in `dir`: the one an earlier run wrote, else an empty one,
    /// or None when Metal cannot make even that
    fn open(
        device: &ProtocolObject<dyn MTLDevice>,
        dir: &warpspec_cachefile::CacheDir,
        source: &str,
    ) -> Option<Self> {
        let name = archive_name(device, source);
        let path = dir.path().join(&name);
        let load = |url: Option<&NSURL>| {
            let d = MTLBinaryArchiveDescriptor::new();
            d.setUrl(url);
            device.newBinaryArchiveWithDescriptor_error(&d).ok()
        };
        // only a regular file reachable through real directories under the cache root is loaded,
        // and its time refreshed through the same handle, so a symlink anywhere below the cache
        // root never leads a hit to read, touch or delete a file outside it
        let owned = dir.open_regular(&name).ok();
        let found = owned.as_ref().and_then(|_| {
            load(Some(&NSURL::fileURLWithPath(&NSString::from_str(
                &path.to_string_lossy(),
            ))))
        });
        let loaded = found.is_some();
        if let Some(file) = owned.as_ref().filter(|_| loaded) {
            warpspec_cachefile::touch_if_stale(file);
        } else if owned.is_some() {
            // a regular cache file Metal refuses, truncated or from another driver the key
            // missed, goes now through the root-anchored path, so any file there when this
            // archive is written is another run's good one
            let _ = dir.remove_regular(&name);
        }
        let raw = found.or_else(|| load(None))?;
        Some(Archive {
            raw,
            dir: dir.clone(),
            name,
            loaded,
            hits: Cell::new(0),
            misses: Cell::new(0),
            status: Cell::new(Status::Saved),
        })
    }

    /// Writes the archive beside its file and renames it over, so a reader never sees half
    /// of one. A larger file another run wrote in the meantime holds more pipelines than
    /// this one adds, and is kept
    fn save(&self) {
        if self.dir.ensure_dir().is_err() {
            self.status.set(Status::ReadOnly);
            return;
        }
        let path = self.dir.path().join(&self.name);
        if let Ok(meta) = std::fs::symlink_metadata(&path)
            && !meta.is_file()
        {
            self.status.set(Status::ReadOnly);
            return;
        }
        let n = WRITES.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_extension(format!("{ARCHIVE_EXT}.partial-{}-{n}", std::process::id()));
        if std::fs::symlink_metadata(&tmp).is_ok() {
            self.status.set(Status::ReadOnly);
            return;
        }
        let url = NSURL::fileURLWithPath(&NSString::from_str(&tmp.to_string_lossy()));
        let written = self.raw.serializeToURL_error(&url).is_ok();
        let size = |p: &Path| {
            std::fs::symlink_metadata(p)
                .ok()
                .filter(|m| m.is_file())
                .map(|m| m.len())
        };
        let target_ok = match std::fs::symlink_metadata(&path) {
            Ok(m) => m.is_file(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
            Err(_) => false,
        };
        let fuller = written && size(&path) > size(&tmp);
        let wrote = written
            && target_ok
            && !fuller
            && self.dir.verify_dir().is_ok()
            && std::fs::rename(&tmp, &path).is_ok();
        if wrote {
            SAVED_WRITES.fetch_add(1, Ordering::Release);
        }
        let ok = written && (fuller || wrote);
        let _ = std::fs::remove_file(&tmp);
        self.status
            .set(if ok { Status::Saved } else { Status::ReadOnly });
    }
}

/// The pipeline `with` builds reading the archive, or, when Metal refuses that, the one
/// `without` builds: the archive is left out of every later build, so a fault in it costs only
/// the reuse
fn past_archive<T, E>(
    archive: &Archive,
    with: impl FnOnce() -> Result<T, E>,
    without: impl FnOnce() -> Result<T, E>,
) -> Result<T, E> {
    with().or_else(|_| {
        archive.status.set(Status::Off);
        without()
    })
}

/// A compute pipeline for one kernel function
pub struct Kernel {
    max_threads: NonZeroUsize,
    pso: Retained<ProtocolObject<dyn MTLComputePipelineState>>,
    pub name: String,
}

impl Kernel {
    /// The most threads a threadgroup of this kernel may have, given its register use
    pub fn max_threads(&self) -> NonZeroUsize {
        self.max_threads
    }

    /// The SIMD-group width
    pub fn simd_width(&self) -> usize {
        self.pso.threadExecutionWidth()
    }
}

/// A shared-storage buffer of `bytes` bytes
pub struct Buffer {
    raw: Retained<ProtocolObject<dyn MTLBuffer>>,
    pub bytes: usize,
    /// Immutable requested byte length (unpadded when created via `GpuDevice::alloc`).
    logical_bytes: usize,
    owner: u64,
}

impl Buffer {
    /// The contents as `T`s; the caller makes sure no queued command uses the buffer
    pub fn ptr<T>(&self) -> *mut T {
        self.raw.contents().as_ptr().cast()
    }

    /// The contents as a slice of `len` `T`s
    ///
    /// # Safety
    /// No command that writes the buffer may be queued or running, and `len * size_of::<T>()`
    /// must fit in the buffer
    pub unsafe fn slice<T>(&self, len: usize) -> &[T] {
        debug_assert!(len * size_of::<T>() <= self.bytes);
        // SAFETY: the caller's contract, and shared storage is host-visible
        unsafe { std::slice::from_raw_parts(self.ptr::<T>(), len) }
    }

    /// The contents as a mutable slice of `len` `T`s
    ///
    /// # Safety
    /// As for `slice`, and no command may read the buffer either
    #[allow(clippy::mut_from_ref)]
    pub unsafe fn slice_mut<T>(&self, len: usize) -> &mut [T] {
        debug_assert!(len * size_of::<T>() <= self.bytes);
        // SAFETY: the caller's contract
        unsafe { std::slice::from_raw_parts_mut(self.ptr::<T>(), len) }
    }
}

/// One argument of a dispatch, bound at its index in order
pub enum Arg<'a> {
    Buf(&'a Buffer),
    /// Bytes copied into the command (`setBytes`), at most 4 KiB
    Bytes(&'a [u8]),
}

impl Gpu {
    /// The system default GPU. Fails before macOS 15, whose Metal first has MSL 3.2 and
    /// `MTLMathMode`, so a caller can fall back to the CPU instead of aborting on a missing
    /// selector, and on a GPU that is not Apple silicon's
    pub fn new() -> Result<Self> {
        let at_least = NSOperatingSystemVersion {
            majorVersion: 15,
            minorVersion: 0,
            patchVersion: 0,
        };
        if !NSProcessInfo::processInfo().isOperatingSystemAtLeastVersion(at_least) {
            bail!(
                "the Metal backend needs macOS 15 or later, not {}",
                NSProcessInfo::processInfo().operatingSystemVersionString()
            );
        }
        let device = MTLCreateSystemDefaultDevice().ok_or_else(|| eyre!("no Metal device"))?;
        // the kernels are verified on Apple silicon (Apple7 and newer) only, so an Intel Mac's
        // Intel or AMD GPU is refused rather than trusted with a search nobody has checked on it
        if !device.supportsFamily(MTLGPUFamily::Apple7) {
            bail!(
                "the Metal backend runs on Apple silicon GPUs only, not {}",
                device.name()
            );
        }
        let queue = device
            .newCommandQueue()
            .ok_or_else(|| eyre!("Metal could not create a command queue"))?;
        Ok(Self {
            device,
            queue,
            queue_id: NEXT_QUEUE_ID.fetch_add(1, Ordering::Relaxed),
        })
    }

    /// The GPU's name, such as `Apple M4 Pro`
    pub fn name(&self) -> String {
        self.device.name().to_string()
    }

    /// The most bytes one buffer may hold
    pub fn max_buffer(&self) -> usize {
        self.device.maxBufferLength()
    }

    /// The device memory Metal recommends a process keeps resident
    pub fn working_set(&self) -> u64 {
        self.device.recommendedMaxWorkingSetSize()
    }

    /// Compiles `source` as MSL 3.2 with IEEE-safe math. The OS caches compiled shaders per
    /// source, so a repeat compile of the same text is much cheaper than the first
    pub fn compile(&self, source: &str) -> Result<Library> {
        self.compile_cached(source, None)
    }

    /// `compile`, with the pipelines kept in a binary archive under `cache` when one is given
    pub fn compile_cached(
        &self,
        source: &str,
        cache: Option<&warpspec_cachefile::CacheDir>,
    ) -> Result<Library> {
        let start = Instant::now();
        let opts = MTLCompileOptions::new();
        opts.setLanguageVersion(MTLLanguageVersion::Version3_2);
        opts.setMathMode(MTLMathMode::Safe);
        let lib = self
            .device
            .newLibraryWithSource_options_error(&NSString::from_str(source), Some(&opts))
            .map_err(|e| {
                let text = e.localizedDescription().to_string();
                let errors: Vec<&str> = text
                    .lines()
                    .filter(|l| l.contains("error"))
                    .take(12)
                    .collect();
                eyre::Report::new(CompileError(format!(
                    "MSL compile failed:\n{}",
                    if errors.is_empty() {
                        text.clone()
                    } else {
                        errors.join("\n")
                    }
                )))
            })?;
        let archive = cache.and_then(|dir| Archive::open(&self.device, dir, source));
        Ok(Library {
            lib,
            compile_s: start.elapsed().as_secs_f64(),
            archive,
        })
    }

    /// The pipeline for kernel `name` of `lib`: from the library's binary archive when it
    /// holds it, else compiled and added to the archive. A pipeline Metal fails to build
    /// with the archive is built without it, as is every later one of the library
    pub fn kernel(&self, lib: &Library, name: &str) -> Result<Kernel> {
        let f = lib
            .lib
            .newFunctionWithName(&NSString::from_str(name))
            .ok_or_else(|| {
                eyre::Report::new(CompileError(format!(
                    "the MSL library has no kernel {name}"
                )))
            })?;
        let refused = |e: Retained<objc2_foundation::NSError>| {
            eyre::Report::new(CompileError(format!(
                "pipeline for {name}: {}",
                e.localizedDescription()
            )))
        };
        let kernel = |pso: Retained<ProtocolObject<dyn MTLComputePipelineState>>| {
            let max_threads =
                NonZeroUsize::new(pso.maxTotalThreadsPerThreadgroup()).ok_or_else(|| {
                    eyre::Report::new(CompileError(format!(
                        "pipeline for {name} allows no threads"
                    )))
                })?;
            Ok(Kernel {
                pso,
                max_threads,
                name: name.to_owned(),
            })
        };
        let plain = || {
            self.device
                .newComputePipelineStateWithFunction_error(&f)
                .map_err(refused)
        };
        let Some(archive) = lib
            .archive
            .as_ref()
            .filter(|a| a.status.get() != Status::Off)
        else {
            return kernel(plain()?);
        };
        let desc = MTLComputePipelineDescriptor::new();
        desc.setComputeFunction(Some(&f));
        desc.setBinaryArchives(Some(&NSArray::from_retained_slice(std::slice::from_ref(
            &archive.raw,
        ))));
        let build = |opts: MTLPipelineOption| {
            self.device
                .newComputePipelineStateWithDescriptor_options_reflection_error(&desc, opts, None)
        };
        // a lookup that only succeeds when the archive holds the pipeline
        if let Ok(pso) = build(MTLPipelineOption::FailOnBinaryArchiveMiss) {
            archive.hits.set(archive.hits.get() + 1);
            return kernel(pso);
        }
        archive.misses.set(archive.misses.get() + 1);
        if archive.status.get() != Status::ReadOnly {
            // adding compiles the pipeline into the archive, so the build after it finds it
            let start = Instant::now();
            if archive
                .raw
                .addComputePipelineFunctionsWithDescriptor_error(&desc)
                .is_err()
            {
                archive.status.set(Status::ReadOnly);
            } else if start.elapsed().as_secs_f64() >= SAVE_NOW_S {
                archive.save();
            } else {
                archive.status.set(Status::Unsaved);
            }
        }
        let pso = past_archive(
            archive,
            || build(MTLPipelineOption::None).map_err(refused),
            plain,
        )?;
        kernel(pso)
    }

    /// A shared buffer of `bytes` bytes (at least one), zeroed
    pub fn buffer(&self, bytes: usize, what: &str) -> Result<Buffer> {
        let bytes = bytes.max(16);
        if bytes > self.max_buffer() {
            return Err(AllocError(format!(
                "{what}: {bytes} bytes exceeds Metal's {}-byte buffer limit",
                self.max_buffer()
            ))
            .into());
        }
        let raw = self
            .device
            .newBufferWithLength_options(bytes, MTLResourceOptions::StorageModeShared)
            .ok_or_else(|| AllocError(format!("{what}: Metal could not allocate {bytes} bytes")))?;
        Ok(Buffer {
            raw,
            bytes,
            logical_bytes: bytes,
            owner: self.queue_id,
        })
    }

    /// A command buffer to encode dispatches into
    pub fn batch(&self) -> Result<Batch> {
        let cb = self
            .queue
            .commandBuffer()
            .ok_or_else(|| eyre!("Metal could not create a command buffer"))?;
        let enc = cb
            .computeCommandEncoder()
            .ok_or_else(|| eyre!("Metal could not create a compute encoder"))?;
        Ok(Batch {
            cb,
            enc: Some(enc),
            owner: self.queue_id,
        })
    }
}

impl warpspec_gpu::GpuDevice for Gpu {
    type Buffer = Buffer;
    type Error = eyre::Report;

    fn name(&self) -> String {
        Gpu::name(self)
    }

    fn memory_bytes(&self) -> u64 {
        self.working_set()
    }

    fn alloc(&self, words: u64) -> Result<Buffer> {
        let bytes = words
            .checked_mul(8)
            .and_then(|b| usize::try_from(b).ok())
            .ok_or_else(|| eyre!("buffer of {words} words overflows usize"))?;
        let mut buf = self.buffer(bytes, "GPU buffer")?;
        buf.logical_bytes = bytes;
        Ok(buf)
    }

    fn try_alloc(&self, words: u64) -> Result<Option<Buffer>> {
        match <Self as warpspec_gpu::GpuDevice>::alloc(self, words) {
            Ok(b) => Ok(Some(b)),
            Err(e) if e.downcast_ref::<AllocError>().is_some() => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn zero(&self, buf: &mut Buffer) -> Result<()> {
        if buf.owner != self.queue_id {
            bail!("buffer belongs to another Metal Gpu queue");
        }
        // Ensure no previously committed async command buffer on this queue is using `buf`.
        self.synchronize()?;
        let len = buf.logical_bytes.min(buf.raw.length());
        // SAFETY: `buf` belongs exclusively to this queue, `self.synchronize()` completed all
        // queued GPU work on it, and `len <= buf.raw.length()`.
        unsafe { std::slice::from_raw_parts_mut(buf.ptr::<u8>(), len).fill(0) };
        Ok(())
    }

    fn upload(&self, buf: &mut Buffer, offset_words: u64, data: &[u64]) -> Result<()> {
        if buf.owner != self.queue_id {
            bail!("buffer belongs to another Metal Gpu queue");
        }
        let off = usize::try_from(offset_words)?;
        let end = off
            .checked_add(data.len())
            .ok_or_else(|| eyre!("upload offset overflow"))?;
        let len = buf.logical_bytes.min(buf.raw.length());
        if end.checked_mul(8).is_none_or(|b| b > len) {
            bail!("upload of {} words at {off} exceeds buffer", data.len());
        }
        self.synchronize()?;
        // SAFETY: `buf` belongs exclusively to this queue, `self.synchronize()` completed all
        // queued GPU work on it, and `end * 8 <= len <= buf.raw.length()`.
        unsafe {
            std::slice::from_raw_parts_mut(buf.ptr::<u64>(), end)[off..end].copy_from_slice(data);
        }
        Ok(())
    }

    fn download(&self, buf: &Buffer, offset_words: u64, out: &mut [u64]) -> Result<()> {
        if buf.owner != self.queue_id {
            bail!("buffer belongs to another Metal Gpu queue");
        }
        let off = usize::try_from(offset_words)?;
        let end = off
            .checked_add(out.len())
            .ok_or_else(|| eyre!("download offset overflow"))?;
        let len = buf.logical_bytes.min(buf.raw.length());
        if end.checked_mul(8).is_none_or(|b| b > len) {
            bail!("download of {} words at {off} exceeds buffer", out.len());
        }
        self.synchronize()?;
        // SAFETY: `buf` belongs exclusively to this queue, `self.synchronize()` completed all
        // queued GPU work on it, and `end * 8 <= len <= buf.raw.length()`.
        out.copy_from_slice(unsafe {
            &std::slice::from_raw_parts(buf.ptr::<u64>(), end)[off..end]
        });
        Ok(())
    }

    fn copy(&self, dst: &mut Buffer, src: &Buffer, words: u64) -> Result<()> {
        if dst.owner != self.queue_id || src.owner != self.queue_id {
            bail!("buffer belongs to another Metal Gpu queue");
        }
        let n = usize::try_from(words)?;
        let bytes = n.checked_mul(8).ok_or_else(|| eyre!("copy overflow"))?;
        let dst_len = dst.logical_bytes.min(dst.raw.length());
        let src_len = src.logical_bytes.min(src.raw.length());
        if bytes > dst_len || bytes > src_len {
            bail!("copy of {words} words exceeds buffer");
        }
        self.synchronize()?;
        // SAFETY: both buffers belong exclusively to this queue, `self.synchronize()` completed
        // all queued GPU work on it, `dst` and `src` cannot alias, and `bytes` fits both.
        unsafe {
            std::slice::from_raw_parts_mut(dst.ptr::<u64>(), n)
                .copy_from_slice(std::slice::from_raw_parts(src.ptr::<u64>(), n));
        }
        Ok(())
    }

    fn synchronize(&self) -> Result<()> {
        // The command queue is FIFO, so committing and waiting on an empty command buffer
        // waits for every previously committed command buffer on this device to complete.
        self.batch()?.finish()?;
        Ok(())
    }
}

/// An open command buffer with one serial compute encoder: each dispatch sees the writes of
/// the ones encoded before it
pub struct Batch {
    cb: Retained<ProtocolObject<dyn MTLCommandBuffer>>,
    enc: Option<Retained<ProtocolObject<dyn MTLComputeCommandEncoder>>>,
    owner: u64,
}

/// GPU time a finished command buffer took
pub struct Done {
    pub gpu_s: f64,
}

impl Batch {
    /// Encodes `k` over `threads` threads in threadgroups of `group`, with `args` bound at
    /// indices 0, 1, ...
    pub fn dispatch(&mut self, k: &Kernel, args: &[Arg], threads: u64, group: NonZeroUsize) {
        let enc = self.bind(k, args);
        let groups = crate::threadgroups(threads, group);
        enc.dispatchThreadgroups_threadsPerThreadgroup(
            MTLSize {
                width: groups,
                height: 1,
                depth: 1,
            },
            MTLSize {
                width: group.get(),
                height: 1,
                depth: 1,
            },
        );
    }

    /// Encodes `k` in threadgroups of `group`, as many as the three uints at byte `offset` of
    /// `grid` say when the dispatch runs (an earlier dispatch of this batch may write them)
    pub fn dispatch_indirect(
        &mut self,
        k: &Kernel,
        args: &[Arg],
        grid: &Buffer,
        offset: usize,
        group: NonZeroUsize,
    ) {
        assert_eq!(
            grid.owner, self.owner,
            "indirect grid buffer belongs to another Metal Gpu queue"
        );
        let enc = self.bind(k, args);
        // SAFETY: the grid buffer outlives the command buffer, which retains it, and holds
        // three uints at `offset`
        unsafe {
            enc.dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup(
                &grid.raw,
                offset,
                MTLSize {
                    width: group.get(),
                    height: 1,
                    depth: 1,
                },
            )
        };
    }

    fn bind(
        &self,
        k: &Kernel,
        args: &[Arg],
    ) -> &Retained<ProtocolObject<dyn MTLComputeCommandEncoder>> {
        let enc = self.enc.as_ref().expect("encoder open until commit");
        enc.setComputePipelineState(&k.pso);
        for (i, a) in args.iter().enumerate() {
            match a {
                // SAFETY: the buffer outlives the command buffer, which retains it
                Arg::Buf(b) => {
                    assert_eq!(
                        b.owner, self.owner,
                        "buffer argument belongs to another Metal Gpu queue"
                    );
                    unsafe { enc.setBuffer_offset_atIndex(Some(&b.raw), 0, i) }
                }
                // SAFETY: Metal copies the bytes while encoding
                Arg::Bytes(v) => unsafe {
                    enc.setBytes_length_atIndex(
                        NonNull::new_unchecked(v.as_ptr() as *mut _),
                        v.len(),
                        i,
                    )
                },
            }
        }
        enc
    }

    /// Commits, waits, and fails if the GPU reported an error
    pub fn finish(self) -> Result<Done> {
        self.commit().wait()
    }

    /// Commits without waiting, so the host can encode the next batch meanwhile
    pub fn commit(mut self) -> InFlight {
        if let Some(enc) = self.enc.take() {
            enc.endEncoding();
        }
        self.cb.commit();
        InFlight { cb: self.cb }
    }
}

/// A committed command buffer
pub struct InFlight {
    cb: Retained<ProtocolObject<dyn MTLCommandBuffer>>,
}

impl InFlight {
    /// Waits for the GPU, and fails if it reported an error
    pub fn wait(self) -> Result<Done> {
        self.cb.waitUntilCompleted();
        match self.cb.status() {
            MTLCommandBufferStatus::Completed => Ok(Done {
                gpu_s: self.cb.GPUEndTime() - self.cb.GPUStartTime(),
            }),
            s => {
                let why = self.cb.error().map_or_else(
                    || "unknown error".to_string(),
                    |e| e.localizedDescription().to_string(),
                );
                bail!("Metal command buffer failed ({s:?}): {why}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "#include <metal_stdlib>\nusing namespace metal;\n\
        kernel void one(device uint* x [[buffer(0)]]) { x[0] = 1u; }\n\
        kernel void two(device uint* x [[buffer(0)]]) { x[0] = 2u; }\n";

    /// A pipeline build that fails with an archive Metal had opened falls back to one
    /// without it, and the library leaves the archive alone from then on
    #[test]
    fn a_metal_build_the_archive_breaks_falls_back_to_the_plain_pipeline() {
        let gpu = Gpu::new().expect("a Metal device");
        let dir = std::env::temp_dir().join(format!("ws-archive-off-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let lib = gpu
            .compile_cached(SOURCE, Some(&warpspec_cachefile::CacheDir::root(&dir)))
            .expect("compiles");
        gpu.kernel(&lib, "one").expect("the first pipeline");
        let archive = lib.archive.as_ref().expect("an archive");
        assert_eq!(archive.status.get(), Status::Unsaved);

        let built = past_archive(archive, || Err("refused"), || Ok(7));
        assert_eq!(built, Ok(7));
        assert_eq!(archive.status.get(), Status::Off);
        // later pipelines are built without the archive, which counts them neither way
        let k = gpu.kernel(&lib, "two").expect("the plain pipeline");
        assert!(k.max_threads().get() > 0);
        assert_eq!(
            lib.finish(),
            ArchiveUse::On {
                loaded: false,
                hits: 0,
                misses: 1,
                stored: false,
            }
        );
        // nothing the broken archive held is written
        assert!(!archive_path(&gpu.device, &dir, SOURCE).exists());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
