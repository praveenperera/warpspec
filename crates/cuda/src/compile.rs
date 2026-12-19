//! Compiling a model's whole program (prelude, model, kernels) with NVRTC, and caching what
//! NVRTC made on disk, so a second check of the same model loads its kernels without
//! compiling. The cache key covers everything that changes the output: the source, the
//! target, the options and NVRTC's own version
//!
//! [`compile_direct`] writes the same kernels as PTX with warpspec-ptx instead, with no NVRTC,
//! which the driver compiles when it loads them, and [`compile_direct_program`] the
//! simulation's too

use std::fmt;
use std::io::Read;
use std::time::Instant;

use sha2::{Digest, Sha256};

use warpspec_cachefile::{CacheDir, Replace};
use warpspec_gpu::ChecksRefusal;
use warpspec_lir::gpu::Blocker;
use warpspec_lir::{GpuModule, VerdictReady};
use warpspec_ptx::Target;

use crate::nvrtc::{Nvrtc, NvrtcError};
use crate::{Model, Program};

/// A model's kernels, compiled or read from the cache, with the model they were compiled
/// from. Only [`compile`] makes one, so the state layout the search sizes its buffers by is
/// always the one the kernels were built for
#[derive(Clone, Debug)]
pub struct Kernels {
    model: Model,
    program: Program,
    arch: String,
    cubin: Option<Vec<u8>>,
    ptx: Option<String>,
    key: String,
    cached: bool,
    cache_written: bool,
    compile_s: f64,
    compiler: Compiler,
}

/// What made a model's kernels
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Compiler {
    /// NVRTC, of this version as `major.minor`
    Nvrtc(String),
    /// warpspec-ptx's direct PTX emitter, which needs no NVRTC
    DirectPtx,
}

impl fmt::Display for Compiler {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Nvrtc(v) => write!(f, "NVRTC {v}"),
            Self::DirectPtx => f.write_str("the built-in direct PTX emitter"),
        }
    }
}

impl Kernels {
    /// The model they were compiled from
    pub fn model(&self) -> &Model {
        &self.model
    }

    /// Which kernels they are
    pub fn program(&self) -> Program {
        self.program
    }

    /// The target they were compiled for, such as `sm_120`
    pub fn arch(&self) -> &str {
        &self.arch
    }

    /// The machine code for the arch, which the driver loads without compiling again
    pub fn cubin(&self) -> Option<&[u8]> {
        self.cubin.as_deref()
    }

    /// The PTX, which the driver compiles for the GPU it runs on
    pub fn ptx(&self) -> Option<&str> {
        self.ptx.as_deref()
    }

    /// The cache key: a hash of everything that went into the compile
    pub fn key(&self) -> &str {
        &self.key
    }

    /// Whether they came from the cache
    pub fn cached(&self) -> bool {
        self.cached
    }

    /// Whether this compile actually wrote a new cache file on disk
    pub fn cache_written(&self) -> bool {
        self.cache_written
    }

    /// Seconds spent compiling, or reading the cache
    pub fn compile_s(&self) -> f64 {
        self.compile_s
    }

    /// What compiled them
    pub fn compiler(&self) -> &Compiler {
        &self.compiler
    }
}

/// Why a model's kernels could not be had
#[derive(Debug)]
pub enum CompileError {
    /// This NVRTC does not compile for the target, as a toolkit newer than an old GPU does not
    UnsupportedArch {
        arch: String,
        /// NVRTC's version, as `major.minor`
        nvrtc: String,
        /// The compute capabilities it does compile for, such as 120 for sm_120, in order
        supported: Vec<u32>,
    },
    /// The program did not compile; NVRTC's log says why
    Compile { log: String },
    /// No NVRTC, or an NVRTC call failed outside compilation
    Nvrtc(NvrtcError),
    /// The direct PTX emitter does not translate the model
    Direct(Blocker),
    /// The GPU is older than the direct PTX emitter's oldest target ([`warpspec_ptx::MIN_SM`]);
    /// the caller says what compiles for it, as only it knows which compilers a check may use
    ArchTooOld { arch: String },
    /// The model holds integers wider than NVRTC compiles on this platform ([`NVRTC_INT_BITS`])
    WideInteger { bits: u32, limit: u32 },
    /// The model left out a check TLC makes (skipped pruned-state checks, dropped checks,
    /// unavailable or incompatible liveness checks, or malformed initial-state evidence)
    IncompleteChecks(ChecksRefusal),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedArch {
                arch,
                nvrtc,
                supported,
            } => {
                write!(f, "NVRTC {nvrtc} does not compile for {arch}")?;
                match (supported.first(), supported.last()) {
                    (Some(lo), Some(hi)) => write!(f, "; it supports sm_{lo} to sm_{hi}"),
                    _ => Ok(()),
                }
            }
            Self::Compile { log } => write!(f, "NVRTC could not compile the model:\n{log}"),
            Self::Nvrtc(e) => write!(f, "{e}"),
            Self::Direct(b) => write!(f, "{b}"),
            Self::ArchTooOld { arch } => write!(
                f,
                "the {} backend targets sm_{} and newer, not {arch}",
                warpspec_ptx::BACKEND,
                warpspec_ptx::MIN_SM
            ),
            Self::WideInteger { bits, limit } => write!(
                f,
                "the model holds {bits}-bit integers, and NVRTC's on this platform hold at most {limit} bits"
            ),
            Self::IncompleteChecks(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for CompileError {}

/// The widest integer NVRTC compiles here: the lowering writes __int128 for values wider
/// than 64 bits, which NVRTC accepts only when asked (`--device-int128`) and only where the
/// host's C++ has it, as MSVC on Windows does not
pub const NVRTC_INT_BITS: u32 = if cfg!(windows) { 64 } else { 128 };

/// NVRTC's options for `arch`
pub fn options(arch: &str) -> Vec<String> {
    let mut o = vec![
        format!("--gpu-architecture={arch}"),
        "-std=c++17".to_string(),
    ];
    if NVRTC_INT_BITS == 128 {
        o.push("--device-int128".to_string());
    }
    o
}

/// Whether NVRTC, whose integers hold `limit` bits, compiles `model`, refused before NVRTC
/// meets an `__int128` it would fail on with a log that reads like a fault in the model
fn fits_nvrtc(model: &Model, limit: u32) -> Result<(), CompileError> {
    match model.meta().int_bits {
        bits if bits > limit => Err(CompileError::WideInteger { bits, limit }),
        _ => Ok(()),
    }
}

/// Whether `model` is complete and fits NVRTC's integer width `limit`, checked before
/// touching the cache or invoking NVRTC
fn check_nvrtc_model(model: &Model, limit: u32) -> Result<(), CompileError> {
    warpspec_gpu::check_model_checks(model.meta()).map_err(CompileError::IncompleteChecks)?;
    fits_nvrtc(model, limit)
}

/// The search kernels of `model` for `arch` (such as `sm_120`): from `cache`, a directory,
/// when it holds them, else compiled with `nvrtc` and stored there
pub fn compile(
    nvrtc: &Nvrtc,
    model: &Model,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    compile_program(nvrtc, model, Program::Search, arch, cache)
}

/// `compile`, for the kernels `program` names
pub fn compile_program(
    nvrtc: &Nvrtc,
    model: &Model,
    program: Program,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    check_nvrtc_model(model, NVRTC_INT_BITS)?;
    let start = Instant::now();
    let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
    let meta = model.meta();
    let module = model.module().ok_or_else(|| CompileError::Compile {
        log: "missing verified module".into(),
    })?;
    let digest =
        warpspec_lir::wire::module_digest(module).map_err(|log| CompileError::Compile { log })?;
    let src = crate::format_program_source(
        meta.words,
        meta.symmetry,
        model
            .try_cu()
            .map_err(|e| CompileError::Compile { log: e.to_string() })?,
        program,
    );
    let opts = options(arch);
    let key = {
        let mut h = Sha256::new();
        for part in [
            "warpspec-nvrtc",
            &digest,
            &meta.name,
            version.as_str(),
            arch,
            &opts.join(" "),
            &src,
        ] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part.as_bytes());
        }
        let d = h.finalize();
        d.iter()
            .take(10)
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };

    if let Some(dir) = cache
        && let Some((cubin, ptx)) = read_cached(dir, &key)
    {
        return Ok(Kernels {
            model: model.clone(),
            program,
            arch: arch.to_string(),
            cubin,
            ptx,
            key,
            cached: true,
            cache_written: false,
            compile_s: start.elapsed().as_secs_f64(),
            compiler: Compiler::Nvrtc(version.clone()),
        });
    }

    // a target this NVRTC dropped fails here with what it does support, rather than as a
    // compile error that reads like a fault in the model; an NVRTC that cannot list its
    // targets leaves the check to the compile
    if let (Some(cap), Ok(supported)) = (capability(arch), nvrtc.supported_archs())
        && !supported.contains(&cap)
    {
        return Err(CompileError::UnsupportedArch {
            arch: arch.to_string(),
            nvrtc: version,
            supported,
        });
    }
    let out = nvrtc
        .compile(&src, &format!("{}.cu", model.meta().name), &opts)
        .map_err(|e| match e {
            NvrtcError::Compile { log } => CompileError::Compile { log },
            e => CompileError::Nvrtc(e),
        })?;
    // a cache that cannot be written costs the next check a compile, nothing more; a cubin
    // that landed before the PTX failed still grew the cache, so the session trims it
    let cache_written = cache.is_some_and(|dir| {
        write_kernels(dir, &key, out.cubin.as_deref(), out.ptx.as_deref()).landed > 0
    });
    Ok(Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin: out.cubin,
        ptx: out.ptx,
        key,
        cached: false,
        cache_written,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::Nvrtc(version),
    })
}

/// Direct PTX compilation of [`Program::Search`] from a sealed [`Model`] without re-parsing
/// CUDA source
pub fn compile_direct(
    model: &Model,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    compile_direct_program(model, Program::Search, arch, cache)
}

/// Direct PTX compilation of `program` from a sealed [`Model`], keyed by its verified IR
/// rather than generated source
pub fn compile_direct_program(
    model: &Model,
    program: Program,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    let lir = model.module().ok_or_else(|| {
        CompileError::Direct(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the model has no sealed GPU module",
        ))
    })?;
    compile_direct_program_parts(model, lir, program, arch, cache)
}

fn compile_direct_program_parts(
    model: &Model,
    lir: &GpuModule<VerdictReady>,
    program: Program,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    let start = Instant::now();
    let target = target(arch)?;
    let meta = model.meta();
    // validate the IR against the host metadata before touching the cache so a mismatched
    // module never receives cached kernels; a verdict module kept its pruned checks
    agrees(&lir.meta, meta).map_err(CompileError::Direct)?;
    if model.module() != Some(lir) {
        return Err(CompileError::Direct(Blocker::construct(
            warpspec_ptx::BACKEND,
            "another GPU module owns this model",
        )));
    }
    let ir_digest = warpspec_lir::wire::module_digest(lir)
        .map_err(|why| CompileError::Direct(Blocker::construct(warpspec_ptx::BACKEND, why)))?;

    let which = match program {
        Program::Search => "search",
        Program::Simulate => "simulate",
    };
    let key = {
        let mut h = Sha256::new();
        for part in [
            "warpspec-ptx-ir",
            warpspec_ptx::SOURCES,
            which,
            arch,
            &meta.name,
            &ir_digest,
        ] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part.as_bytes());
        }
        let d = h.finalize();
        d.iter()
            .take(10)
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let kernels = |ptx: String, cached: bool, cache_written: bool| Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin: None,
        ptx: Some(ptx),
        key: key.clone(),
        cached,
        cache_written,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::DirectPtx,
    };
    if let Some(dir) = cache
        && let Some((_, Some(ptx))) = read_cached(dir, &key)
    {
        return Ok(kernels(ptx, true, false));
    }
    let ptx = match program {
        Program::Search => warpspec_ptx::emit(lir, target),
        Program::Simulate => warpspec_ptx::emit_simulation(lir, target),
    }
    .map_err(CompileError::Direct)?;
    let cache_written = cache.is_some_and(|dir| write_cached(dir, &key, None, Some(&ptx)).is_ok());
    Ok(kernels(ptx, false, cache_written))
}

/// Whether the typed module agrees with the metadata the host runs it by:
/// the state's width, and the VIEW and `INIT_ERROR`, since the host stops after Init by the
/// metadata's, and the dense key's width, which sizes the bitmap the kernels set bits in
fn agrees(
    ir: &warpspec_lir::ir::Meta,
    meta: &warpspec_lir::meta::ModelMeta,
) -> Result<(), Blocker> {
    let pruned = warpspec_gpu::check_model_checks(meta)
        .map_err(|refusal| refusal.into_blocker(warpspec_ptx::BACKEND))?;
    if ir.words != meta.words as u64 {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            format!(
                "the IR has {} words per state and the metadata {}",
                ir.words, meta.words
            ),
        ));
    }
    if (ir.view, ir.view_init_error()) != (meta.view, meta.view_init_error) {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the IR's VIEW and its metadata's disagree",
        ));
    }
    if ir.symmetry != meta.symmetry {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the IR's SYMMETRY and its metadata's disagree",
        ));
    }
    match pruned {
        None => {
            if ir.pruned_checks {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the IR checks pruned states, but the metadata reports none",
                ));
            }
        }
        Some(codes) => {
            if !ir.pruned_checks || !ir.pruned_lowered {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the metadata requires pruned-state checks, but the IR does not carry them",
                ));
            }
            if ir.pruned_property != codes.property
                || ir.pruned_truncated != codes.truncated
                || ir.init_pruned != codes.init
            {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the IR's pruned-state codes and its metadata's disagree",
                ));
            }
        }
    }
    if ir.dense_key_bits != meta.dense_key_bits {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            format!(
                "the IR's dense key has {} bits and the metadata's {}",
                ir.dense_key_bits, meta.dense_key_bits
            ),
        ));
    }
    Ok(())
}

/// The direct PTX emitter's target for `arch`, or [`CompileError::ArchTooOld`]
pub(crate) fn target(arch: &str) -> Result<Target, CompileError> {
    Target::parse(arch).ok_or_else(|| CompileError::ArchTooOld {
        arch: arch.to_string(),
    })
}

/// The compute capability a target names, such as 120 for `sm_120`, `compute_120` or
/// `sm_120a`
fn capability(arch: &str) -> Option<u32> {
    let rest = arch
        .strip_prefix("sm_")
        .or_else(|| arch.strip_prefix("compute_"))?;
    let digits = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..digits].parse().ok()
}

type Cached = (Option<Vec<u8>>, Option<String>);

/// How many leading bytes of a cached kernel file [`is_kernel_head`] reads
pub const KERNEL_HEAD: u64 = 8192;

/// Ownership header prepended to every `.ptx` file written to the cache (`v1/ptx/`, `v1/cuda/`)
/// so a foreign PTX file from another CUDA tool is never mistaken for warpspec's own
pub const PTX_CACHE_HEADER: &str = "// warpspec-ptx-v1\n";

/// Ownership magic prepended to every `.cubin` file written to the cache (`v1/cuda/`) so a
/// foreign ELF binary or CUBIN is never mistaken for warpspec's own
pub const CUBIN_CACHE_MAGIC: &[u8] = b"WSCUBIN1";

/// Leading bytes of a cached CUBIN: warpspec's magic followed by the ELF header
const CUBIN_FULL_HEAD: &[u8] = b"WSCUBIN1\x7fELF";

/// Whether `bytes` starts with `head` (or, for a `partial` write, is a prefix of `head`)
fn starts_as(bytes: &[u8], head: &[u8], partial: bool) -> bool {
    if partial {
        let n = bytes.len().min(head.len());
        bytes[..n] == head[..n]
    } else {
        bytes.starts_with(head)
    }
}

/// Whether `head`, at most the first [`KERNEL_HEAD`] bytes of a cached kernel file, is one
/// warpspec writes: a CUBIN (`cubin`) starts with [`CUBIN_CACHE_MAGIC`] followed by an ELF
/// header, and PTX text starts with [`PTX_CACHE_HEADER`] and has its `.version` directive near
/// the top. A `partial` file a writer may have stopped in the middle of need only start with
/// that header. This is the one rule for the `ptx/` and `cuda/` areas: a lookup reads only such
/// a file, a write replaces only one, and the cache's maintenance counts and removes only one,
/// so a file another tool left at a kernel's name — even a valid PTX or ELF file — is never
/// read, overwritten or deleted
pub fn is_kernel_head(cubin: bool, head: &[u8], partial: bool) -> bool {
    if cubin {
        return starts_as(head, CUBIN_FULL_HEAD, partial);
    }
    if partial {
        return starts_as(head, PTX_CACHE_HEADER.as_bytes(), true);
    }
    let Some(body) = head.strip_prefix(PTX_CACHE_HEADER.as_bytes()) else {
        return false;
    };
    std::str::from_utf8(body)
        .ok()
        .or_else(|| {
            // a head cut inside a multibyte character still reads up to it
            let valid = std::str::from_utf8(body).err()?.valid_up_to();
            std::str::from_utf8(&body[..valid]).ok()
        })
        .is_some_and(|t| t.lines().any(|l| l.trim_start().starts_with(".version")))
}

/// Whether the open kernel `file` holds what [`is_kernel_head`] accepts
fn owns_kernel(cubin: bool, file: &mut std::fs::File) -> bool {
    let mut head = Vec::new();
    file.take(KERNEL_HEAD).read_to_end(&mut head).is_ok() && is_kernel_head(cubin, &head, false)
}

/// The cached CUBIN and PTX under `key`, when there is at least one. A file lacking warpspec's
/// cache header ([`is_kernel_head`]), as another tool may leave, reads as absent after reading
/// at most [`KERNEL_HEAD`] bytes, so the caller compiles again and keeps the file. Valid hits
/// refresh stale modification times at most once per hour so LRU pruning keeps recently used
/// kernels
pub(crate) fn read_cached(dir: &CacheDir, key: &str) -> Option<Cached> {
    read_cached_with_prefix(dir, key, None)
}

/// Like [`read_cached`], requiring any cached PTX body (after [`PTX_CACHE_HEADER`]) to start
/// with `ptx_prefix` when given before accepting it or refreshing its modification time
pub(crate) fn read_cached_with_prefix(
    dir: &CacheDir,
    key: &str,
    ptx_prefix: Option<&str>,
) -> Option<Cached> {
    let cubin = read_owned_kernel(dir, &format!("{key}.cubin"), true, |c| {
        Some(c[CUBIN_CACHE_MAGIC.len()..].to_vec())
    });
    let ptx = read_owned_kernel(dir, &format!("{key}.ptx"), false, |bytes| {
        let text = String::from_utf8(bytes).ok()?;
        let body = text.strip_prefix(PTX_CACHE_HEADER)?;
        ptx_prefix
            .is_none_or(|prefix| body.starts_with(prefix))
            .then(|| body.to_string())
    });
    (cubin.is_some() || ptx.is_some()).then_some((cubin, ptx))
}

/// Reads the cached kernel `name` under `dir` only after verifying its first [`KERNEL_HEAD`]
/// bytes with [`is_kernel_head`], never following a symlink and never reading the body of a
/// foreign file into memory. Refreshes stale modification times through the same handle when
/// `parse` accepts it
fn read_owned_kernel<T>(
    dir: &CacheDir,
    name: &str,
    cubin: bool,
    parse: impl FnOnce(Vec<u8>) -> Option<T>,
) -> Option<T> {
    let mut file = dir.open_regular(name).ok()?;
    let mut bytes = Vec::new();
    file.by_ref()
        .take(KERNEL_HEAD)
        .read_to_end(&mut bytes)
        .ok()?;
    if !is_kernel_head(cubin, &bytes, false) {
        return None;
    }
    file.read_to_end(&mut bytes).ok()?;
    let parsed = parse(bytes)?;
    warpspec_cachefile::touch_if_stale(&file);
    Some(parsed)
}

/// What [`write_kernels`] put in the cache. Each file lands whole or not at all, and the first
/// that fails stops the write, so the files before it stay: a write that stops short may still
/// have grown the cache
pub(crate) struct KernelWrite {
    /// How many files landed
    pub(crate) landed: usize,
    /// Why the write stopped short, when it did
    pub(crate) error: Option<std::io::Error>,
}

/// Stores what NVRTC or direct PTX made under `key`, stamped with [`CUBIN_CACHE_MAGIC`] /
/// [`PTX_CACHE_HEADER`]; each file goes in under a temporary name and is renamed into place
/// through the root-anchored cache directory, so a concurrent check never reads half a file and
/// a symlink is never followed or overwritten. A file at either name that [`is_kernel_head`]
/// does not own is foreign and kept, failing the write
pub(crate) fn write_kernels(
    dir: &CacheDir,
    key: &str,
    cubin: Option<&[u8]>,
    ptx: Option<&str>,
) -> KernelWrite {
    let mut landed = 0;
    let mut write = |name: String, bytes: &[u8], cubin: bool| -> std::io::Result<()> {
        let owns = |f: &mut std::fs::File| owns_kernel(cubin, f);
        dir.write_atomic(name, bytes, Replace::Owned(&owns))?;
        landed += 1;
        Ok(())
    };
    let wrote = (|| -> std::io::Result<()> {
        if let Some(c) = cubin {
            let mut stamped = Vec::with_capacity(CUBIN_CACHE_MAGIC.len() + c.len());
            stamped.extend_from_slice(CUBIN_CACHE_MAGIC);
            stamped.extend_from_slice(c);
            write(format!("{key}.cubin"), &stamped, true)?;
        }
        if let Some(p) = ptx {
            let stamped = format!("{PTX_CACHE_HEADER}{p}");
            write(format!("{key}.ptx"), stamped.as_bytes(), false)?;
        }
        Ok(())
    })();
    KernelWrite {
        landed,
        error: wrote.err(),
    }
}

/// [`write_kernels`], as whether every file landed
pub(crate) fn write_cached(
    dir: &CacheDir,
    key: &str,
    cubin: Option<&[u8]>,
    ptx: Option<&str>,
) -> std::io::Result<()> {
    match write_kernels(dir, key, cubin, ptx).error {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Kernels for tests that never load them
#[cfg(test)]
pub(crate) mod test_support {
    use super::{Compiler, Kernels};
    use crate::{Model, Program};

    /// The kernels of `model` for `program`, with no code, for a test that ends before a load
    pub(crate) fn unloaded(model: Model, program: Program) -> Kernels {
        Kernels {
            model,
            program,
            arch: String::new(),
            cubin: None,
            ptx: None,
            key: String::new(),
            cached: false,
            cache_written: false,
            compile_s: 0.0,
            compiler: Compiler::DirectPtx,
        }
    }
}

#[cfg(test)]
mod tests {

    use std::fs::File;
    use std::time::{Duration, SystemTime};

    use super::*;

    #[test]
    fn targets_name_their_compute_capability() {
        assert_eq!(capability("sm_120"), Some(120));
        assert_eq!(capability("compute_75"), Some(75));
        assert_eq!(capability("sm_90a"), Some(90));
        assert_eq!(capability("sm_100f"), Some(100));
        assert_eq!(capability("gfx90a"), None);
        assert_eq!(capability("sm_"), None);
    }

    /// A file another tool left at the exact names NVRTC's kernels go to is neither read nor
    /// replaced, while warpspec's own kernels there are read and replaced
    #[test]
    fn a_foreign_file_at_a_kernel_name_is_never_read_or_replaced() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let key = "0123456789abcdef0123";
        let ptx = ".version 8.0\n.target sm_89\n";
        let cubin = b"\x7fELF\x02\x01";
        let notes = "My own notes\n";
        for name in [format!("{key}.cubin"), format!("{key}.ptx")] {
            std::fs::write(dir.path().join(&name), notes).unwrap();
        }
        assert!(read_cached(&cache, key).is_none());
        // the foreign cubin stops the write before anything lands
        let refused = write_kernels(&cache, key, Some(cubin), Some(ptx));
        assert_eq!(refused.landed, 0);
        let refused = refused.error.expect("the foreign cubin stops the write");
        assert_eq!(refused.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(
            std::fs::read_to_string(dir.path().join(format!("{key}.cubin"))).unwrap(),
            notes
        );
        std::fs::remove_file(dir.path().join(format!("{key}.cubin"))).unwrap();
        // the cubin lands before the foreign PTX stops the write, and the write says so, so
        // the session that made it still trims the cache
        let partial = write_kernels(&cache, key, Some(cubin), Some(ptx));
        assert_eq!(partial.landed, 1);
        let refused = partial.error.expect("the foreign PTX stops the write");
        assert_eq!(refused.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(read_cached(&cache, key), Some((Some(cubin.to_vec()), None)));
        assert_eq!(
            std::fs::read_to_string(dir.path().join(format!("{key}.ptx"))).unwrap(),
            notes
        );

        // even a foreign valid ELF binary or foreign valid PTX lacking warpspec's cache header
        // is refused and kept intact
        std::fs::write(dir.path().join(format!("{key}.cubin")), cubin).unwrap();
        std::fs::write(dir.path().join(format!("{key}.ptx")), ptx).unwrap();
        assert!(read_cached(&cache, key).is_none());
        assert_eq!(
            write_cached(&cache, key, Some(cubin), Some(ptx))
                .unwrap_err()
                .kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(
            std::fs::read(dir.path().join(format!("{key}.cubin"))).unwrap(),
            cubin
        );
        std::fs::remove_file(dir.path().join(format!("{key}.cubin"))).unwrap();
        assert_eq!(
            write_cached(&cache, key, Some(cubin), Some(ptx))
                .unwrap_err()
                .kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join(format!("{key}.ptx"))).unwrap(),
            ptx
        );

        std::fs::remove_file(dir.path().join(format!("{key}.ptx"))).unwrap();
        write_cached(&cache, key, Some(cubin), Some(ptx)).unwrap();
        let newer = ".version 8.5\n.target sm_89\n";
        write_cached(&cache, key, Some(cubin), Some(newer)).unwrap();
        assert_eq!(
            read_cached(&cache, key),
            Some((Some(cubin.to_vec()), Some(newer.to_string())))
        );
    }

    fn cuda_model(
        name: &str,
        ir: warpspec_lir::VerifiedModule,
    ) -> (Model, GpuModule<VerdictReady>) {
        let runnable = warpspec_lir::lower_module(ir, name, warpspec_lir::Dialect::Cuda)
            .expect("CUDA lowering")
            .into_runnable();
        let model = Model::from_runnable(&runnable).expect("CUDA runnable artifact");
        (model, runnable.module().clone())
    }

    /// A counter whose invariant compares a 128-bit product
    fn wide_model() -> (Model, GpuModule<VerdictReady>) {
        use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
        use warpspec_lir::ir::{Int, Pass, Ty};

        let mut m = warpspec_gen::fixtures::width(1).into_module();
        let mut checks = ModuleBuilder::new();
        checks
            .func("invariants_hold", Ty::Int(Int::U32), false, |f| {
                let s = f.param("s", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
                let x = s.get().index(V::u64(0))?.cast(Int::U128)?;
                let product = x.wrapping_mul(V::u128(1 << 64))?;
                f.body().ret(product.ge(V::u128(3 << 64))?.cast(Int::U32)?)
            })
            .unwrap();
        m.funcs.retain(|f| f.name != "invariants_hold");
        m.funcs.extend(checks.finish().unwrap().funcs);
        cuda_model("wide", warpspec_lir::verify(m).unwrap())
    }

    fn pruned_model() -> (Model, GpuModule<VerdictReady>) {
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant, compile};
        use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("Pruned.tla");
        let cfg = dir.path().join("Pruned.cfg");
        std::fs::write(
            &spec,
            "---- MODULE Pruned ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = (x + 1) % 4\n\
             Small == x < 3\n\
             Inv == x # 3\n\
             ====\n",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\n",
        )
        .unwrap();
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let ir = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    return Ok(Err("Pruned settled before search".to_string()));
                };
                let snapshot = ready.snapshot().map_err(|e| format!("{e:?}"));
                let input =
                    snapshot.and_then(|s| s.compiler_input(request).map_err(|e| format!("{e:?}")));
                let package = input
                    .and_then(|i| compile(&i, Default::default()).map_err(|e| format!("{e:?}")));
                Ok(package.map(|p| p.lir().expect("verdict module").clone()))
            },
        )
        .unwrap()
        .unwrap();
        assert!(ir.meta.pruned_checks && ir.meta.pruned_lowered);
        cuda_model("pruned", ir.clone())
    }

    /// The metadata carries the model's widest integer, so NVRTC without 128-bit integers
    /// refuses the model before compiling, while one with them takes it
    #[test]
    fn nvrtc_refuses_integers_wider_than_its_own() {
        let (model, _) = wide_model();
        assert_eq!(model.meta().int_bits, 128);
        match fits_nvrtc(&model, 64) {
            Err(CompileError::WideInteger {
                bits: 128,
                limit: 64,
            }) => {}
            other => panic!("{other:?}"),
        }
        assert!(fits_nvrtc(&model, 128).is_ok());
        assert_eq!(
            options("sm_89").contains(&"--device-int128".to_string()),
            NVRTC_INT_BITS == 128
        );
    }

    #[test]
    fn direct_search_does_not_lower_cuda_source() {
        let module = GpuModule::try_from(warpspec_gen::fixtures::width(1)).unwrap();
        let model = Model::from_module(module, "Direct");
        let kernels = compile_direct(&model, "sm_89", None).unwrap();
        assert_eq!(kernels.compiler(), &Compiler::DirectPtx);
        for m in [&model, kernels.model()] {
            let crate::ModelInner::Verified { source, .. } = &m.inner else {
                panic!("expected verified module")
            };
            assert!(source.get().is_none());
        }
    }

    /// The direct PTX of each program of a model that checks pruned states: the simulation's
    /// kernels and the search's, its counterexample kernels included, cached apart
    #[test]
    fn direct_ptx_writes_each_program_with_its_pruned_checks() {
        let (model, _) = pruned_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let at = Some(&cache);
        let search = compile_direct(&model, "sm_89", at).expect("the search's PTX");
        let sim = compile_direct_program(&model, Program::Simulate, "sm_89", at)
            .expect("the simulation's PTX");
        assert_eq!(
            (search.program(), sim.program()),
            (Program::Search, Program::Simulate)
        );
        assert_ne!(search.key(), sim.key());
        let (sp, mp) = (search.ptx().expect("PTX"), sim.ptx().expect("PTX"));
        for k in ["ws_expand", "ws_tr_eval", "ws_tr_count", "ws_tr_emit"] {
            assert!(sp.contains(&format!(".entry {k}(")), "{k}");
        }
        for k in [
            "ws_sim_start",
            "ws_sim_walk",
            "ws_sim_replay",
            "ws_sim_init",
        ] {
            assert!(mp.contains(&format!(".entry {k}(")), "{k}");
            assert!(!sp.contains(&format!(".entry {k}(")), "{k}");
        }
        let again = compile_direct_program(&model, Program::Simulate, "sm_89", at)
            .expect("the simulation's PTX");
        assert!(again.cached());
        assert_eq!(
            (again.program(), again.ptx()),
            (Program::Simulate, Some(mp))
        );
    }

    /// A file at a kernel's PTX name that is empty or has no `.version` is not one warpspec
    /// writes, whose atomic writes never leave either: it is never handed to the driver, and it
    /// is kept while the kernels are compiled in memory
    #[test]
    fn a_ptx_name_holding_no_ptx_is_compiled_around_and_kept() {
        let (model, _) = wide_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let first = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(!first.cached);
        assert!(first.cache_written());
        let path = dir.path().join(format!("{}.ptx", first.key));
        let whole = first.ptx.clone().expect("the compiled PTX");
        let on_disk = std::fs::read_to_string(&path).expect("the cached PTX");
        assert!(on_disk.starts_with(PTX_CACHE_HEADER), "{on_disk:.80}");
        let again = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(again.cached);
        assert!(!again.cache_written());
        for foreign in [
            "",
            "// written by warpspec-ptx\n.target sm_89\n",
            ".version 8.0\n.target sm_89\n// foreign PTX\n",
        ] {
            std::fs::write(&path, foreign).expect("plant the file");
            let k = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
            assert!(!k.cached, "{foreign:?} read as a cache hit");
            assert!(!k.cache_written(), "{foreign:?} replaced");
            assert_eq!(k.ptx.as_deref(), Some(whole.as_str()));
            assert_eq!(std::fs::read_to_string(&path).expect("kept"), foreign);
        }
    }

    /// A VIEW model whose view fails on an initial state
    fn view_model() -> (Model, GpuModule<VerdictReady>) {
        let mut m = warpspec_gen::fixtures::width(1).into_module();
        m.meta.view = true;
        m.meta.init_stop = Some(warpspec_lir::ir::InitStop::View);
        let (model, rs) = cuda_model("view_init_error", warpspec_lir::verify(m).unwrap());
        assert!(model.meta().view && model.meta().view_init_error);
        (model, rs)
    }

    /// Metadata that disagrees with the Rust on the VIEW is refused, even once the PTX of the
    /// agreeing pair is cached
    #[test]
    fn a_cached_ptx_never_runs_by_metadata_of_another_view() {
        let (model, rs) = view_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let first = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(!first.cached);
        assert!(
            compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached
        );
        for (view, init_error) in [(true, false), (false, false)] {
            let mut meta = model.meta().clone();
            meta.view = view;
            meta.view_init_error = init_error;
            let other = Model::raw_for_test(meta, model.cu().to_owned());
            match compile_direct_program_parts(&other, &rs, Program::Search, "sm_89", Some(&cache))
            {
                Err(CompileError::Direct(b)) => {
                    assert!(b.reason.contains("VIEW"), "{b:?}")
                }
                Ok(k) => panic!("view {view} init_error {init_error}: cached {}", k.cached),
                Err(e) => panic!("{e:?}"),
            }
        }
    }

    /// Metadata that disagrees with the Rust on the dense key's width is refused, before and
    /// after the PTX of the agreeing pair is cached, since that width sizes the bitmap
    #[test]
    fn a_cached_ptx_never_runs_by_metadata_of_another_dense_key() {
        let mut m = warpspec_gen::fixtures::width(1).into_module();
        m.meta.dense_key_bits = 10;
        let (model, rs) = cuda_model("dense", warpspec_lir::verify(m).unwrap());
        assert_eq!(model.meta().dense_key_bits, 10);
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let narrow = |m: &Model| {
            let mut meta = m.meta().clone();
            meta.dense_key_bits = 6;
            let other = Model::raw_for_test(meta, m.cu().to_owned());
            match compile_direct_program_parts(&other, &rs, Program::Search, "sm_89", Some(&cache))
            {
                Err(CompileError::Direct(b)) => assert!(b.reason.contains("dense key"), "{b:?}"),
                Ok(k) => panic!("a 6-bit key compiled, cached {}", k.cached),
                Err(e) => panic!("{e:?}"),
            }
        };
        narrow(&model);
        assert!(
            !compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached
        );
        assert!(
            compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached
        );
        narrow(&model);
    }

    /// A warm PTX cache hit refreshes a modification time older than an hour and leaves a
    /// recent one untouched; a cache that cannot be written reports `cache_written() == false`
    #[test]
    fn ptx_cache_hits_refresh_stale_mtimes_hourly_and_report_actual_writes() {
        let (model, _) = wide_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = CacheDir::root(dir.path());
        let first = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(first.cache_written());
        let path = dir.path().join(format!("{}.ptx", first.key));

        // fresh hit: mtime unchanged
        let fresh_mtime = std::fs::metadata(&path).unwrap().modified().unwrap();
        let warm_fresh = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(warm_fresh.cached() && !warm_fresh.cache_written());
        assert_eq!(
            std::fs::metadata(&path).unwrap().modified().unwrap(),
            fresh_mtime
        );

        // stale (>1h) hit: mtime refreshed
        let old = SystemTime::now() - Duration::from_secs(7200);
        File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_modified(old)
            .unwrap();
        let warm_stale = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(warm_stale.cached() && !warm_stale.cache_written());
        let after = std::fs::metadata(&path).unwrap().modified().unwrap();
        assert!(
            after > SystemTime::now() - Duration::from_secs(60),
            "stale PTX hit did not refresh mtime"
        );

        // unwritable cache path (a regular file standing in for a directory): compile succeeds
        // but reports `cache_written() == false`
        let not_a_dir = dir.path().join("blocked");
        std::fs::write(&not_a_dir, b"x").unwrap();
        let blocked = CacheDir::under(dir.path(), "blocked");
        let uncached = compile_direct(&model, "sm_89", Some(&blocked)).expect("PTX");
        assert!(!uncached.cached() && !uncached.cache_written());
    }

    /// A symlinked `ptx/` (or intermediate ancestor) beneath the cache root is never followed for
    /// reading, touching or writing cached PTX files
    #[cfg(unix)]
    #[test]
    fn symlinked_ptx_cache_dir_never_reads_touches_or_writes_outside() {
        use std::os::unix::fs::symlink;

        let (model, _) = wide_model();
        let t = tempfile::tempdir().expect("a temporary directory");
        let external = t.path().join("external");
        let ext_dir = CacheDir::root(&external);
        let warm = compile_direct(&model, "sm_89", Some(&ext_dir)).expect("PTX");
        let ext_ptx = external.join(format!("{}.ptx", warm.key));
        let old = SystemTime::now() - Duration::from_secs(7200);
        File::options()
            .write(true)
            .open(&ext_ptx)
            .unwrap()
            .set_modified(old)
            .unwrap();
        let before = std::fs::metadata(&ext_ptx).unwrap().modified().unwrap();

        let cache = t.path().join("cache");
        std::fs::create_dir_all(&cache).unwrap();
        symlink(&external, cache.join("ptx")).unwrap();
        let anchored = CacheDir::under(&cache, "ptx");
        let res = compile_direct(&model, "sm_89", Some(&anchored)).expect("PTX");
        assert!(!res.cached(), "followed symlinked ptx/ for a cache hit");
        assert!(!res.cache_written(), "wrote through symlinked ptx/");
        assert_eq!(
            std::fs::metadata(&ext_ptx).unwrap().modified().unwrap(),
            before,
            "touched external PTX through symlinked ptx/"
        );
    }

    /// A multi-gigabyte sparse foreign `.ptx` or `.cubin` file at a cache key must be rejected
    /// after reading only its leading header bytes, never allocating or reading the full file into
    /// memory
    #[test]
    fn read_cached_rejects_huge_sparse_foreign_kernel_without_reading_body() {
        use std::io::Write;
        let t = tempfile::tempdir().expect("tempdir");
        let dir = CacheDir::root(t.path());
        let key = "0123456789abcdef0123";
        for ext in ["ptx", "cubin"] {
            let path = t.path().join(format!("{key}.{ext}"));
            let mut f = File::create(&path).unwrap();
            f.write_all(b"foreign cache file\n").unwrap();
            f.set_len(5u64 << 30).unwrap();
        }
        assert!(read_cached(&dir, key).is_none());
    }

    #[test]
    fn direct_module_compile_rejects_mismatched_pruned_metadata() {
        let (pruned_model, _) = pruned_model();
        let plain = GpuModule::try_from(warpspec_gen::fixtures::width(1)).unwrap();
        let err =
            compile_direct_program_parts(&pruned_model, &plain, Program::Search, "sm_89", None)
                .expect_err("pruned metadata paired with non-pruned IR must be refused");
        assert!(
            matches!(err, CompileError::Direct(ref b) if b.reason.contains("pruned")),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn agrees_and_nvrtc_preserve_refusal_kinds() {
        use serde_json::json;
        use warpspec_lir::gpu::Kind;
        use warpspec_lir::meta::{ModelMeta, Pruned};

        let base_meta = ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": false, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata");
        let ir = warpspec_lir::ir::Meta {
            words: 1,
            ..warpspec_lir::ir::Meta::default()
        };
        assert!(agrees(&ir, &base_meta).is_ok());

        let mut skipped = base_meta.clone();
        skipped.pruned = Pruned::Skipped;
        let err = agrees(&ir, &skipped).expect_err("skipped pruned checks must be refused");
        assert_eq!(err.kind, Kind::PrunedChecks);
        assert_eq!(
            err.reason,
            Blocker::pruned_checks(warpspec_ptx::BACKEND).reason
        );
        let skipped_model = Model::raw_for_test(skipped, String::new());
        assert!(matches!(
            check_nvrtc_model(&skipped_model, NVRTC_INT_BITS),
            Err(CompileError::IncompleteChecks(ChecksRefusal::SkippedPruned))
        ));

        let mut dropped = base_meta;
        dropped.dropped_checks = true;
        let err = agrees(&ir, &dropped).expect_err("dropped checks must be refused");
        assert_eq!(err.kind, Kind::UnsupportedConstruct);
        assert_eq!(
            err.reason,
            Blocker::construct(
                warpspec_ptx::BACKEND,
                ChecksRefusal::DroppedChecks.to_string(),
            )
            .reason
        );
        let dropped_model = Model::raw_for_test(dropped, String::new());
        assert!(matches!(
            check_nvrtc_model(&dropped_model, NVRTC_INT_BITS),
            Err(CompileError::IncompleteChecks(ChecksRefusal::DroppedChecks))
        ));
    }
}
