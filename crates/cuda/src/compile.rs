//! Cache CUDA programs by backend, compiler version, target architecture, ABI, verified
//! model and compiler inputs so a warm check can load the matching binary directly
//!
//! [`compile_direct`] emits PTX offline. [`compile_direct_for_device`] also assembles
//! it into a CUBIN with the CUDA driver for the selected device's real architecture

use std::fmt;
use std::io::Read;
use std::time::Instant;

use sha2::{Digest, Sha256, digest::Output};

use crate::driver::{Device, DriverError, Image, Module};
use warpspec_cachefile::{CacheDir, Replace};
use warpspec_gpu::ChecksRefusal;
use warpspec_lir::Dialect;
use warpspec_lir::gpu::{Blocker, IntegerLimit};
use warpspec_ptx::Target;
use warpspec_trace::GENERATOR_CONTRACT_HASH;

use crate::nvrtc::{Nvrtc, NvrtcError};
use crate::{Model, Program, StepRule};

/// A model's kernels, compiled or read from the cache, with the model they were compiled
/// from. The state layout the search sizes its buffers by is the one the kernels were built for
#[derive(Clone, Debug)]
pub struct Kernels {
    model: Model,
    program: Program,
    arch: String,
    cubin: Option<Vec<u8>>,
    ptx: Option<String>,
    key: String,
    cache: CacheStatus,
    compile_s: f64,
    compiler: Compiler,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CacheStatus {
    Hit,
    Written,
    Uncached,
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
    pub(crate) fn load(&self, device: &Device) -> Result<Module, DriverError> {
        let image = match (self.cubin(), self.ptx()) {
            (Some(_), _) if self.arch != device.arch() => {
                return Err(DriverError::Invalid {
                    call: "cuModuleLoadData",
                    why: format!("binary for {} cannot run on {}", self.arch, device.arch()),
                });
            }
            (Some(bytes), _) => Image::cubin(bytes)?,
            (None, Some(text)) => Image::ptx(text)?,
            (None, None) => {
                return Err(DriverError::Invalid {
                    call: "cuModuleLoadData",
                    why: "no kernels to load".into(),
                });
            }
        };
        device.load_module(image)
    }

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
        self.cache == CacheStatus::Hit
    }

    /// Whether this compile actually wrote a new cache file on disk
    pub fn cache_written(&self) -> bool {
        self.cache == CacheStatus::Written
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
    /// The driver could not assemble direct PTX for the device
    Driver(DriverError),
    /// The direct PTX emitter does not translate the model
    Direct(Blocker),
    /// The GPU is older than the direct PTX emitter's oldest target ([`warpspec_ptx::MIN_SM`]);
    /// the caller says what compiles for it, as only it knows which compilers a check may use
    ArchTooOld { arch: String },
    /// The model holds integers wider than NVRTC compiles on this platform
    /// ([`Dialect::integer_limit`])
    WideInteger { bits: u32, limit: IntegerLimit },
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
            Self::Driver(e) => write!(f, "{e}"),
            Self::Direct(b) => write!(f, "{b}"),
            Self::ArchTooOld { arch } => write!(
                f,
                "the {} backend targets sm_{} and newer, not {arch}",
                warpspec_ptx::BACKEND,
                warpspec_ptx::MIN_SM
            ),
            Self::WideInteger { bits, limit } => write!(
                f,
                "the model holds {bits}-bit integers, and NVRTC's on this platform hold at most {} bits",
                limit.bits()
            ),
            Self::IncompleteChecks(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for CompileError {}

/// The widest integer NVRTC compiles here, the lowering's own limit for the code it gives it
const NVRTC_LIMIT: IntegerLimit = Dialect::Cuda.integer_limit();

/// NVRTC's options for `arch`
pub fn options(arch: &str) -> Vec<String> {
    let mut o = vec![
        format!("--gpu-architecture={arch}"),
        "-std=c++17".to_string(),
    ];
    // the lowering writes __int128 for values wider than 64 bits, which NVRTC takes only
    // when asked
    if NVRTC_LIMIT == IntegerLimit::Bits128 {
        o.push("--device-int128".to_string());
    }
    o
}

/// Whether NVRTC, whose widest integers are `limit`, compiles `model`, refused before NVRTC
/// meets an `__int128` it would fail on with a log that reads like a fault in the model
fn fits_nvrtc(model: &Model, limit: IntegerLimit) -> Result<(), CompileError> {
    let bits = model.meta().int_bits;
    if limit.holds(bits) {
        Ok(())
    } else {
        Err(CompileError::WideInteger { bits, limit })
    }
}

/// Whether `model` is complete and fits NVRTC's integer width `limit`, checked before
/// touching the cache or invoking NVRTC
fn check_nvrtc_model(model: &Model, limit: IntegerLimit) -> Result<(), CompileError> {
    warpspec_gpu::check_model_checks(model.meta()).map_err(CompileError::IncompleteChecks)?;
    fits_nvrtc(model, limit)
}

/// The code producer and all inputs outside the verified module
enum Producer<'a> {
    Direct {
        driver: Option<(i32, i32)>,
    },
    Nvrtc {
        version: &'a str,
        options: &'a [String],
        source: &'a str,
    },
}

impl Producer<'_> {
    /// A real target needs its binary. Direct emission without a device needs PTX.
    fn cached(
        &self,
        dir: Option<&CacheDir>,
        key: &str,
        arch: &str,
        compile: impl FnOnce() -> Result<Cached, CompileError>,
    ) -> Result<(Cached, CacheStatus), CompileError> {
        if let Some(pair) = dir.and_then(|d| read_program(d, key)) {
            let (cubin, ptx) = &pair;
            let usable = match self {
                Self::Direct { driver: None } => ptx.is_some(),
                Self::Direct { driver: Some(_) } => cubin.is_some(),
                Self::Nvrtc { .. } => !arch.starts_with("sm_") || cubin.is_some(),
            };
            if usable {
                return Ok((pair, CacheStatus::Hit));
            }
        }
        let (cubin, ptx) = compile()?;
        // A partial write still grew the cache, so the session trims it.
        let status = if dir.is_some_and(|d| write_program(d, key, cubin.as_deref(), ptx.as_deref()))
        {
            CacheStatus::Written
        } else {
            CacheStatus::Uncached
        };
        Ok(((cubin, ptx), status))
    }

    fn key(&self, arch: &str, program: Program, name: &str, digest: &str, abi: u64) -> String {
        let mut hash = Sha256::new();
        let mut add = |part: &str| {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part.as_bytes());
        };
        add("warpspec-cuda-v2");
        add(&abi.to_string());
        add(arch);
        add(match program {
            Program::Search => "search",
            Program::Simulate(_) => "simulate",
        });
        if let Program::Simulate(rule) = program {
            add(&match rule {
                StepRule::Action { actions } => format!("one of {actions} actions"),
                StepRule::Successor => "one successor".to_owned(),
            });
        }
        add(name);
        add(digest);
        match self {
            Self::Direct { driver } => {
                add("ptx");
                add(warpspec_ptx::SOURCES);
                if let Some((major, minor)) = driver {
                    add(&format!("driver {major}.{minor}"));
                }
            }
            Self::Nvrtc {
                version,
                options,
                source,
            } => {
                add("nvrtc");
                add(version);
                add(source);
                for option in *options {
                    add(option);
                }
            }
        }
        format!("{:x}", hash.finalize())
    }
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
    check_nvrtc_model(model, NVRTC_LIMIT)?;
    let start = Instant::now();
    let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
    let meta = model.meta();
    let module = model.module().ok_or_else(|| CompileError::Compile {
        log: "missing verified module".into(),
    })?;
    let digest =
        warpspec_lir::wire::module_digest(module).map_err(|log| CompileError::Compile { log })?;
    let src = model
        .program_source(program)
        .map_err(|e| CompileError::Compile { log: e.to_string() })?;
    let opts = options(arch);
    let producer = Producer::Nvrtc {
        version: &version,
        options: &opts,
        source: &src,
    };
    let key = producer.key(arch, program, &meta.name, &digest, GENERATOR_CONTRACT_HASH);
    let ((cubin, ptx), cache) = producer.cached(cache, &key, arch, || {
        // a target this NVRTC dropped fails here with what it does support, rather than as a
        // compile error that reads like a fault in the model; an NVRTC that cannot list its
        // targets leaves the check to the compile
        if let (Some(cap), Ok(supported)) = (capability(arch), nvrtc.supported_archs())
            && !supported.contains(&cap)
        {
            return Err(CompileError::UnsupportedArch {
                arch: arch.to_string(),
                nvrtc: version.clone(),
                supported,
            });
        }
        let out = nvrtc
            .compile(&src, &format!("{}.cu", model.meta().name), &opts)
            .map_err(|e| match e {
                NvrtcError::Compile { log } => CompileError::Compile { log },
                e => CompileError::Nvrtc(e),
            })?;
        Ok((out.cubin, out.ptx))
    })?;
    Ok(Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin,
        ptx,
        key,
        cache,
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
    direct(model, program, arch, None, cache)
}

/// Compile a binary for the device's real architecture with the driver's PTX compiler.
/// This does not load a module, allocate search buffers or launch a kernel
pub fn compile_direct_for_device(
    model: &Model,
    program: Program,
    device: &Device,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    direct(model, program, &device.arch(), Some(device), cache)
}

fn direct(
    model: &Model,
    program: Program,
    arch: &str,
    device: Option<&Device>,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    let lir = model.module().ok_or_else(|| {
        CompileError::Direct(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the model has no sealed GPU module",
        ))
    })?;
    let start = Instant::now();
    let target = target(arch)?;
    let meta = model.meta();
    // validate the IR against the host metadata before touching the cache so a mismatched
    // module never receives cached kernels; a verdict module kept its pruned checks
    agrees(&lir.meta, meta).map_err(CompileError::Direct)?;
    let ir_digest = warpspec_lir::wire::module_digest(lir)
        .map_err(|why| CompileError::Direct(Blocker::construct(warpspec_ptx::BACKEND, why)))?;

    let driver = device
        .map(Device::compiler_version)
        .transpose()
        .map_err(CompileError::Driver)?;
    let producer = Producer::Direct { driver };
    let key = producer.key(
        arch,
        program,
        &meta.name,
        &ir_digest,
        GENERATOR_CONTRACT_HASH,
    );
    let ((cubin, ptx), cache) = producer.cached(cache, &key, arch, || {
        let ptx = match program {
            Program::Search => warpspec_ptx::emit(lir, target),
            Program::Simulate(rule) => warpspec_ptx::emit_simulation(lir, rule, target),
        }
        .map_err(CompileError::Direct)?;
        let cubin = device
            .map(|d| d.assemble(&ptx))
            .transpose()
            .map_err(CompileError::Driver)?;
        Ok((cubin, Some(ptx)))
    })?;
    Ok(Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin,
        ptx,
        key,
        cache,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::DirectPtx,
    })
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

// bind the bytes to the requested inputs even when a cache file was moved or truncated
fn stamp(key: &str, bytes: &[u8]) -> Output<Sha256> {
    Sha256::new()
        .chain_update(key)
        .chain_update(bytes)
        .finalize()
}

// the separator owns its newline so the original PTX round-trips with or without one
const PTX_STAMP: &str = "\n// warpspec-sha256 ";

fn ptx_stamp(key: &str, body: &str) -> String {
    format!("{:x}", stamp(key, body.as_bytes()))
}

fn write_program(dir: &CacheDir, key: &str, cubin: Option<&[u8]>, ptx: Option<&str>) -> bool {
    let text = ptx.map(|p| format!("// warpspec {key}\n{p}"));
    write_kernels(dir, key, cubin, text.as_deref()).landed > 0
}

fn read_program(dir: &CacheDir, key: &str) -> Option<Cached> {
    let prefix = format!("// warpspec {key}\n");
    let (cubin, ptx) = read_cached_with_prefix(dir, key, Some(&prefix))?;
    Some((cubin, ptx.map(|s| s[prefix.len()..].to_owned())))
}

/// How many leading bytes of a cached kernel file [`is_kernel_head`] reads
pub const KERNEL_HEAD: u64 = 8192;

/// Ownership header prepended to every `.ptx` file written to the cache (`v1/ptx/`, `v1/cuda/`)
/// so a foreign PTX file from another CUDA tool is never mistaken for warpspec's own
pub const PTX_CACHE_HEADER: &str = "// warpspec-ptx-v1\n";

/// Ownership magic prepended to every cached `.cubin` (`v1/ptx/`, `v1/cuda/`) so a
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

pub(crate) fn read_cached_with_prefix(
    dir: &CacheDir,
    key: &str,
    ptx_prefix: Option<&str>,
) -> Option<Cached> {
    let cubin = read_owned_kernel(dir, &format!("{key}.cubin"), true, |c| {
        let bytes = c.strip_prefix(CUBIN_CACHE_MAGIC)?;
        let (image, tag) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
        (tag == &stamp(key, image)[..]).then(|| image.to_vec())
    });
    let ptx = read_owned_kernel(dir, &format!("{key}.ptx"), false, |bytes| {
        let text = String::from_utf8(bytes).ok()?;
        let (body, tag) = text
            .strip_prefix(PTX_CACHE_HEADER)?
            .strip_suffix('\n')?
            .rsplit_once(PTX_STAMP)?;
        (ptx_prefix.is_none_or(|prefix| body.starts_with(prefix)) && tag == ptx_stamp(key, body))
            .then(|| body.to_owned())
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
            let mut stamped = Vec::with_capacity(CUBIN_CACHE_MAGIC.len() + c.len() + 32);
            stamped.extend_from_slice(CUBIN_CACHE_MAGIC);
            stamped.extend_from_slice(c);
            stamped.extend_from_slice(&stamp(key, c));
            write(format!("{key}.cubin"), &stamped, true)?;
        }
        if let Some(p) = ptx {
            let tag = ptx_stamp(key, p);
            let stamped = format!("{PTX_CACHE_HEADER}{p}{PTX_STAMP}{tag}\n");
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
            cache: super::CacheStatus::Uncached,
            compile_s: 0.0,
            compiler: Compiler::DirectPtx,
        }
    }
}

#[cfg(test)]
mod tests {

    use std::fs::File;
    use std::time::{Duration, SystemTime};

    use warpspec_lir::{GpuModule, VerdictReady};

    use super::*;

    #[test]
    fn a_ptx_only_cache_hit_depends_on_the_compilation_target() {
        let dir = tempfile::tempdir().unwrap();
        let cache = CacheDir::root(dir.path());
        let nvrtc = || Producer::Nvrtc {
            version: "13.2",
            options: &[],
            source: "model",
        };
        let ptx = ".version 8.0\n";
        let binary = b"\x7fELFmodel";
        for (producer, arch, expected) in [
            (Producer::Direct { driver: None }, "sm_89", CacheStatus::Hit),
            (
                Producer::Direct {
                    driver: Some((13, 2)),
                },
                "sm_89",
                CacheStatus::Written,
            ),
            (nvrtc(), "compute_89", CacheStatus::Hit),
            (nvrtc(), "sm_89", CacheStatus::Written),
        ] {
            let key = producer.key(
                arch,
                Program::Search,
                "M",
                "module",
                GENERATOR_CONTRACT_HASH,
            );
            assert!(write_program(&cache, &key, None, Some(ptx)));
            let ((code, text), status) = producer
                .cached(Some(&cache), &key, arch, || {
                    Ok((Some(binary.to_vec()), Some(ptx.to_owned())))
                })
                .unwrap();
            assert_eq!(status, expected);
            assert_eq!(text.as_deref(), Some(ptx));
            assert_eq!(
                code.as_deref(),
                (expected == CacheStatus::Written).then_some(binary.as_slice())
            );
        }
    }

    #[test]
    fn a_binary_belongs_to_one_compiler_target_program_and_abi() {
        let dir = tempfile::tempdir().unwrap();
        let cache = CacheDir::root(dir.path());
        let direct = |version| Producer::Direct {
            driver: Some(version),
        };
        let nvrtc = |version| Producer::Nvrtc {
            version,
            options: &[],
            source: "model",
        };
        let key = |producer: Producer<'_>, arch, program, abi| {
            producer.key(arch, program, "M", "module", abi)
        };
        let current = |producer| key(producer, "sm_120", Program::Search, GENERATOR_CONTRACT_HASH);
        let ptx = direct((13, 2));
        let binary = b"\x7fELFmodel";
        let path = |key: &str| dir.path().join(format!("{key}.cubin"));
        let original = current(ptx);
        assert!(write_program(&cache, &original, Some(binary), None));
        assert_eq!(
            read_program(&cache, &original),
            Some((Some(binary.to_vec()), None))
        );
        for other in [
            current(nvrtc("13.2")),
            current(direct((13, 1))),
            key(
                direct((13, 2)),
                "sm_121",
                Program::Search,
                GENERATOR_CONTRACT_HASH,
            ),
            key(
                direct((13, 2)),
                "sm_120",
                Program::Simulate(StepRule::Successor),
                GENERATOR_CONTRACT_HASH,
            ),
            key(
                direct((13, 2)),
                "sm_120",
                Program::Search,
                GENERATOR_CONTRACT_HASH ^ 1,
            ),
        ] {
            assert_ne!(original, other);
            std::fs::copy(path(&original), path(&other)).unwrap();
            assert!(read_program(&cache, &other).is_none());
        }
        assert_ne!(current(nvrtc("13.2")), current(nvrtc("13.1")));
    }

    #[test]
    fn damaged_or_unstamped_ptx_is_rebuilt() {
        let (model, _) = wide_model();
        let dir = tempfile::tempdir().unwrap();
        let cache = CacheDir::root(dir.path());
        let build = || compile_direct(&model, "sm_89", Some(&cache)).unwrap();
        let first = build();
        let path = dir.path().join(format!("{}.ptx", first.key()));
        let original = std::fs::read_to_string(&path).unwrap();
        let (unstamped, _) = original.rsplit_once(PTX_STAMP).unwrap();
        let mut modified = original.as_bytes().to_vec();
        modified[unstamped.len() - 1] ^= 1;
        for damage in [
            &modified[..],
            &unstamped.as_bytes()[..unstamped.len() / 2],
            unstamped.as_bytes(),
            &original.as_bytes()[..original.len() - 1],
        ] {
            std::fs::write(&path, damage).unwrap();
            assert!(read_program(&cache, first.key()).is_none());
            let rebuilt = build();
            assert!(!rebuilt.cached() && rebuilt.cache_written());
            assert_eq!(rebuilt.ptx(), first.ptx());
            assert_eq!(std::fs::read_to_string(&path).unwrap(), original);
            assert!(build().cached());
        }
    }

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
        assert!(read_cached_with_prefix(&cache, key, None).is_none());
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
        assert_eq!(
            read_cached_with_prefix(&cache, key, None),
            Some((Some(cubin.to_vec()), None))
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join(format!("{key}.ptx"))).unwrap(),
            notes
        );

        // even a foreign valid ELF binary or foreign valid PTX lacking warpspec's cache header
        // is refused and kept intact
        std::fs::write(dir.path().join(format!("{key}.cubin")), cubin).unwrap();
        std::fs::write(dir.path().join(format!("{key}.ptx")), ptx).unwrap();
        assert!(read_cached_with_prefix(&cache, key, None).is_none());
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
            read_cached_with_prefix(&cache, key, None),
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
        match fits_nvrtc(&model, IntegerLimit::Bits64) {
            Err(CompileError::WideInteger {
                bits: 128,
                limit: IntegerLimit::Bits64,
            }) => {}
            other => panic!("{other:?}"),
        }
        assert!(fits_nvrtc(&model, IntegerLimit::Bits128).is_ok());
        assert_eq!(
            options("sm_89").contains(&"--device-int128".to_string()),
            Dialect::Cuda.integer_limit() == IntegerLimit::Bits128
        );
    }

    #[test]
    fn direct_search_does_not_lower_cuda_source() {
        let module = GpuModule::try_from(warpspec_gen::fixtures::width(1)).unwrap();
        let model = Model::from_module(module, "Direct").unwrap();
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
        let walks = Program::Simulate(StepRule::Successor);
        let search = compile_direct(&model, "sm_89", at).expect("the search's PTX");
        let sim = compile_direct_program(&model, walks, "sm_89", at).expect("the simulation's PTX");
        assert_eq!((search.program(), sim.program()), (Program::Search, walks));
        assert_ne!(search.key(), sim.key());
        let (sp, mp) = (search.ptx().expect("PTX"), sim.ptx().expect("PTX"));
        for k in [
            "ws_expand",
            "ws_tr_eval",
            "ws_tr_count",
            "ws_tr_emit",
            "ws_tr_ordered",
        ] {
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
        let again =
            compile_direct_program(&model, walks, "sm_89", at).expect("the simulation's PTX");
        assert!(again.cached());
        assert_eq!((again.program(), again.ptx()), (walks, Some(mp)));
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
        assert!(!first.cached());
        assert!(first.cache_written());
        let path = dir.path().join(format!("{}.ptx", first.key));
        let whole = first.ptx.clone().expect("the compiled PTX");
        let on_disk = std::fs::read_to_string(&path).expect("the cached PTX");
        assert!(on_disk.starts_with(PTX_CACHE_HEADER), "{on_disk:.80}");
        let again = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
        assert!(again.cached());
        assert!(!again.cache_written());
        for foreign in [
            "",
            "// written by warpspec-ptx\n.target sm_89\n",
            ".version 8.0\n.target sm_89\n// foreign PTX\n",
        ] {
            std::fs::write(&path, foreign).expect("plant the file");
            let k = compile_direct(&model, "sm_89", Some(&cache)).expect("PTX");
            assert!(!k.cached(), "{foreign:?} read as a cache hit");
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
        assert!(!first.cached());
        assert!(
            compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached()
        );
        for (view, init_error) in [(true, false), (false, false)] {
            let mut meta = model.meta().clone();
            meta.view = view;
            meta.view_init_error = init_error;
            let other = Model::mismatched_for_test(rs.clone(), meta);
            match compile_direct_program(&other, Program::Search, "sm_89", Some(&cache)) {
                Err(CompileError::Direct(b)) => {
                    assert!(b.reason.contains("VIEW"), "{b:?}")
                }
                Ok(k) => panic!("view {view} init_error {init_error}: cached {}", k.cached()),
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
            let other = Model::mismatched_for_test(rs.clone(), meta);
            match compile_direct_program(&other, Program::Search, "sm_89", Some(&cache)) {
                Err(CompileError::Direct(b)) => assert!(b.reason.contains("dense key"), "{b:?}"),
                Ok(k) => panic!("a 6-bit key compiled, cached {}", k.cached()),
                Err(e) => panic!("{e:?}"),
            }
        };
        narrow(&model);
        assert!(
            !compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached()
        );
        assert!(
            compile_direct(&model, "sm_89", Some(&cache))
                .expect("PTX")
                .cached()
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
        assert!(read_cached_with_prefix(&dir, key, None).is_none());
    }

    #[test]
    fn direct_module_compile_rejects_mismatched_pruned_metadata() {
        let (pruned_model, _) = pruned_model();
        let plain = GpuModule::try_from(warpspec_gen::fixtures::width(1)).unwrap();
        let mismatched = Model::mismatched_for_test(plain, pruned_model.meta().clone());
        let err = compile_direct_program(&mismatched, Program::Search, "sm_89", None)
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
            check_nvrtc_model(&skipped_model, NVRTC_LIMIT),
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
            check_nvrtc_model(&dropped_model, NVRTC_LIMIT),
            Err(CompileError::IncompleteChecks(ChecksRefusal::DroppedChecks))
        ));
    }

    #[test]
    fn read_cached_with_prefix_checks_prefix_and_stamp() {
        let dir = tempfile::tempdir().unwrap();
        let cache = CacheDir::root(dir.path());
        let key = "0123456789abcdef0123";
        let prefix = format!("// warpspec liveness tables {key}\n");
        let body = ".version 8.0\n.target sm_89\n";
        let full = format!("{prefix}{body}");

        assert!(write_cached(&cache, key, None, Some(&full)).is_ok());
        assert_eq!(
            read_cached_with_prefix(&cache, key, Some(&prefix)),
            Some((None, Some(full.clone())))
        );

        let file = dir.path().join(format!("{key}.ptx"));
        let on_disk = std::fs::read_to_string(&file).unwrap();
        let expected_tag = ptx_stamp(key, &full);
        assert_eq!(
            on_disk,
            format!("{PTX_CACHE_HEADER}{full}{PTX_STAMP}{expected_tag}\n")
        );

        // a validly stamped entry missing the required prefix misses on the prefix check
        let untabled_tag = ptx_stamp(key, body);
        std::fs::write(
            &file,
            format!("{PTX_CACHE_HEADER}{body}{PTX_STAMP}{untabled_tag}\n"),
        )
        .unwrap();
        assert_eq!(read_cached_with_prefix(&cache, key, Some(&prefix)), None);
        assert_eq!(
            read_cached_with_prefix(&cache, key, None),
            Some((None, Some(body.to_owned())))
        );

        // an entry with the right prefix but no trailing integrity stamp misses
        std::fs::write(&file, format!("{PTX_CACHE_HEADER}{full}")).unwrap();
        assert_eq!(read_cached_with_prefix(&cache, key, Some(&prefix)), None);
    }
}
