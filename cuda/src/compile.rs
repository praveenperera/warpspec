//! Compiling a model's whole program (prelude, model, kernels) with NVRTC, and caching what
//! NVRTC made on disk, so a second check of the same model loads its kernels without
//! compiling. The cache key covers everything that changes the output: the source, the
//! target, the options and NVRTC's own version
//!
//! [`compile_direct`] writes the same kernels as PTX with warpspec-ptx instead, with no NVRTC,
//! which the driver compiles when it loads them, and [`compile_direct_program`] the
//! simulation's too

use std::fmt;
use std::path::Path;
use std::time::Instant;

use sha2::{Digest, Sha256};

use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};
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
    /// The direct PTX emitter does not translate the model, or targets no such arch
    Direct(Blocker),
    /// The model holds integers wider than NVRTC compiles on this platform ([`NVRTC_INT_BITS`])
    WideInteger { bits: u32, limit: u32 },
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
            Self::WideInteger { bits, limit } => write!(
                f,
                "the model holds {bits}-bit integers, and NVRTC's on this platform hold at most {limit} bits"
            ),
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
    match model.meta.int_bits {
        bits if bits > limit => Err(CompileError::WideInteger { bits, limit }),
        _ => Ok(()),
    }
}

/// The search kernels of `model` for `arch` (such as `sm_120`): from `cache`, a directory,
/// when it holds them, else compiled with `nvrtc` and stored there
pub fn compile(
    nvrtc: &Nvrtc,
    model: &Model,
    arch: &str,
    cache: Option<&Path>,
) -> Result<Kernels, CompileError> {
    compile_program(nvrtc, model, Program::Search, arch, cache)
}

/// `compile`, for the kernels `program` names
pub fn compile_program(
    nvrtc: &Nvrtc,
    model: &Model,
    program: Program,
    arch: &str,
    cache: Option<&Path>,
) -> Result<Kernels, CompileError> {
    fits_nvrtc(model, NVRTC_INT_BITS)?;
    let start = Instant::now();
    let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
    let src = model.program_source(program);
    let opts = options(arch);
    let key = {
        let mut h = Sha256::new();
        for part in [version.as_str(), arch, &opts.join(" "), &src] {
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
        .compile(&src, &format!("{}.cu", model.meta.name), &opts)
        .map_err(|e| match e {
            NvrtcError::Compile { log } => CompileError::Compile { log },
            e => CompileError::Nvrtc(e),
        })?;
    if let Some(dir) = cache {
        // a cache that cannot be written costs the next check a compile, nothing more
        let _ = write_cached(dir, &key, out.cubin.as_deref(), out.ptx.as_deref());
    }
    Ok(Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin: out.cubin,
        ptx: out.ptx,
        key,
        cached: false,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::Nvrtc(version),
    })
}

/// The search kernels of `model` for `arch` written as PTX by warpspec-ptx from `rs`, the
/// generator's Rust model, with no NVRTC: [`compile_direct_program`] for
/// [`Program::Search`]
pub fn compile_direct(
    model: &Model,
    rs: &str,
    arch: &str,
    cache: Option<&Path>,
) -> Result<Kernels, CompileError> {
    compile_direct_program(model, rs, Program::Search, arch, cache)
}

/// The kernels `program` names of `model` for `arch` written as PTX by warpspec-ptx from
/// `rs`, the generator's Rust model, with no NVRTC; the driver compiles the PTX when the
/// search or the simulator loads it. A model that checks the states its CONSTRAINT prunes is
/// lowered with those checks ([`warpspec_ptx::lower_model`]), which both programs make. The
/// PTX goes into `cache`, a directory, under a hash of what decides it: the program, the Rust,
/// the arch, the emitter's sources ([`warpspec_ptx::SOURCES`]) and what the metadata must
/// agree with the IR on (the state's width, the VIEW and `INIT_ERROR`), so a second check of
/// the same model and metadata reads it back without lowering or emitting again, and metadata
/// that disagrees with the Rust misses the cache and is refused. Lowering
/// and emitting recurse as deeply as the model's expressions nest, so a large model needs a
/// thread with a large stack
pub fn compile_direct_program(
    model: &Model,
    rs: &str,
    program: Program,
    arch: &str,
    cache: Option<&Path>,
) -> Result<Kernels, CompileError> {
    let start = Instant::now();
    let target = target(arch)?;
    let agreed = format!(
        "words={} view={} init_error={}",
        model.meta.words, model.meta.view, model.meta.view_init_error
    );
    let which = match program {
        Program::Search => "search",
        Program::Simulate => "simulate",
    };
    let key = {
        let mut h = Sha256::new();
        for part in [
            "warpspec-ptx",
            warpspec_ptx::SOURCES,
            which,
            arch,
            &agreed,
            rs,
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
    let kernels = |ptx: String, cached: bool| Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin: None,
        ptx: Some(ptx),
        key: key.clone(),
        cached,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::DirectPtx,
    };
    if let Some(dir) = cache
        && let Some((_, Some(ptx))) = read_cached(dir, &key)
    {
        return Ok(kernels(ptx, true));
    }
    let lir = warpspec_ptx::lower_model(rs).map_err(CompileError::Direct)?;
    agrees(&lir.meta, &model.meta).map_err(CompileError::Direct)?;
    let ptx = match program {
        Program::Search => warpspec_ptx::emit(&lir, target),
        Program::Simulate => warpspec_ptx::emit_simulation(&lir, target),
    }
    .map_err(CompileError::Direct)?;
    if let Some(dir) = cache {
        // a cache that cannot be written costs nothing: the PTX is in hand
        let _ = write_cached(dir, &key, None, Some(&ptx));
    }
    Ok(kernels(ptx, false))
}

/// Whether the IR lowered from the Rust model agrees with the metadata the host runs it by:
/// the state's width, and the VIEW and `INIT_ERROR`, since the host stops after Init by the
/// metadata's
fn agrees(
    ir: &warpspec_lir::ir::Meta,
    meta: &warpspec_lir::meta::ModelMeta,
) -> Result<(), Blocker> {
    if ir.words != meta.words as u64 {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            format!(
                "the IR has {} words per state and the metadata {}",
                ir.words, meta.words
            ),
        ));
    }
    if (ir.view, ir.view_init_error) != (meta.view, meta.view_init_error) {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the IR's VIEW and its metadata's disagree",
        ));
    }
    Ok(())
}

/// The direct PTX emitter's target for `arch`, or the blocker of an arch older than it
pub(crate) fn target(arch: &str) -> Result<Target, CompileError> {
    Target::parse(arch).ok_or_else(|| {
        CompileError::Direct(
            Blocker::new(
                Kind::Device,
                format!(
                    "the {} backend targets sm_{} and newer, not {arch}",
                    warpspec_ptx::BACKEND,
                    warpspec_ptx::MIN_SM
                ),
                "install NVRTC (`warpspec install-nvrtc`), or set WARPSPEC_ARCH if the GPU is not this arch",
            )
            .about(SubjectKind::Env, "WARPSPEC_ARCH"),
        )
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

/// The cached CUBIN and PTX under `key`, when there is at least one. An empty CUBIN, or PTX
/// with no `.version` directive, as a full disk or another tool may leave, reads as absent,
/// so the caller compiles again and renames a whole file over it
pub(crate) fn read_cached(dir: &Path, key: &str) -> Option<Cached> {
    let cubin = std::fs::read(dir.join(format!("{key}.cubin")))
        .ok()
        .filter(|c| !c.is_empty());
    let ptx = std::fs::read_to_string(dir.join(format!("{key}.ptx")))
        .ok()
        .filter(|p| p.lines().any(|l| l.trim_start().starts_with(".version")));
    (cubin.is_some() || ptx.is_some()).then_some((cubin, ptx))
}

/// Stores what NVRTC made under `key`; each file goes in under a temporary name and is
/// renamed into place, so a concurrent check never reads half a file
pub(crate) fn write_cached(
    dir: &Path,
    key: &str,
    cubin: Option<&[u8]>,
    ptx: Option<&str>,
) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let put = |ext: &str, bytes: &[u8]| -> std::io::Result<()> {
        let tmp = dir.join(format!("{key}.{ext}.{}.tmp", std::process::id()));
        std::fs::write(&tmp, bytes)?;
        std::fs::rename(&tmp, dir.join(format!("{key}.{ext}")))
    };
    if let Some(c) = cubin {
        put("cubin", c)?;
    }
    if let Some(p) = ptx {
        put("ptx", p.as_bytes())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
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

    /// VariantMsgs, whose 124-bit state variable the model holds in 128-bit integers
    fn wide_model() -> (Model, &'static str) {
        let rs = include_str!("../../ptx/fixtures/variant_msgs.rs");
        let low = warpspec_lir::lower_model(rs, "variant_msgs", warpspec_lir::Dialect::Cuda)
            .expect("the CUDA lowering takes 128-bit integers on every platform");
        let model = Model {
            meta: low.meta,
            cu: low.code,
        };
        (model, rs)
    }

    /// The metadata carries the model's widest integer, so NVRTC without 128-bit integers
    /// refuses the model before compiling, while one with them takes it
    #[test]
    fn nvrtc_refuses_integers_wider_than_its_own() {
        let (model, _) = wide_model();
        assert_eq!(model.meta.int_bits, 128);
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

    /// The direct PTX of each program of a model that checks pruned states: the simulation's
    /// kernels and the search's, its counterexample kernels included, cached apart
    #[test]
    fn direct_ptx_writes_each_program_with_its_pruned_checks() {
        let rs = include_str!("../../model/gen/trace_pruned.rs");
        let low = warpspec_lir::lower_model(rs, "trace_pruned", warpspec_lir::Dialect::Cuda)
            .expect("the CUDA lowering");
        let model = Model {
            meta: low.meta,
            cu: low.code,
        };
        let dir = tempfile::tempdir().expect("a temporary directory");
        let at = Some(dir.path());
        let search = compile_direct(&model, rs, "sm_89", at).expect("the search's PTX");
        let sim = compile_direct_program(&model, rs, Program::Simulate, "sm_89", at)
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
        let again = compile_direct_program(&model, rs, Program::Simulate, "sm_89", at)
            .expect("the simulation's PTX");
        assert!(again.cached());
        assert_eq!(
            (again.program(), again.ptx()),
            (Program::Simulate, Some(mp))
        );
    }

    /// A cached PTX file that is empty or has no `.version`, as a failed write leaves, is
    /// written again rather than handed to the driver
    #[test]
    fn a_broken_ptx_cache_entry_is_written_again() {
        let (model, rs) = wide_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let first = compile_direct(&model, rs, "sm_89", Some(dir.path())).expect("PTX");
        assert!(!first.cached);
        let path = dir.path().join(format!("{}.ptx", first.key));
        let whole = std::fs::read_to_string(&path).expect("the cached PTX");
        let again = compile_direct(&model, rs, "sm_89", Some(dir.path())).expect("PTX");
        assert!(again.cached);
        for broken in ["", "// written by warpspec-ptx\n.target sm_89\n"] {
            std::fs::write(&path, broken).expect("break the entry");
            let k = compile_direct(&model, rs, "sm_89", Some(dir.path())).expect("PTX");
            assert!(!k.cached, "{broken:?} read as a cache hit");
            assert_eq!(k.ptx.as_deref(), Some(whole.as_str()));
            assert_eq!(std::fs::read_to_string(&path).expect("rewritten"), whole);
        }
    }

    /// A VIEW model whose view fails on an initial state
    fn view_model() -> (Model, &'static str) {
        let rs = include_str!("../../ptx/fixtures/view_init_error.rs");
        let low = warpspec_lir::lower_model(rs, "view_init_error", warpspec_lir::Dialect::Cuda)
            .expect("the CUDA lowering takes a VIEW");
        assert!(low.meta.view && low.meta.view_init_error);
        let model = Model {
            meta: low.meta,
            cu: low.code,
        };
        (model, rs)
    }

    /// Metadata that disagrees with the Rust on the VIEW is refused, even once the PTX of the
    /// agreeing pair is cached
    #[test]
    fn a_cached_ptx_never_runs_by_metadata_of_another_view() {
        let (model, rs) = view_model();
        let dir = tempfile::tempdir().expect("a temporary directory");
        let first = compile_direct(&model, rs, "sm_89", Some(dir.path())).expect("PTX");
        assert!(!first.cached);
        assert!(
            compile_direct(&model, rs, "sm_89", Some(dir.path()))
                .expect("PTX")
                .cached
        );
        for (view, init_error) in [(true, false), (false, false)] {
            let mut other = model.clone();
            other.meta.view = view;
            other.meta.view_init_error = init_error;
            match compile_direct(&other, rs, "sm_89", Some(dir.path())) {
                Err(CompileError::Direct(b)) => {
                    assert!(b.reason.contains("VIEW"), "{b:?}")
                }
                Ok(k) => panic!("view {view} init_error {init_error}: cached {}", k.cached),
                Err(e) => panic!("{e:?}"),
            }
        }
    }
}
