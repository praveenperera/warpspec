//! Cache CUDA programs by backend, compiler version, target architecture, ABI, verified
//! model and compiler inputs so a warm check can load the matching binary directly
//!
//! [`compile_direct`] emits PTX offline. [`compile_direct_for_device`] also assembles
//! it into a CUBIN with the CUDA driver for the selected device's real architecture

mod cache;
mod direct;
mod error;
mod nvrtc;

use std::fmt;

use crate::driver::{Device, DriverError, Image, Module};
use crate::{Model, ModelMeta, Program};
use cache::CacheStatus;
pub use cache::{CUBIN_CACHE_MAGIC, KERNEL_HEAD, PTX_CACHE_HEADER, is_kernel_head};
pub(crate) use cache::{read_cached_with_prefix, write_cached};
pub(crate) use direct::target;
pub use direct::{compile_direct, compile_direct_for_device, compile_direct_program};
pub use error::CompileError;
pub use nvrtc::{compile, compile_program, options};
use warpspec_lir::admission::{self, Mode};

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

impl admission::Artifact for Kernels {
    fn meta(&self) -> &ModelMeta {
        self.model.meta()
    }

    fn holds(&self, mode: Mode) -> bool {
        match (self.program, mode) {
            (Program::Search, Mode::Search | Mode::Compact | Mode::Trace)
            | (Program::Simulate(_), Mode::Simulate) => true,
            (Program::Search, Mode::Simulate | Mode::Live)
            | (Program::Simulate(_), Mode::Search | Mode::Compact | Mode::Trace | Mode::Live) => {
                false
            }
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

/// Kernels for tests that never load them
#[cfg(test)]
pub(crate) mod test_support {
    use super::{Compiler, Kernels};
    use crate::compile::cache::CacheStatus;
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
            cache: CacheStatus::Uncached,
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
    use crate::StepRule;
    use crate::compile::cache::{
        PTX_STAMP, Producer, ptx_stamp, read_program, write_kernels, write_program,
    };
    use crate::compile::direct::agrees;
    use crate::compile::nvrtc::{NVRTC_LIMIT, capability, check_nvrtc_model, fits_nvrtc};
    use warpspec_cachefile::CacheDir;
    use warpspec_gpu::ChecksRefusal;
    use warpspec_lir::Dialect;
    use warpspec_lir::gpu::{Blocker, IntegerLimit};
    use warpspec_trace::GENERATOR_CONTRACT_HASH;

    const CONSTANTS: &str = "#define WS_ST_ERR 3u\n";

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
                CONSTANTS,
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
            producer.key(arch, program, "M", "module", abi, CONSTANTS)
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

    /// Kernels compiled with one value of a constant are never served to a host built with
    /// another, whichever compiler made them
    #[test]
    fn every_kernel_constant_is_part_of_the_cache_key() {
        use warpspec_abi::kernel::{KernelConst, KernelValue, SHARED, cuda};
        use warpspec_lir::{define_constants, kernel_constants};

        let table: Vec<KernelConst> = SHARED.iter().chain(cuda::CONSTANTS).copied().collect();
        let render = |table: &[KernelConst]| define_constants(table, Dialect::Cuda);
        let built = render(&table);
        assert_eq!(built, kernel_constants(Dialect::Cuda));
        let keys = |constants: &str| {
            let nvrtc = Producer::Nvrtc {
                version: "13.2",
                options: &[],
                source: "model",
            };
            let search = [Producer::Direct { driver: None }, nvrtc].map(|producer| {
                producer.key(
                    "sm_120",
                    Program::Search,
                    "M",
                    "module",
                    GENERATOR_CONTRACT_HASH,
                    constants,
                )
            });
            (
                search,
                crate::live::live_key("sm_120", "1", "{}", "module", constants),
            )
        };
        let (search, live) = keys(&built);
        assert_eq!(keys(&built), (search.clone(), live.clone()));
        for i in 0..table.len() {
            let mut changed = table.clone();
            changed[i].value = match changed[i].value {
                KernelValue::U32(v) => KernelValue::U32(v ^ 1),
                KernelValue::U64(v) => KernelValue::U64(v ^ 1),
            };
            let (other, other_live) = keys(&render(&changed));
            for (key, other) in search.iter().zip(&other) {
                assert_ne!(key, other, "{}", table[i].name);
            }
            assert_ne!(live, other_live, "{}", table[i].name);
        }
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
        let mut checks = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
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
        assert!(ir.meta.checks.pruned_codes().is_some());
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
        use warpspec_lir::gpu::Kind;
        use warpspec_lir::meta::ModelMeta;
        use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks};

        let base_meta = ModelMeta::new("M", &warpspec_gen::fixtures::width(1), None);
        let ir = warpspec_gen::fixtures::width(1).meta.clone();
        assert!(agrees(&ir, &base_meta).is_ok());

        let mut skipped = base_meta.clone();
        skipped.checks = CheckCoverage::Incomplete(MissingChecks::Pruned);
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
        dropped.checks =
            CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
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
