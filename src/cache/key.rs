use color_eyre::eyre::Result;
use sha2::{Digest, Sha256};
use std::path::Path;
use warpspec_gen::pipeline::{CompileOptions, CompilePlan, CompiledPackage};
use warpspec_interp::{CompilerInput, Options, PackedModel, SourceDeps};
use warpspec_syntax::ReadPolicy;

include!(concat!(env!("OUT_DIR"), "/code_build.rs"));

/// Build-time fingerprint of the compiler and runtime code used to key cache files
pub(crate) fn code_build() -> &'static str {
    CODE_BUILD
}

/// Everything a startup of one check reads, hashed: the spec, the cfg, every module they load,
/// every path that must stay absent for the same modules to load, and the options
pub(crate) struct Sources(Sha256);

/// What an entry is stored under: 64 lowercase hex digits, so equal keys have one spelling
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Key(String);

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl Key {
    /// The key a cache file name gives, when it is one
    pub(crate) fn parse(name: &str) -> Option<Self> {
        let is_digit = |b| matches!(b, b'0'..=b'9' | b'a'..=b'f');
        (name.len() == 64 && name.bytes().all(is_digit)).then(|| Self(name.into()))
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

fn field(hash: &mut Sha256, value: impl AsRef<[u8]>) {
    let bytes = value.as_ref();
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

/// Pure startup can share a source lookup across scheduling choices. Observed
/// values and registers are part of the compiler input key
fn feed_source_options(hash: &mut Sha256, opts: &Options) {
    let projected = Options {
        workers: 1,
        worker_choice: warpspec_interp::WorkerChoice::Automatic,
        ..opts.clone()
    };
    field(hash, format!("{projected:?}"));
}

impl Sources {
    /// The sources of `spec` that `deps` lists, read under `opts`
    pub(crate) fn of(spec: &Path, deps: &SourceDeps, opts: &Options) -> Self {
        let mut hash = Sha256::new();
        field(&mut hash, spec.as_os_str().as_encoded_bytes());
        field(&mut hash, &deps.root_bytes);
        field(&mut hash, &deps.cfg_bytes);
        field(&mut hash, (deps.files.len() as u64).to_le_bytes());
        for (path, bytes) in &deps.files {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
            field(&mut hash, bytes);
        }
        field(&mut hash, (deps.absent_paths.len() as u64).to_le_bytes());
        for path in &deps.absent_paths {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
        }
        feed_source_options(&mut hash, opts);
        Self(hash)
    }

    /// Pre-compile cache key computed from sources, startup inputs, options and compiler build
    pub(crate) fn input_key(&self, input: &CompilerInput<'_>, plan: CompilePlan) -> Result<Key> {
        let mut hash = self.0.clone();
        warpspec_gen::pipeline::types::feed_compiler_input(input, plan, &mut |bytes| {
            hash.update(bytes)
        });
        field(&mut hash, crate::runner::runtime::Tree::hash());
        field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
        field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
        field(&mut hash, warpspec_cranelift::target_id()?);
        Ok(finish(hash, CODE_BUILD))
    }
}

/// Lightweight pre-startup cache key hashed from already-read `spec` and `cfg` bytes and
/// normalized options without invoking `warpspec-syntax` or `warpspec-interp`
pub(crate) fn pre_startup_key_from_bytes(
    spec: &Path,
    spec_bytes: &[u8],
    cfg: &Path,
    cfg_bytes: &[u8],
    opts: &Options,
    flags: CompileOptions,
) -> Result<Key> {
    let mut hash = Sha256::new();
    field(&mut hash, b"warpspec-pre-startup-v1");
    field(&mut hash, spec.as_os_str().as_encoded_bytes());
    field(&mut hash, spec_bytes);
    field(&mut hash, cfg.as_os_str().as_encoded_bytes());
    field(&mut hash, cfg_bytes);
    feed_source_options(&mut hash, opts);
    let plan = crate::dispatch::Engine::Jit
        .compilation(flags)
        .cache_projection();
    field(&mut hash, format!("{plan:?}"));
    field(&mut hash, crate::runner::runtime::Tree::hash());
    field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
    field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    field(
        &mut hash,
        warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes(),
    );
    field(&mut hash, warpspec_cranelift::target_id()?);
    Ok(finish(hash, CODE_BUILD))
}

/// Lightweight pre-startup cache key hashed from `spec` and `cfg` files on disk and normalized
/// options without invoking `warpspec-syntax` or `warpspec-interp`
pub(crate) fn pre_startup_key(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    flags: CompileOptions,
) -> Result<Key> {
    let spec_bytes = ReadPolicy::RereadableOnly.read(spec)?;
    let cfg_bytes = ReadPolicy::RereadableOnly.read(cfg)?;
    pre_startup_key_from_bytes(spec, &spec_bytes, cfg, &cfg_bytes, opts, flags)
}

/// Pre-startup cache key for a check settled during startup without compiling a model
pub(crate) fn settled_startup_key_from_bytes(
    spec: &Path,
    spec_bytes: &[u8],
    cfg: &Path,
    cfg_bytes: &[u8],
    opts: &Options,
    backend: crate::request::Backend,
) -> Key {
    settled_startup_key_for_build(
        spec,
        spec_bytes,
        cfg,
        cfg_bytes,
        opts,
        backend,
        env!("CARGO_PKG_VERSION"),
        CODE_BUILD,
    )
}

#[allow(clippy::too_many_arguments)]
fn settled_startup_key_for_build(
    spec: &Path,
    spec_bytes: &[u8],
    cfg: &Path,
    cfg_bytes: &[u8],
    opts: &Options,
    backend: crate::request::Backend,
    version: &str,
    build: &str,
) -> Key {
    let mut hash = Sha256::new();
    field(&mut hash, b"warpspec-warm-settled-v1");
    field(&mut hash, spec.as_os_str().as_encoded_bytes());
    field(&mut hash, spec_bytes);
    field(&mut hash, cfg.as_os_str().as_encoded_bytes());
    field(&mut hash, cfg_bytes);
    feed_source_options(&mut hash, opts);
    field(&mut hash, format!("{backend:?}"));
    field(&mut hash, version);
    finish(hash, build)
}

/// Pre-startup cache key for a settled check, reading `spec` and `cfg` directly from disk
pub(crate) fn settled_startup_key(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    backend: crate::request::Backend,
) -> Result<Key> {
    let spec_bytes = ReadPolicy::RereadableOnly.read(spec)?;
    let cfg_bytes = ReadPolicy::RereadableOnly.read(cfg)?;
    Ok(settled_startup_key_from_bytes(
        spec,
        &spec_bytes,
        cfg,
        &cfg_bytes,
        opts,
        backend,
    ))
}

/// Binds a pre-compile cache key to `package` so cached rustc runners stay cryptographically
/// bound to the compiled package even if sources on disk change between startup and key read
pub(crate) fn package_key(code_key: &Key, package: &CompiledPackage) -> Key {
    let mut hash = Sha256::new();
    field(&mut hash, code_key.bytes());
    field(
        &mut hash,
        format!(
            "{:?}",
            (
                package.request(),
                package.plan(),
                package.layout(),
                package.artifact_id(),
            )
        ),
    );
    finish(hash, CODE_BUILD)
}

fn finish(mut hash: Sha256, compiler: &str) -> Key {
    field(&mut hash, compiler);
    Key(format!("{:x}", hash.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, RunConfig, StartupOutcome, Stop, startup};

    /// The sources a startup of `spec` and `cfg` loads
    fn sources(spec: &Path, cfg: &Path) -> Result<Sources, Stop> {
        let options = Options::default();
        let config = RunConfig::recorded(options.clone(), Default::default());
        startup(spec, cfg, config, |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search");
            };
            Ok(Sources::of(spec, ready.source_deps(), &options))
        })
    }

    #[test]
    fn same_inputs_require_the_same_compiler() {
        let inputs = Sha256::new_with_prefix(b"same verified model");
        let key = finish(inputs.clone(), CODE_BUILD);
        assert_eq!(key.bytes(), finish(inputs.clone(), CODE_BUILD).bytes());
        assert_ne!(key.bytes(), finish(inputs, "different compiler").bytes());
    }

    #[test]
    fn a_bundled_import_keeps_transitive_instances_in_the_key() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        let local = dir.path().join("PJ.tla");
        fs::write(
            &spec,
            "---- MODULE M ----\nEXTENDS SequencesExt\nI == INSTANCE PK\nVARIABLE x\nInit == x = I!R\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("PK.tla"),
            "---- MODULE PK ----\nK == INSTANCE PJ\nR == K!R\n====\n",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        assert!(sources(&spec, &cfg).is_err());
        let key = |n| {
            fs::write(
                &local,
                format!("---- MODULE PJ ----\nEXTENDS Functions, FiniteSetsExt\nR == {n}\n====\n"),
            )
            .unwrap();
            finish(sources(&spec, &cfg).unwrap().0, CODE_BUILD).to_string()
        };
        assert_ne!(key(0), key(1));
    }

    #[test]
    fn package_key_changes_when_compiled_package_differs() {
        let code_a = finish(Sha256::new_with_prefix(b"code-a"), CODE_BUILD);
        let code_b = finish(Sha256::new_with_prefix(b"code-b"), CODE_BUILD);
        let keys_for = |body: &str| {
            let dir = tempfile::tempdir().unwrap();
            let tla = dir.path().join("M.tla");
            let cfg = dir.path().join("M.cfg");
            fs::write(&tla, body).unwrap();
            fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            let effects = crate::dispatch::CheckEffects::new().unwrap();
            let result = startup(
                &tla,
                &cfg,
                RunConfig {
                    grant: effects.grant(),
                    limits: Default::default(),
                    options: Options::default(),
                },
                |outcome| {
                    let StartupOutcome::Ready(ready) = outcome else {
                        panic!("expected search");
                    };
                    let snap = ready.snapshot().unwrap().clone();
                    let input = snap
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Denied,
                        )))
                        .unwrap();
                    let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
                    Ok((
                        package_key(&code_a, &package),
                        package_key(&code_a, &package),
                        package_key(&code_b, &package),
                    ))
                },
            );
            result.unwrap()
        };

        let (first_a1, first_a2, first_b) = keys_for(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        );
        let (second_a, _, _) = keys_for(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y\n====\n",
        );

        assert_eq!(first_a1.bytes(), first_a2.bytes());
        assert_ne!(
            first_a1.bytes(),
            second_a.bytes(),
            "distinct compiled packages must not share a runner key even with the same pre-compile key"
        );
        assert_ne!(
            first_a1.bytes(),
            first_b.bytes(),
            "distinct pre-compile keys must not share a runner key"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_read_apart_from_startup_declines_a_file_that_is_not_regular() {
        let dir = tempfile::tempdir().unwrap();
        let tla = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        fs::write(
            &tla,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

        let key =
            |cfg: &Path| pre_startup_key(&tla, cfg, &Options::default(), CompileOptions::default());
        assert!(key(&cfg).is_ok());
        assert!(key(Path::new("/dev/stdin")).is_err());
        assert!(key(Path::new("/dev/null")).is_err());
    }

    #[test]
    fn input_key_isolates_expansion_and_observable_worker_counts() {
        let keys_for = |body: &str, requests: &[(u32, bool)]| {
            let dir = tempfile::tempdir().unwrap();
            let tla = dir.path().join("M.tla");
            let cfg = dir.path().join("M.cfg");
            fs::write(&tla, body).unwrap();
            fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            // hold the source digest fixed so it cannot hide a missing compiler field
            let sources = sources(&tla, &cfg).unwrap();
            requests
                .iter()
                .map(|&(workers, continue_search)| {
                    let options = Options {
                        workers,
                        continue_search,
                        worker_choice: warpspec_interp::WorkerChoice::Requested,
                        ..Options::default()
                    };
                    let effects = crate::dispatch::CheckEffects::new().unwrap();
                    startup(
                        &tla,
                        &cfg,
                        RunConfig {
                            grant: effects.grant(),
                            limits: Default::default(),
                            options,
                        },
                        |outcome| {
                            let StartupOutcome::Ready(ready) = outcome else {
                                panic!("expected search");
                            };
                            let snap = ready.snapshot().unwrap().clone();
                            let input = snap
                                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                                    EffectGrant::Denied,
                                )))
                                .unwrap();
                            let buffered =
                                sources.input_key(&input, CompilePlan::default()).unwrap();
                            let streaming = sources
                                .input_key(
                                    &input,
                                    CompilePlan {
                                        successor_sink: pipeline::SuccessorSink::Streaming,
                                        ..Default::default()
                                    },
                                )
                                .unwrap();
                            assert_ne!(buffered.bytes(), streaming.bytes());
                            Ok(buffered)
                        },
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>()
        };

        let plain = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
        for first in [false, true] {
            let keys = keys_for(plain, &[(1, first), (1, !first), (16, first), (8, !first)]);
            assert_ne!(keys[0].bytes(), keys[1].bytes());
            assert_eq!(keys[0].bytes(), keys[2].bytes());
            assert_eq!(keys[1].bytes(), keys[3].bytes());
        }
        let plain_keys = keys_for(plain, &[(1, false), (8, false), (16, false)]);
        assert_eq!(
            plain_keys[0].bytes(),
            plain_keys[1].bytes(),
            "specs whose startup does not observe worker count must share pre-compile cache keys"
        );
        assert_eq!(
            plain_keys[0].bytes(),
            plain_keys[2].bytes(),
            "multi-digit worker counts must normalize identically to single-digit counts"
        );

        let reads_worker = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, TLCGet(\"config\").worker)\nInit == x = TLCGet(1)\nNext == x' = x\n====\n";
        let worker_keys = keys_for(reads_worker, &[(1, false), (8, false)]);
        assert_ne!(
            worker_keys[0].bytes(),
            worker_keys[1].bytes(),
            "specs that observe TLCGet(\"config\").worker at startup must keep distinct cache keys"
        );
    }

    #[test]
    fn settled_startup_key_varies_with_every_input_dimension() {
        use crate::request::{Backend, Cpu};
        use std::num::NonZeroU32;
        use warpspec_interp::IntegerPolicy;

        let spec_path = Path::new("/tmp/M.tla");
        let cfg_path = Path::new("/tmp/M.cfg");
        let spec_bytes = b"---- MODULE M ----\nASSUME TRUE\n====\n";
        let cfg_bytes = b"";
        let base_opts = Options::default();
        let base_backend = Backend::Automatic {
            cpu: Cpu::Auto,
            cuda: None,
        };

        let base = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            cfg_bytes,
            &base_opts,
            base_backend,
            "0.5.0",
            "build-a",
        );

        let diff_spec = settled_startup_key_for_build(
            spec_path,
            b"---- MODULE M ----\nASSUME 1 = 1\n====\n",
            cfg_path,
            cfg_bytes,
            &base_opts,
            base_backend,
            "0.5.0",
            "build-a",
        );
        assert_ne!(
            base.bytes(),
            diff_spec.bytes(),
            "spec bytes must change key"
        );

        let diff_cfg = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            b"CONSTANT N = 1\n",
            &base_opts,
            base_backend,
            "0.5.0",
            "build-a",
        );
        assert_ne!(base.bytes(), diff_cfg.bytes(), "cfg bytes must change key");

        let diff_cfg_path = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            Path::new("/tmp/Other.cfg"),
            cfg_bytes,
            &base_opts,
            base_backend,
            "0.5.0",
            "build-a",
        );
        assert_ne!(
            base.bytes(),
            diff_cfg_path.bytes(),
            "cfg path must change key"
        );

        let diff_version = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            cfg_bytes,
            &base_opts,
            base_backend,
            "0.5.1",
            "build-a",
        );
        assert_ne!(
            base.bytes(),
            diff_version.bytes(),
            "package version must change key"
        );

        let diff_build = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            cfg_bytes,
            &base_opts,
            base_backend,
            "0.5.0",
            "build-b",
        );
        assert_ne!(
            base.bytes(),
            diff_build.bytes(),
            "CODE_BUILD must change key"
        );

        let backends = [
            Backend::Automatic {
                cpu: Cpu::Auto,
                cuda: None,
            },
            Backend::Cpu(Cpu::Auto),
            Backend::Cpu(Cpu::Jit),
            Backend::Cpu(Cpu::Rustc),
            Backend::Cpu(Cpu::Interp),
        ];
        for (i, a) in backends.iter().enumerate() {
            for b in &backends[i + 1..] {
                let ka = settled_startup_key_for_build(
                    spec_path, spec_bytes, cfg_path, cfg_bytes, &base_opts, *a, "0.5.0", "build-a",
                );
                let kb = settled_startup_key_for_build(
                    spec_path, spec_bytes, cfg_path, cfg_bytes, &base_opts, *b, "0.5.0", "build-a",
                );
                assert_ne!(
                    ka.bytes(),
                    kb.bytes(),
                    "backends {a:?} and {b:?} must differ"
                );
            }
        }

        let mut tlc_ints = base_opts.clone();
        tlc_ints.integers = IntegerPolicy::Tlc32;
        assert_ne!(
            base.bytes(),
            settled_startup_key_for_build(
                spec_path,
                spec_bytes,
                cfg_path,
                cfg_bytes,
                &tlc_ints,
                base_backend,
                "0.5.0",
                "build-a",
            )
            .bytes(),
            "--tlc-ints must change key"
        );

        let mut max_set = base_opts.clone();
        max_set.max_set_size = 10;
        assert_ne!(
            base.bytes(),
            settled_startup_key_for_build(
                spec_path,
                spec_bytes,
                cfg_path,
                cfg_bytes,
                &max_set,
                base_backend,
                "0.5.0",
                "build-a",
            )
            .bytes(),
            "--max-set-size must change key"
        );

        let mut dfid = base_opts.clone();
        dfid.dfid = Some(NonZeroU32::new(5).unwrap());
        assert_ne!(
            base.bytes(),
            settled_startup_key_for_build(
                spec_path,
                spec_bytes,
                cfg_path,
                cfg_bytes,
                &dfid,
                base_backend,
                "0.5.0",
                "build-a",
            )
            .bytes(),
            "--dfid must change key"
        );

        let mut prop_a = base_opts.clone();
        prop_a.jvm.set("ws.flag", "ok");
        let mut prop_b = base_opts.clone();
        prop_b.jvm.set("ws.flag", "bad");
        let ka = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            cfg_bytes,
            &prop_a,
            base_backend,
            "0.5.0",
            "build-a",
        );
        let kb = settled_startup_key_for_build(
            spec_path,
            spec_bytes,
            cfg_path,
            cfg_bytes,
            &prop_b,
            base_backend,
            "0.5.0",
            "build-a",
        );
        assert_ne!(base.bytes(), ka.bytes(), "-D property must change key");
        assert_ne!(ka.bytes(), kb.bytes(), "different -D values must differ");
    }
}
