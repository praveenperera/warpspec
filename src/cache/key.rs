use color_eyre::eyre::{Result, ensure, eyre};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use warpspec_gen::pipeline::{CompileOptions, CompilePlan, CompiledPackage};
use warpspec_interp::{CompilerInput, Options, PackedModel};
use warpspec_syntax::{Library, check_file};

include!(concat!(env!("OUT_DIR"), "/code_build.rs"));

/// Build-time fingerprint of the compiler and runtime code used to key cache files
pub(crate) fn code_build() -> &'static str {
    CODE_BUILD
}

pub(crate) struct Sources {
    hash: Sha256,
    spec_digest: [u8; 32],
    cfg_digest: [u8; 32],
}

#[derive(Clone)]
pub(crate) struct Key(String);

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl Key {
    /// The key a cache file name gives, when it is one: 64 hex digits
    pub(crate) fn parse(name: &str) -> Option<Self> {
        (name.len() == 64 && name.bytes().all(|b| b.is_ascii_hexdigit())).then(|| Self(name.into()))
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

/// Where a check run with `opts` looks for the modules its spec names
pub(crate) fn library(opts: &Options) -> Library {
    opts.library()
}

/// Whether `path` names a regular file that can be read more than once without draining a
/// pipe or advancing a process-shared file descriptor such as `/dev/stdin`
pub(crate) fn is_rereadable(path: &Path) -> bool {
    if path == Path::new("/dev/stdin")
        || path.starts_with("/dev/fd")
        || path.starts_with("/proc/self/fd")
    {
        return false;
    }
    fs::metadata(path).is_ok_and(|m| m.is_file())
}

impl Sources {
    /// Reads `spec`, `cfg` and every module they reach once, accepting non-regular inputs such
    /// as `/dev/stdin` for single-pass callers like `warpspec gen`
    pub(crate) fn read(spec: &Path, cfg: &Path, opts: &Options) -> Result<Self> {
        let mut hash = Sha256::new();
        let checked = check_file(spec, &library(opts));
        // a failed load has no sources, not even the root. Hashing only the spec and cfg
        // would let distinct INSTANCE implementations share compiled code
        ensure!(
            !checked.sources().is_empty(),
            "cannot resolve source dependencies for {}: {}",
            spec.display(),
            checked
                .errors()
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        );
        for source in checked.sources() {
            field(&mut hash, source.name.as_bytes());
            if let Some(path) = &source.path {
                field(&mut hash, path.as_os_str().as_encoded_bytes());
            }
            field(&mut hash, source.text.as_bytes());
        }
        let spec_bytes = fs::read(spec)?;
        let cfg_bytes = fs::read(cfg)?;
        let spec_digest: [u8; 32] = Sha256::digest(&spec_bytes).into();
        let cfg_digest: [u8; 32] = Sha256::digest(&cfg_bytes).into();
        field(&mut hash, &spec_bytes);
        field(&mut hash, &cfg_bytes);
        feed_source_options(&mut hash, opts);
        Ok(Self {
            hash,
            spec_digest,
            cfg_digest,
        })
    }

    /// Reads `spec` and `cfg` only when both are rereadable regular files, so multi-read cache
    /// and probe callers never drain a pipe or advance `/dev/stdin` before startup reads it
    pub(crate) fn read_rereadable(spec: &Path, cfg: &Path, opts: &Options) -> Result<Self> {
        if !is_rereadable(spec) || !is_rereadable(cfg) {
            return Err(eyre!("source path is not a rereadable regular file"));
        }
        Self::read(spec, cfg, opts)
    }

    /// The digest of every source read, which two reads of the same input share
    pub(crate) fn digest(&self) -> [u8; 32] {
        self.hash.clone().finalize().into()
    }

    /// SHA-256 of the root spec bytes read when constructing this snapshot
    pub(crate) fn spec_digest(&self) -> [u8; 32] {
        self.spec_digest
    }

    /// SHA-256 of the cfg bytes read when constructing this snapshot
    pub(crate) fn cfg_digest(&self) -> [u8; 32] {
        self.cfg_digest
    }

    /// Pre-compile cache key computed from sources, startup inputs, options and compiler build
    pub(crate) fn input_key(&self, input: &CompilerInput<'_>, plan: CompilePlan) -> Result<Key> {
        let mut hash = self.hash.clone();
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
    if !is_rereadable(spec) || !is_rereadable(cfg) {
        return Err(eyre!("source path is not a rereadable regular file"));
    }
    let spec_bytes = fs::read(spec)?;
    let cfg_bytes = fs::read(cfg)?;
    pre_startup_key_from_bytes(spec, &spec_bytes, cfg, &cfg_bytes, opts, flags)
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
    use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, RunConfig, StartupOutcome, startup};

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
        let read = || Sources::read_rereadable(&spec, &cfg, &Options::default());
        assert!(read().is_err());
        let digest = |n| {
            fs::write(
                &local,
                format!("---- MODULE PJ ----\nEXTENDS Functions, FiniteSetsExt\nR == {n}\n====\n"),
            )
            .unwrap();
            read().unwrap().digest()
        };
        assert_ne!(digest(0), digest(1));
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
    fn read_accepts_non_regular_files_while_read_rereadable_declines_them() {
        let dir = tempfile::tempdir().unwrap();
        let tla = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        fs::write(
            &tla,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

        assert!(Sources::read_rereadable(&tla, &cfg, &Options::default()).is_ok());
        assert!(
            Sources::read_rereadable(&tla, Path::new("/dev/stdin"), &Options::default()).is_err()
        );
        // /dev/null is a character device: single-pass Sources::read accepts it while
        // multi-read Sources::read_rereadable declines it
        assert!(Sources::read(&tla, Path::new("/dev/null"), &Options::default()).is_ok());
        assert!(
            Sources::read_rereadable(&tla, Path::new("/dev/null"), &Options::default()).is_err()
        );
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
            let sources = Sources::read_rereadable(&tla, &cfg, &Options::default()).unwrap();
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
}
