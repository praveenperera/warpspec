use color_eyre::eyre::{Result, eyre};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_interp::{CompilerInput, Options, PackedModel};
use warpspec_syntax::{Library, SearchDir, check_file};

include!(concat!(env!("OUT_DIR"), "/code_build.rs"));

/// Build-time fingerprint of the compiler and runtime code used to key cache files
pub(crate) fn code_build() -> &'static str {
    CODE_BUILD
}

pub(crate) struct Sources(Sha256);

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

/// Where a check run with `opts` looks for the modules its spec names
pub(crate) fn library(opts: &Options) -> Library {
    let dirs = opts
        .lib_first
        .iter()
        .cloned()
        .map(SearchDir::Dir)
        .chain([SearchDir::RootDir])
        .chain(opts.libs.iter().cloned().map(SearchDir::Dir))
        .collect();
    Library::with_path(dirs)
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
        for source in checked.sources() {
            field(&mut hash, source.name.as_bytes());
            if let Some(path) = &source.path {
                field(&mut hash, path.as_os_str().as_encoded_bytes());
            }
            field(&mut hash, source.text.as_bytes());
        }
        field(&mut hash, fs::read(spec)?);
        field(&mut hash, fs::read(cfg)?);
        // a compiled model only observes `tlc_workers()`, so automatic core count must not fork
        // cache keys between `warpspec gen`, default `check`, and `--threads 1`
        let mut key_opts = opts.clone();
        key_opts.workers = opts.tlc_workers();
        key_opts.worker_choice = warpspec_interp::WorkerChoice::Requested;
        field(&mut hash, format!("{key_opts:?}"));
        Ok(Self(hash))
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
        self.0.clone().finalize().into()
    }

    /// Pre-compile cache key computed from sources, startup inputs, options and compiler build
    pub(crate) fn input_key(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
    ) -> Result<Key> {
        let mut hash = self.0.clone();
        let startup = &input.startup;
        field(
            &mut hash,
            format!(
                "{:?}",
                (
                    &startup.cfg,
                    &startup.memos,
                    &startup.rec_doms,
                    &*startup.registers,
                    input.names,
                    input.made_models
                )
            ),
        );
        // compile-budget ceilings only decide whether lowering stops and never alter the
        // compiled model, so `warpspec gen` and `warpspec check` share the same `.wscode` key
        let key_flags = CompileOptions {
            max_code_bytes: None,
            max_temps: None,
            ..flags
        };
        field(
            &mut hash,
            format!(
                "{:?}",
                (
                    input.config,
                    &input.checks,
                    input.request,
                    &input.permutations,
                    key_flags
                )
            ),
        );
        field(&mut hash, crate::runner::runtime::Tree::hash());
        field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
        field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
        field(&mut hash, warpspec_cranelift::target_id()?);
        Ok(finish(hash, CODE_BUILD))
    }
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
}
