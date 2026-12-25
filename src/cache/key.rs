use color_eyre::eyre::{Result, eyre};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_interp::{CompilerInput, Options, PackedModel};
use warpspec_syntax::{Library, SearchDir, check_file};

include!(concat!(env!("OUT_DIR"), "/code_build.rs"));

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

impl Sources {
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
        field(&mut hash, format!("{opts:?}"));
        Ok(Self(hash))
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
        field(
            &mut hash,
            format!(
                "{:?}",
                (
                    input.config,
                    &input.checks,
                    input.request,
                    &input.permutations,
                    flags
                )
            ),
        );
        field(&mut hash, crate::runner::runtime::Tree::hash());
        field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
        field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
        field(&mut hash, warpspec_cranelift::target_id()?);
        Ok(finish(hash, CODE_BUILD))
    }

    pub(crate) fn key(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &CompiledPackage,
    ) -> Result<Key> {
        if package.lir().is_none() || package.startup() != input.identity {
            return Err(eyre!("cache input does not identify the verdict package"));
        }
        self.input_key(input, flags)
    }
}

fn finish(mut hash: Sha256, compiler: &str) -> Key {
    field(&mut hash, compiler);
    Key(format!("{:x}", hash.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_inputs_require_the_same_compiler() {
        let inputs = Sha256::new_with_prefix(b"same verified model");
        let key = finish(inputs.clone(), CODE_BUILD);
        assert_eq!(key.bytes(), finish(inputs.clone(), CODE_BUILD).bytes());
        assert_ne!(key.bytes(), finish(inputs, "different compiler").bytes());
    }
}
