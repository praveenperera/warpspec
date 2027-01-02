//! Cached kernels: their keys, the headers and digests that prove a file is ours, and the reads
//! and writes that check them

use std::io::Read;

use sha2::digest::Output;
use sha2::{Digest, Sha256};
use warpspec_cachefile::{CacheDir, Replace};

use crate::compile::error::CompileError;
use crate::{Program, StepRule};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CacheStatus {
    Hit,
    Written,
    Uncached,
}

/// The code producer and all inputs outside the verified module
pub(super) enum Producer<'a> {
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
    pub(super) fn cached(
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

    pub(super) fn key(
        &self,
        arch: &str,
        program: Program,
        name: &str,
        digest: &str,
        abi: u64,
        constants: &str,
    ) -> String {
        let mut hash = Sha256::new();
        let mut add = |part: &str| {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part.as_bytes());
        };
        add("warpspec-cuda-v3");
        add(&abi.to_string());
        add(constants);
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

type Cached = (Option<Vec<u8>>, Option<String>);

// bind the bytes to the requested inputs even when a cache file was moved or truncated
fn stamp(key: &str, bytes: &[u8]) -> Output<Sha256> {
    Sha256::new()
        .chain_update(key)
        .chain_update(bytes)
        .finalize()
}

// the separator owns its newline so the original PTX round-trips with or without one
pub(super) const PTX_STAMP: &str = "\n// warpspec-sha256 ";

pub(super) fn ptx_stamp(key: &str, body: &str) -> String {
    format!("{:x}", stamp(key, body.as_bytes()))
}

pub(super) fn write_program(
    dir: &CacheDir,
    key: &str,
    cubin: Option<&[u8]>,
    ptx: Option<&str>,
) -> bool {
    let text = ptx.map(|p| format!("// warpspec {key}\n{p}"));
    write_kernels(dir, key, cubin, text.as_deref()).landed > 0
}

pub(super) fn read_program(dir: &CacheDir, key: &str) -> Option<Cached> {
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
