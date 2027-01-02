//! The shape of the directories cargo builds rustc runners in

use super::{Kind, every_child, holds_only, is_lower_hex, is_rust_source};
use std::{fs, io::Read, path::Path};
use warpspec_cachefile::CacheDir;

/// Whether `dir`, which the marker file `marker` marks, holds only a build of runners: this
/// release's `models/`, `runtime/` and `target/`, or the cargo target directory itself, as older
/// releases marked it
pub(in crate::cache) fn is_build_tree(dir: &Path, marker: &str) -> bool {
    every_child(dir, |kind, name, path| match (kind, name) {
        (Kind::File, _) => name == marker || is_target_file(name),
        (Kind::Dir, "models") => every_child(path, |kind, name, path| {
            kind == Kind::Dir && is_crate_output(name) && is_generated_model(path)
        }),
        (Kind::Dir, "runtime") => every_child(path, |kind, _, path| {
            kind == Kind::Dir && is_runtime_tree(path, None)
        }),
        (Kind::Dir, "target") => every_child(path, |kind, name, path| match kind {
            Kind::File => name == ".warpspec-runner.lock" || is_target_file(name),
            Kind::Dir => is_target_dir(name, path),
        }),
        (Kind::Dir, _) => is_target_dir(name, path),
    })
}

/// Whether the cargo target directory `dir` was tagged by cargo and built a runner. An older
/// release's build directory has no marker, and only this tells it from another project's
pub(in crate::cache) fn holds_host_artifact(dir: &Path) -> bool {
    let is_tagged = fs::symlink_metadata(dir.join("CACHEDIR.TAG")).is_ok_and(|m| m.is_file());
    is_tagged
        && fs::read_dir(dir.join("release")).is_ok_and(|files| {
            files
                .flatten()
                .any(|f| f.file_name().to_str().is_some_and(is_host_artifact))
        })
}

fn is_target_file(name: &str) -> bool {
    matches!(name, "CACHEDIR.TAG" | ".rustc_info.json") || is_cargo_lock(name)
}

fn is_target_dir(name: &str, path: &Path) -> bool {
    match name {
        "tmp" => fs::read_dir(path).is_ok_and(|mut files| files.next().is_none()),
        "release" => is_profile(path),
        // a build for a named target triple nests the profile in a directory of its name
        _ => {
            name.contains('-')
                && is_crate_output(name)
                && every_child(path, |kind, name, path| match kind {
                    Kind::File => is_cargo_lock(name),
                    Kind::Dir => name == "release" && is_profile(path),
                })
        }
    }
}

fn is_generated_model(dir: &Path) -> bool {
    every_child(dir, |kind, name, _| {
        kind == Kind::File && matches!(name, "model.rs" | "models.rs")
    })
}

/// Whether `dir` is a tree of runtime sources from the first releases, whose marker names the
/// tree `name` and lists nothing
pub(in crate::cache) fn is_named_runtime(dir: &Path, name: &str) -> bool {
    const MARKER: &str = ".complete";
    let is_named = CacheDir::root(dir).open_regular(MARKER).is_ok_and(|file| {
        let mut text = String::new();
        let read = file.take(128).read_to_string(&mut text);
        read.is_ok() && text.trim() == name
    });
    is_named && is_runtime_tree(dir, Some(MARKER))
}

/// The runtime sources a runner is built with: packages, and the modules of the generator
fn is_runtime_tree(dir: &Path, marker: Option<&str>) -> bool {
    every_child(dir, |kind, name, path| match (kind, name) {
        (Kind::Dir, "gen") => holds_only(path, |name| name.ends_with(".tla")),
        (Kind::Dir, _) => every_child(path, |kind, name, path| match kind {
            Kind::File => {
                matches!(name, "Cargo.toml" | "Cargo.lock" | "build.rs") || is_rust_source(name)
            }
            Kind::Dir => holds_only(path, is_rust_source),
        }),
        (Kind::File, _) => marker == Some(name),
    })
}

fn is_profile(dir: &Path) -> bool {
    every_child(dir, |kind, name, path| match (kind, name) {
        (Kind::File, _) => is_cargo_lock(name) || is_host_artifact(name),
        (Kind::Dir, ".fingerprint") => every_crate(path, is_fingerprint_dir),
        (Kind::Dir, "build") => every_crate(path, is_unit_dir),
        (Kind::Dir, "incremental") => every_crate(path, is_incremental_dir),
        (Kind::Dir, "deps" | "examples") => every_child(path, |kind, name, path| {
            (kind == Kind::File && is_crate_artifact(name))
                || is_leftover(kind, name, path, is_crate_artifact)
        }),
        (Kind::Dir, _) => false,
    })
}

fn every_crate(dir: &Path, owned: fn(&Path) -> bool) -> bool {
    every_child(dir, |kind, name, path| {
        kind == Kind::Dir && is_crate_output(name) && owned(path)
    })
}

fn is_fingerprint_dir(dir: &Path) -> bool {
    const PREFIXES: [&str; 11] = [
        "dep-",
        "lib-",
        "bin-",
        "output-",
        "build-script-",
        "run-build-script-",
        "custom-build-",
        "test-",
        "doc-",
        "bench-",
        "example-",
    ];
    every_child(dir, |kind, name, _| {
        let stem = name.strip_suffix(".json").unwrap_or(name);
        kind == Kind::File
            && (name == "invoked.timestamp"
                || (is_crate_output(stem) && PREFIXES.iter().any(|p| stem.starts_with(p))))
    })
}

fn is_incremental_dir(dir: &Path) -> bool {
    every_child(dir, |kind, name, path| {
        name.starts_with("s-")
            && match kind {
                Kind::File => name.ends_with(".lock"),
                Kind::Dir => every_child(path, |kind, name, _| {
                    kind == Kind::File
                        && [".bin", ".o", ".rmeta", ".bc", ".lock"]
                            .iter()
                            .any(|extension| name.ends_with(extension))
                }),
            }
    })
}

/// A crate's `build/<crate>/`: its build script, what running that printed and wrote, and, since
/// cargo 1.100, a directory per unit that holds the same with the unit's own output
fn is_unit_dir(dir: &Path) -> bool {
    let is_run_file = |name: &str| {
        matches!(
            name,
            "invoked.timestamp" | "output" | "root-output" | "stderr" | "stdout"
        )
    };
    every_child(dir, |kind, name, path| match (kind, name) {
        (Kind::File, _) => {
            is_run_file(name)
                || ((name.starts_with("build-script-") || name.starts_with("build_script_"))
                    && is_crate_artifact(name))
        }
        (Kind::Dir, "out") => is_out_dir(path),
        (Kind::Dir, "fingerprint") => is_fingerprint_dir(path),
        (Kind::Dir, "run") => every_child(path, |kind, name, _| {
            kind == Kind::File && is_run_file(name)
        }),
        (Kind::Dir, hash) => is_lower_hex(hash, 16) && is_unit_dir(path),
    })
}

/// What a crate's compiler or build script wrote: compiled and generated files, never a user's
/// text, notes or modules
fn is_out_dir(dir: &Path) -> bool {
    let is_output = |name: &str| {
        let (stem, extension) = name.split_once('.').unwrap_or((name, ""));
        is_crate_artifact(name)
            || (is_crate_output(stem)
                && matches!(extension, "rs" | "c" | "h" | "def" | "bc" | "ll" | "ptx"))
    };
    every_child(dir, |kind, name, path| {
        is_leftover(kind, name, path, is_output)
            || match kind {
                Kind::File => is_output(name),
                Kind::Dir => is_crate_output(name) && is_out_dir(path),
            }
    })
}

/// Whether this is scratch rustc, LLVM or the linker writes beside the output `artifact` names
/// and removes once done, which a build cut short leaves behind
fn is_leftover(kind: Kind, name: &str, path: &Path, artifact: impl Fn(&str) -> bool) -> bool {
    let filled = |template: Option<&str>, len| {
        template.is_some_and(|t| t.len() == len && t.bytes().all(|b| b.is_ascii_alphanumeric()))
    };
    if kind == Kind::File {
        return is_codegen_object(name)
            || unfinished_artifact(name, filled)
                .is_some_and(|whole| artifact(whole) || is_codegen_object(whole));
    }
    if filled(name.strip_prefix("rmeta"), 6) {
        // the metadata rustc is still writing
        return every_child(path, |kind, name, _| {
            kind == Kind::File && matches!(name, "full.rmeta" | "lib.rmeta")
        });
    }
    if filled(name.strip_prefix("rustc"), 6) {
        // what rustc hands the linker
        return every_child(path, |kind, name, path| match kind {
            Kind::File => is_linker_input(name),
            Kind::Dir => {
                name == "raw-dylibs"
                    && every_child(path, |kind, name, _| {
                        kind == Kind::File && is_crate_artifact(name)
                    })
            }
        });
    }
    let archive = name
        .strip_prefix(".tmp")
        .and_then(|n| n.strip_suffix(".temp-archive"));
    filled(archive, 6) && every_child(path, |kind, name, _| kind == Kind::File && name == "tmp.a")
}

/// `<crate>[-<hash>].<unit>.<disambiguator>.rcgu.o`, one codegen unit's object
fn is_codegen_object(name: &str) -> bool {
    name.strip_suffix(".rcgu.o")
        .is_some_and(|stem| stem.contains('.') && stem.split('.').all(is_crate_output))
}

/// The artifact a file still being written stands in for: LLVM's
/// `<artifact>.temp-stream-XXXXXX` and `<artifact>.temp-archive-XXXXXXX.a`, lld's
/// `<artifact>.tmpXXXXXXX` and mold's `.<artifact>.<pid>`
fn unfinished_artifact(name: &str, filled: fn(Option<&str>, usize) -> bool) -> Option<&str> {
    let split = |name: &'_ str, infix: &str, len| {
        let at = name.rfind(infix)?;
        filled(name.get(at + infix.len()..), len).then_some(at)
    };
    let archive = name.strip_suffix(".a").unwrap_or("");
    let at = split(name, ".temp-stream-", 6)
        .or_else(|| split(archive, ".temp-archive-", 7))
        .or_else(|| split(name, ".tmp", 7));
    if let Some(at) = at {
        return Some(&name[..at]);
    }
    let (artifact, pid) = name.strip_prefix('.')?.rsplit_once('.')?;
    (!pid.is_empty() && pid.bytes().all(|b| b.is_ascii_digit())).then_some(artifact)
}

fn is_linker_input(name: &str) -> bool {
    name == "linker-arguments"
        || name.split_once('.').is_some_and(|(stem, extension)| {
            is_crate_output(stem)
                && matches!(
                    extension,
                    "o" | "rmeta" | "rmeta-link" | "def" | "a" | "lib"
                )
        })
}

fn is_cargo_lock(name: &str) -> bool {
    matches!(
        name,
        ".cargo-lock" | ".cargo-artifact-lock" | ".cargo-build-lock"
    )
}

/// What cargo leaves in `release/` for the runner package, whose name was once `tla-gpu-host`
fn is_host_artifact(name: &str) -> bool {
    let (stem, extension) = name.split_once('.').unwrap_or((name, ""));
    match stem {
        "warpspec-host" | "tla-gpu-host" => matches!(extension, "" | "exe" | "d" | "pdb"),
        "warpspec_host" | "tla_gpu_host" => extension == "pdb",
        "libwarpspec_host" | "libtla_gpu_host" => matches!(extension, "rlib" | "d"),
        _ => false,
    }
}

/// A name cargo gives a crate, a unit or what it makes of one, such as `serde-1a2b3c4d5e6f7a8b`
fn is_crate_output(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

/// A compiled file of a crate, such as `libserde-1a2b3c4d5e6f7a8b.rlib`, or an executable
fn is_crate_artifact(name: &str) -> bool {
    let (stem, extension) = name.split_once('.').unwrap_or((name, ""));
    is_crate_output(stem)
        && matches!(
            extension,
            "" | "rlib"
                | "rmeta"
                | "d"
                | "so"
                | "dylib"
                | "dll"
                | "lib"
                | "pdb"
                | "exp"
                | "a"
                | "o"
                | "exe"
                | "dwp"
                | "dll.lib"
                | "dll.exp"
        )
}
