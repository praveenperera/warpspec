use crate::{
    cache,
    commands::generate::{Gen, Target},
    dispatch::Engine,
};
use color_eyre::eyre::{Result, ensure, eyre};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;
use warpspec_gen::pipeline::{
    CompileOptions, CompilePlan, CompileRequest, CompileTarget, EffectGrant,
};
use warpspec_interp::{Options, PackedModel, RunConfig, StartupOutcome, Stop, startup};
use warpspec_lir::{Dialect, wire};

pub(crate) fn run(mut args: Gen) -> Result<()> {
    // held until the generation ends, so an upgrade never replaces this warpspec while it
    // writes the code cache
    let pinned = crate::install::Pinned::acquire()?;
    let root = cache::root(args.cache_dir)?;
    let options = Options {
        integers: warpspec_interp::IntegerPolicy::from_tlc_flag(args.tlc_ints),
        libs: args.libs,
        skip_liveness: args.skip_liveness,
        ..Default::default()
    };
    let flags = CompileOptions {
        int_bits: args.int_bits,
        seq_words: args.seq_words,
        set_cap: args.set_cap,
        seq_cap_room: args.seq_cap_room,
        ..CompileOptions::default()
    };
    // spool non-rereadable cfg inputs (such as /dev/stdin pipes or redirected fds on macOS)
    // once so both source hashing and startup read the exact same cfg bytes
    let (_spooled_cfg, cfg_path) = if cache::key::is_rereadable(&args.cfg) {
        (None, args.cfg.clone())
    } else {
        let mut temp = NamedTempFile::new()?;
        temp.write_all(&fs::read(&args.cfg)?)?;
        let path = temp.path().to_path_buf();
        (Some(temp), path)
    };
    let sources = cache::key::Sources::read(&args.spec, &cfg_path, &options)?;
    let snap = startup(
        &args.spec,
        &cfg_path,
        RunConfig::recorded(options, Default::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                return Err(Stop::Unsupported(
                    "startup settled before generation".into(),
                ));
            };
            ready
                .snapshot()
                .cloned()
                .map_err(|e| Stop::Unsupported(e.to_string()))
        },
    )
    .map_err(|e| eyre!("{}", e.message()))?;
    let is_file =
        args.out.extension().is_some_and(|e| e == "rs") || args.out == Path::new("/dev/null");
    let base = if is_file {
        args.out.clone()
    } else {
        args.out
            .join(
                args.spec
                    .file_stem()
                    .ok_or_else(|| eyre!("missing module name"))?,
            )
            .with_extension("rs")
    };
    let mut explicit: std::collections::BTreeMap<_, _> = [
        (Target::Lir, args.emit_lir),
        (Target::Msl, args.emit_msl),
        (Target::Cuda, args.emit_cuda),
        (Target::Wscode, args.emit_wscode),
    ]
    .into_iter()
    .filter_map(|(t, p)| p.map(|p| (t, p)))
    .collect();
    args.target.extend(explicit.keys().copied());
    let gpu_lir = args.target.contains(&Target::GpuLir);
    ensure!(
        !gpu_lir || !args.target.contains(&Target::Lir),
        "choose either lir or gpu-lir"
    );
    let discard = args.out == Path::new("/dev/null");
    if gpu_lir || args.target.contains(&Target::Lir) {
        args.target.push(Target::Rust);
        if discard
            && let Some(path) = explicit.get(&Target::Lir)
            && path != Path::new("/dev/null")
        {
            let companion = if path.extension().is_some_and(|e| e == "lir")
                && path
                    .with_extension("")
                    .extension()
                    .is_some_and(|e| e == "gpu")
            {
                path.with_extension("").with_extension("rs")
            } else {
                path.with_extension("rs")
            };
            explicit.insert(Target::Rust, companion);
        }
    }
    args.target.sort_unstable();
    args.target.dedup();
    let manifest_path = args
        .manifest
        .or_else(|| (!discard).then(|| base.with_extension("manifest.json")))
        .filter(|path| path != Path::new("/dev/null"));
    let mut files = Vec::new();
    for gpu in [false, true] {
        let targets: Vec<_> = args
            .target
            .iter()
            .copied()
            .filter(|t| match t {
                Target::GpuLir | Target::Msl | Target::Cuda => gpu,
                Target::Rust => gpu_lir == gpu,
                Target::Lir | Target::Wscode => !gpu,
            })
            .collect();
        if targets.is_empty() {
            continue;
        }
        let (target, plan) = if gpu {
            (CompileTarget::Gpu, CompilePlan::from(flags))
        } else {
            let engine = if targets.contains(&Target::Wscode) {
                Engine::Jit
            } else {
                Engine::Rustc
            };
            (
                CompileTarget::Cpu(EffectGrant::Denied),
                engine.compilation(flags),
            )
        };
        let input = snap
            .compiler_input(CompileRequest::verdict(target))
            .map_err(|e| eyre!("{e}"))?;
        let package = plan.compile(&input).map_err(|e| eyre!("{e:?}"))?;
        let m = package
            .lir()
            .ok_or_else(|| eyre!("expected a verdict module"))?;
        if let Some(limit) = args.max_temps.filter(|n| *n != 0) {
            let temps = m
                .all_funcs()
                .fold(0u64, |n, f| n.saturating_add(f.locals.len() as u64));
            ensure!(temps <= limit, "generated temporaries exceed --max-temps");
        }
        ensure!(
            package.startup() == input.identity,
            "cache input does not identify the verdict package"
        );
        let code_key = sources.input_key(&input, plan)?;
        let package_key = cache::key::package_key(&code_key, &package);
        let rust = if targets.contains(&Target::Rust) {
            warpspec_lir::emit_runner(
                m,
                &warpspec_lir::RunnerSource {
                    header: &["Generated by warpspec".into()],
                    layout: package.layout(),
                },
            )
            .map_err(|e| eyre!("{e:?}"))?
            .code
        } else {
            String::new()
        };
        for t in targets {
            let (ext, bytes, target_key) = match t {
                Target::Rust => {
                    ensure!(
                        !args.max_code_mb.is_some_and(
                            |n| n != 0 && rust.len() as u64 > n.saturating_mul(1 << 20)
                        ),
                        "generated Rust exceeds --max-code-mb"
                    );
                    ("rs", rust.as_bytes().to_vec(), &package_key)
                }
                Target::Lir | Target::GpuLir => (
                    "gpu.lir",
                    wire::to_string(m.module(), &rust)?.into_bytes(),
                    &package_key,
                ),
                Target::Msl | Target::Cuda => {
                    let (ext, dialect) = if t == Target::Msl {
                        ("metal", Dialect::Msl)
                    } else {
                        ("cu", Dialect::Cuda)
                    };
                    let module = package
                        .gpu_module()
                        .ok_or_else(|| eyre!("not a GPU package"))?;
                    (
                        ext,
                        warpspec_lir::emit(&module, dialect)
                            .map_err(|e| eyre!("{e:?}"))?
                            .into_bytes(),
                        &package_key,
                    )
                }
                Target::Wscode => (
                    "wscode",
                    cache::image(
                        &pinned,
                        &root,
                        &code_key,
                        &package,
                        cache::Limits::environment()?,
                    )?
                    .encode(code_key.bytes())
                    .map_err(|e| eyre!(e))?,
                    &code_key,
                ),
            };
            if discard && !explicit.contains_key(&t) {
                continue;
            }
            let path = explicit
                .get(&t)
                .cloned()
                .unwrap_or_else(|| base.with_extension(ext));
            if path == Path::new("/dev/null") {
                continue;
            }
            ensure!(
                Some(&path) != manifest_path.as_ref()
                    && !files.iter().any(|(p, _, _, _)| p == &path),
                "duplicate output {}",
                path.display()
            );
            files.push((path, t, bytes, target_key.to_string()));
        }
    }
    // stage every output before replacing any destination, with the manifest last
    let mut pending = Vec::new();
    let mut manifest = vec![];
    for (path, target, bytes, key) in files {
        pending.push(stage(&path, &bytes)?);
        if let Some(ref manifest_path) = manifest_path {
            let parent = manifest_path.parent().unwrap_or(Path::new("."));
            let relative = path
                .strip_prefix(parent)
                .map(Path::to_path_buf)
                .or_else(|_| std::path::absolute(&path))?;
            manifest.push(json!({"target":target,"file":relative,"sha256":format!("{:x}",Sha256::digest(&bytes)),"key":key}));
        }
    }
    if let Some(path) = manifest_path {
        pending.push(stage(&path, &serde_json::to_vec_pretty(
            &json!({"files":manifest,"format":wire::format(),"skip_liveness":args.skip_liveness}),
        )?)?);
    }
    for (file, path) in pending {
        file.persist(path)?;
    }
    Ok(())
}

fn stage(path: &Path, bytes: &[u8]) -> Result<(NamedTempFile, PathBuf)> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        ensure!(meta.is_file(), "not a regular file: {}", path.display());
    }
    let mut file = NamedTempFile::new_in(parent)?;
    file.write_all(bytes)?;
    Ok((file, path.to_owned()))
}
