//! `cargo xtask gen ptx-sweep`: every exhaustive corpus model and every regression fixture
//! through the direct PTX emitter (warpspec-ptx) and ptxas, with no GPU. The generator writes
//! each model's Rust and, when the CUDA lowering takes it, its CUDA C++; each model the CUDA
//! backend could run, 128-bit integers and all, must emit PTX that ptxas assembles for every
//! arch asked for. Writes `results/gen/ptx-sweep.tsv`, with the models that hold 128-bit
//! integers marked

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, eyre};
use rayon::prelude::*;

use crate::util::{self, Waited, capture, say};

/// What the sweep does
#[derive(Debug)]
pub struct PtxSweepOpts {
    pub gen_bin: PathBuf,
    pub ptxas: PathBuf,
    /// The archs to assemble for, such as `sm_89`
    pub archs: Vec<String>,
    /// A generator run's limit
    pub timeout: Duration,
    pub tsv: PathBuf,
    /// Where the generated models and their PTX go
    pub work: PathBuf,
}

/// How one model fared
#[derive(Debug)]
enum Outcome {
    /// The generator refused it or timed out: no model for any backend
    NoModel(String),
    /// The CUDA lowering refused it, so neither CUDA backend runs it
    NotLowerable,
    /// Assembled for every arch; `wide` when the model holds 128-bit integers
    Ok { ptx_bytes: usize, wide: bool },
    /// The emitter refused a model the CUDA lowering took, or ptxas refused the PTX
    Failed(String),
}

impl Outcome {
    fn columns(&self) -> (&'static str, String) {
        match self {
            Outcome::NoModel(why) => ("no-model", why.clone()),
            Outcome::NotLowerable => ("not-lowerable", String::new()),
            Outcome::Ok { ptx_bytes, wide } => (
                "ok",
                format!(
                    "{ptx_bytes} bytes{}",
                    if *wide { ", 128-bit integers" } else { "" }
                ),
            ),
            Outcome::Failed(why) => ("FAILED", why.clone()),
        }
    }
}

fn one_line(text: &str) -> String {
    let line = text
        .lines()
        .find(|l| l.contains("error"))
        .or_else(|| text.lines().find(|l| !l.trim().is_empty()))
        .unwrap_or("");
    util::first_chars(line.trim(), 300).replace('\t', " ")
}

fn sweep_one(opts: &PtxSweepOpts, model: &util::ManifestModel, k: usize) -> Result<Outcome> {
    let dir = opts.work.join(format!("{k:04}"));
    fs::create_dir_all(&dir)?;
    let rs = dir.join("model.rs");
    let spec_dir = model
        .spec
        .parent()
        .ok_or_else(|| eyre!("{}: spec path has no directory", model.cfg_path))?;
    let spec_name = model
        .spec
        .file_name()
        .ok_or_else(|| eyre!("{}: spec path has no file name", model.cfg_path))?;
    let generate = |out: &Path, targets: &str| {
        let mut cmd = Command::new(&opts.gen_bin);
        cmd.arg("__gen")
            .arg(spec_name)
            .arg(&model.cfg)
            .arg(out)
            .args(["--skip-liveness", "--target", targets])
            .current_dir(spec_dir);
        capture(&mut cmd, Some(opts.timeout))
    };
    let timeout = || Outcome::NoModel(format!("timed out after {}s", opts.timeout.as_secs()));
    match generate(&rs, "gpu-lir,cuda")? {
        Waited::TimedOut => return Ok(timeout()),
        Waited::Done(c) if !c.status.success() => {
            // only a successful CPU compile distinguishes a GPU refusal from no model
            return Ok(match generate(Path::new("/dev/null"), "rust")? {
                Waited::TimedOut => timeout(),
                Waited::Done(cpu) if cpu.status.success() => Outcome::NotLowerable,
                Waited::Done(cpu) => Outcome::NoModel(one_line(&cpu.both())),
            });
        }
        Waited::Done(_) => {}
    }
    let module = warpspec_lir::wire::read_gpu(&rs).map_err(|e| eyre!("{e}"))?;
    let wide = module.widest_int() > 64;
    // a model only the CPU runs (interned values, host calls) fails the sweep as the emitter
    // would have refused it
    let module = match warpspec_lir::GpuModule::try_from(module) {
        Ok(m) => m,
        Err(b) => return Ok(Outcome::Failed(b.to_string())),
    };
    let mut bytes = 0;
    for arch in &opts.archs {
        let target = warpspec_ptx::Target::parse(arch)
            .ok_or_else(|| eyre!("{arch}: not an arch the PTX emitter targets"))?;
        let ptx = match warpspec_ptx::emit(&module, target) {
            Ok(p) => p,
            Err(b) => return Ok(Outcome::Failed(format!("{arch}: {b}"))),
        };
        bytes = ptx.len();
        let path = dir.join(format!("model.{arch}.ptx"));
        fs::write(&path, &ptx)?;
        let out = Command::new(&opts.ptxas)
            .args(["--gpu-name", arch, "-o"])
            .arg(dir.join(format!("model.{arch}.cubin")))
            .arg(&path)
            .output()?;
        if !out.status.success() {
            let err = String::from_utf8_lossy(&out.stderr);
            return Ok(Outcome::Failed(format!("{arch}: {}", one_line(&err))));
        }
    }
    Ok(Outcome::Ok {
        ptx_bytes: bytes,
        wide,
    })
}

/// Runs the sweep; false when any model failed
pub fn ptx_sweep(root: &Path, opts: &PtxSweepOpts) -> Result<bool> {
    let ex = root.join("corpus/examples");
    let mut models = Vec::new();
    for man in util::corpus_manifests(root)? {
        models.extend(
            util::load_manifest(&ex, &man)?
                .into_iter()
                .filter(|m| m.exhaustive),
        );
    }
    models.extend(util::load_manifest(root, &util::regress_manifest(root))?);
    let _ = fs::remove_dir_all(&opts.work);
    fs::create_dir_all(&opts.work)?;
    // lowering a large model recurses past a pool thread's default stack
    let pool = rayon::ThreadPoolBuilder::new()
        .stack_size(256 << 20)
        .build()?;
    let outcomes: Vec<Result<Outcome>> = pool.install(|| {
        models
            .par_iter()
            .enumerate()
            .map(|(k, m)| sweep_one(opts, m, k))
            .collect()
    });
    let mut lines = vec!["cfg\toutcome\tdetail".to_string()];
    let (mut ok, mut wide, mut failed) = (0, 0, 0);
    for (m, o) in models.iter().zip(outcomes) {
        let o = o?;
        match o {
            Outcome::Ok { wide: w, .. } => {
                ok += 1;
                wide += usize::from(w);
            }
            Outcome::Failed(_) => failed += 1,
            _ => {}
        }
        let (what, detail) = o.columns();
        lines.push(format!("{}\t{what}\t{detail}", m.cfg_path));
    }
    util::write_lines(&opts.tsv, &lines)?;
    say(&format!(
        "{ok} assembled for {} ({wide} with 128-bit integers), {failed} failed, of {} models; {}",
        opts.archs.join(", "),
        models.len(),
        opts.tsv.display()
    ));
    Ok(failed == 0)
}

#[cfg(test)]
mod tests {
    use super::{Outcome, PtxSweepOpts, sweep_one};
    use crate::util::ManifestModel;
    use std::{fs, os::unix::fs::PermissionsExt, time::Duration};

    #[test]
    fn a_cpu_only_model_is_not_a_failed_ptx_emission_or_missing_model() {
        let tmp = tempfile::tempdir().unwrap();
        let bin = tmp.path().join("gen");
        fs::write(
            &bin,
            r#"#!/bin/sh
case "$7" in
    gpu-lir,cuda) touch gpu-requested; exit 1 ;;
    rust) test -f gpu-requested && test "$2" = cpu.tla ;;
    *) exit 2 ;;
esac
"#,
        )
        .unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        let opts = PtxSweepOpts {
            gen_bin: bin,
            ptxas: "unused".into(),
            archs: vec![],
            timeout: Duration::from_secs(5),
            tsv: "unused".into(),
            work: tmp.path().into(),
        };
        let run = |name: &str| {
            let model = ManifestModel {
                cfg_path: "M.cfg".into(),
                spec: tmp.path().join(name),
                cfg: tmp.path().join("M.cfg"),
                exhaustive: true,
                result: None,
                evaluation: None,
                untraced: None,
                counts: None,
                distinct_text: None,
                sound: None,
            };
            sweep_one(&opts, &model, 0).unwrap()
        };
        assert!(matches!(run("cpu.tla"), Outcome::NotLowerable));
        assert!(matches!(run("missing.tla"), Outcome::NoModel(_)));
    }
}
