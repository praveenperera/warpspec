//! The GPU verification pass for the corpus models warpspec-gen lowers, in two halves so
//! that no rented GPU time is spent compiling
//!
//! `cargo xtask verify gpu-build` runs on a CPU box from a clean checkout of HEAD. It takes
//! every corpus model and regression fixture whose CPU run agreed with TLC in
//! `results/gen/sweep-check.tsv` (and whose generated code is at most `--max-bytes`,
//! listing the larger ones in `skipped.txt`), generates them from a `git archive` of HEAD
//! and packs them first-fit-decreasing into PTX shards of at most `--shard-max-bytes` of
//! generated Rust each, so no single cargo-oxide build stalls on one huge LLVM module.
//! It builds the shards `--jobs` at a time beside the base PTX (the hand kernels and
//! `model/gen`) and one host binary with every model, then packs the host, the shards'
//! PTX, this xtask binary, the source tree and `expected.tsv` into the bundle directory
//! and `gpu-verify.tgz` next to it
//!
//! `cargo xtask verify gpu-run` (or `./xtask verify gpu-run` in the unpacked bundle, which
//! needs no Rust toolchain) checks each corpus model on the GPU against TLC's outcome and
//! counts, loading the model's shard PTX through `TLAGPU_PTX`, then runs the GPU suite's
//! regression phases (gencheck, kvs, sym, genpc) with the same binary. It writes
//! `results/verify.tsv` in the bundle and fails on any disagreement

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::Instant;

use color_eyre::eyre::{Context, Result, bail, eyre};
use rayon::prelude::*;

use super::sweep::CheckRow;
use super::{Agreement, Outcome, parse_run};
use crate::build::{Arch, Oxide, PtxJob};
use crate::gpu_run::{self, Phases, SuiteOpts};
use crate::util::{self, Catalog, capture_now, py_splitlines, py_strip, say, strip_ansi};

/// The file that marks a directory as a bundle this tool wrote, and so safe to replace
pub const MARKER: &str = ".gpu-verify-bundle";

/// One PTX shard: the corpus models compiled into one kernels crate
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shard {
    /// The models, largest first
    pub models: Vec<String>,
    /// Their generated Rust, in bytes
    pub bytes: u64,
}

/// Packs models (name and generated Rust bytes) first-fit-decreasing into shards of at
/// most `cap` bytes; a model larger than `cap` gets a shard of its own. The largest shard
/// comes first, so it starts building first
pub fn pack_shards(models: &[(String, u64)], cap: u64) -> Vec<Shard> {
    let mut sorted: Vec<&(String, u64)> = models.iter().collect();
    // largest first; ties by name, so a bundle's layout doesn't depend on input order
    sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut shards: Vec<Shard> = Vec::new();
    for (name, bytes) in sorted {
        match shards.iter_mut().find(|s| s.bytes + bytes <= cap) {
            Some(s) => {
                s.models.push(name.clone());
                s.bytes += bytes;
            }
            None => shards.push(Shard {
                models: vec![name.clone()],
                bytes: *bytes,
            }),
        }
    }

    shards
}

/// The file name of shard `k`'s PTX in the bundle's `ptx/`
pub fn shard_ptx_name(k: usize) -> String {
    format!("verify_shard_{k}.ptx")
}

/// One corpus model the bundle checks
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpectedRow {
    /// The generated model's name
    pub model: String,
    /// Its cfg path
    pub cfg: String,
    /// TLC's verdict as `sweep-check.tsv` writes it, without its source
    pub expected: String,
    /// The PTX shard holding its kernels
    pub shard: usize,
}

/// The header of the bundle's `expected.tsv`
pub const EXPECTED_HEADER: &str = "model\tcfg\texpected\tshard";

impl ExpectedRow {
    /// The TSV line
    pub fn line(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}",
            self.model, self.cfg, self.expected, self.shard
        )
    }

    /// Parses a TSV line
    pub fn parse(fields: &[String]) -> Result<Self> {
        let [model, cfg, expected, shard] = fields else {
            bail!(
                "an expected.tsv row has {} fields, not 4: {}",
                fields.len(),
                fields.join("\t")
            );
        };
        Ok(Self {
            model: model.clone(),
            cfg: cfg.clone(),
            expected: expected.clone(),
            shard: shard
                .parse()
                .wrap_err_with(|| format!("{model}: shard {shard:?}"))?,
        })
    }
}

/// `expected` without a trailing ` [source]`
pub fn strip_source(expected: &str) -> &str {
    if expected.ends_with(']')
        && let Some(i) = expected.find(" [")
    {
        return &expected[..i];
    }

    expected
}

/// The expectation the GPU is held to for a CPU row that passed: TLC's verdict, or the CPU
/// run's counts where TLC's record has none
pub fn gpu_expectation(row: &CheckRow) -> String {
    let exp = strip_source(&row.expected);
    if exp.contains('?') && row.got.starts_with("success") {
        row.got.clone()
    } else {
        exp.to_string()
    }
}

/// The largest generated model a bundle takes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaxBytes {
    /// Every model, however long its PTX build takes
    Unlimited,
    /// Models of at most this many bytes of generated Rust
    At(u64),
}

impl MaxBytes {
    /// Whether a model of `size` bytes goes in the bundle
    pub fn admits(self, size: u64) -> bool {
        match self {
            Self::Unlimited => true,
            Self::At(max) => size <= max,
        }
    }
}

impl Default for MaxBytes {
    /// 1 MB, the old script's cap, which keeps the slowest LLVM builds out
    fn default() -> Self {
        Self::At(1_000_000)
    }
}

impl FromStr for MaxBytes {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        if s == "unlimited" {
            return Ok(Self::Unlimited);
        }

        s.parse()
            .map(Self::At)
            .wrap_err_with(|| format!("max bytes {s:?} is neither a byte count nor `unlimited`"))
    }
}

impl fmt::Display for MaxBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unlimited => f.write_str("unlimited"),
            Self::At(max) => write!(f, "{max}"),
        }
    }
}

/// Settings for `gpu-build`
#[derive(Clone, Debug)]
pub struct BuildOpts {
    /// The bundle directory; `gpu-verify.tgz` goes next to it
    pub out: PathBuf,
    /// The PTX arch; sm_89 PTX also JITs forward onto an L40S, an H100 or a 5090
    pub arch: Arch,
    /// Models whose generated code is larger are skipped
    pub max_bytes: MaxBytes,
    /// The most generated Rust one PTX shard compiles
    pub shard_max_bytes: u64,
    /// PTX shards built at once
    pub jobs: usize,
    /// The generator's cargo target directory
    pub gen_target: PathBuf,
}

fn prepare_out(out: &Path) -> Result<()> {
    // only ever delete a directory this tool made
    if out.exists() {
        if !out.join(MARKER).is_file() {
            bail!(
                "{} exists and is not a bundle this tool wrote; remove it or pass another --out",
                out.display()
            );
        }

        fs::remove_dir_all(out)?;
    }

    fs::create_dir_all(out.join("src"))?;
    fs::write(out.join(MARKER), "")?;
    Ok(())
}

/// Extracts the committed tree at HEAD into `dest`, so the bundle matches a commit
fn archive_head(root: &Path, dest: &Path) -> Result<()> {
    let mut git = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["archive", "HEAD"])
        .stdout(Stdio::piped())
        .spawn()?;
    let stdout = git
        .stdout
        .take()
        .ok_or_else(|| eyre!("git archive has no stdout"))?;
    let tar = Command::new("tar")
        .arg("-x")
        .arg("-C")
        .arg(dest)
        .stdin(stdout)
        .status()?;
    let git = git.wait()?;
    if !git.success() || !tar.success() {
        bail!("git archive HEAD | tar -x failed (git {git}, tar {tar})");
    }

    Ok(())
}

/// The `gen_kernels!` invocation for `models`, whose files are in `dir`: a shard crate's
/// `src/models.rs`. No `expand_inline` ablation kernels, which `gpu-run` never loads and
/// which would double each model's device code
pub fn gen_kernels_block(models: &[String], dir: &Path, comment: &str) -> String {
    let mut text = format!("// {comment}\ngen_kernels! {{\n");
    for n in models {
        text.push_str(&format!(
            "    {n} => \"{}/{n}.rs\": {n}_seed, {n}_expand, {n}_filter, {n}_vinsert;\n",
            dir.display()
        ));
    }

    text.push_str("}\n");
    text
}

/// Writes shard `k`'s kernels crate beside `src/kernels` (so its `#[path]`s resolve the
/// same), listing the shard's models in `src/models.rs` and built without the
/// `builtin-models` the base PTX holds, and returns its directory
fn write_shard_crate(src: &Path, k: usize, shard: &Shard, vdir: &Path) -> Result<PathBuf> {
    let base = src.join("crates/kernels");
    let dir = src.join(format!("crates/kernels-shard-{k}"));
    fs::create_dir_all(dir.join("src"))?;
    for f in [
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain.toml",
        "src/lib.rs",
    ] {
        util::copy(&base.join(f), &dir.join(f))?;
    }

    let block = gen_kernels_block(
        &shard.models,
        vdir,
        &format!("GPU verification shard {k}, written by cargo xtask verify gpu-build"),
    );
    fs::write(dir.join("src/models.rs"), block)?;
    Ok(dir)
}

fn host_build(dir: &Path, target: &Path, models_rs: &Path) -> Result<PathBuf> {
    let mut cmd = util::cargo();
    cmd.args(["build", "-q", "--release", "--features", "gpu,sweep"])
        .current_dir(dir)
        .env("CARGO_TARGET_DIR", target)
        .env("CARGO_BUILD_BUILD_DIR", target.join("build"))
        .env("CARGO_PROFILE_RELEASE_DEBUG", "0")
        .env("RUST_MIN_STACK", util::RUSTC_STACK.to_string())
        .env("TLA_SWEEP_MODELS", models_rs);
    util::run_checked(&mut cmd)?;
    Ok(target.join("release/warpspec-host"))
}

/// `cargo xtask verify gpu-build`
pub fn gpu_build(root: &Path, opts: &BuildOpts) -> Result<()> {
    let out = util::absolute(&opts.out)?;
    let parent = out
        .parent()
        .ok_or_else(|| eyre!("--out needs a parent directory"))?
        .to_path_buf();
    let out_name = out
        .file_name()
        .ok_or_else(|| eyre!("--out needs a name"))?
        .to_os_string();
    if opts.jobs == 0 {
        bail!("--jobs must be at least 1");
    }

    prepare_out(&out)?;
    // the runner, so the GPU box needs no Rust toolchain to check the bundle; copied first,
    // since a rebuild of this binary during the hours of PTX builds deletes its path
    util::copy(&std::env::current_exe()?, &out.join("xtask"))?;
    let src = out.join("src");
    archive_head(root, &src)?;
    let gen_bin = crate::generate::build_generator(&src, &opts.gen_target)?;

    let catalog = Catalog::load(root)?;
    let rows: Vec<CheckRow> = util::read_tsv(&root.join("results/gen/sweep-check.tsv"))?
        .iter()
        .map(|r| CheckRow::parse(r))
        .collect::<Result<_>>()?;
    let vdir = src.join("model/verify");
    fs::create_dir_all(&vdir)?;
    // GPU BFS checks safety only (--skip-liveness), so skip models whose expected verdict is a
    // temporal, action or initial property failure checked only on the CPU liveness pass
    let passed: Vec<&CheckRow> = rows
        .iter()
        .filter(|r| {
            r.passed() && !Outcome::from_expected(&gpu_expectation(r)).is_property_failure()
        })
        .collect();
    // the generator is single-threaded, so the models generate in parallel
    let generated: Vec<Result<u64>> = passed
        .par_iter()
        .map(|r| {
            let m = catalog.get(&r.cfg)?;
            // as sweep-check generated it: --int-bits only for a model it widened
            let bits: &[&str] = if r.verdict.contains("--int-bits 8") {
                &["--int-bits", "8"]
            } else {
                &[]
            };
            let file = vdir.join(format!("{}.rs", r.model));
            let dir = m
                .spec
                .parent()
                .ok_or_else(|| eyre!("{}: spec has no directory", r.cfg))?;
            let spec = m
                .spec
                .file_name()
                .ok_or_else(|| eyre!("{}: spec has no name", r.cfg))?;
            let mut cmd = Command::new(&gen_bin);
            cmd.arg(spec)
                .arg(&m.cfg)
                .arg(&file)
                .arg("--skip-liveness")
                .args(bits)
                .current_dir(dir);
            let c = capture_now(&mut cmd)?;
            if !c.status.success() {
                let both = c.both();
                let last = py_splitlines(py_strip(&both))
                    .last()
                    .copied()
                    .unwrap_or("")
                    .to_string();
                bail!("{}: the generator now refuses it: {last}", r.cfg);
            }

            util::file_size(&file)
        })
        .collect();

    let mut picked = Vec::new();
    let mut skipped = Vec::new();
    for (r, size) in passed.iter().zip(generated) {
        let size = size?;
        if !opts.max_bytes.admits(size) {
            // cuda-oxide takes tens of minutes on the largest generated models
            fs::remove_file(vdir.join(format!("{}.rs", r.model)))?;
            skipped.push(r.cfg.clone());
            continue;
        }

        picked.push((*r, size));
    }

    let mut regress: Vec<String> = fs::read_dir(src.join("model/gen"))?
        .map(|e| Ok(e?.path()))
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "rs"))
        .filter_map(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
        .collect();
    regress.sort();
    let mut models_rs = String::from("// written by cargo xtask verify gpu-build\nmodels! {\n");
    for n in &regress {
        models_rs.push_str(&format!(
            "    {n} => \"{}/model/gen/{n}.rs\",\n",
            src.display()
        ));
    }

    for (r, _) in &picked {
        models_rs.push_str(&format!(
            "    {} => \"{}/{}.rs\",\n",
            r.model,
            vdir.display(),
            r.model
        ));
    }

    models_rs.push_str("}\n");
    let models_path = vdir.join("models.rs");
    fs::write(&models_path, models_rs)?;

    let sizes: Vec<(String, u64)> = picked.iter().map(|(r, s)| (r.model.clone(), *s)).collect();
    let shards = pack_shards(&sizes, opts.shard_max_bytes);
    let shard_of = |model: &str| {
        shards
            .iter()
            .position(|s| s.models.iter().any(|m| m == model))
            .expect("every picked model is in a shard")
    };
    let shard_dirs: Vec<PathBuf> = shards
        .iter()
        .enumerate()
        .map(|(k, s)| write_shard_crate(&src, k, s, &vdir))
        .collect::<Result<_>>()?;

    fs::write(
        out.join("skipped.txt"),
        skipped.iter().map(|c| format!("{c}\n")).collect::<String>(),
    )?;
    let mut expected = vec![EXPECTED_HEADER.to_string()];
    expected.extend(picked.iter().map(|(r, _)| {
        ExpectedRow {
            model: r.model.clone(),
            cfg: r.cfg.clone(),
            expected: gpu_expectation(r),
            shard: shard_of(&r.model),
        }
        .line()
    }));
    util::write_lines(&out.join("expected.tsv"), &expected)?;
    let mut plan = vec!["shard\tbytes\tmodels".to_string()];
    plan.extend(
        shards
            .iter()
            .enumerate()
            .map(|(k, s)| format!("{k}\t{}\t{}", s.bytes, s.models.join(","))),
    );
    util::write_lines(&out.join("shards.tsv"), &plan)?;
    say(&format!(
        "{} models in {} PTX shards of at most {} bytes, {} at a time",
        picked.len(),
        shards.len(),
        opts.shard_max_bytes,
        opts.jobs
    ));

    let ox = Oxide::from_env(&src)?;
    let cache = util::cache_dir()?;
    let verify_target = cache.join("target-verify");
    let host_target = cache.join("target-verify-host");
    let ptx_dir = out.join("ptx");
    let arch = &opts.arch;
    // the base PTX (hand kernels and model/gen) and then the host that embeds it, beside
    // the shards; each concurrent cargo gets its own target and build dir, since a build-dir
    // in cargo's config would share one lock with every other build of these crates
    let (base, shard_results) = std::thread::scope(|scope| {
        let base = scope.spawn(|| -> Result<PathBuf> {
            let mut job = PtxJob::kernels(&src, arch, &verify_target);
            job.build_dir = Some(verify_target.join("build"));
            let start = Instant::now();
            let report = job.run(&ox)?;
            print!("{report}");
            say(&format!(
                "base PTX in {:.0} s",
                start.elapsed().as_secs_f64()
            ));
            if arch.to_string() != "sm_120" {
                // the host embeds crates/kernels/ptx/tla_gpu.sm_120.ptx; PTX built for an older arch
                // also JITs forward onto newer GPUs
                util::copy(&job.ptx, &src.join("crates/kernels/ptx/tla_gpu.sm_120.ptx"))?;
            }

            let start = Instant::now();
            let host = host_build(&src.join("crates/host"), &host_target, &models_path)?;
            say(&format!("host in {:.0} s", start.elapsed().as_secs_f64()));
            Ok(host)
        });
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(opts.jobs)
            .build();
        let shard_results: Result<Vec<Result<()>>> = pool.map_err(Into::into).map(|pool| {
            let results = std::sync::Mutex::new(
                (0..shard_dirs.len())
                    .map(|_| None)
                    .collect::<Vec<Option<Result<()>>>>(),
            );
            pool.scope_fifo(|s| {
                for (k, dir) in shard_dirs.iter().enumerate() {
                    let (results, ox, ptx_dir, verify_target) =
                        (&results, &ox, &ptx_dir, &verify_target);
                    s.spawn_fifo(move |_| {
                        let slot = rayon::current_thread_index().expect("runs on the pool");
                        let slot_dir = verify_target.join(format!("shard-slot-{slot}"));
                        let job = PtxJob {
                            crate_dir: dir.clone(),
                            arch: arch.clone(),
                            target_dir: slot_dir.join(arch.to_string()),
                            build_dir: Some(slot_dir.join("build")),
                            ptx: ptx_dir.join(shard_ptx_name(k)),
                            ptxas_stats: ptx_dir.join(format!("ptxas.verify_shard_{k}.txt")),
                            tools: None,
                            builtin_models: false,
                        };
                        let start = Instant::now();
                        let r = job.run(ox).map(|_| {
                            say(&format!(
                                "shard {k}: {} in {:.0} s",
                                job.ptx.display(),
                                start.elapsed().as_secs_f64()
                            ))
                        });
                        results.lock().expect("no panics hold it")[k] =
                            Some(r.wrap_err_with(|| format!("shard {k}")));
                    });
                }
            });
            results
                .into_inner()
                .expect("no panics hold it")
                .into_iter()
                .map(|r| r.expect("every shard ran"))
                .collect()
        });
        (
            base.join()
                .map_err(|_| eyre!("the base PTX build panicked")),
            shard_results,
        )
    });

    let mut failures: Vec<String> = Vec::new();
    for r in shard_results? {
        if let Err(e) = r {
            failures.push(format!("{e:?}"));
        }
    }

    let host = match base? {
        Ok(h) => Some(h),
        Err(e) => {
            failures.push(format!("base PTX or host: {e:?}"));
            None
        }
    };
    if !failures.is_empty() {
        bail!(
            "{} of {} builds failed:\n{}",
            failures.len(),
            shard_dirs.len() + 1,
            failures.join("\n")
        );
    }

    let host = host.expect("no failures means the host built");
    fs::write(out.join("arch.txt"), format!("{arch}\n"))?;
    util::copy(&host, &out.join("warpspec-host"))?;
    // the model paths in models.rs, for a rebuild on a box where the binary will not start
    fs::write(out.join("src-prefix.txt"), format!("{}\n", src.display()))?;
    let tgz = parent.join("gpu-verify.tgz");
    util::run_checked(
        Command::new("tar")
            .arg("-C")
            .arg(&parent)
            .arg("-czf")
            .arg(&tgz)
            .arg(&out_name),
    )?;
    say(&format!(
        "{} corpus models and fixtures in {} PTX shards, and {} regression models; bundle {}",
        picked.len(),
        shards.len(),
        regress.len(),
        tgz.display()
    ));
    Ok(())
}

/// The host binary to run in `bundle`: the bundled one, or, on a box where it will not
/// start (an older glibc than the build box's), one rebuilt from the bundled source and
/// PTX, which needs only stable Rust, not cargo-oxide
fn bundle_host(bundle: &Path) -> Result<PathBuf> {
    let bin = bundle.join("warpspec-host");
    if capture_now(Command::new(&bin).arg("help")).is_ok_and(|c| c.status.success()) {
        return Ok(bin);
    }

    let old = fs::read_to_string(bundle.join("src-prefix.txt"))?
        .trim()
        .to_string();
    let models = bundle.join("src/model/verify/models.rs");
    let text = fs::read_to_string(&models)?;
    fs::write(
        &models,
        text.replace(&old, &bundle.join("src").to_string_lossy()),
    )?;
    host_build(
        &bundle.join("src/crates/host"),
        &bundle.join("target"),
        &models,
    )
}

/// The header of the bundle's `results/verify.tsv`
pub const VERIFY_HEADER: &str = "model\tcfg\texpected\tgot\tverdict\tseconds";

/// `cargo xtask verify gpu-run`: returns whether every model and regression phase passed
pub fn gpu_run(bundle: &Path) -> Result<bool> {
    let bundle = util::absolute(bundle)?;
    if !bundle.join(MARKER).is_file() {
        bail!(
            "{} is not a bundle cargo xtask verify gpu-build wrote",
            bundle.display()
        );
    }

    let bin = bundle_host(&bundle)?;
    // a bad tool list stops the run here, before the corpus pass spends the GPU
    let sanitizers = match std::env::var("GPU_SANITIZERS") {
        Ok(list) => list.parse()?,
        Err(_) => gpu_run::CudaSanitizers::default(),
    };
    match capture_now(Command::new("nvidia-smi").args([
        "--query-gpu=name,driver_version,memory.total",
        "--format=csv",
    ])) {
        Ok(c) => print!("{}{}", c.stdout, c.stderr),
        Err(e) => eprintln!("nvidia-smi: {e}"),
    }

    let rows: Vec<ExpectedRow> = util::read_tsv(&bundle.join("expected.tsv"))?
        .iter()
        .map(|r| ExpectedRow::parse(r))
        .collect::<Result<_>>()?;
    let mut lines = vec![VERIFY_HEADER.to_string()];
    let mut bad = 0;
    for row in &rows {
        let ptx = bundle.join("ptx").join(shard_ptx_name(row.shard));
        let mut last = None;
        for (slots, frontier) in [(1u64 << 24, 1u64 << 22), (1 << 28, 1 << 25)] {
            let mut cmd = Command::new(&bin);
            cmd.args([
                "gen-gpu-bfs",
                "--model",
                &row.model,
                "--no-trace",
                "--slots",
                &slots.to_string(),
                "--frontier",
                &frontier.to_string(),
            ])
            .env("TLAGPU_PTX", &ptx);
            let c = capture_now(&mut cmd)?;
            let text = strip_ansi(&c.both());
            // a successful run's JSON also says "frontier"; retry only a run that filled up
            let done = c.status.success()
                || (!text.contains("table full") && !text.to_lowercase().contains("frontier"));
            last = Some(c);
            if done {
                break;
            }
        }

        let c = last.expect("the loop runs at least once");
        let (got, summary) = parse_run(c.status.success(), &c.stdout, &c.both(), 160)?;
        let secs = summary
            .and_then(|v| v.get("seconds").and_then(serde_json::Value::as_f64))
            .map(|s| format!("{s:.3}"))
            .unwrap_or_default();
        let ok = match Outcome::from_expected(&row.expected) {
            // TLC's record has no counts and the CPU run gave none to hold the GPU to
            Outcome::Success(None) => false,
            o => o.compare(&got) != Agreement::Disagrees,
        };
        bad += usize::from(!ok);
        let line = format!(
            "{}\t{}\t{}\t{got}\t{}\t{secs}",
            row.model,
            row.cfg,
            row.expected,
            if ok { "PASS" } else { "FAIL" }
        );
        say(&line);
        lines.push(line);
    }

    util::write_lines(&bundle.join("results/verify.tsv"), &lines)?;
    say(&format!(
        "{}/{} corpus models and fixtures agree with TLC on the GPU",
        rows.len() - bad,
        rows.len()
    ));
    // the regression gates, with this binary
    let suite = SuiteOpts {
        root: bundle.join("src"),
        tag: "verify".into(),
        phases: "gencheck,kvs,sym,genpc".parse::<Phases>()?,
        bin,
        dry_only: false,
        lm: gpu_run::LmOpts::default(),
        sanitizers,
    };
    let gates = match gpu_run::suite(&suite) {
        Ok(ok) => ok,
        Err(e) => {
            eprintln!("regression phases: {e:?}");
            false
        }
    };
    Ok(bad == 0 && gates)
}

/// `cargo xtask verify gpu-modal`: runs the bundle on one Modal L40S through
/// `scripts/gpu_verify_modal.py` and copies its results back to `out`; the container's
/// `verify gpu-run` gets `sanitizers` as its `GPU_SANITIZERS`
pub fn gpu_modal(
    root: &Path,
    bundle: Option<&Path>,
    out: Option<&Path>,
    sanitizers: &gpu_run::CudaSanitizers,
) -> Result<bool> {
    let mut cmd = Command::new("modal");
    cmd.arg("run")
        .arg(root.join("scripts/gpu_verify_modal.py"))
        .current_dir(root)
        // the container sees none of this process's environment, so the list goes as an
        // argument of the local entrypoint
        .arg("--sanitizers")
        .arg(sanitizers.to_string());
    if let Some(o) = out {
        cmd.arg("--out").arg(util::absolute(o)?);
    }

    if let Some(b) = bundle {
        cmd.env("GPU_VERIFY_BUNDLE", util::absolute(b)?);
    }

    Ok(cmd
        .status()
        .wrap_err("starting modal; pip install modal and run modal setup")?
        .success())
}
