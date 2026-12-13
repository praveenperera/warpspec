//! Running `tla-gpu-gen`, the spec-to-Rust generator

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use warpspec_lir::Dialect;
use warpspec_lir::gpu::Blocker;

use crate::eligibility;
use crate::outcome::{Stop, StopKind, Verdict, parse_generator_failure, strip_ansi};

/// The generator flags `check` and `gen` share
#[derive(Clone, Debug, Default)]
pub struct GenFlags {
    pub libs: Vec<PathBuf>,
    pub int_bits: Option<u32>,
    pub skip_liveness: bool,
    /// Evaluate the constants without writing the files their CSV and Json operators write
    /// or printing what they print (`--no-effects`), for a second generator run over inputs
    /// a first run already did that for; not part of the input key, as the model is the same
    pub no_effects: bool,
    /// The first run's record of what the files it wrote held before (`--io-replay`), so a
    /// second run reads what the first read
    pub io_replay: Option<PathBuf>,
    /// Where this run records what the files it writes held before (`--io-record`), a path
    /// in warpspec's own scratch space; none for `warpspec gen`, which has no second run
    pub io_record: Option<PathBuf>,
}

/// A model the generator wrote, recorded in the cache under its inputs' key so that a check
/// whose inputs are unchanged skips the generator
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Generated {
    /// Lowercase hex SHA-256 of the model's source
    pub digest: String,
    /// The generator's `note:` lines other than unchecked ASSUMEs, such as liveness skipped
    pub notes: Vec<String>,
    /// ASSUMEs the generator could not evaluate (`ASSUME 1 not checked: why`), which TLC
    /// checks before the search; a pass holds only if they are TRUE
    pub unchecked_assumptions: Vec<String>,
    /// Words, slots, initial states and whether deadlock is checked
    pub summary: Option<String>,
    /// What keeps the model off the backend the run lowered it for (a GPU, or the zero-rustc
    /// CPU backends for `--emit-c`), when the run was asked (`--gpu-eligibility`); a recorded
    /// generation without it cannot stand in for such a check's
    #[serde(default)]
    pub gpu_blockers: Option<Vec<Blocker>>,
    /// The SHA-256 of the C lowering, its description and its IR, when the run lowered the model for
    /// the zero-rustc CPU backends; the cache stores them under it, since another generator
    /// may lower the same Rust model differently
    #[serde(default)]
    pub lowered: Option<String>,
    /// What the ASSUMEs and constant definitions printed through TLC's Print and PrintT, as
    /// TLC prints them before its search
    #[serde(default)]
    pub prints: Vec<String>,
    /// What evaluating the constants read or wrote outside the spec and cfg (`effects:`
    /// lines), such as the environment or a file; a generation with any is never recorded,
    /// since another run may read or write differently
    #[serde(default)]
    pub effects: Vec<String>,
    /// Time the generator took; zero for a recorded generation
    #[serde(skip)]
    pub seconds: f64,
    /// What the files this run wrote held before it (`--io-record`), for a second run over
    /// the same inputs to replay
    #[serde(skip)]
    pub io_record: Option<PathBuf>,
}

/// `$WARPSPEC_GEN`, else `tla-gpu-gen` next to this executable, else on PATH, as an
/// absolute path because the generator runs in the spec's directory
pub fn locate() -> Result<PathBuf, Stop> {
    let found = find()?;
    std::path::absolute(&found)
        .map_err(|e| Stop::new(StopKind::Usage, format!("{}: {e}", found.display())))
}

fn find() -> Result<PathBuf, Stop> {
    if let Some(p) = std::env::var_os("WARPSPEC_GEN").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(p);
        return if p.is_file() {
            Ok(p)
        } else {
            Err(Stop::new(
                StopKind::Usage,
                format!("WARPSPEC_GEN={} is not a file", p.display()),
            ))
        };
    }

    let name = format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX);
    if let Some(sibling) = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(|d| d.join(&name)))
        .filter(|p| p.is_file())
    {
        return Ok(sibling);
    }

    if let Some(found) = std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join(&name))
            .find(|p| p.is_file())
    }) {
        return Ok(found);
    }

    Err(Stop::new(
        StopKind::Usage,
        "tla-gpu-gen not found next to warpspec or on PATH",
    )
    .with_hint("install both binaries with scripts/install.sh, or set WARPSPEC_GEN"))
}

/// Generates the model for `spec` and `cfg` into `out`; with `gpu` also what keeps it off
/// the GPU there (`--gpu-eligibility`), and with `lowering` its MSL or CUDA C++ there
/// (metadata beside it as .json). `bundled` is the directory holding the generator's own modules,
/// searched after the spec's directory and `--lib`. `cancel` kills the generator from another
/// thread, which fails the generation
#[allow(clippy::too_many_arguments)]
pub fn generate(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    out: &Path,
    gpu: Option<&Path>,
    lowering: Option<(Dialect, &Path)>,
    flags: &GenFlags,
    bundled: &Path,
    cancel: Option<&crate::proc::Cancel>,
) -> Result<Generated, Failed> {
    let mut prints = Vec::new();
    run(
        bin,
        spec,
        cfg,
        out,
        gpu,
        lowering,
        flags,
        bundled,
        cancel,
        &mut prints,
    )
    .map_err(|verdict| Failed {
        verdict: Box::new(verdict),
        prints,
    })
}

/// A generator run that failed: why, and what the ASSUMEs and constants printed before the
/// one that failed, as TLC prints it before stopping
#[derive(Debug)]
pub struct Failed {
    // boxed, as a verdict is large and the failure is the rare path
    pub verdict: Box<Verdict>,
    pub prints: Vec<String>,
}

impl From<Verdict> for Failed {
    fn from(verdict: Verdict) -> Self {
        Failed {
            verdict: Box::new(verdict),
            prints: Vec::new(),
        }
    }
}

/// [`generate`], with what the run printed collected into `prints` whether it fails or not
#[allow(clippy::too_many_arguments)]
fn run(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    out: &Path,
    gpu: Option<&Path>,
    lowering: Option<(Dialect, &Path)>,
    flags: &GenFlags,
    bundled: &Path,
    cancel: Option<&crate::proc::Cancel>,
    prints: &mut Vec<String>,
) -> Result<Generated, Verdict> {
    let dir = spec_dir(spec);
    let mut cmd = Command::new(bin);
    cmd.arg(spec)
        .arg(cfg)
        .arg(out)
        .current_dir(dir)
        .env("RUST_BACKTRACE", "0")
        .env("RUST_LIB_BACKTRACE", "0");
    if let Some(bits) = flags.int_bits {
        cmd.arg("--int-bits").arg(bits.to_string());
    }
    if flags.skip_liveness {
        cmd.arg("--skip-liveness");
    }
    let record = flags.io_record.as_deref().filter(|_| !flags.no_effects);
    if flags.no_effects {
        cmd.arg("--no-effects");
    }
    if let Some(r) = record {
        let _ = std::fs::remove_file(r);
        cmd.arg("--io-record").arg(r);
    }
    if let Some(r) = &flags.io_replay {
        cmd.arg("--io-replay").arg(r);
    }
    java_io_args(&mut cmd);
    if let Some(g) = gpu {
        cmd.arg("--gpu-eligibility").arg(g);
    }
    match lowering {
        Some((Dialect::Msl, p)) => {
            cmd.arg("--emit-msl").arg(p);
        }
        Some((Dialect::Cuda, p)) => {
            cmd.arg("--emit-cuda").arg(p);
        }
        Some((Dialect::C, p)) => {
            cmd.arg("--emit-c").arg(p);
        }
        None => {}
    }
    for lib in lib_dirs(flags, bundled) {
        cmd.arg("--lib").arg(lib);
    }

    let start = Instant::now();
    let output = match cancel {
        Some(c) => crate::proc::output_until(&mut cmd, c),
        None => crate::proc::output(&mut cmd),
    }
    .map_err(|e| Stop::new(StopKind::Usage, format!("run {}: {e}", bin.display())))?;
    let seconds = start.elapsed().as_secs_f64();
    let stderr = String::from_utf8_lossy(&output.stderr);
    *prints = strip_ansi(&stderr)
        .lines()
        .filter_map(|l| l.strip_prefix("print: "))
        .map(str::to_string)
        .collect();
    if !output.status.success() {
        // a generator older than the zero-rustc CPU backends refuses the flag they need
        if matches!(lowering, Some((Dialect::C, _))) && stderr.contains("'--emit-c'") {
            return Err(Verdict::Stopped(
                Stop::new(
                    StopKind::Usage,
                    format!(
                        "{} predates --emit-c, which the zero-rustc CPU backends need",
                        bin.display()
                    ),
                )
                .with_hint(
                    "install the tla-gpu-gen released with this warpspec, or pass --cpu-backend rustc",
                ),
            ));
        }
        return Err(parse_generator_failure(&stderr));
    }

    let text = strip_ansi(&stderr);
    let (unchecked_assumptions, notes) = sort_notes(
        text.lines()
            .filter_map(|l| l.strip_prefix("note: "))
            .map(str::to_string),
    );
    // `<out>: 4 words, 45 slots, 1 initial states, deadlock check true`
    let summary = text
        .lines()
        .find(|l| l.contains(" words, ") && l.contains(" slots, "))
        .and_then(|l| l.rsplit_once(": "))
        .map(|(_, s)| s.to_string());
    let gpu_blockers = gpu.map(eligibility::read).transpose()?;
    let lowered = match lowering {
        Some((Dialect::C, c)) if c.is_file() => Some(
            lowering_hash(c, &c.with_extension("json"))
                .map_err(|e| Stop::new(StopKind::Generation, e))?,
        ),
        _ => None,
    };
    let source = std::fs::read(out).map_err(|e| {
        Stop::new(
            StopKind::Generation,
            format!("read the generated model {}: {e}", out.display()),
        )
    })?;
    let effects = text
        .lines()
        .filter_map(|l| l.strip_prefix("effects: "))
        .map(str::to_string)
        .collect();
    Ok(Generated {
        digest: hex(&Sha256::digest(&source)),
        notes,
        unchecked_assumptions,
        summary,
        gpu_blockers,
        lowered,
        prints: prints.clone(),
        effects,
        seconds,
        io_record: record.filter(|r| r.is_file()).map(Path::to_path_buf),
    })
}

/// Gives the generator what TLC's Java operators read: the caller's environment and working
/// directory
fn java_io_args(cmd: &mut Command) {
    // IOEnv reports the environment warpspec was given, not the quieter one the generator
    // runs with
    for k in ["RUST_BACKTRACE", "RUST_LIB_BACKTRACE"] {
        cmd.arg("--ioenv").arg(match std::env::var_os(k) {
            Some(v) => format!("{k}={}", v.to_string_lossy()),
            None => k.to_string(),
        });
    }
    // TLC resolves the file names its IOUtils, Json and CSV operators take against its working
    // directory, which for a check is the one warpspec runs in, not the spec's
    if let Ok(cwd) = std::env::current_dir() {
        cmd.arg("--io-dir").arg(cwd);
    }
}

/// Prints the trace states in `input` through the cfg's ALIAS into `out`
/// (`tla-gpu-gen --eval-alias`), or says why it could not
pub fn eval_alias(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    flags: &GenFlags,
    bundled: &Path,
    input: &Path,
    out: &Path,
) -> Result<(), String> {
    eval_after_run("--eval-alias", bin, spec, cfg, flags, bundled, input, out)
}

/// Evaluates the cfg's POSTCONDITIONs after the run `input` describes into `out`
/// (`tla-gpu-gen --eval-postcondition`), or says why it could not
pub fn eval_postcondition(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    flags: &GenFlags,
    bundled: &Path,
    input: &Path,
    out: &Path,
) -> Result<(), String> {
    eval_after_run(
        "--eval-postcondition",
        bin,
        spec,
        cfg,
        flags,
        bundled,
        input,
        out,
    )
}

/// Runs the generator's evaluation `flag` over `input` once a check ended
#[allow(clippy::too_many_arguments)]
fn eval_after_run(
    flag: &str,
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    flags: &GenFlags,
    bundled: &Path,
    input: &Path,
    out: &Path,
) -> Result<(), String> {
    let mut cmd = Command::new(bin);
    cmd.arg(spec)
        .arg(cfg)
        .arg(out)
        .arg(flag)
        .arg(input)
        .current_dir(spec_dir(spec))
        .env("RUST_BACKTRACE", "0")
        .env("RUST_LIB_BACKTRACE", "0");
    // it reads files and the environment as the generation that checked the model did
    java_io_args(&mut cmd);
    for lib in lib_dirs(flags, bundled) {
        cmd.arg("--lib").arg(lib);
    }
    let output =
        crate::proc::output(&mut cmd).map_err(|e| format!("run {}: {e}", bin.display()))?;
    if output.status.success() {
        return Ok(());
    }
    Err(
        match parse_generator_failure(&String::from_utf8_lossy(&output.stderr)) {
            Verdict::Stopped(s) => s.message,
            v => format!("{v:?}"),
        },
    )
}

/// The spec's directory, where the generator runs and looks for modules first
fn spec_dir(spec: &Path) -> &Path {
    spec.parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

/// The generator's `--lib` directories in the order it searches them, after the spec's
/// directory: `flags.libs`, then `bundled`. It runs in the spec's directory, so a relative
/// one is made absolute here
fn lib_dirs<'a>(flags: &'a GenFlags, bundled: &'a Path) -> impl Iterator<Item = PathBuf> + 'a {
    flags
        .libs
        .iter()
        .map(PathBuf::as_path)
        .chain([bundled])
        .map(|lib| std::path::absolute(lib).unwrap_or_else(|_| lib.to_path_buf()))
}

/// What the generator reads for one set of inputs, from `input_key`; with the generator's
/// digest, the key its generation is recorded under (`key`)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InputKey {
    /// The inputs' bytes, apart from the generator's own
    content: String,
    /// Also covers each file's length and modification time, which a save changes even when
    /// it restores earlier bytes, and the generator executable's identity
    stamp: String,
}

impl InputKey {
    /// The key a generation by the executable whose SHA-256 is `bin_digest`
    /// (`Cache::exe_digest`) is recorded under
    pub fn key(&self, bin_digest: &str) -> String {
        crate::cache::hash_parts([
            b"warpspec generator inputs v3".as_slice(),
            bin_digest.as_bytes(),
            self.content.as_bytes(),
        ])
    }
}

/// What the generator reads for `spec` and `cfg`, or `None` when some of it cannot be read or
/// `bin` is a script that launches the generator. The generator reads the cfg,
/// `<dir>/<Module>.tla` for each module the spec extends or instances in each directory it
/// searches (the spec's, then `lib_dirs`), and the modules built into its executable. The
/// key covers the executable (`InputKey::key`), the flags, the cfg and every `.tla` file
/// directly in those directories, so editing, adding or removing any module the spec could
/// load changes it. The executable's bytes are not read here: hashing them took longer than
/// the rest of a check, so `Cache::exe_digest` remembers them, and a check that has no
/// digest yet hashes it while the generator runs
pub fn input_key(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    flags: &GenFlags,
    bundled: &Path,
    lowering: Option<Dialect>,
) -> Option<InputKey> {
    // a script launcher's bytes say nothing about the generator it runs
    if bin
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| ["cmd", "bat", "ps1"].contains(&e.to_ascii_lowercase().as_str()))
    {
        return None;
    }
    let mut h = Sha256::new();
    let mut part = |bytes: &[u8]| {
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    let mut stamps = Sha256::new();
    // a generator replaced while it ran may not have written what the key would name
    stamps.update(crate::cache::file_identity(bin)?.as_bytes());
    let mut read = |path: &Path| -> Option<Vec<u8>> {
        let meta = std::fs::metadata(path).ok()?;
        let modified = meta
            .modified()
            .ok()?
            .duration_since(std::time::UNIX_EPOCH)
            .ok()?;
        stamps.update(path.as_os_str().as_encoded_bytes());
        stamps.update(meta.len().to_le_bytes());
        stamps.update(modified.as_nanos().to_le_bytes());
        std::fs::read(path).ok()
    };
    part(spec.as_os_str().as_encoded_bytes());
    part(cfg.as_os_str().as_encoded_bytes());
    part(&read(cfg)?);
    part(format!("{:?} {}", flags.int_bits, flags.skip_liveness).as_bytes());
    // a generation that lowered the model records that lowering's blockers
    part(format!("lowering {lowering:?}").as_bytes());
    let dirs = std::iter::once(spec_dir(spec).to_path_buf()).chain(lib_dirs(flags, bundled));
    for dir in dirs {
        part(dir.as_os_str().as_encoded_bytes());
        // a directory that is not there holds no module, and creating it changes the key;
        // one that cannot be listed may hold modules the generator can still open
        let mut modules = Vec::new();
        match std::fs::read_dir(&dir) {
            Ok(rd) => {
                for entry in rd {
                    let path = entry.ok()?.path();
                    if !path
                        .extension()
                        .is_some_and(|e| e.eq_ignore_ascii_case("tla"))
                    {
                        continue;
                    }
                    // a module name that is no file (a directory named Naturals.tla) may fail
                    // the generator's load, which a recorded generation would hide
                    if !path.is_file() {
                        return None;
                    }
                    modules.push(path);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(_) => return None,
        }
        modules.sort();
        part(&(modules.len() as u64).to_le_bytes());
        for m in modules {
            part(m.file_name()?.as_encoded_bytes());
            part(&read(&m)?);
        }
    }
    let content = hex(&h.finalize());
    stamps.update(content.as_bytes());
    Some(InputKey {
        content,
        stamp: hex(&stamps.finalize()),
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Splits the generator's notes (its `note: ` lines without the prefix) into the ASSUMEs it
/// could not evaluate and everything else, in order
fn sort_notes(notes: impl IntoIterator<Item = String>) -> (Vec<String>, Vec<String>) {
    notes
        .into_iter()
        .partition(|n| n.starts_with("ASSUME ") && n.contains(" not checked"))
}

/// The SHA-256 a C lowering `c` and its description `desc` are cached under
/// ([`Generated::lowered`]), with the IR beside `c` when it is there
pub fn lowering_hash(c: &Path, desc: &Path) -> Result<String, String> {
    let mut h = Sha256::new();
    for p in [c, desc] {
        let bytes =
            std::fs::read(p).map_err(|e| format!("read the C lowering {}: {e}", p.display()))?;
        // each file's length first, so no two pairs hash alike
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    // the IR, which a generator older than it does not write, is hashed when it is there,
    // so a lowering with it is cached apart from one without
    if let Ok(bytes) = std::fs::read(c.with_extension("lir")) {
        h.update(b"lir");
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    Ok(hex(&h.finalize()))
}
