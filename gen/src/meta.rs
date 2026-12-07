//! The `--meta-out` record: every fact warpspec reads from a generator run, as typed JSON
//! ([`GenMeta`]). The run's stderr also shows the notes, prints and summary to a person, but
//! it carries spec text, so warpspec reads none of it
//!
//! A run writes the record once its arguments parse, naming only the contract, and again
//! when it ends, so a run that crashes leaves one warpspec reads as unfinished

use std::path::{Path, PathBuf};
use std::sync::Mutex;

use color_eyre::Result;
use color_eyre::eyre::eyre;
use warpspec_trace::gen_meta::{
    Effect, GenFailure, GenMeta, InitCut, Site, Summary, UnderSymmetry,
};

/// The record so far, and where it goes; None for a run without `--meta-out`
static META: Mutex<Option<(PathBuf, GenMeta)>> = Mutex::new(None);

fn with(f: impl FnOnce(&mut GenMeta)) {
    let mut meta = META.lock().unwrap_or_else(|p| p.into_inner());
    if let Some((_, m)) = meta.as_mut() {
        f(m);
    }
}

/// Writes the record to a file beside `path` and renames it over `path`, so a reader never
/// sees half a record, and a file `path` already names, another link to it included, keeps
/// its contents rather than being truncated in place
fn write(path: &Path, meta: &GenMeta) -> Result<()> {
    let text = serde_json::to_string(meta)?;
    let err = |e: std::io::Error| eyre!("--meta-out {}: {e}", path.display());
    let name = path
        .file_name()
        .ok_or_else(|| eyre!("--meta-out {} names no file", path.display()))?;
    let mut tmp_name = std::ffi::OsString::from(".");
    tmp_name.push(name);
    tmp_name.push(format!(".{}.tmp", std::process::id()));
    let tmp = path.with_file_name(tmp_name);
    std::fs::write(&tmp, text).map_err(err)?;
    std::fs::rename(&tmp, path).map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        err(e)
    })
}

/// Identifies this running `tla-gpu-gen` executable, so `warpspec` can check that every
/// generation and evaluation after the search in one check ran the same binary, even behind a
/// `WARPSPEC_GEN` launcher; None where the platform gives no metadata for it
fn identity() -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    #[cfg(target_os = "linux")]
    let meta = std::fs::metadata("/proc/self/exe")
        .or_else(|_| std::fs::metadata(&exe))
        .ok()?;
    #[cfg(not(target_os = "linux"))]
    let meta = std::fs::metadata(&exe).ok()?;
    let modified = meta
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?
        .as_nanos();
    let path_hex: String = exe
        .as_os_str()
        .as_encoded_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Some(format!(
            "v1:{}:{}:{}:{modified}:{}.{}:{path_hex}",
            meta.dev(),
            meta.ino(),
            meta.len(),
            meta.ctime(),
            meta.ctime_nsec(),
        ))
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        Some(format!(
            "v1:{}:{}:{}:{modified}:{path_hex}",
            meta.creation_time(),
            meta.last_write_time(),
            meta.file_size(),
        ))
    }
    #[cfg(not(any(unix, windows)))]
    {
        Some(format!("v1:{}:{modified}:{path_hex}", meta.len()))
    }
}

/// Starts the record at `path`, writing the contract it is read under and the running
/// executable's identity
pub fn start(path: &Path) -> Result<()> {
    let meta = GenMeta {
        generator_id: identity(),
        ..GenMeta::started()
    };
    write(path, &meta)?;
    *META.lock().unwrap_or_else(|p| p.into_inner()) = Some((path.to_path_buf(), meta));
    Ok(())
}

/// Ends the record with how the run ended and writes it
pub fn finish(failure: Option<GenFailure>) -> Result<()> {
    let meta = META.lock().unwrap_or_else(|p| p.into_inner()).take();
    let Some((path, mut meta)) = meta else {
        return Ok(());
    };
    meta.finished = true;
    meta.failure = failure;
    write(&path, &meta)
}

/// A note for the user
pub fn note(n: String) {
    eprintln!("note: {n}");
    with(|m| m.notes.push(n));
}

/// A line the constants printed through Print or PrintT, as TLC prints it before its search
pub fn print(line: &str) {
    eprintln!("print: {line}");
    with(|m| m.prints.push(line.to_string()));
}

/// What evaluating the constants did outside the spec and cfg, every one of it
pub fn effects(effects: &[Effect]) {
    for e in effects {
        eprintln!("effects: {e}");
    }
    with(|m| m.effects = Some(effects.to_vec()));
}

/// Notes that `--no-effects` refused an effect whose result the evaluation needed
pub fn withheld() {
    with(|m| m.withheld = true);
}

/// The written model's size
pub fn summary(out: &Path, s: Summary) {
    eprintln!("{}: {s}", out.display());
    with(|m| m.summary = Some(s));
}

/// The model's overflow sites, in id order
pub fn sites(sites: Vec<Site>) {
    with(|m| m.sites = sites);
}

/// Next's actions in TLC's coverage order
pub fn actions(actions: &[String]) {
    with(|m| m.actions = actions.to_vec());
}

/// What a run that computes all of Init before it checks a state meets past an error on
/// Init's first state, or the CONSTRAINT error on an initial state hides from `--simulate`
pub fn init_cut(cut: InitCut) {
    with(|m| m.init_cut = cut);
}

/// The SPECIFICATION has no `[][Next]_v`, so an error computing a successor is TLC's error
/// with no action
pub fn no_next_action() {
    with(|m| m.no_next_action = true);
}

/// The temporal checks under the cfg's SYMMETRY
pub fn symmetry_liveness(u: &UnderSymmetry) {
    with(|m| m.symmetry_liveness = Some(u.clone()));
}
