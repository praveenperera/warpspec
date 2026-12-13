//! The `--meta-out` record: every fact warpspec reads from a generator run, as typed JSON
//! ([`GenMeta`]). The run's stderr also shows the notes, prints and summary to a person, but
//! it carries spec text, so warpspec reads none of it
//!
//! A CLI run writes the record once its arguments parse, naming only the contract, and again
//! when it ends, so a run that crashes leaves one warpspec reads as unfinished. An in-process
//! run captures the same [`GenMeta`] and formatted lines directly in a thread-local sink on
//! its worker thread without touching stderr or disk

use std::cell::RefCell;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use color_eyre::Result;
use color_eyre::eyre::eyre;
use warpspec_trace::gen_meta::{
    Effect, GenFailure, GenHint, GenMeta, InitCut, Site, StoredSets, Summary, UnderSymmetry,
};

enum Sink {
    /// CLI / subprocess mode: echoes protocol lines to stderr and writes `--meta-out` if set
    Cli {
        file: Option<PathBuf>,
        meta: GenMeta,
    },
    /// In-process mode: records into `GenMeta` and captures protocol lines without writing stderr
    InProcess { meta: GenMeta, stderr: String },
}

thread_local! {
    /// The active sink on this generator worker thread; `None` in direct unit-test calls
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

fn with_meta(f: impl FnOnce(&mut GenMeta)) {
    SINK.with(|cell| {
        if let Some(sink) = cell.borrow_mut().as_mut() {
            match sink {
                Sink::Cli { meta, .. } | Sink::InProcess { meta, .. } => f(meta),
            }
        }
    });
}

fn emit_line(line: &str) {
    SINK.with(|cell| match cell.borrow_mut().as_mut() {
        Some(Sink::InProcess { stderr, .. }) => {
            let _ = writeln!(stderr, "{line}");
        }
        Some(Sink::Cli { .. }) | None => {
            eprintln!("{line}");
        }
    });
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

/// Identifies this running executable so `warpspec` can check that any subprocess invocation
/// ran the same binary; None where the platform gives no metadata for it
pub fn identity() -> Option<String> {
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

/// Writes the initial `finished: false` record to `path` before worker execution starts, so a
/// run that crashes leaves a record naming its contract and identity
pub fn write_started(path: &Path) -> Result<()> {
    let meta = GenMeta {
        generator_id: identity(),
        ..GenMeta::started()
    };
    write(path, &meta)
}

/// Starts CLI-mode metadata recording on the current worker thread
pub fn enter_cli(file: Option<PathBuf>) {
    let meta = GenMeta {
        generator_id: identity(),
        ..GenMeta::started()
    };
    SINK.with(|cell| {
        *cell.borrow_mut() = Some(Sink::Cli { file, meta });
    });
}

/// Finishes CLI-mode metadata recording on the current worker thread and writes `--meta-out`
pub fn leave_cli(failure: Option<(GenFailure, Option<GenHint>)>) -> Result<()> {
    let sink = SINK.with(|cell| cell.borrow_mut().take());
    let Some(Sink::Cli {
        file: Some(path),
        mut meta,
    }) = sink
    else {
        return Ok(());
    };
    meta.finished = true;
    if let Some((f, h)) = failure {
        meta.failure = Some(f);
        meta.hint = h;
    }
    write(&path, &meta)
}

/// Starts in-process metadata recording on the current worker thread (capturing protocol lines
/// instead of printing to stderr)
pub fn enter_in_process() {
    let meta = GenMeta {
        generator_id: identity(),
        ..GenMeta::started()
    };
    SINK.with(|cell| {
        *cell.borrow_mut() = Some(Sink::InProcess {
            meta,
            stderr: String::new(),
        });
    });
}

/// Finishes in-process metadata recording on the current worker thread, returning the final
/// [`GenMeta`] and captured protocol lines
pub fn leave_in_process(failure: Option<(GenFailure, Option<GenHint>)>) -> (GenMeta, String) {
    let sink = SINK.with(|cell| cell.borrow_mut().take());
    let (failure, hint) = match failure {
        Some((f, h)) => (Some(f), h),
        None => (None, None),
    };
    match sink {
        Some(Sink::InProcess { mut meta, stderr }) => {
            meta.finished = true;
            meta.failure = failure;
            meta.hint = hint;
            (meta, stderr)
        }
        _ => (
            GenMeta {
                finished: true,
                failure,
                hint,
                generator_id: identity(),
                ..GenMeta::started()
            },
            String::new(),
        ),
    }
}

/// A note for the user
pub fn note(n: String) {
    emit_line(&format!("note: {n}"));
    with_meta(|m| m.notes.push(n));
}

/// A line the constants printed through Print or PrintT, as TLC prints it before its search
pub fn print(line: &str) {
    emit_line(&format!("print: {line}"));
    with_meta(|m| m.prints.push(line.to_string()));
}

/// What evaluating the constants did outside the spec and cfg, every one of it
pub fn effects(effects: &[Effect]) {
    for e in effects {
        emit_line(&format!("effects: {e}"));
    }
    with_meta(|m| m.effects = Some(effects.to_vec()));
}

/// Notes that `--no-effects` refused an effect whose result the evaluation needed
pub fn withheld() {
    with_meta(|m| m.withheld = true);
}

/// Whether the current evaluation omitted an effect it needed
pub fn has_withheld() -> bool {
    let mut withheld = false;
    with_meta(|m| withheld = m.withheld);
    withheld
}

/// The written model's size
pub fn summary(out: &Path, s: Summary) {
    emit_line(&format!("{}: {s}", out.display()));
    with_meta(|m| m.summary = Some(s));
}

/// The model's overflow sites, in id order
pub fn sites(sites: Vec<Site>) {
    with_meta(|m| m.sites = sites);
}

/// Next's actions in TLC's coverage order
pub fn actions(actions: &[String]) {
    with_meta(|m| m.actions = actions.to_vec());
}

/// What a run that computes all of Init before it checks a state meets past an error on
/// Init's first state, or the CONSTRAINT error on an initial state hides from `--simulate`
pub fn init_cut(cut: InitCut) {
    with_meta(|m| m.init_cut = cut);
}

/// The SPECIFICATION has no `[][Next]_v`, so an error computing a successor is TLC's error
/// with no action
pub fn no_next_action() {
    with_meta(|m| m.no_next_action = true);
}

/// The temporal checks under the cfg's SYMMETRY
pub fn symmetry_liveness(u: &UnderSymmetry) {
    with_meta(|m| m.symmetry_liveness = Some(u.clone()));
}

/// How TLC holds the sets each state variable of the written model stores
pub fn stored_sets(sets: &StoredSets) {
    with_meta(|m| m.stored_sets = Some(sets.clone()));
}

/// Records the entry points emitted for every runner
pub fn runner(model: &crate::model::Model) {
    with_meta(|m| {
        m.runner = Some(warpspec_trace::gen_meta::RunnerFeatures {
            one_worker: model.rt.as_ref().map(|r| r.one_worker),
            invariant_failed: true,
        })
    });
}
