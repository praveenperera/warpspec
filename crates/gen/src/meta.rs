//! The `--meta-out` record: every fact warpspec reads from a generator run, as typed JSON
//! ([`GenMeta`]). The run's stderr also shows the notes, prints and summary to a person, but
//! it carries spec text, so warpspec reads none of it
//!
//! A CLI run writes the record once its arguments parse, naming only the contract, and again
//! when it ends, so a run that crashes leaves one warpspec reads as unfinished. An in-process
//! run captures the same [`GenMeta`] and formatted lines directly in a session sink without touching stderr or disk

use std::cell::RefCell;
use std::fmt::Write as _;
use std::path::Path;

use color_eyre::Result;
use color_eyre::eyre::eyre;
use warpspec_trace::gen_meta::{
    Effect, GenFailure, GenHint, GenMeta, InitCut, Site, StoredSets, Summary, UnderSymmetry,
};

/// Protocol output owned by one invocation
pub(crate) struct MetaSink {
    meta: RefCell<GenMeta>,
    stderr: Option<RefCell<String>>,
}

impl Default for MetaSink {
    fn default() -> Self {
        Self {
            meta: RefCell::new(GenMeta::started()),
            stderr: None,
        }
    }
}

impl MetaSink {
    pub(crate) fn in_process() -> Self {
        Self {
            stderr: Some(RefCell::default()),
            ..Self::default()
        }
    }

    fn emit_line(&self, line: &str) {
        if let Some(stderr) = &self.stderr {
            let _ = writeln!(stderr.borrow_mut(), "{line}");
        } else {
            eprintln!("{line}");
        }
    }

    fn with_meta(&self, f: impl FnOnce(&mut GenMeta)) {
        f(&mut self.meta.borrow_mut());
    }

    pub(crate) fn finish(
        &self,
        failure: Option<(GenFailure, Option<GenHint>)>,
    ) -> (GenMeta, String) {
        let mut meta = self.meta.replace(GenMeta::started());
        meta.generator_id = identity();
        meta.finished = true;
        if let Some((failure, hint)) = failure {
            meta.failure = Some(failure);
            meta.hint = hint;
        }
        (
            meta,
            self.stderr.as_ref().map(RefCell::take).unwrap_or_default(),
        )
    }
}

/// Writes the record to a file beside `path` and renames it over `path`, so a reader never
/// sees half a record, and a file `path` already names, another link to it included, keeps
/// its contents rather than being truncated in place
pub(crate) fn write(path: &Path, meta: &GenMeta) -> Result<()> {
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

impl MetaSink {
    /// A note for the user
    pub(crate) fn note(&self, n: String) {
        self.emit_line(&format!("note: {n}"));
        self.with_meta(|m| m.notes.push(n));
    }

    /// A line the constants printed through Print or PrintT, as TLC prints it before its search
    pub(crate) fn print(&self, line: &str) {
        self.emit_line(&format!("print: {line}"));
        self.with_meta(|m| m.prints.push(line.to_string()));
    }

    /// What evaluating the constants did outside the spec and cfg, every one of it
    pub(crate) fn effects(&self, effects: &[Effect]) {
        for e in effects {
            self.emit_line(&format!("effects: {e}"));
        }
        self.with_meta(|m| m.effects = Some(effects.to_vec()));
    }

    /// Notes that `--no-effects` refused an effect whose result the evaluation needed
    pub(crate) fn withheld(&self) {
        self.with_meta(|m| m.withheld = true);
    }

    /// Whether the current evaluation omitted an effect it needed
    pub(crate) fn has_withheld(&self) -> bool {
        let mut withheld = false;
        self.with_meta(|m| withheld = m.withheld);
        withheld
    }

    /// The written model's size
    pub(crate) fn summary(&self, out: &Path, s: Summary) {
        self.emit_line(&format!("{}: {s}", out.display()));
        self.with_meta(|m| m.summary = Some(s));
    }

    /// The model's overflow sites, in id order
    pub(crate) fn sites(&self, sites: Vec<Site>) {
        self.with_meta(|m| m.sites = sites);
    }

    /// Next's actions in TLC's coverage order
    pub(crate) fn actions(&self, actions: &[String]) {
        self.with_meta(|m| m.actions = actions.to_vec());
    }

    /// What a run that computes all of Init before it checks a state meets past an error on
    /// Init's first state, or the CONSTRAINT error on an initial state hides from `--simulate`
    pub(crate) fn init_cut(&self, cut: InitCut) {
        self.with_meta(|m| m.init_cut = cut);
    }

    /// The SPECIFICATION has no `[][Next]_v`, so an error computing a successor is TLC's error
    /// with no action
    pub(crate) fn no_next_action(&self) {
        self.with_meta(|m| m.no_next_action = true);
    }

    /// The temporal checks under the cfg's SYMMETRY
    pub(crate) fn symmetry_liveness(&self, u: &UnderSymmetry) {
        self.with_meta(|m| m.symmetry_liveness = Some(u.clone()));
    }

    /// How TLC holds the sets each state variable of the written model stores
    pub(crate) fn stored_sets(&self, sets: &StoredSets) {
        self.with_meta(|m| m.stored_sets = Some(sets.clone()));
    }

    /// Records the entry points emitted for every runner
    pub(crate) fn runner(&self, model: &crate::model::Model) {
        self.with_meta(|m| {
            m.runner = Some(warpspec_trace::gen_meta::RunnerFeatures {
                one_worker: model.rt.as_ref().map(|r| r.one_worker),
                invariant_failed: true,
            })
        });
    }
}
