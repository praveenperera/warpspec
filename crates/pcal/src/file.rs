//! What `pcal.trans File.tla` does to the file system: rewrite the module, keep the old text as
//! `File.old`, and write `File.cfg`

use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use eyre::{Result, WrapErr, bail};

use crate::params::Params;
use crate::trans::{CfgOutput, build_cfg, perform_translation};
use crate::{PcalError, join_lines, split_lines};

/// How to translate a file
#[derive(Clone, Debug, Default)]
pub struct FileOptions {
    pub params: Params,
    /// Only report whether the file's translation is up to date; write nothing
    pub check: bool,
}

/// What translating a file did
#[derive(Clone, Debug, Default)]
pub struct FileReport {
    /// The module translated
    pub tla: PathBuf,
    /// The rewritten module's text differs from what was on disk
    pub changed: bool,
    /// Where the old text was kept, when the module was rewritten without `-noold`
    pub old: Option<PathBuf>,
    /// The `.cfg` written, if any
    pub cfg: Option<PathBuf>,
    /// pcal.trans's informational messages, in order
    pub messages: Vec<String>,
}

/// The path pcal.trans calls `TLAInputFile`: `arg` without its extension. A path whose name ends
/// in `.tla` (any case) loses those four characters and one with no extension is kept, so a
/// module `S.copy.tla` gets `S.copy.old` and `S.copy.cfg`
fn input_base(arg: &Path) -> Result<PathBuf> {
    let name = arg
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| eyre::eyre!("Input file {} has no name", arg.display()))?;
    if !name.contains('.') {
        return Ok(arg.to_path_buf());
    }
    if !name.to_lowercase().ends_with(".tla") {
        bail!("Command-line error: Input file has extension other than tla.");
    }
    let stem = &name[..name.len() - ".tla".len()];
    Ok(arg.with_file_name(stem))
}

/// `base` with `suffix` appended to its last component, as pcal.trans builds its file names
fn with_suffix(base: &Path, suffix: &str) -> PathBuf {
    let mut path = base.as_os_str().to_owned();
    path.push(suffix);
    PathBuf::from(path)
}

/// Reads a file as pcal.trans's `fileToStringVector` does, with its messages
fn read_text(path: &Path, what: &str) -> Result<String> {
    fs::read_to_string(path).map_err(|e| match e.kind() {
        ErrorKind::NotFound => eyre::eyre!("{what} {} not found", path.display()),
        _ => eyre::eyre!("Error reading file {}.", path.display()),
    })
}

/// Translates the module `arg` names. A translation error comes back as a [`PcalError`] inside
/// the report, which `downcast_ref` recovers for its position
pub fn translate_file(arg: &Path, options: &FileOptions) -> Result<FileReport> {
    let base = input_base(arg)?;
    let tla = with_suffix(&base, ".tla");
    let text = read_text(&tla, "Input file")?;
    let mut params = options.params.clone();
    let translation = perform_translation(&split_lines(&text), &mut params)
        .map_err(eyre::Report::new::<PcalError>)?;
    let new_text = join_lines(&translation.lines);
    let mut report = FileReport {
        changed: new_text != text,
        tla: tla.clone(),
        messages: translation.messages,
        ..FileReport::default()
    };
    if options.check {
        return Ok(report);
    }

    if params.no_old {
        fs::write(&tla, &new_text)
            .wrap_err_with(|| format!("Could not write file {}", tla.display()))?;
    } else {
        // the new text goes to a sibling file first and is renamed over the module, so the
        // module becomes a new file even when renaming it to `.old` does nothing because the
        // two are already hard links to one file, and an existing `.old` symlink is replaced
        // rather than written through
        let staged = with_suffix(&base, &format!(".tla.pcal-{}.tmp", std::process::id()));
        fs::write(&staged, &new_text)
            .wrap_err_with(|| format!("Could not write file {}", staged.display()))?;
        let old = with_suffix(&base, ".old");
        let replaced = fs::rename(&tla, &old)
            .wrap_err_with(|| {
                format!(
                    "Could not rename input file {} to {}",
                    tla.display(),
                    old.display()
                )
            })
            .and_then(|()| {
                fs::rename(&staged, &tla)
                    .wrap_err_with(|| format!("Could not write file {}", tla.display()))
            });
        if let Err(e) = replaced {
            let _ = fs::remove_file(&staged);
            return Err(e);
        }
        report.old = Some(old);
    }
    report
        .messages
        .push(format!("New file {} written.", tla.display()));

    if params.nocfg {
        return Ok(report);
    }
    let cfg_path = with_suffix(&base, ".cfg");
    let existing = match fs::read_to_string(&cfg_path) {
        Ok(text) => Some(split_lines(&text)),
        Err(e) if e.kind() == ErrorKind::NotFound => None,
        Err(e) if e.kind() == ErrorKind::PermissionDenied => {
            report.messages.push(format!(
                "File {}.cfg is read only, new version not written.",
                base.display()
            ));
            return Ok(report);
        }
        Err(_) => bail!("Error reading file {}.", cfg_path.display()),
    };
    let CfgOutput {
        lines,
        kept_specification,
    } = build_cfg(existing.as_deref(), &params, &translation.flags);
    if kept_specification {
        report.messages.push(format!(
            "File {}.cfg already contains SPECIFICATION statement,\n   so new one not written.",
            base.display()
        ));
    }
    fs::write(&cfg_path, join_lines(&lines))
        .wrap_err_with(|| format!("Could not write file {}", cfg_path.display()))?;
    report
        .messages
        .push(format!("New file {} written.", cfg_path.display()));
    report.cfg = Some(cfg_path);
    Ok(report)
}
