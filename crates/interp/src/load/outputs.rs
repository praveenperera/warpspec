//! The files a command writes, none of which may be a file it reads or another of its outputs
//!
//! This is the one owner of that rule for `warpspec gen`, `check` and `tlc`. A command names
//! every file it will write in an [`Outputs`], which refuses two outputs in one file, and the
//! loader holds them against each file startup reads ([`super::Options::outputs`]) before the
//! spec is evaluated, so nothing is written by then. Paths are compared as the files they lead
//! to ([`same_path`]): through links, by hard link, and without letter case where the file
//! system ignores it. A pipe or a device keeps what it holds, so it is never overwritten

use std::fmt;
use std::path::{Component, Path, PathBuf};

use warpspec_tlc_value::file::{Identity, same_path};

/// Where one option writes
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutputPath {
    File(PathBuf),
    /// The files `PREFIX_<worker>_<behavior>` of TLC's `-simulate file=PREFIX`, however many
    /// there will be
    Numbered(PathBuf),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Output {
    /// The option, as an error names it
    option: String,
    at: OutputPath,
}

/// Every file a command will write, each a file of its own
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outputs(Vec<Output>);

/// What a file the command reads is to it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputRole {
    Spec,
    Cfg,
    Module,
}

/// Why a command's outputs are refused
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutputClash {
    /// `option` would overwrite a file the command reads
    Input {
        option: String,
        path: PathBuf,
        role: InputRole,
        input: PathBuf,
    },
    /// `option` would create a file that the spec's next run loads in place of a module found
    /// further along the search path
    Hides { option: String, path: PathBuf },
    /// Two options would write the same file
    Output {
        first: String,
        second: String,
        path: PathBuf,
    },
}

impl fmt::Display for OutputClash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input {
                option,
                path,
                role,
                input,
            } => {
                let role = match role {
                    InputRole::Spec => "the spec",
                    InputRole::Cfg => "the cfg",
                    InputRole::Module => "the imported module",
                };
                write!(
                    f,
                    "{option} {} is the same file as {role} {}; give each output its own path",
                    path.display(),
                    input.display()
                )
            }
            Self::Hides { option, path } => {
                let module = path.file_stem().unwrap_or_default().to_string_lossy();
                write!(
                    f,
                    "{option} {} would hide the module {module} that the spec loads; give each \
                     output its own path",
                    path.display()
                )
            }
            Self::Output {
                first,
                second,
                path,
            } => write!(
                f,
                "{first} and {second} would both be written to {}",
                path.display()
            ),
        }
    }
}

impl std::error::Error for OutputClash {}

impl Outputs {
    /// The files each option writes, refused where two options share one. An option given
    /// twice for one file writes it once
    pub fn new(files: impl IntoIterator<Item = (String, OutputPath)>) -> Result<Self, OutputClash> {
        let mut outputs: Vec<Output> = Vec::new();
        for (option, at) in files {
            let output = Output { option, at };
            for earlier in outputs.iter().filter(|o| o.option != output.option) {
                if let Some(path) = earlier.shared(&output) {
                    return Err(OutputClash::Output {
                        first: earlier.option.clone(),
                        second: output.option,
                        path,
                    });
                }
            }
            outputs.push(output);
        }
        Ok(Self(outputs))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Refuses an output that is `input`, a file the command reads as its `role`
    pub(crate) fn spare(&self, role: InputRole, input: &Path) -> Result<(), OutputClash> {
        self.writer(input).map_or(Ok(()), |(option, path)| {
            Err(OutputClash::Input {
                option,
                path,
                role,
                input: input.to_path_buf(),
            })
        })
    }

    /// Refuses an output at one of the `absent` paths, where startup looked for a module and
    /// found no file
    pub(crate) fn hide_none_of(&self, absent: &[PathBuf]) -> Result<(), OutputClash> {
        if self.is_empty() {
            return Ok(());
        }
        let hiding = absent.iter().find_map(|path| self.writer(path));
        hiding.map_or(Ok(()), |(option, path)| {
            Err(OutputClash::Hides { option, path })
        })
    }

    /// The option that writes `path`, and where it does
    fn writer(&self, path: &Path) -> Option<(String, PathBuf)> {
        let found = |output: &Output| Some((output.option.clone(), output.writes(path)?));
        self.0.iter().find_map(found)
    }
}

impl Output {
    /// Where this output and `other` write one file, if they do
    fn shared(&self, other: &Self) -> Option<PathBuf> {
        match &other.at {
            OutputPath::File(path) => self.writes(path).map(|_| path.clone()),
            OutputPath::Numbered(prefix) => match &self.at {
                OutputPath::File(path) => other.writes(path),
                OutputPath::Numbered(own) => same_file(own, prefix).then(|| prefix.clone()),
            },
        }
    }

    /// This output's own name for the file at `path`, if it writes that file
    fn writes(&self, path: &Path) -> Option<PathBuf> {
        match &self.at {
            OutputPath::File(own) => {
                (is_replaced(own) && is_replaced(path) && same_file(own, path)).then(|| own.clone())
            }
            OutputPath::Numbered(prefix) => {
                let dir = parent(prefix);
                if is_numbered(prefix, path) && same_file(dir, parent(path)) {
                    return Some(path.to_path_buf());
                }
                // one of the files may already be there as a link to `path`
                let entries = std::fs::read_dir(dir).ok()?;
                entries
                    .filter_map(|entry| Some(entry.ok()?.path()))
                    .filter(|own| is_numbered(prefix, own) && is_replaced(own))
                    .find(|own| same_file(own, path))
            }
        }
    }
}

/// Whether writing `path` replaces what it holds, which a pipe or a device keeps
fn is_replaced(path: &Path) -> bool {
    std::fs::metadata(path).map_or(true, |m| m.is_file())
}

/// Whether `path` is named as one of the files `prefix` numbers
fn is_numbered(prefix: &Path, path: &Path) -> bool {
    let name = |p: &Path| p.file_name().map(|n| n.to_string_lossy().into_owned());
    let (Some(prefix), Some(name)) = (name(prefix), name(path)) else {
        return false;
    };
    let number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    name.strip_prefix(&prefix)
        .and_then(|rest| rest.strip_prefix('_'))
        .and_then(|rest| rest.split_once('_'))
        .is_some_and(|(worker, behavior)| number(worker) && number(behavior))
}

/// Whether `a` and `b` lead to one file, or would once created
fn same_file(a: &Path, b: &Path) -> bool {
    let (a, b) = (settled(a), settled(b));
    same_path(&a, &b, &mut Identity::lookup).unwrap_or_else(|_| {
        // the file system does not say whether two names of uncreated files are one, as for
        // letters outside ASCII on a file system that ignores case
        let folded = |p: &Path| p.to_string_lossy().to_lowercase();
        folded(&a) == folded(&b)
    })
}

/// `path` from the root, as the file a writer that makes missing directories puts it at. A `..`
/// after a directory that does not exist is resolved as written, since creating that directory
/// makes a real one
pub fn settled(path: &Path) -> PathBuf {
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut settled = PathBuf::new();
    for part in absolute.components() {
        if part == Component::ParentDir && settled.symlink_metadata().is_err() {
            settled.pop();
        } else {
            settled.push(part);
        }
    }
    settled
}

/// The directory `path` is in
fn parent(path: &Path) -> &Path {
    match path.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn of(files: &[(&str, &Path)]) -> Result<Outputs, OutputClash> {
        let file = |(option, path): &(&str, &Path)| {
            (option.to_string(), OutputPath::File(path.to_path_buf()))
        };
        Outputs::new(files.iter().map(file))
    }

    #[test]
    fn an_output_is_refused_over_an_input_by_any_spelling_of_it() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        fs::create_dir(at("sub")).unwrap();
        fs::write(at("M.tla"), "spec").unwrap();
        fs::write(at("old.json"), "an earlier run's output").unwrap();
        fs::hard_link(at("M.tla"), at("hard.json")).unwrap();
        let mut aliases = vec!["M.tla", "sub/../M.tla", "new/../M.tla", "hard.json"];
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("M.tla", at("link.json")).unwrap();
            std::os::unix::fs::symlink(dir.path(), at("here")).unwrap();
            aliases.extend(["link.json", "here/M.tla"]);
        }
        for alias in aliases {
            let outputs = of(&[("--manifest", &at(alias))]).unwrap();
            let refused = OutputClash::Input {
                option: "--manifest".into(),
                path: at(alias),
                role: InputRole::Spec,
                input: at("M.tla"),
            };
            assert_eq!(
                outputs.spare(InputRole::Spec, &at("M.tla")),
                Err(refused),
                "{alias}"
            );
        }
        for own in ["old.json", "new.json", "sub/M.tla"] {
            let outputs = of(&[("--manifest", &at(own))]).unwrap();
            assert_eq!(
                outputs.spare(InputRole::Spec, &at("M.tla")),
                Ok(()),
                "{own}"
            );
        }
    }

    #[test]
    fn two_outputs_of_one_file_are_refused_before_either_exists() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        fs::create_dir(at("sub")).unwrap();
        let first = at("m.json");
        for second in ["m.json", "sub/../m.json", "new/../m.json"] {
            assert_eq!(
                of(&[("--manifest", &first), ("--emit-lir", &at(second))]),
                Err(OutputClash::Output {
                    first: "--manifest".into(),
                    second: "--emit-lir".into(),
                    path: at(second),
                })
            );
        }
        // TLC writes one format's file once for each place it is named
        of(&[("-dumpTrace json", &first), ("-dumpTrace json", &first)]).unwrap();
        of(&[("--manifest", &first), ("--emit-lir", &at("sub/m.json"))]).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_device_is_never_overwritten() {
        let null = Path::new("/dev/null");
        let outputs = of(&[("--dump-dot", null), ("--dump-trace-json", null)]).unwrap();
        assert_eq!(outputs.spare(InputRole::Cfg, null), Ok(()));
    }

    #[test]
    fn a_new_file_where_a_module_was_looked_for_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        let absent = [at("Naturals.tla"), at("Sequences.tla")];
        let outputs = of(&[("--dump-trace-tla", &at("Sequences.tla"))]).unwrap();
        assert_eq!(
            outputs.hide_none_of(&absent),
            Err(OutputClash::Hides {
                option: "--dump-trace-tla".into(),
                path: at("Sequences.tla"),
            })
        );
        let outputs = of(&[("--dump-trace-tla", &at("Trace.tla"))]).unwrap();
        assert_eq!(outputs.hide_none_of(&absent), Ok(()));
    }

    #[test]
    fn numbered_files_count_as_outputs() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        fs::write(at("M.cfg"), "cfg").unwrap();
        let outputs =
            || Outputs::new([("file=".to_owned(), OutputPath::Numbered(at("walk")))]).unwrap();
        for input in ["walk_0_0", "walk_3_12"] {
            fs::write(at(input), "cfg").unwrap();
            assert!(outputs().spare(InputRole::Cfg, &at(input)).is_err());
        }
        for input in ["M.cfg", "walk_0", "walk_0_", "walk_a_0", "walk_0_0.cfg"] {
            assert_eq!(
                outputs().spare(InputRole::Cfg, &at(input)),
                Ok(()),
                "{input}"
            );
        }
        fs::hard_link(at("M.cfg"), at("walk_7_7")).unwrap();
        assert!(outputs().spare(InputRole::Cfg, &at("M.cfg")).is_err());
        let log = ("-userFile".to_owned(), OutputPath::File(at("walk_1_0")));
        let walks = ("file=".to_owned(), OutputPath::Numbered(at("walk")));
        assert!(Outputs::new([log.clone(), walks.clone()]).is_err());
        assert!(Outputs::new([walks, log]).is_err());
    }
}
