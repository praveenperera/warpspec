//! One lasting reading of a spec's files: which of them may be opened, and what each held
//!
//! A spec's sources are asked for several times: to check it, to list the modules TLC loads and
//! to list the names TLC interns. A [`Snapshot`] looks at each path once and answers from that
//! look ever after, so every answer describes the same text and an input that can be read only
//! once, such as a pipe, is opened once. [`ReadPolicy`] decides whether such an input may be
//! opened at all

use std::cell::{OnceCell, RefCell};
use std::collections::BTreeMap;
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::parser::{self, ParseError};
use crate::sema;
use crate::{Checked, Diagnostic, Library, SourceFile, ast};

/// Whether `path` names a regular file that can be read more than once without draining a
/// pipe or advancing a process-shared file descriptor such as `/dev/stdin`. Links are followed
/// and nothing is opened
pub fn is_rereadable(path: &Path) -> bool {
    if path == Path::new("/dev/stdin")
        || path.starts_with("/dev/fd")
        || path.starts_with("/proc/self/fd")
    {
        return false;
    }
    std::fs::metadata(path).is_ok_and(|m| m.is_file())
}

/// Which files a reader may open
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadPolicy {
    /// Any file, for the one reader an input that can be read only once is meant for
    Any,
    /// Only a file that [`is_rereadable`], for a reader that runs before or beside another
    /// reader of the same input
    RereadableOnly,
}

impl ReadPolicy {
    /// Reads `path` whole, refusing a file this policy excludes before opening it
    pub fn read(self, path: &Path) -> Result<Vec<u8>, ReadError> {
        match self {
            Self::RereadableOnly if !is_rereadable(path) => {
                Err(ReadError::NotRereadable(path.to_path_buf()))
            }
            Self::Any | Self::RereadableOnly => {
                std::fs::read(path).map_err(|source| ReadError::Io {
                    path: path.to_path_buf(),
                    source,
                })
            }
        }
    }
}

/// Why a file was not read
#[derive(Debug)]
pub enum ReadError {
    /// [`ReadPolicy::RereadableOnly`] excludes it, so it was never opened
    NotRereadable(PathBuf),
    /// Opening or reading it failed
    Io { path: PathBuf, source: io::Error },
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotRereadable(path) => write!(
                f,
                "{} is not a regular file, so reading it could take it from a later reader",
                path.display()
            ),
            Self::Io { path, source } => write!(f, "cannot read {}: {source}", path.display()),
        }
    }
}

impl std::error::Error for ReadError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::NotRereadable(_) => None,
            Self::Io { source, .. } => Some(source),
        }
    }
}

/// What a file held when the snapshot read it
#[derive(Debug)]
pub(crate) struct FileText {
    pub(crate) text: Rc<str>,
    /// The file's own bytes, where `text` only stands in for them: they are not UTF-8, or the
    /// root module's were translated
    source: Option<Vec<u8>>,
    parsed: OnceCell<Result<Rc<ast::Module>, ParseError>>,
}

impl FileText {
    /// Decodes malformed UTF-8 to U+FFFD as SANY's reader does, which no token takes, so a bad
    /// byte is a lexical error rather than a missing file
    fn new(bytes: Vec<u8>) -> Self {
        let (text, source) = match String::from_utf8(bytes) {
            Ok(text) => (Rc::from(text), None),
            Err(err) => {
                let bytes = err.into_bytes();
                (Rc::from(String::from_utf8_lossy(&bytes)), Some(bytes))
            }
        };
        Self {
            text,
            source,
            parsed: OnceCell::new(),
        }
    }

    fn bytes(&self) -> &[u8] {
        self.source
            .as_deref()
            .unwrap_or_else(|| self.text.as_bytes())
    }

    /// The file as `text`, which a translator made of it
    fn translated(&self, text: String) -> Self {
        Self {
            text: Rc::from(text),
            source: Some(self.bytes().to_vec()),
            parsed: OnceCell::new(),
        }
    }

    /// The file's outermost module, parsed on the first call
    pub(crate) fn parse(&self) -> Result<Rc<ast::Module>, ParseError> {
        self.parsed
            .get_or_init(|| parser::parse_tree(&self.text).map(|parsed| Rc::new(parsed.module)))
            .clone()
    }
}

/// What the snapshot found at a path the one time it looked
#[derive(Clone, Debug)]
pub(crate) enum Probe {
    Absent,
    Unreadable(Rc<ReadError>),
    File(Rc<FileText>),
}

/// How a snapshot answers for a path it has not looked at
#[derive(Clone, Copy, Debug)]
enum Unseen {
    /// From the file system
    Read(ReadPolicy),
    /// As absent, since another snapshot listed every path that matters
    Absent,
}

/// A spec's files as they were when first looked at
#[derive(Debug)]
pub struct Snapshot {
    root: PathBuf,
    unseen: Unseen,
    probes: RefCell<BTreeMap<PathBuf, Probe>>,
}

impl Snapshot {
    /// A snapshot of the spec whose root module is in `root`, which reads each file as it is
    /// first needed and only as `policy` allows
    pub fn new(root: &Path, policy: ReadPolicy) -> Self {
        Self {
            root: root.to_path_buf(),
            unseen: Unseen::Read(policy),
            probes: RefCell::default(),
        }
    }

    /// The snapshot an earlier one of `root` recorded in `files`, its [`Snapshot::files`], which
    /// never touches the file system
    pub fn recorded<'f>(
        root: &Path,
        files: impl IntoIterator<Item = (&'f Path, &'f [u8])>,
    ) -> Self {
        let probes = files
            .into_iter()
            .map(|(path, bytes)| {
                let file = FileText::new(bytes.to_vec());
                (path.to_path_buf(), Probe::File(Rc::new(file)))
            })
            .collect();
        Self {
            root: root.to_path_buf(),
            unseen: Unseen::Absent,
            probes: RefCell::new(probes),
        }
    }

    /// The root module's file
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Puts `translate`'s text of the root module in its place, so every later answer is about the
    /// translation, read by the same loader as any module. [`Self::files`] still gives the
    /// file's own bytes. A root that cannot be read is left for the loader to report
    pub fn translate_root<E>(
        &mut self,
        translate: impl FnOnce(&str) -> Result<String, E>,
    ) -> Result<(), E> {
        if let Probe::File(file) = self.probe(&self.root) {
            let translated = file.translated(translate(&file.text)?);
            let probe = Probe::File(Rc::new(translated));
            self.probes.get_mut().insert(self.root.clone(), probe);
        }
        Ok(())
    }

    /// What `path` holds, looked up on the first call and remembered
    pub(crate) fn probe(&self, path: &Path) -> Probe {
        if let Some(probe) = self.probes.borrow().get(path) {
            return probe.clone();
        }
        let probe = match self.unseen {
            Unseen::Read(policy) if path.exists() => match policy.read(path) {
                Ok(bytes) => Probe::File(Rc::new(FileText::new(bytes))),
                Err(err) => Probe::Unreadable(Rc::new(err)),
            },
            Unseen::Read(_) | Unseen::Absent => Probe::Absent,
        };
        self.probes
            .borrow_mut()
            .insert(path.to_path_buf(), probe.clone());
        probe
    }

    /// Parses and checks the root module and every module it extends or instantiates
    pub fn check(&self, library: &Library) -> Checked {
        sema::check(self, library)
    }

    /// Looks at every file the spec's imports lead to, past those that are missing or do not
    /// parse, where [`Self::check`] stops at the first. [`Self::files`] then gives them all
    pub fn probe_imports(&self, library: &Library) {
        sema::load::probe_imports(self, library);
    }

    /// The modules TLC loads for the spec as it processes the cfg, in the order SANY analyzes
    /// them: those the root module reaches and, with `generate_spec_te`, `_TLCTrace` and the
    /// modules it reaches, which TLC loads to write a trace (`-noGenerateSpecTE`, `-noTE`,
    /// `-tool` and `-continue` turn that off). A module loaded only beside the root, such as
    /// the generated `_POSSIBLE` module's, is not among them. A spec that does not load gives
    /// the loader's diagnostics
    pub fn tlc_loaded_modules(
        &self,
        library: &Library,
        generate_spec_te: bool,
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let files = self.tlc_files(library, generate_spec_te)?;
        Ok(files.iter().map(|f| f.name.to_string()).collect())
    }

    /// The names TLC interns for the spec, in the order it interns them, which is the order it
    /// sorts strings and model values in, and so a record's fields. SANY's built-in operators'
    /// names come first, then the operator symbols its parser knows. Then come the tokens of
    /// each file, identifiers, keywords, operator symbols, numbers and punctuation alike, in
    /// the order SANY parses the files; with `generate_spec_te`, TLC loads `_TLCTrace` and the
    /// modules it extends as though the root module extended it last. Then comes the name SANY
    /// gives a LAMBDA as its semantic pass starts, and then the string values of each file as
    /// that pass creates them, dependencies first and the root module last. TLC's Java record
    /// keys follow, keeping any earlier ranks from the spec. Comments and text outside a file's
    /// modules are skipped, and a name is listed at each use. A spec that does not load has no
    /// such order and gives the loader's diagnostics
    pub fn tlc_interned_names(
        &self,
        library: &Library,
        generate_spec_te: bool,
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        self.tlc_files(library, generate_spec_te)
            .map(|files| crate::interned_names(&files))
    }

    fn tlc_files(
        &self,
        library: &Library,
        generate_spec_te: bool,
    ) -> Result<Vec<SourceFile>, Vec<Diagnostic>> {
        sema::load::load_for_tlc(self, library, generate_spec_te)
    }

    /// Every file read so far and its exact bytes, in path order
    pub fn files(&self) -> Vec<(PathBuf, Vec<u8>)> {
        self.probes
            .borrow()
            .iter()
            .filter_map(|(path, probe)| match probe {
                Probe::File(file) => Some((path.clone(), file.bytes().to_vec())),
                Probe::Absent | Probe::Unreadable(_) => None,
            })
            .collect()
    }

    /// Every path looked at so far where there was no file, in path order: one that appears
    /// later could shadow a module found further along the search path
    pub fn absent(&self) -> Vec<PathBuf> {
        self.probes
            .borrow()
            .iter()
            .filter_map(|(path, probe)| match probe {
                Probe::Absent => Some(path.clone()),
                Probe::Unreadable(_) | Probe::File(_) => None,
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Duration;

    /// A fresh directory holding `files` (module name, body)
    fn spec(case: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("warpspec-snapshot-{case}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (name, body) in files {
            let text = format!("---- MODULE {name} ----\n{body}\n====\n");
            std::fs::write(dir.join(format!("{name}.tla")), text).unwrap();
        }
        dir
    }

    /// `run`'s answer, failing where it waits, as opening a pipe nothing writes does
    #[cfg(unix)]
    fn without_waiting<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || tx.send(run()));
        rx.recv_timeout(Duration::from_secs(20))
            .expect("opened a file that is not rereadable")
    }

    #[cfg(unix)]
    #[test]
    fn rereadable_only_refuses_a_pipe_before_opening_it() {
        let dir = spec("pipe", &[("Root", "EXTENDS Dep\nx == y")]);
        let pipe = dir.join("Pipe.tla");
        let made = std::process::Command::new("mkfifo")
            .arg(&pipe)
            .status()
            .unwrap();
        assert!(made.success());
        std::os::unix::fs::symlink(&pipe, dir.join("Dep.tla")).unwrap();
        for path in [pipe.clone(), dir.join("Dep.tla"), dir.clone()] {
            assert!(!is_rereadable(&path));
            let read = without_waiting(move || ReadPolicy::RereadableOnly.read(&path));
            assert!(matches!(read, Err(ReadError::NotRereadable(_))), "{read:?}");
        }
        // an imported pipe is refused as the root is, and named
        for (root, named) in [(dir.join("Root.tla"), "Dep.tla"), (pipe, "Pipe.tla")] {
            let message = without_waiting(move || {
                let checked =
                    Snapshot::new(&root, ReadPolicy::RereadableOnly).check(&Library::default());
                assert!(checked.sources().is_empty());
                checked.errors()[0].to_string()
            });
            assert!(message.contains(named), "{message}");
            assert!(message.contains("is not a regular file"), "{message}");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_descriptor_path_is_never_rereadable() {
        for path in ["/dev/stdin", "/dev/fd/0", "/proc/self/fd/0"] {
            assert!(!is_rereadable(Path::new(path)), "{path}");
        }
    }

    #[test]
    fn every_answer_describes_the_text_first_read() {
        let files = [("Root", "EXTENDS Dep\nx == \"b\""), ("Dep", "y == \"a\"")];
        let dir = spec("lasting", &files);
        let (root, dep) = (dir.join("Root.tla"), dir.join("Dep.tla"));
        let library = Library::default();
        let whole = crate::tlc_interned_names(&root, &library).unwrap();
        let at = |names: &[String], name: &str| names.iter().position(|n| n == name);
        assert!(at(&whole, "a").unwrap() < at(&whole, "b").unwrap());

        let edits: [fn(&Path); 3] = [
            |dep| std::fs::remove_file(dep).unwrap(),
            |dep| std::fs::write(dep, "---- MODULE Dep ----\ny == \"b\"\n====\n").unwrap(),
            |dep| std::fs::write(dep, "not a module").unwrap(),
        ];
        for edit in edits {
            let _ = spec("lasting", &files);
            let snapshot = Snapshot::new(&root, ReadPolicy::Any);
            assert!(snapshot.check(&library).accepted());
            edit(&dep);
            assert_eq!(snapshot.tlc_interned_names(&library, true).unwrap(), whole);
            assert_eq!(
                snapshot.tlc_loaded_modules(&library, false).unwrap(),
                ["Dep", "Root"]
            );
        }

        // a module that was absent stays absent, and a spec that does not load has no names
        std::fs::remove_file(&dep).unwrap();
        let snapshot = Snapshot::new(&root, ReadPolicy::Any);
        assert!(!snapshot.check(&library).accepted());
        assert_eq!(snapshot.absent(), std::slice::from_ref(&dep));
        let _ = spec("lasting", &files);
        let errors = snapshot.tlc_interned_names(&library, true).unwrap_err();
        assert!(errors[0].message.contains("module Dep"), "{errors:?}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_recorded_snapshot_answers_without_the_files() {
        let dir = spec("recorded", &[("Root", "EXTENDS Dep"), ("Dep", "y == 1")]);
        let root = dir.join("Root.tla");
        let library = Library::default();
        let snapshot = Snapshot::new(&root, ReadPolicy::Any);
        let names = snapshot.tlc_interned_names(&library, true).unwrap();
        let files = snapshot.files();
        assert_eq!(files.len(), 2);
        std::fs::remove_dir_all(dir).unwrap();
        let recorded = Snapshot::recorded(
            &root,
            files
                .iter()
                .map(|(path, bytes)| (path.as_path(), bytes.as_slice())),
        );
        assert!(recorded.check(&library).accepted());
        assert_eq!(recorded.tlc_interned_names(&library, true).unwrap(), names);
    }

    /// The loader reads a translated root as it reads the file pcal.trans writes, and the
    /// snapshot still records the file the translation came from
    #[test]
    fn a_translated_root_loads_as_the_file_pcal_trans_writes() {
        let fixtures =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../pcal/tests/fixtures/FairAlgorithm.tla");
        let source = std::fs::read_to_string(&fixtures).unwrap();
        let expected = fixtures.with_file_name("expected/FairAlgorithm.tla");
        let translation = std::fs::read_to_string(&expected).unwrap();
        let library = Library::default();

        let mut snapshot = Snapshot::new(&fixtures, ReadPolicy::Any);
        snapshot
            .translate_root(|text| {
                assert_eq!(text, source);
                Ok::<_, String>(translation.clone())
            })
            .unwrap();
        let translated = snapshot.check(&library);
        let written = Snapshot::new(&expected, ReadPolicy::Any).check(&library);
        assert!(translated.accepted(), "{:?}", translated.errors());
        assert!(written.accepted(), "{:?}", written.errors());
        let texts = |checked: &Checked| -> Vec<(String, String)> {
            let files = checked.sources().iter();
            files
                .map(|f| (f.name.to_string(), f.text.to_string()))
                .collect()
        };
        assert_eq!(texts(&translated), texts(&written));
        assert_eq!(
            snapshot.tlc_interned_names(&library, true).unwrap(),
            Snapshot::new(&expected, ReadPolicy::Any)
                .tlc_interned_names(&library, true)
                .unwrap()
        );
        assert_eq!(snapshot.files(), [(fixtures, source.into_bytes())]);
    }

    #[test]
    fn a_root_that_is_not_translated_keeps_its_text() {
        let dir = spec("untranslated", &[("Root", "x == 1")]);
        let root = dir.join("Root.tla");
        let mut snapshot = Snapshot::new(&root, ReadPolicy::Any);
        assert_eq!(snapshot.translate_root(|_| Err("refused")), Err("refused"));
        assert!(snapshot.check(&Library::default()).accepted());

        // a missing root is the loader's to report
        let mut missing = Snapshot::new(&dir.join("Missing.tla"), ReadPolicy::Any);
        let untouched = missing
            .translate_root(|_| -> Result<String, ()> { panic!("there is no text to translate") });
        assert_eq!(untouched, Ok(()));
        let checked = missing.check(&Library::default());
        assert!(checked.errors()[0].message.contains("Missing"));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A malformed cfg is found before the spec's files are looked at, so a run with both faults
    /// reports the cfg's
    #[test]
    fn a_malformed_cfg_is_reported_without_looking_for_the_spec() {
        let snapshot = Snapshot::new(Path::new("/no/such/Spec.tla"), ReadPolicy::Any);
        let error = crate::cfg::parse("Spec.cfg", "INIT Init\nNEXT = Next\n").unwrap_err();
        assert!(error.to_string().contains("Spec.cfg"), "{error}");
        assert!(snapshot.absent().is_empty());

        assert!(!snapshot.check(&Library::default()).accepted());
        assert_eq!(snapshot.absent(), [snapshot.root()]);
    }
}
