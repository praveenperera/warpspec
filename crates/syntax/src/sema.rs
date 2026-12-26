//! The semantic layer: SANY's `tla2sany.semantic` port
//!
//! [`check`] loads a spec's files ([`load`]), generates each module's semantic graph the way
//! SANY's `Generator` does ([`generate`]), level-checks each module while no error has been
//! found ([`level`]), and renders the root module for the parity harness ([`crate::dump`])

pub mod generate;
pub mod graph;
pub mod level;
pub mod load;

use std::path::Path;
use std::sync::OnceLock;

use crate::diag::{Diagnostic, Phase};
use crate::{Checked, Library};
use graph::{Graph, Loc};

/// SANY's `Errors`: the errors and warnings found so far; warnings do not reject a spec
#[derive(Debug, Default)]
pub struct Report {
    /// The errors, in the order found
    pub errors: Vec<Diagnostic>,
    /// The warnings, in the order found
    pub warnings: Vec<Diagnostic>,
}

impl Report {
    /// Records an error at `loc`, or in `module` when the node has no location; like SANY's
    /// `Errors.addMessage`, a message already recorded at the same place is dropped
    pub fn error(&mut self, phase: Phase, module: &str, loc: Option<&Loc>, message: String) {
        push_new(&mut self.errors, diagnostic(phase, module, loc, message));
    }

    /// Records a warning, dropping a repeat as [`Report::error`] does
    pub fn warning(&mut self, phase: Phase, module: &str, loc: Option<&Loc>, message: String) {
        push_new(&mut self.warnings, diagnostic(phase, module, loc, message));
    }

    /// SANY's `isSuccess`: no errors so far
    pub fn is_success(&self) -> bool {
        self.errors.is_empty()
    }
}

fn push_new(list: &mut Vec<Diagnostic>, diagnostic: Diagnostic) {
    if !list.contains(&diagnostic) {
        list.push(diagnostic);
    }
}

fn diagnostic(phase: Phase, module: &str, loc: Option<&Loc>, message: String) -> Diagnostic {
    match loc {
        Some(loc) => Diagnostic::new(phase, loc.module.to_string(), Some(loc.range), message),
        None => Diagnostic::new(phase, module.to_owned(), None, message),
    }
}

/// Loads, generates and level-checks the spec rooted at `path`, as SANY's
/// `frontEndSemanticAnalysis` does
pub fn check(path: &Path, library: &Library) -> Checked {
    let root = path
        .file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default();
    let (files, absent_files) = match load::load(path, library) {
        Ok(loaded) => loaded,
        Err(errors) => {
            return Checked {
                root,
                diagnostics: errors,
                warnings: Vec::new(),
                dump: OnceLock::new(),
                sources: Vec::new(),
                absent_files: Vec::new(),
                resolved: None,
            };
        }
    };
    let mut graph = Graph::default();
    let mut report = Report::default();
    let mut table = generate::ModuleTable::new(&mut graph);
    level::install_builtin_levels(&mut graph);
    let mut modules = Vec::new();
    // like SANY, every module is generated even after one has errors, and only an aborted
    // module stops the pass; level checking runs while no error has been found
    for file in &files {
        let Some(module) = generate::generate(&mut graph, &mut table, file, &mut report) else {
            break;
        };
        modules.push(module);
        if report.is_success() {
            level::check_module(&mut graph, module, &mut report);
        }
    }
    // a location names the outermost module of its file, as SANY records it
    for d in report.errors.iter_mut().chain(&mut report.warnings) {
        d.file = files
            .iter()
            .find(|f| *f.name == *d.module)
            .and_then(|f| f.path.clone());
    }
    let accepted = report.is_success();
    Checked {
        root,
        diagnostics: report.errors,
        warnings: report.warnings,
        dump: OnceLock::new(),
        sources: files,
        absent_files,
        resolved: accepted.then_some((graph, modules)),
    }
}
