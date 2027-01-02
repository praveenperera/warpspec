//! Where the spec's own modules hold the names a GPU blocker is about

use std::path::{Path, PathBuf, absolute};
use warpspec_interp::{self as interp, SourceDeps};
use warpspec_lir::{Blocker, gpu::Location};
use warpspec_syntax::Checked;
use warpspec_syntax::ast::{Def, ExprKind, Ident, Module, PathKind, Unit};

/// What `blocker` says, with its place in the spec
pub(super) fn placed(blocker: &Blocker) -> String {
    let reason = &blocker.reason;
    match &blocker.location {
        Some(at) => {
            let file = Path::new(&at.file);
            let file = file.file_name().unwrap_or(file.as_os_str());
            format!("{reason} ({}:{}:{})", file.display(), at.line, at.column)
        }
        None => reason.clone(),
    }
}

/// The path from the filesystem's root, or as given where the current directory has none
pub(super) fn shown(path: &Path) -> String {
    absolute(path)
        .unwrap_or_else(|_| path.to_owned())
        .display()
        .to_string()
}

/// Where the spec's own modules declare, define and use names, read from their syntax
pub(super) struct Places {
    checked: Checked,
}

impl Places {
    /// The places in the sources startup loaded, which `deps` holds, without reading them again
    pub(super) fn of(spec: &Path, deps: &SourceDeps, options: &interp::Options) -> Self {
        Self {
            checked: deps.snapshot(spec).check(&options.library()),
        }
    }

    /// Each module of the spec's own files, the root's first and the others as SANY parsed them
    fn modules(&self) -> Vec<(PathBuf, &Module)> {
        fn nested<'m>(path: &Path, module: &'m Module, found: &mut Vec<(PathBuf, &'m Module)>) {
            found.push((path.to_owned(), module));
            for unit in &module.units {
                if let Unit::Module(inner) = unit {
                    nested(path, inner, found);
                }
            }
        }
        let mut files: Vec<_> = self
            .checked
            .sources()
            .iter()
            .filter(|file| !file.standard)
            .filter_map(|file| Some((file.parsed, file.path.as_ref()?, &file.module)))
            .collect();
        files.sort_by_key(|(parsed, ..)| *parsed);
        let mut found = Vec::new();
        for (_, path, module) in files {
            nested(path, module, &mut found);
        }
        found
    }

    pub(super) fn variable(&self, name: &str) -> Option<Location> {
        self.modules().iter().find_map(|(path, module)| {
            module
                .units
                .iter()
                .filter_map(|unit| match unit {
                    Unit::Variables { names, .. } => Some(names),
                    _ => None,
                })
                .flatten()
                .find(|declared| *declared.name == *name)
                .map(|declared| at(path, declared))
        })
    }

    pub(super) fn definition(&self, name: &str) -> Option<Location> {
        let name = unqualified(name);
        self.modules().iter().find_map(|(path, module)| {
            definitions(module)
                .find(|def| *def.name.name == *name)
                .map(|def| at(path, &def.name))
        })
    }

    /// The first use of `operator` in the definitions `within`, else its first use in the spec's
    /// modules, else the first use of the library definition that applies it
    pub(super) fn call(&self, operator: &str, within: &[&str]) -> Option<Location> {
        let modules = self.modules();
        let first = |sought: &dyn Fn(&str) -> bool, inside: &dyn Fn(&str) -> bool| {
            modules.iter().find_map(|(path, module)| {
                definitions(module)
                    .filter(|def| inside(&def.name.name))
                    .find_map(|def| first_use(def, sought))
                    .map(|used| at(path, &used))
            })
        };
        let within: Vec<&str> = within.iter().map(|name| unqualified(name)).collect();
        let is_operator = |name: &str| name == operator;
        let applies_it = |name: &str| within.contains(&name);
        first(&is_operator, &applies_it)
            .or_else(|| first(&is_operator, &|_| true))
            .or_else(|| first(&applies_it, &|_| true))
    }
}

/// The name an instance's definition `I!J!Op` has in its own module
fn unqualified(name: &str) -> &str {
    name.rsplit('!').next().unwrap_or(name)
}

fn definitions(module: &Module) -> impl Iterator<Item = &Def> {
    module.units.iter().filter_map(|unit| match unit {
        Unit::Def(def) => Some(def),
        _ => None,
    })
}

/// The first name in `def` that `sought` accepts, in reading order
fn first_use(def: &Def, sought: &dyn Fn(&str) -> bool) -> Option<Ident> {
    let mut first: Option<Ident> = None;
    def.each_expr(&mut |e| {
        if let ExprKind::Name(id) = &e.kind
            && let PathKind::Name(ident) = &id.last().kind
            && sought(&ident.name)
        {
            let place = |i: &Ident| (i.range.begin_line, i.range.begin_col);
            if first.as_ref().is_none_or(|f| place(ident) < place(f)) {
                first = Some(ident.clone());
            }
        }
    });
    first
}

fn at(path: &Path, ident: &Ident) -> Location {
    Location {
        file: shown(path),
        line: ident.range.begin_line,
        column: ident.range.begin_col,
    }
}
