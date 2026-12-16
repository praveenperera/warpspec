//! A module other than the root sees its LOCAL definitions alone, and so the definitions a
//! LOCAL INSTANCE brings it, so another module may define the same name otherwise (`Bags`'
//! `LOCAL Sum` beside a spec's own `Sum`, or `SetToSeqs` of a `LOCAL INSTANCE SequencesExt`
//! beside a spec's own `SetToSeqs`). The loaded modules share one namespace, so such a
//! definition is renamed apart, with each use in its module, once the module's INSTANCEs are
//! expanded and before another module's INSTANCE copies it

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_syntax::lower::{self, Decl, Def, Module};

use super::{is_standard_op, is_symbol, mentions};

/// The name a LOCAL definition `x` of module `owner` takes apart from the other definitions
/// of `x`; no TLA+ source can write it, as `__local_` is no module name's prefix of `x`'s
pub(super) fn local_name(x: &str, owner: &str) -> String {
    format!("{x}__local_{owner}")
}

/// What decides whether a module's LOCAL definition clashes with another module's: every
/// definition and declaration of the modules the spec loads, before INSTANCEs copy them
pub(super) struct Clashes<'s> {
    root: &'s str,
    /// Each name's definitions, with the module that writes each
    defs: HashMap<&'s str, Vec<(&'s str, &'s Def)>>,
    /// The names some module declares a constant or variable
    declared: HashSet<&'s str>,
}

impl<'s> Clashes<'s> {
    /// The definitions and declarations of `sources`, whose root module is `root`
    pub(super) fn of(sources: &'s HashMap<String, Result<Module, String>>, root: &'s str) -> Self {
        let mut defs: HashMap<&str, Vec<(&str, &Def)>> = HashMap::new();
        let mut declared = HashSet::new();
        for (name, m) in sources {
            let Ok(m) = m else { continue };
            for d in &m.defs {
                defs.entry(d.name.as_str())
                    .or_default()
                    .push((name.as_str(), d));
            }
            declared.extend(m.constants.iter().chain(&m.variables).map(String::as_str));
        }
        Clashes {
            root,
            defs,
            declared,
        }
    }

    /// Whether a module other than `origin` defines `x` otherwise than `origin` does
    fn clashes(&self, origin: &str, x: &str) -> bool {
        let Some(ds) = self.defs.get(x) else {
            return false;
        };
        let mine = ds.iter().find(|(o, _)| *o == origin).map(|(_, d)| *d);
        ds.iter()
            .any(|(o, d)| *o != origin && mine.is_none_or(|m| *m != **d))
    }

    /// Whether `x` is left in the shared namespace whatever it clashes with: a declared name,
    /// an operator symbol, or a standard operator the interpreter computes natively by its
    /// name. A definition TLC computes in Java is renamed with the rest, as the loader binds
    /// its Java by the module and name it is written with
    fn kept(&self, x: &str) -> bool {
        self.declared.contains(x) || is_symbol(x) || is_standard_op(x)
    }
}

/// Renames apart each definition module `m`, not the root, sees alone, that another loaded
/// module defines differently: its LOCAL definitions, and those `imported` names, which its
/// bare LOCAL INSTANCEs copied in. `m`'s INSTANCEs are expanded already, so the copies'
/// bodies are renamed with its own. A rename is skipped, leaving the clash to be refused where
/// it is evaluated, for a name [`Clashes::kept`] keeps, when a module nested in `m` reads it,
/// or when a binder in `m` takes the name or the new one. Records each new name in `renamed`,
/// with the module and name it was written as
pub(super) fn rename_local_clashes(
    m: &mut Module,
    imported: &[String],
    clashes: &Clashes<'_>,
    renamed: &mut HashMap<String, (String, String)>,
) {
    if m.name == clashes.root {
        return;
    }
    let own = m.decls.iter().filter_map(|d| match d {
        Decl::Sym {
            name,
            local: true,
            var: false,
        } => Some((name.clone(), (m.name.clone(), name.clone()))),
        _ => None,
    });
    // a copy keeps the name it has where it is written, so its origin tells where that is
    let copies = imported.iter().filter_map(|x| {
        let origin = m.origins.get(x)?;
        (origin.1 == *x).then(|| (x.clone(), origin.clone()))
    });
    let todo: Vec<(String, (String, String))> = own
        .chain(copies)
        .filter(|(x, (om, _))| {
            m.defs.iter().any(|d| d.name == *x)
                && clashes.clashes(om, x)
                && !clashes.kept(x)
                && !nested_reads(m, x)
        })
        .collect();
    for (x, origin) in todo {
        let y = local_name(&x, &m.name);
        if let Some(out) = rename_module(m, &x, &y) {
            *m = out;
            renamed.insert(y, (m.name.clone(), origin.1));
        }
    }
}

/// Whether a module nested in `m` names `x`, which there means `m`'s definition
fn nested_reads(m: &Module, x: &str) -> bool {
    let mut inner: Vec<&Module> = m.inner.iter().collect();
    while let Some(n) = inner.pop() {
        if n.defs.iter().any(|d| mentions(&d.body, x))
            || n.assumes.iter().any(|a| mentions(&a.expr, x))
            || n.instances
                .iter()
                .any(|i| i.subs.iter().any(|(_, e)| mentions(e, x)))
        {
            return true;
        }
        inner.extend(&n.inner);
    }
    false
}

/// `m` with its definition `x` named `y` and every use of `x` in it renamed, or none where a
/// binder of either name would change what a use names
fn rename_module(m: &Module, x: &str, y: &str) -> Option<Module> {
    let mut out = m.clone();
    let mut defs = Vec::with_capacity(m.defs.len());
    for d in &m.defs {
        if d.params.iter().any(|p| p == x || p == y) || d.name == y {
            return None;
        }
        defs.push(Arc::new(Def {
            name: if d.name == x {
                y.to_string()
            } else {
                d.name.clone()
            },
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: lower::rename(&d.body, x, y).ok()?,
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        }));
    }
    out.defs = defs;
    for a in &mut out.assumes {
        a.expr = lower::rename(&a.expr, x, y).ok()?;
    }
    for i in &mut out.instances {
        if i.params.iter().any(|(p, _)| p == x || p == y) {
            return None;
        }
        for (_, e) in &mut i.subs {
            *e = lower::rename(e, x, y).ok()?;
        }
    }
    if let Some(r) = out.body_ranges.remove(x) {
        out.body_ranges.insert(y.to_string(), r);
    }
    if let Some(o) = out.origins.remove(x) {
        out.origins.insert(y.to_string(), o);
    }
    if let Some(by) = out.copied_by.remove(x) {
        out.copied_by.insert(y.to_string(), by);
    }
    if out.named_copies.remove(x) {
        out.named_copies.insert(y.to_string());
    }
    if let Some(w) = out.wrapped_by.remove(x) {
        out.wrapped_by.insert(y.to_string(), w);
    }
    for r in &mut out.internal_refs {
        if r.def == x {
            r.def = y.to_string();
        }
        if r.names == x {
            r.names = y.to_string();
        }
    }
    Some(out)
}
