//! A module other than the root sees its LOCAL definitions alone, and so the definitions a
//! LOCAL INSTANCE brings it, so another module may define the same name otherwise (`Bags`'
//! `LOCAL Sum` beside a spec's own `Sum`, or `SetToSeqs` of a `LOCAL INSTANCE SequencesExt`
//! beside a spec's own `SetToSeqs`). The loaded modules share one namespace, so such a
//! definition is renamed apart, with each use in its module, once the module's INSTANCEs are
//! expanded and before another module's INSTANCE copies it. A module nested in it reads the
//! definition by its new name too, wherever it is instantiated
//!
//! A module only a `-postCondition` loads is apart from the spec the same way: neither sees
//! the other's names. What such a module exports is renamed too where it clashes, with each
//! use in the other modules the option loads

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::binding::InitialBindings;
use warpspec_syntax::lower::{self, Ast, Decl, Def, Module, Name};
use warpspec_syntax::resolved::SymbolKind;

use super::{L, Scoping, is_standard_op, is_symbol, mentions, unsupported};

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
    defs: HashMap<&'s str, HashSet<&'s str>>,
    /// The names some module declares a constant or variable
    declared: HashSet<&'s str>,
    /// The modules apart from the spec
    apart: Vec<&'s Module>,
    /// The modules one of those instantiates, whose copies keep the names they export
    instantiated: HashSet<&'s str>,
}

impl<'s> Clashes<'s> {
    /// The definitions and declarations of `sources`, whose root module is `root` and of which
    /// the spec does not see the modules named in `apart`
    pub(super) fn of(
        sources: &'s HashMap<String, Result<Module, String>>,
        root: &'s str,
        apart: &HashSet<String>,
    ) -> Self {
        let mut defs: HashMap<&str, HashSet<&str>> = HashMap::new();
        let mut declared = HashSet::new();
        for (name, m) in sources {
            let Ok(m) = m else { continue };
            for d in &m.defs {
                defs.entry(d.name.as_str())
                    .or_default()
                    .insert(name.as_str());
            }
            declared.extend(m.constants.iter().chain(&m.variables).map(String::as_str));
        }
        let mut apart: Vec<&Module> = apart
            .iter()
            .filter_map(|m| sources.get(m)?.as_ref().ok())
            .collect();
        apart.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        let mut instantiated = HashSet::new();
        for m in &apart {
            instantiated.extend(m.instances.iter().map(|i| i.module.as_str()));
            for d in &m.defs {
                let_instances(&d.body, &mut instantiated);
            }
        }
        Clashes {
            root,
            defs,
            declared,
            apart,
            instantiated,
        }
    }

    /// Whether what `module` exports is renamed where it clashes
    fn renames_exports(&self, module: &str) -> bool {
        self.apart.iter().any(|m| m.name == module) && !self.instantiated.contains(module)
    }

    /// Equal bodies can read different declarations or run separate startup effects. Every
    /// other module may read a standard operator, which no loaded module defines
    fn clashes(&self, origin: &str, x: &str) -> bool {
        is_standard_op(x)
            || self.declared.contains(x)
            || self
                .defs
                .get(x)
                .is_some_and(|owners| owners.iter().any(|&m| m != origin))
    }

    /// Only synthetic symbols have fixed spellings
    fn kept(x: &str) -> bool {
        is_symbol(x) && lower::spelling(x).is_none()
    }
}

/// The modules a `LET I == INSTANCE M` in `a` names
fn let_instances<'a>(a: &'a Ast, out: &mut HashSet<&'a str>) {
    if let Ast::LetInstance(inst, _) = a {
        out.insert(&inst.module);
    }
    for c in lower::children(a) {
        let_instances(c, out);
    }
}

/// Renames apart each definition module `m`, not the root, sees alone, that another loaded
/// module also defines: its LOCAL definitions, and those `imported` names, which its
/// bare LOCAL INSTANCEs copied in. `m`'s INSTANCEs are expanded already, so the copies'
/// bodies are renamed with its own. A private definition and a declaration in a different
/// module have separate identities even when their names match. Keep the original owner
/// for binding every renamed occurrence
///
/// A definition is renamed only where `m` and every module nested in it that reads it can all
/// take the new name, and each of those reads it by that name once it is loaded
pub(super) fn rename_local_clashes(
    m: &mut Module,
    imported: &[String],
    clashes: &Clashes<'_>,
    plan: &InitialBindings,
    scoping: &mut Scoping,
) -> L<()> {
    for (x, y) in scoping.nested.get(&m.name).into_iter().flatten() {
        // only what an INSTANCE copied in could stop a name that renamed cleanly as written
        *m = (!m.defs.iter().any(|d| d.name == *x))
            .then(|| rename_module(m, x, y, plan))
            .flatten()
            .ok_or_else(|| {
                unsupported(format!(
                    "{x}, which {} reads from another module that keeps it apart, beside a name {} copies in",
                    m.name, m.name
                ))
            })?;
    }
    if m.name == clashes.root {
        return Ok(());
    }
    let exports = clashes.renames_exports(&m.name);
    let own = m.decls.iter().filter_map(|d| match d {
        Decl::Sym {
            name,
            local,
            var: false,
        } if *local || exports => Some(name),
        _ => None,
    });
    // a copy keeps the name it has where it is written, so its origin tells where that is
    let copies = imported
        .iter()
        .filter(|x| m.origins.get(*x).is_some_and(|(_, n)| n == *x));
    let todo: Vec<_> = own
        .chain(copies)
        .filter(|x| {
            m.defs.iter().any(|d| d.name == **x)
                // a LOCAL INSTANCE owns a declaration apart from its source
                && clashes.clashes(&m.name, x)
                && !Clashes::kept(x)
        })
        .cloned()
        .collect();
    for x in todo {
        let y = local_name(&x, &m.name);
        let mut readers = nested_readers(m, &x, plan);
        if exports && let Some(own) = plan.symbol(&m.name, &x) {
            readers.extend(clashes.apart.iter().filter(|n| {
                n.name != m.name
                    && plan
                        .symbol(&n.name, &x)
                        .is_some_and(|s| s.key() == own.key())
            }));
        }
        let (Some(out), true) = (
            rename_module(m, &x, &y, plan),
            readers
                .iter()
                .all(|n| rename_module(n, &x, &y, plan).is_some()),
        ) else {
            continue;
        };
        for n in readers {
            let names = scoping.nested.entry(n.name.clone()).or_default();
            // a module extended and instantiated loads more than once
            if !names.iter().any(|(_, new)| *new == y) {
                names.push((x.clone(), y.clone()));
            }
        }
        *m = out;
        scoping.renamed.insert(y, (m.name.clone(), x));
    }
    Ok(())
}

/// The modules nested in `m`, at any depth, whose scope gives `x` the declaration `m`'s does,
/// rather than one of their own or none, as for a module written before it
fn nested_readers<'m>(m: &'m Module, x: &str, plan: &InitialBindings) -> Vec<&'m Module> {
    let Some(own) = plan.symbol(&m.name, x) else {
        return Vec::new();
    };
    let mut readers = Vec::new();
    let mut inner: Vec<&Module> = m.inner.iter().collect();
    while let Some(n) = inner.pop() {
        if plan
            .symbol(&n.name, x)
            .is_some_and(|s| s.key() == own.key())
        {
            readers.push(n);
        }
        inner.extend(&n.inner);
    }
    readers
}

/// `a` with each `LET I == INSTANCE M` that leaves `M`'s constant or variable `x` to the
/// definition `x` around it written `WITH x <- x`, so a rename of the definition reaches it
fn explicit_instances(a: &Ast, x: &str, plan: &InitialBindings) -> Ast {
    let mut out = lower::map_children(a, &mut |c| explicit_instances(c, x, plan));
    if let Ast::LetInstance(inst, _) = &mut out
        && !inst.subs.iter().any(|(n, _)| n == x)
        && plan
            .symbol(&inst.module, x)
            .is_some_and(|s| matches!(s.kind(), SymbolKind::Constant | SymbolKind::Variable))
    {
        inst.subs.push((x.to_string(), Ast::Ident(Name::new(x))));
    }
    out
}

/// `a` with every free use of `x` renamed to `y`, preserving each occurrence's original written
/// spelling while refusing a binder that would capture `x` or `y`
fn rename_preserving_written(a: &Ast, x: &str, y: &str) -> Result<Ast, String> {
    let named = |n: &str| n == x || n == y;
    let shadows = match a {
        Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
            bs.iter().any(|b| b.names.iter().any(|n| named(n)))
        }
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => b.names.iter().any(|n| named(n)),
        Ast::Lambda(ps, _) => ps.iter().any(|p| named(p)),
        Ast::Let(ds, _) => ds
            .iter()
            .any(|d| named(&d.name) || d.params.iter().any(|p| named(p))),
        Ast::LetInstance(inst, _) => inst.params.iter().any(|(p, _)| named(p)),
        _ => false,
    };
    if shadows {
        return Err(format!(
            "a binder of {x} or {y} inside would change what it names"
        ));
    }
    let mut err = None;
    let out = match a {
        Ast::Ident(n) if n == x => Ast::Ident(n.copied_as(y)),
        Ast::Apply(n, args) if n == x => Ast::Apply(
            n.copied_as(y),
            args.iter()
                .map(|e| {
                    rename_preserving_written(e, x, y).unwrap_or_else(|w| {
                        err.get_or_insert(w);
                        e.clone()
                    })
                })
                .collect(),
        ),
        _ => lower::map_children(a, &mut |e| {
            rename_preserving_written(e, x, y).unwrap_or_else(|w| {
                err.get_or_insert(w);
                e.clone()
            })
        }),
    };
    match err {
        Some(w) => Err(w),
        None => Ok(out),
    }
}

/// `m` with its definition `x` named `y` and every use of `x` in it renamed, or none where a
/// binder of either name would change what a use names
fn rename_module(m: &Module, x: &str, y: &str, plan: &InitialBindings) -> Option<Module> {
    let mut out = m.clone();
    let mut defs = Vec::with_capacity(m.defs.len());
    for d in &m.defs {
        if d.name == y {
            return None;
        }
        let written = explicit_instances(&d.body, x, plan);
        // a copied definition can bind the same name in an unrelated LET
        if d.name != x && !mentions(&written, x) {
            defs.push(d.clone());
            continue;
        }
        let body = match rename_preserving_written(&written, x, y) {
            Ok(body) if !d.params.iter().any(|p| p == x || p == y) => body,
            _ => {
                // the module's own definition would hide a recursive reference
                if d.name == x {
                    return None;
                }
                let single = Module {
                    defs: vec![d.clone()],
                    ..Module::default()
                };
                if lower::free_external_names(&[single]).contains(x) {
                    return None;
                }
                d.body.clone()
            }
        };
        defs.push(Arc::new(Def {
            name: if d.name == x {
                y.to_string()
            } else {
                d.name.clone()
            },
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        }));
    }
    out.defs = defs;
    for a in &mut out.assumes {
        a.expr = rename_preserving_written(&explicit_instances(&a.expr, x, plan), x, y).ok()?;
    }
    for i in &mut out.instances {
        if i.params.iter().any(|(p, _)| p == x || p == y) {
            return None;
        }
        for (_, e) in &mut i.subs {
            *e = rename_preserving_written(e, x, y).ok()?;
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
