//! TLC `SpecProcessor` `.cfg` override and Java-method precedence.
//!
//! Models TLC's exact override table precedence for both unscoped (`X = v`, `X <- Y`) and
//! module-scoped (`X = [M]v`, `X <-[M] Y`) entries across `EXTENDS`, bare `INSTANCE`, and
//! named `INSTANCE` declarations, plus standard-module Java-method precedence:
//!
//! 1. **Unscoped root overrides (`X = v`, `X <- Y`)** attach to the declaration resolved in
//!    the root module's scope (`scopes.root_node(X)`). When a module reaches that exact
//!    [`DeclId`], TLC's lookup hits the unscoped override before checking body overrides.
//! 2. **Module-scoped overrides (`X = [M]v`, `X <-[M] Y`)** attach to the body [`DeclId`] of
//!    `X` in module `M` (`scopes.body(M, X)`), which is shared across every declaration that
//!    copies `M`'s body without wrapping it in a substituting `SubstInNode`.
//! 3. **Topological module order**: SANY finishes module `B` before any module `A` that reads
//!    `B` (`scopes.reads(A, B)`), so TLC applies `A`'s scoped override after `B`'s, and `A`'s
//!    wins when both target the same body [`DeclId`].
//! 4. **Within one `(scope, name)` key**: later `.cfg` entries overwrite earlier ones
//!    ([`crate::cfg::last_by`]).
//! 5. **Java standard modules**: operators of [`crate::shadow::JAVA_STANDARD`] modules are
//!    bound to TLC's Java methods unless overridden in `.cfg`.

use std::collections::HashMap;

use crate::cfg::{CfgBase, ScopedValue, Value};
use crate::scopes::{DeclId, ModuleId, Node, Scopes};

/// What a `.cfg` override installs for a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverrideKind {
    /// `X = v` or `X = [M]v`: replaces the declaration with a constant value.
    Value(Value),
    /// `X <- Y` or `X <-[M] Y`: replaces the declaration with definition `Y` from root scope.
    Replace(String),
}

/// One normalized override entry from a `.cfg` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverrideEntry {
    /// `None` for an unscoped entry, `Some(module)` for a module-scoped entry.
    pub module: Option<String>,
    /// The overridden symbol name.
    pub name: String,
    /// Value or definition replacement.
    pub kind: OverrideKind,
    /// Relative order in the `.cfg` (higher = later).
    pub order: usize,
}

/// How [`SpecProcessor`] resolves a declaration in a module's scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedOverride {
    /// Overridden by a `.cfg` entry (either unscoped on the root declaration or scoped on the
    /// declaration's body).
    Cfg(OverrideEntry),
    /// Bound natively to a TLC Java standard-module method (no `.cfg` override applies).
    JavaStandard { module: String, name: String },
    /// Uses the TLA+ definition as written in the spec.
    SpecBody,
}

/// Evaluates TLC's `.cfg` override and Java precedence rules over a resolved [`Scopes`] table.
pub struct SpecProcessor<'a> {
    scopes: &'a Scopes<'a>,
    /// Unscoped overrides keyed by root declaration `(DeclId)` (for definitions) or name (for
    /// declared constants).
    unscoped_by_decl: HashMap<DeclId, OverrideEntry>,
    unscoped_by_name: HashMap<String, OverrideEntry>,
    /// Winning module-scoped override for each body [`DeclId`], after applying topological
    /// `reads(a, b)` precedence.
    scoped_by_body: HashMap<DeclId, OverrideEntry>,
}

impl<'a> SpecProcessor<'a> {
    /// Constructs a [`SpecProcessor`] from resolved [`Scopes`] and lowered `.cfg` entries.
    ///
    /// Returns an error if two module-scoped overrides target the same body [`DeclId`] from
    /// two unrelated modules (neither `reads` the other), where TLC's application order
    /// depends on SANY's module-list order.
    pub fn new(
        scopes: &'a Scopes<'a>,
        cfg: &CfgBase,
        scoped_values: &[ScopedValue],
    ) -> Result<Self, String> {
        let mut unscoped_by_decl = HashMap::new();
        let mut unscoped_by_name = HashMap::new();

        // Unscoped values (`X = v`) and substitutions (`X <- Y`).
        // In TLC, `defns` stores constant values and operator overrides in one table;
        // substitutions are applied after constant values in SpecProcessor.processConfigConstants
        // when both appear, and `last_by` already deduplicated each table.
        let mut order = 0usize;
        for (name, val) in &cfg.constants {
            let entry = OverrideEntry {
                module: None,
                name: name.clone(),
                kind: OverrideKind::Value(val.clone()),
                order,
            };
            order += 1;
            if let Some(decl) = scopes.root_node(name) {
                unscoped_by_decl.insert(decl, entry.clone());
            }
            unscoped_by_name.insert(name.clone(), entry);
        }
        for (name, by) in &cfg.substitutions {
            let entry = OverrideEntry {
                module: None,
                name: name.clone(),
                kind: OverrideKind::Replace(by.clone()),
                order,
            };
            order += 1;
            if let Some(decl) = scopes.root_node(name) {
                unscoped_by_decl.insert(decl, entry.clone());
            }
            unscoped_by_name.insert(name.clone(), entry);
        }

        // Collect all module-scoped entries (`X = [M]v` and `X <-[M] Y`) keyed by body DeclId.
        // TLC applies scoped values then scoped substitutions per module in SANY post-order
        // (dependencies before dependents: if A reads B, A's override runs after B's and wins).
        let mut by_body: HashMap<DeclId, Vec<(String, OverrideEntry)>> = HashMap::new();
        for sv in scoped_values {
            let body = scopes.body(&sv.module, &sv.name).unwrap_or_else(|| DeclId {
                name: sv.name.clone(),
                at: Node::Written(sv.module.clone()),
            });
            // In TLC's `SpecProcessor.processSpec`, module-scoped constant values (`modConstants`,
            // `X = [M]v`) run before `processModuleOverrides`, so a Java module method overwrites
            // `opDef.getBody()` on any Java-overridden operator.
            if scopes
                .arity(Some(&sv.module), &sv.name)
                .is_some_and(|arity| {
                    use crate::overrides::{
                        ConfigBinding, OverrideClasses, OverrideResolution, resolve_override,
                    };
                    !matches!(
                        resolve_override(
                            &body,
                            arity,
                            ConfigBinding::ScopedValue,
                            OverrideClasses::BuiltIn
                        ),
                        OverrideResolution::ReplacedByCfg
                    )
                })
            {
                continue;
            }
            let entry = OverrideEntry {
                module: Some(sv.module.clone()),
                name: sv.name.clone(),
                kind: OverrideKind::Value(sv.value.clone()),
                order,
            };
            order += 1;
            by_body
                .entry(body)
                .or_default()
                .push((sv.module.clone(), entry));
        }
        for (m, x, y) in &cfg.scoped_substitutions {
            let body = scopes.body(m, x).unwrap_or_else(|| DeclId {
                name: x.clone(),
                at: Node::Written(m.clone()),
            });
            let entry = OverrideEntry {
                module: Some(m.clone()),
                name: x.clone(),
                kind: OverrideKind::Replace(y.clone()),
                order,
            };
            order += 1;
            by_body.entry(body).or_default().push((m.clone(), entry));
        }

        let mut scoped_by_body = HashMap::new();
        for (body, entries) in by_body {
            let winner = select_body_winner(scopes, &body, entries)?;
            scoped_by_body.insert(body, winner);
        }

        Ok(Self {
            scopes,
            unscoped_by_decl,
            unscoped_by_name,
            scoped_by_body,
        })
    }

    /// Resolves which override or Java binding governs symbol `name` in module `module`
    /// (`ModuleId`).
    pub fn resolve_in(&self, module: ModuleId, name: &str) -> ResolvedOverride {
        self.resolve_in_name(self.scopes.module_name(module), name)
    }

    /// Resolves which override or Java binding governs symbol `name` in module `module_name`.
    ///
    /// Supports both direct names (following every intermediate substituting bare `INSTANCE`
    /// body layer down to the inner written body) and qualified named-instance operators
    /// (`I!Op`, `I!J!Op`, `I!\leq`, `I!!!`), resolved strictly from SANY's top-level `EXTENDS`
    /// and `md.decls` `INSTANCE` scope table without inheriting unscoped root overrides.
    pub fn resolve_in_name(&self, module_name: &str, name: &str) -> ResolvedOverride {
        if name.contains('!')
            && let Some((op_name, sym)) = self.scopes.resolve_qualified(module_name, name)
        {
            for at in &sym.body_layers {
                let layer = DeclId {
                    name: op_name.clone(),
                    at: at.clone(),
                };
                if let Some(entry) = self.scoped_by_body.get(&layer) {
                    return ResolvedOverride::Cfg(entry.clone());
                }
            }
            if sym.standard {
                return ResolvedOverride::JavaStandard {
                    module: sym.node.origin_module().to_string(),
                    name: op_name,
                };
            }
            return ResolvedOverride::SpecBody;
        }

        // 1. Check unscoped override on this exact declaration (takes precedence over body
        //    overrides because TLC checks the root defns table before the OpDefNode body).
        if let Some(decl) = self.scopes.node(module_name, name)
            && let Some(entry) = self.unscoped_by_decl.get(&decl)
        {
            return ResolvedOverride::Cfg(entry.clone());
        }

        // 2. Check module-scoped override along this declaration's full body-layer chain
        //    (outermost SubstInNode wrapper through intermediate wrappers down to the inner
        //    written body).
        for layer in self.scopes.body_layers(module_name, name) {
            if let Some(entry) = self.scoped_by_body.get(&layer) {
                return ResolvedOverride::Cfg(entry.clone());
            }
        }

        // 3. Check unscoped override for a declared CONSTANT in scope (no DeclId of kind
        //    Definition).
        if let Some(sym) = self.scopes.resolve_symbol(module_name, name) {
            if sym.kind == crate::scopes::SymKind::Constant
                && let Some(entry) = self.unscoped_by_name.get(name)
            {
                return ResolvedOverride::Cfg(entry.clone());
            }
            // 4. Standard module Java override precedence when no cfg override applies.
            if sym.standard {
                return ResolvedOverride::JavaStandard {
                    module: sym.node.origin_module().to_string(),
                    name: name.to_string(),
                };
            }
        }

        ResolvedOverride::SpecBody
    }

    /// Returns the winning module-scoped overrides indexed by body [`DeclId`].
    pub fn scoped_body_winners(&self) -> &HashMap<DeclId, OverrideEntry> {
        &self.scoped_by_body
    }

    /// Returns the unscoped override targeting root declaration `decl`, if any.
    pub fn unscoped_for_decl(&self, decl: &DeclId) -> Option<&OverrideEntry> {
        self.unscoped_by_decl.get(decl)
    }
}

/// Picks the winning module-scoped override for a single body [`DeclId`] under TLC's
/// precedence: TLC applies all scoped values before all scoped substitutions, so any
/// [`OverrideKind::Replace`] targeting `body` beats every [`OverrideKind::Value`] targeting
/// `body`. Within each kind, SANY topological order governs (`scopes.reads(a, b)` means `a`
/// runs after `b` and wins; within the same module, the later entry in `.cfg` wins).
fn select_body_winner(
    scopes: &Scopes<'_>,
    body: &DeclId,
    entries: Vec<(String, OverrideEntry)>,
) -> Result<OverrideEntry, String> {
    let (replaces, values): (Vec<_>, Vec<_>) = entries
        .into_iter()
        .partition(|(_, e)| matches!(e.kind, OverrideKind::Replace(_)));
    let active = if !replaces.is_empty() {
        replaces
    } else {
        values
    };
    select_topological_winner(scopes, body, active)
}

fn select_topological_winner(
    scopes: &Scopes<'_>,
    body: &DeclId,
    mut entries: Vec<(String, OverrideEntry)>,
) -> Result<OverrideEntry, String> {
    // Collapse multiple entries from the same module by taking the highest `order`.
    let mut per_mod: Vec<(String, OverrideEntry)> = Vec::new();
    for (m, e) in entries.drain(..) {
        if let Some(slot) = per_mod.iter_mut().find(|(k, _)| *k == m) {
            if e.order >= slot.1.order {
                slot.1 = e;
            }
        } else {
            per_mod.push((m, e));
        }
    }

    // Find the unique maximal element under `reads`: module `winner` dominates every other
    // module in `per_mod` (handles diamonds such as B, C extending A and Root extending both
    // regardless of entry order).
    let winner_idx = per_mod.iter().enumerate().find_map(|(i, (m, _))| {
        per_mod
            .iter()
            .enumerate()
            .all(|(j, (other, _))| i == j || scopes.reads(m, other))
            .then_some(i)
    });
    match winner_idx {
        Some(idx) => Ok(per_mod.swap_remove(idx).1),
        None => {
            let names: Vec<&str> = per_mod.iter().map(|(m, _)| m.as_str()).collect();
            Err(format!(
                "ambiguous scoped cfg overrides for {} across unrelated modules {:?} sharing body {:?}",
                body.name, names, body.at
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::from_config;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use warpspec_syntax::{Library, cfg as syntax_cfg, check_file, lower};

    static SEQ: AtomicUsize = AtomicUsize::new(0);

    fn check_temp(
        root_name: &str,
        root_src: &str,
        extra: &[(&'static str, &'static str)],
    ) -> warpspec_syntax::Checked {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-sema-specproc-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::create_dir_all(&dir);
        let root_path = dir.join(format!("{root_name}.tla"));
        std::fs::write(&root_path, root_src).unwrap();
        let mut lib = Library::default();
        for &(name, src) in extra {
            lib = lib.with_module(name, src);
        }
        let checked = check_file(&root_path, &lib);
        let _ = std::fs::remove_dir_all(&dir);
        checked
    }

    fn load(
        root_name: &str,
        root_src: &str,
        extra: &[(&'static str, &'static str)],
    ) -> HashMap<String, Result<lower::Module, String>> {
        let checked = check_temp(root_name, root_src, extra);
        assert!(checked.accepted(), "{:?}", checked.errors());
        let mut out = HashMap::new();
        for f in checked.sources() {
            if !crate::shadow::is_standard_module(&f.name) {
                let m = lower::lower(&f.module).map_err(|e| e.to_string());
                out.insert(f.name.to_string(), m);
            }
        }
        out
    }

    #[test]
    fn unscoped_override_beats_scoped_on_root_decl_but_not_on_wrapped_instance() {
        let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
        let root =
            "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nAlt == 99\n====\n";
        let user = load("Root", root, &[("Base", base)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  X = 1\n  F = [Base] 10\n  F <- Alt\nINIT F\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        // Root's F is a wrapped Copied declaration, so unscoped `F <- Alt` hits Root's F,
        // while Base's own Written F gets the scoped `F = [Base] 10`.
        assert_eq!(
            proc.resolve_in_name("Root", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: None,
                name: "F".into(),
                kind: OverrideKind::Replace("Alt".into()),
                order: 1,
            })
        );
        assert_eq!(
            proc.resolve_in_name("Base", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("Base".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(10)),
                order: 2,
            })
        );
    }

    #[test]
    fn importer_scoped_override_beats_imported_scoped_override() {
        let a = "---- MODULE A ----\nF == 1\n====\n";
        let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
        let root = "---- MODULE Root ----\nEXTENDS B\nH == G\n====\n";
        let user = load("Root", root, &[("A", a), ("B", b)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        // B extends A, so SANY finishes A before B -> B's scoped override wins over A's.
        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  F = [B] 20\n  F = [A] 10\nINIT H\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        match proc.resolve_in_name("Root", "F") {
            ResolvedOverride::Cfg(e) => {
                assert_eq!(e.module.as_deref(), Some("B"));
                assert_eq!(e.kind, OverrideKind::Value(Value::Int(20)));
            }
            other => panic!("expected B's scoped override to win, got {other:?}"),
        }
    }

    #[test]
    fn java_standard_operator_reports_java_precedence_unless_overridden() {
        let root = "---- MODULE Root ----\nEXTENDS Sequences\nAlt(s) == s\n====\n";
        let user = load("Root", root, &[]);
        // Build standard module map with Sequences marked as Java standard.
        let seq_src = warpspec_syntax::standard_source("Sequences").unwrap();
        let checked = check_temp("Sequences", seq_src, &[]);
        let seq_mod = lower::lower(&checked.sources().last().unwrap().module).unwrap();
        let mut std = HashMap::new();
        std.insert("Sequences".to_string(), (seq_mod, true));

        let scopes = Scopes::new(&user, &std, "Root");
        let parsed = syntax_cfg::parse("Root.cfg", "CONSTANT Tail <- Alt\nINIT Alt\n").unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert!(matches!(
            proc.resolve_in_name("Root", "Head"),
            ResolvedOverride::JavaStandard { ref module, ref name }
                if module == "Sequences" && name == "Head"
        ));
        assert!(matches!(
            proc.resolve_in_name("Root", "Tail"),
            ResolvedOverride::Cfg(OverrideEntry {
                kind: OverrideKind::Replace(ref by),
                ..
            }) if by == "Alt"
        ));
    }

    #[test]
    fn scoped_substitution_beats_scoped_value_across_extends() {
        let a = "---- MODULE A ----\nF == 1\n====\n";
        let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
        let root = "---- MODULE Root ----\nEXTENDS B\nAlt == 99\nH == G\n====\n";
        let user = load("Root", root, &[("A", a), ("B", b)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        // B extends A, but TLC applies scoped substitutions after all scoped values, so
        // `F <-[A] Alt` must beat `F = [B] 20`.
        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  F = [B] 20\n  F <-[A] Alt\nINIT H\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        match proc.resolve_in_name("Root", "F") {
            ResolvedOverride::Cfg(e) => {
                assert_eq!(e.module.as_deref(), Some("A"));
                assert_eq!(e.kind, OverrideKind::Replace("Alt".into()));
            }
            other => panic!("expected scoped substitution to win, got {other:?}"),
        }
    }

    #[test]
    fn bare_and_named_instances_inherit_inner_written_scoped_override() {
        let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
        let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nI == INSTANCE Base WITH C <- X\nG == {F, I!F}\n====\n";
        let user = load("Root", root, &[("Base", base)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed =
            syntax_cfg::parse("Root.cfg", "CONSTANTS\n  X = 1\n  F = [Base] 10\nINIT G\n").unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        // Bare substituting INSTANCE wraps F in Root, but with no Root override it falls back
        // to Base's written override.
        assert_eq!(
            proc.resolve_in_name("Root", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("Base".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(10)),
                order: 1,
            })
        );
        // Named instance `I!F` steps into Base and sees Base's scoped override too.
        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("Base".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(10)),
                order: 1,
            })
        );
    }

    #[test]
    fn named_instance_ignores_root_unscoped_override_and_inherited_local_instance() {
        let base = "---- MODULE Base ----\nF == 1\n====\n";
        let other = "---- MODULE Other ----\nF == 2\n====\n";
        let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE Other\nM == I!F\n====\n";
        let root =
            "---- MODULE Root ----\nEXTENDS Base, Mid\nI == INSTANCE Base\nG == {F, I!F}\n====\n";
        let user = load(
            "Root",
            root,
            &[("Base", base), ("Other", other), ("Mid", mid)],
        );
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        // Unscoped `F = 99` overrides Root's F (from Base), NOT I!F.
        // Scoped `F = [Other] 7` would only hit if Mid's LOCAL I masked Root's I.
        let parsed =
            syntax_cfg::parse("Root.cfg", "CONSTANTS\n  F = 99\n  F = [Other] 7\nINIT G\n")
                .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert!(matches!(
            proc.resolve_in_name("Root", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: None,
                kind: OverrideKind::Value(Value::Int(99)),
                ..
            })
        ));
        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::SpecBody
        );
    }

    #[test]
    fn chained_bare_instance_sees_intermediate_wrapper_override() {
        let a = "---- MODULE A ----\nCONSTANT C\nF == C\n====\n";
        let b = "---- MODULE B ----\nCONSTANT D\nINSTANCE A WITH C <- D\n====\n";
        let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE B WITH D <- X\nG == F\n====\n";
        let user = load("Root", root, &[("A", a), ("B", b)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        // Root wraps B which wraps A; override on B's intermediate wrapper must beat A's body.
        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  X = 1\n  F = [A] 10\n  F = [B] 20\nINIT G\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert_eq!(
            proc.resolve_in_name("Root", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("B".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(20)),
                order: 2,
            })
        );
    }

    #[test]
    fn diamond_override_picks_unique_dominator_regardless_of_entry_order() {
        let a = "---- MODULE A ----\nF == 1\n====\n";
        let b = "---- MODULE B ----\nEXTENDS A\n====\n";
        let c = "---- MODULE C ----\nEXTENDS A\n====\n";
        let root = "---- MODULE Root ----\nEXTENDS B, C\nG == F\n====\n";
        let user = load("Root", root, &[("A", a), ("B", b), ("C", c)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        // B and C are incomparable, but Root dominates both -> Root's override uniquely wins.
        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  F = [B] 10\n  F = [C] 20\n  F = [Root] 30\nINIT G\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert_eq!(
            proc.resolve_in_name("Root", "F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("Root".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(30)),
                order: 2,
            })
        );
    }

    #[test]
    fn bare_instance_imports_named_instance_for_override_resolution() {
        let base = "---- MODULE Base ----\nF == 1\n====\n";
        let mid = "---- MODULE Mid ----\nI == INSTANCE Base\n====\n";
        let root = "---- MODULE Root ----\nINSTANCE Mid\nG == I!F\n====\n";
        let user = load("Root", root, &[("Base", base), ("Mid", mid)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed = syntax_cfg::parse("Root.cfg", "CONSTANT F = [Base] 7\nINIT G\n").unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("Base".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(7)),
                order: 0,
            })
        );
    }

    #[test]
    fn disjoint_named_instances_with_shared_prefix_resolve_each_member() {
        let base_a = "---- MODULE BaseA ----\nF == 1\n====\n";
        let base_b = "---- MODULE BaseB ----\nG == 2\n====\n";
        let mid_a = "---- MODULE MidA ----\nI == INSTANCE BaseA\n====\n";
        let mid_b = "---- MODULE MidB ----\nI == INSTANCE BaseB\n====\n";
        let root = "---- MODULE Root ----\nINSTANCE MidB\nINSTANCE MidA\nH == {I!F, I!G}\n====\n";
        let user = load(
            "Root",
            root,
            &[
                ("BaseA", base_a),
                ("BaseB", base_b),
                ("MidA", mid_a),
                ("MidB", mid_b),
            ],
        );
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  F = [BaseA] 11\n  G = [BaseB] 22\nINIT H\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("BaseA".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(11)),
                order: 0,
            })
        );
        assert_eq!(
            proc.resolve_in_name("Root", "I!G"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("BaseB".into()),
                name: "G".into(),
                kind: OverrideKind::Value(Value::Int(22)),
                order: 1,
            })
        );
    }

    #[test]
    fn let_local_and_constant_declarations_do_not_mask_caller_named_instance() {
        let a = "---- MODULE A ----\nF == 1\n====\n";
        let b = "---- MODULE B ----\nF == 2\n====\n";
        let has_const = "---- MODULE HasConst ----\nCONSTANT F\nG == F\n====\n";
        let mid = "---- MODULE Mid ----\nCONSTANT C\nHelper == LET I == INSTANCE A IN I!F\nI == INSTANCE HasConst WITH F <- C\n====\n";
        let root =
            "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE B\nH == {Helper, I!F}\n====\n";
        let user = load(
            "Root",
            root,
            &[("A", a), ("B", b), ("HasConst", has_const), ("Mid", mid)],
        );
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  C = 0\n  F = [A] 10\n  F = [B] 20\nINIT H\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        // Neither Mid's LET-local `I == INSTANCE A` nor Mid's `I == INSTANCE HasConst`
        // (which only declares CONSTANT F) masks Root's `I == INSTANCE B`.
        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("B".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(20)),
                order: 2,
            })
        );
    }

    #[test]
    fn local_collision_in_extended_module_blocks_later_duplicate_export() {
        let a = "---- MODULE A ----\nF == 1\n====\n";
        let b = "---- MODULE B ----\nF == 2\n====\n";
        let c = "---- MODULE C ----\nF == 3\n====\n";
        let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE A\nI == INSTANCE B\n====\n";
        let root = "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE C\nH == I!F\n====\n";
        let user = load("Root", root, &[("A", a), ("B", b), ("C", c), ("Mid", mid)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let parsed = syntax_cfg::parse(
            "Root.cfg",
            "CONSTANTS\n  F = [A] 10\n  F = [B] 20\n  F = [C] 30\nINIT H\n",
        )
        .unwrap();
        let cfg = from_config(parsed).unwrap();
        let proc = SpecProcessor::new(&scopes, &cfg.base, &cfg.scoped_values).unwrap();

        // In Mid, `LOCAL I == INSTANCE A` binds `I!F` first (locally), discarding B's `I!F`,
        // so neither leaks into Root; Root's own `I == INSTANCE C` governs `I!F`.
        assert_eq!(
            proc.resolve_in_name("Root", "I!F"),
            ResolvedOverride::Cfg(OverrideEntry {
                module: Some("C".into()),
                name: "F".into(),
                kind: OverrideKind::Value(Value::Int(30)),
                order: 2,
            })
        );
    }
}
