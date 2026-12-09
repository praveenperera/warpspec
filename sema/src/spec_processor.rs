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
    /// Supports both direct names (following `Node::Copied` body chains back to their inner
    /// written bodies) and named instance paths (`I!Op` or nested `I!J!Op`).
    pub fn resolve_in_name(&self, module_name: &str, name: &str) -> ResolvedOverride {
        // Handle named instance paths such as `I!Op` or `I!J!Op` by stepping into the
        // instantiated module's scope.
        if let Some((inst_name, rest)) = name.split_once('!')
            && let Some(target_mod) = self.scopes.named_instance_module(module_name, inst_name)
        {
            return self.resolve_in_name(target_mod, rest);
        }

        // 1. Check unscoped override on this exact declaration (takes precedence over body
        //    overrides because TLC checks the root defns table before the OpDefNode body).
        if let Some(decl) = self.scopes.node(module_name, name)
            && let Some(entry) = self.unscoped_by_decl.get(&decl)
        {
            return ResolvedOverride::Cfg(entry.clone());
        }

        // 2. Check module-scoped override along this declaration's body chain (outermost
        //    SubstInNode wrapper down to the inner written body).
        if let Some(mut body) = self.scopes.body(module_name, name) {
            let mut visited = std::collections::HashSet::new();
            loop {
                if let Some(entry) = self.scoped_by_body.get(&body) {
                    return ResolvedOverride::Cfg(entry.clone());
                }
                if !visited.insert(body.clone()) {
                    break;
                }
                match &body.at {
                    Node::Copied { from, .. } => {
                        let next = self
                            .scopes
                            .body(from, &body.name)
                            .unwrap_or_else(|| DeclId {
                                name: body.name.clone(),
                                at: Node::Written(from.clone()),
                            });
                        body = next;
                    }
                    Node::Written(_) => break,
                }
            }
        }

        // 3. Check unscoped override for a declared CONSTANT in scope (no DeclId of kind
        //    Definition).
        if let Some(scope) = self.scopes.scope(module_name)
            && let Some(sym) = scope.get(name)
        {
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

    // Find the unique maximal element under `reads`: module `a` dominates `b` if `reads(a, b)`.
    let mut best_idx = 0usize;
    for i in 1..per_mod.len() {
        let a = &per_mod[i].0;
        let b = &per_mod[best_idx].0;
        if scopes.reads(a, b) {
            best_idx = i;
        } else if !scopes.reads(b, a) {
            return Err(format!(
                "ambiguous scoped cfg overrides for {} in unrelated modules {a} and {b} sharing body {:?}",
                body.name, body.at
            ));
        }
    }
    // Verify the chosen winner dominates every other module in `per_mod`.
    let winner_mod = &per_mod[best_idx].0;
    for (i, (other_mod, _)) in per_mod.iter().enumerate() {
        if i != best_idx && !scopes.reads(winner_mod, other_mod) {
            return Err(format!(
                "ambiguous scoped cfg overrides for {} in unrelated modules {winner_mod} and {other_mod} sharing body {:?}",
                body.name, body.at
            ));
        }
    }
    Ok(per_mod.swap_remove(best_idx).1)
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
}
