//! Resolution of local INSTANCE definitions shared by both CPU front ends

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use warpspec_syntax::lower::{self, Ast, Def, Instance, InstanceRole, Module, children, pinst};

use crate::{DeclId, Node, Scopes, SymKind, shadow};

/// Written operators replaced on the root declaration, independently of their local copies
#[derive(Default)]
pub struct LetOverrides {
    targets: HashSet<DeclId>,
    forwards: BTreeMap<String, Arc<Def>>,
}

impl Scopes<'_> {
    /// The root operator whose internal references follow an unscoped cfg entry
    pub fn let_operator(&self, name: &str) -> Option<DeclId> {
        let sym = self.resolve_symbol(self.root_name(), name)?;
        let Node::Written(module) = &sym.node else {
            return None;
        };
        (sym.kind == SymKind::Definition
            // SANY gives even a nullary operator a separate body when it
            // copies the declaring module under substitutions
            && (sym.arity > 0 || self.substitutes(module))
            && !sym.standard
            && !shadow::may_be_java_method(module, name))
        .then(|| self.root_node(name))?
    }

    /// Resolves unscoped cfg entries before expanding local instances
    pub fn let_overrides<'b>(&self, names: impl Iterator<Item = &'b str>) -> LetOverrides {
        LetOverrides {
            targets: names.filter_map(|n| self.let_operator(n)).collect(),
            forwards: BTreeMap::new(),
        }
    }
}

impl LetOverrides {
    /// Checks the context inherited by local calls inside a module being copied
    pub fn check_context(&self, inst: &Instance, group: &[Module]) -> Result<bool, String> {
        let contextual = inst
            .subs
            .iter()
            .any(|(n, v)| !matches!(v, Ast::Ident(id) if id == n))
            || inst
                .params
                .iter()
                .any(|(p, _)| group.iter().any(|m| m.constants.contains(p)));
        // a nested LET was expanded before its enclosing instance. Its private
        // root calls cannot see the enclosing instance's substitutions either
        if contextual && !self.forwards.is_empty() {
            for d in group.iter().flat_map(|m| &m.defs) {
                if self
                    .forwards
                    .values()
                    .any(|f| pinst::mentions(&d.body, &f.name))
                {
                    return Err(format!(
                        "{} calls a cfg replacement under an enclosing INSTANCE substitution",
                        d.name
                    ));
                }
            }
        }
        Ok(contextual)
    }

    /// Installs private calls in root scope after enclosing instances have been expanded
    pub fn install(&mut self, modules: &mut [Module], root: &str) {
        if let Some(module) = modules.iter_mut().find(|m| m.name == root) {
            module
                .defs
                .extend(std::mem::take(&mut self.forwards).into_values());
        }
    }

    /// Expands a local instance in the caller's scope and keeps the definitions it can reach
    pub fn expand(
        &mut self,
        inst: &mut Instance,
        group: &[Module],
        body: &Ast,
    ) -> Result<lower::Expanded, String> {
        let with_vars = pinst::variable_params(inst, group)?;
        *inst = with_vars;
        let mut x = lower::expand(inst, group)?;
        // a replacement called through a substituted declaration inherits the
        // substitution context, which a call back to a global definition would lose
        let contextual = self.check_context(inst, group)?;
        let mut needs_context = HashSet::new();
        // SANY copies the body of F into I!F, but a reference to F inside G still
        // points to F's declaration. Resolve that edge before adding I's arguments
        for r in &x.internal_refs {
            if r.copied_by.is_some()
                || !self.targets.contains(&DeclId {
                    name: r.name.clone(),
                    at: Node::Written(r.module.clone()),
                })
            {
                continue;
            }
            if contextual {
                needs_context.insert(r.def.clone());
                continue;
            }
            // neither an enclosing binder nor a later INSTANCE can capture the
            // private name. Only the root definition resolves the cfg target
            let target = x
                .defs
                .iter()
                .find(|d| d.name == r.names)
                .ok_or_else(|| format!("missing local definition {}", r.names))?;
            let forward = self.forwards.entry(r.name.clone()).or_insert_with(|| {
                let params: Vec<_> = (0..target.params.len())
                    .map(|i| format!("$arg{i}"))
                    .collect();
                Arc::new(Def {
                    name: format!("$root/{}", r.name),
                    body: if params.is_empty() {
                        Ast::Ident(lower::Name::new(r.name.as_str()))
                    } else {
                        Ast::Apply(
                            lower::Name::new(r.name.as_str()),
                            params
                                .iter()
                                .map(|p| Ast::Ident(lower::Name::new(p.as_str())))
                                .collect(),
                        )
                    },
                    params,
                    op_arity: target.op_arity.clone(),
                    in_recursive: false,
                    instance: lower::InstanceRole::Plain,
                    origin: None,
                })
            });
            for d in x.defs.iter_mut().filter(|d| d.name == r.def) {
                let body = lower::rename(&d.body, &r.names, &forward.name)?;
                *d = Arc::new(Def {
                    name: d.name.clone(),
                    params: d.params.clone(),
                    op_arity: d.op_arity.clone(),
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                    body,
                });
            }
        }
        if inst.params.is_empty() {
            pinst::check_group(inst, group)?;
        } else {
            x = pinst::parameterize(inst, group, x)?;
        }
        // a local INSTANCE has no effect until referenced, including through an
        // operator argument. An unrelated fairness definition needs no fresh state
        let defs = &mut x.defs;
        let has_vars = group.iter().any(|m| !m.variables.is_empty());
        if has_vars || !needs_context.is_empty() {
            let mut by_name = HashMap::<&str, Vec<&Ast>>::new();
            for d in defs.iter() {
                by_name.entry(&d.name).or_default().push(&d.body);
            }
            let mut pending = vec![body];
            let mut reached = HashSet::new();
            while let Some(a) = pending.pop() {
                match a {
                    Ast::Temporal("ENABLED" | "WF" | "SF", _, _) if has_vars => {
                        return Err(format!(
                            "INSTANCE {} in LET with ENABLED/WF/SF",
                            inst.module
                        ));
                    }
                    Ast::Ident(n) | Ast::Apply(n, _) if reached.insert(n.to_string()) => {
                        if needs_context.contains(n.as_str()) {
                            return Err(format!(
                                "{n} calls a cfg replacement under an INSTANCE substitution"
                            ));
                        }
                        if let Some(bodies) = by_name.get(n.as_str()) {
                            pending.extend(bodies);
                        }
                    }
                    // an INSTANCE expanded already keeps what its LET cannot reach for level
                    // checks alone, and nothing evaluates those bodies
                    Ast::Let(local, inner) => {
                        let evaluated = local.iter().filter(|d| match d.instance {
                            InstanceRole::LetLevelOnly | InstanceRole::LetPrivateLevelOnly => false,
                            InstanceRole::Plain
                            | InstanceRole::Substitution
                            | InstanceRole::SubstitutedCopy
                            | InstanceRole::BuiltinCopy
                            | InstanceRole::LetPrivate
                            | InstanceRole::LetPrivateSubstituted => true,
                        });
                        pending.extend(evaluated.map(|d| &d.body));
                        pending.push(inner);
                        continue;
                    }
                    _ => {}
                }
                pending.extend(children(a));
            }
            // callers record the leading substitution helpers separately
            let mut index = 0;
            defs.retain(|d| {
                index += 1;
                index <= inst.subs.len() || reached.contains(&d.name)
            });
        }
        Ok(x)
    }
}
