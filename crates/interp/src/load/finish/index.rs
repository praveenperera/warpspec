//! Stage 1 of [`Loader::finish`]: indexing invocation copies, Java helpers, native overrides,
//! recursive self-references, passed operators, and `ENABLED` fresh scopes

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::binding::{Binding, BodySource, DeclKind, DeclSource, WrittenOpId};
use warpspec_sema::hir::{BuiltinId, JavaNative, OpId};
use warpspec_sema::resolve::{FreshScopes, Scope};
use warpspec_sema::shadow::STANDARD;
use warpspec_syntax::lower::{self, Ast, Def};

use super::super::passed_operators::PassedOperators;
use super::super::{
    L, Loader, WrittenOp, bindings, collect_ast_names, distinct_declarations, unsupported,
};

/// The definition a cfg substitution (`C <- D`) makes for the declared constant `C`: `D`'s
/// invocation, which TLC computes anew at each use of `C`
pub(super) struct Substitution {
    /// The first module to process the selected declaration
    pub(super) module: String,
    /// The constant, `C`
    pub(super) constant: String,
    /// The definition substituted for it, `D`, by name
    pub(super) by: String,
    /// `D` itself
    pub(super) of: OpId,
    pub(super) arity: usize,
}

/// Output of stage 1 (`index`), consumed by stage 2 (`resolve`)
pub(super) struct Indexed<'a> {
    pub(super) loader: Loader<'a>,
    pub(super) orig_index: HashMap<String, OpId>,
    pub(super) orig_len: usize,
    pub(super) copy_ids: HashSet<OpId>,
    pub(super) copies: Vec<Substitution>,
    pub(super) has_op_override: bool,
    pub(super) java_index: HashMap<String, OpId>,
    pub(super) java_clean_ids: HashSet<OpId>,
    pub(super) op_params: Vec<Vec<u32>>,
    pub(super) op_wrapped: Vec<bool>,
    pub(super) natives: HashMap<OpId, BuiltinId>,
    pub(super) const_names: Vec<String>,
    pub(super) fresh_scopes: FreshScopes,
    pub(super) specials: Vec<(OpId, Scope)>,
    pub(super) fresh_names: Vec<String>,
}

impl<'a> Loader<'a> {
    pub(super) fn index(mut self, bindings: &bindings::Bindings<'_>) -> L<Indexed<'a>> {
        // Snapshot the definition table before any invocation copy is pushed, so
        // Java-overridden operators that the interpreter evaluates from their built-in TLA+
        // bodies never pick up cfg overrides on other operators
        let orig_index = self.index.clone();
        let orig_len = self.defs.len();
        // TLC evaluates the definition a replacement binds directly, past the value startup
        // keeps on that definition: `C <- D` and `F <- D` (scoped or not) point `C` and `F` at
        // `D`'s `OpDefNode`, so each of their uses computes `D`'s body anew. Every written
        // definition a binding reads gets one uncached invocation, apart from the definition
        // its own name reads
        let plan = bindings.plan;
        let mut written: Vec<WrittenOpId> = plan
            .declarations()
            .iter()
            .map(|(_, d)| d.binding())
            .chain(
                plan.bodies()
                    .iter()
                    .filter(|(_, b)| b.source() != BodySource::Java)
                    .map(|(_, b)| b.binding()),
            )
            .filter_map(|b| match b {
                Binding::Definition(w) => Some(w),
                Binding::Value(_) | Binding::Native(_) | Binding::Table(_) => None,
            })
            .collect();
        written.sort();
        written.dedup();
        let mut copy_ids: HashSet<OpId> = HashSet::new();
        for w in written {
            let name = bindings::lowered(plan.written().get(w).name());
            let ordinary = *orig_index
                .get(name)
                .ok_or_else(|| unsupported(format!("missing definition of {name}")))?;
            let invocation = self.push_invocation(ordinary);
            copy_ids.insert(invocation);
            self.written_ops.insert(
                w,
                WrittenOp {
                    ordinary,
                    invocation,
                },
            );
        }
        for of in (0..orig_len).map(OpId::from_index) {
            if self.read_past_startup(of) {
                let invocation = self.push_invocation(of);
                copy_ids.insert(invocation);
                self.at_use.insert(of, invocation);
            }
        }
        // TLC computes the definition the cfg substitutes for a declared constant as it reads
        // the cfg, keeping its value on that definition alone
        let mut copies: Vec<Substitution> = plan
            .declarations()
            .iter()
            .filter(|(_, d)| d.kind() == DeclKind::Constant)
            .filter_map(|(_, d)| match d.binding() {
                Binding::Definition(w) => Some((d, w)),
                Binding::Value(_) | Binding::Native(_) | Binding::Table(_) => None,
            })
            .map(|(d, w)| {
                let of = self.written_ops[&w].ordinary;
                let module = plan.modules().constant_owner(d.key()).ok_or_else(|| {
                    unsupported(format!("missing declaring module for {}", d.name()))
                })?;
                Ok(Substitution {
                    module: module.to_owned(),
                    constant: bindings::lowered(d.name()).to_string(),
                    by: bindings::lowered(plan.written().get(w).name()).to_string(),
                    of,
                    arity: d.arity(),
                })
            })
            .collect::<L<_>>()?;
        copies.sort_by(|a, b| (&a.constant, &a.by).cmp(&(&b.constant, &b.by)));
        // When any cfg operator override is active, clone any non-Java helper definitions
        // transitively referenced inside Java-overridden TLA+ bodies so Java-overridden bodies
        // evaluate against un-overridden built-in helpers while user calls still see cfg overrides
        let has_op_override = !self.rebound.is_empty()
            || !copy_ids.is_empty()
            || plan.declarations().iter().any(|(_, d)| {
                d.kind() == DeclKind::Definition || d.source() == DeclSource::Replacement
            });
        let mut java_index = orig_index.clone();
        let mut java_clean_ids: HashSet<OpId> = HashSet::new();
        if has_op_override {
            let mut work: Vec<usize> = (0..orig_len)
                .filter(|&id| {
                    let (om, on) = &self.origins[id];
                    (STANDARD.contains(&om.as_str()) || self.standard.library.contains(om))
                        && warpspec_sema::overrides::bypasses_body(
                            om,
                            on,
                            self.defs[id].params.len(),
                        )
                })
                .collect();
            let mut visited: HashSet<usize> = work.iter().copied().collect();
            let mut helper_ids: Vec<usize> = Vec::new();
            while let Some(id) = work.pop() {
                let mut refs = HashSet::new();
                collect_ast_names(&self.defs[id].body, &mut refs);
                for r in refs {
                    if let Some(&tid) = orig_index.get(r) {
                        let tid = tid.index();
                        if tid < orig_len && visited.insert(tid) {
                            let (tom, ton) = &self.origins[tid];
                            if !((STANDARD.contains(&tom.as_str())
                                || self.standard.library.contains(tom))
                                && warpspec_sema::overrides::bypasses_body(
                                    tom,
                                    ton,
                                    self.defs[tid].params.len(),
                                ))
                            {
                                helper_ids.push(tid);
                            }
                            work.push(tid);
                        }
                    }
                }
            }
            helper_ids.sort_unstable();
            for hid in helper_ids {
                let clean_id = self.java_helper(hid);
                let name = self.defs[hid].name.clone();
                java_index.insert(name, clean_id);
                java_clean_ids.insert(clean_id);
            }
        }
        let op_params: Vec<Vec<u32>> = self
            .defs
            .iter()
            .map(|d| d.op_arity.iter().map(|&a| a as u32).collect())
            .collect();
        let op_wrapped: Vec<bool> = self.defs.iter().map(|d| d.is_wrapped()).collect();
        // TLC binds a Java override by the module and name of the definition, wherever the
        // module's source comes from, and a cfg replacement `Op <- R` calls R, as TLC does.
        // Each is inlined where applied, as TLC calls the method there rather than keep a
        // value at startup, and a copy the cfg substitutes for a constant is not one. A
        // module-scoped `<-` on the method's body keeps the entry: the uses it binds already
        // call the replacement, while TLC's root table, which another `<-` naming the method
        // reads, still holds the Java method
        let natives: HashMap<OpId, BuiltinId> = self
            .defs
            .iter()
            .enumerate()
            .filter_map(|(i, d)| {
                let id = OpId::from_index(i);
                let (om, on) = &self.origins[i];
                if !self.standard.library.contains(om) || copy_ids.contains(&id) {
                    return None;
                }
                let base = warpspec_sema::resolve::unqualified(&d.name);
                let written = self.renamed.get(base).map_or(base, |(_, x)| x.as_str());
                let (op, n) = JavaNative::of(om, on)?;
                (written == on && n == op_params[i].len()).then_some((id, BuiltinId::Java(op)))
            })
            .collect();
        // Lowering a recursive function `f[i \in S] == ...` inlines `f`'s constructor into
        // `f!app` wherever `f` appears as a value (e.g., `Apply0(f)` or `DOMAIN f`). Restore
        // those self-value occurrences to `Ast::Ident(f)` so they go through `f`'s cached
        // startup domain rather than re-evaluating `S` on every recursive step.
        {
            fn replace_self_whole(a: &Ast, target: &Ast, name: &str, origin: lower::Origin) -> Ast {
                if a == target {
                    return Ast::Ident(lower::Name::new(name).with_origin(origin));
                }
                let binds =
                    |bs: &[lower::Bound]| bs.iter().any(|b| b.names.iter().any(|n| n == name));
                match a {
                    Ast::Let(defs, body) => {
                        if defs.iter().any(|d| d.name == name) {
                            return a.clone();
                        }
                        let new_defs = defs
                            .iter()
                            .map(|d| {
                                if d.params.iter().any(|p| p == name) {
                                    d.clone()
                                } else {
                                    Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        in_recursive: d.in_recursive,
                                        body: replace_self_whole(&d.body, target, name, origin),
                                        instance: d.instance,
                                        origin: d.origin.clone(),
                                    })
                                }
                            })
                            .collect();
                        Ast::Let(
                            new_defs,
                            Box::new(replace_self_whole(body, target, name, origin)),
                        )
                    }
                    Ast::Quant(k, bs, body) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name, origin),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name, origin)
                        };
                        Ast::Quant(*k, new_bs, Box::new(new_body))
                    }
                    Ast::SetMap(body, bs) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name, origin),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name, origin)
                        };
                        Ast::SetMap(Box::new(new_body), new_bs)
                    }
                    Ast::FuncCons(bs, body) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name, origin),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name, origin)
                        };
                        Ast::FuncCons(new_bs, Box::new(new_body))
                    }
                    Ast::Choose(b, body) => {
                        let new_b = lower::Bound {
                            names: b.names.clone(),
                            tuple: b.tuple,
                            set: replace_self_whole(&b.set, target, name, origin),
                            shares_set: b.shares_set,
                        };
                        let new_body = if b.names.iter().any(|n| n == name) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name, origin)
                        };
                        Ast::Choose(Box::new(new_b), Box::new(new_body))
                    }
                    Ast::SetFilter(b, body) => {
                        let new_b = lower::Bound {
                            names: b.names.clone(),
                            tuple: b.tuple,
                            set: replace_self_whole(&b.set, target, name, origin),
                            shares_set: b.shares_set,
                        };
                        let new_body = if b.names.iter().any(|n| n == name) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name, origin)
                        };
                        Ast::SetFilter(Box::new(new_b), Box::new(new_body))
                    }
                    Ast::Lambda(ps, body) => {
                        if ps.iter().any(|p| p == name) {
                            a.clone()
                        } else {
                            Ast::Lambda(
                                ps.clone(),
                                Box::new(replace_self_whole(body, target, name, origin)),
                            )
                        }
                    }
                    _ => {
                        lower::map_children(a, &mut |c| replace_self_whole(c, target, name, origin))
                    }
                }
            }
            let rewrites: Vec<(usize, Arc<Def>)> = (0..self.defs.len())
                .filter_map(|owner_id| {
                    let owner = &self.defs[owner_id];
                    if !owner.params.is_empty()
                        || !matches!(owner.body, Ast::FuncCons(..))
                        || copy_ids.contains(&OpId::from_index(owner_id))
                        || self.cfg_rebinds(OpId::from_index(owner_id))
                        || self.ambiguous.contains_key(&owner.name)
                    {
                        return None;
                    }
                    let &app_id =
                        self.index
                            .get(&format!("{}{}", owner.name, lower::FUNCTION_APP))?;
                    let app = &self.defs[app_id.index()];
                    if app.params.len() != 1 {
                        return None;
                    }
                    let origin = if owner.is_wrapped() {
                        lower::Origin::Internal
                    } else {
                        lower::Origin::Written
                    };
                    let new_body = replace_self_whole(&app.body, &owner.body, &owner.name, origin);
                    (new_body != app.body).then(|| {
                        (
                            app_id.index(),
                            Arc::new(Def {
                                name: app.name.clone(),
                                params: app.params.clone(),
                                op_arity: app.op_arity.clone(),
                                in_recursive: app.in_recursive,
                                body: new_body,
                                instance: app.instance,
                                origin: app.origin.clone(),
                            }),
                        )
                    })
                })
                .collect();
            for (app_idx, new_def) in rewrites {
                self.defs[app_idx] = new_def;
            }
        }
        // a name found to read another definition than the loaded one is shared, and so is bound
        // at each of its occurrences
        self.references = loop {
            let bound = bindings.references(&self, &orig_index)?;
            if bound.misread.is_empty() {
                self.unloaded = bound.unloaded;
                break bound.references;
            }
            (self.ambiguous).extend(bound.misread.into_iter().map(|n| {
                let why = distinct_declarations(&n);
                (n, why)
            }));
        };
        self.dropped_references = bindings.dropped_references(&self, &orig_index);
        PassedOperators::rewrite(&mut self)?;
        let const_names = self.const_names();
        let (fresh_scopes, specials) = self.fresh_scopes();
        let mut fresh_names: Vec<(u32, String)> = fresh_scopes
            .slots
            .iter()
            .map(|(n, &k)| (k, n.clone()))
            .collect();
        fresh_names.sort();
        let fresh_names: Vec<String> = fresh_names.into_iter().map(|(_, n)| n).collect();
        Ok(Indexed {
            loader: self,
            orig_index,
            orig_len,
            copy_ids,
            copies,
            has_op_override,
            java_index,
            java_clean_ids,
            op_params,
            op_wrapped,
            natives,
            const_names,
            fresh_scopes,
            specials,
            fresh_names,
        })
    }
}
