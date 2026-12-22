//! Modules and their units: declarations, definitions, LET, RECURSIVE, INSTANCE, ASSUME and
//! THEOREM (`generateModule` through `processAssumption`)

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::builtins::op;
use super::context::{CtxId, Space};
use super::{Binders, Gen, Generator, MAX_LET_IN_LEVEL, UserOpDef};
use crate::ast::{self, Decl, Def, DefKind, Expr, Ident, LetItem, OpOrExpr, QuantBound, Unit};
use crate::diag::Range;
use crate::sema::graph::{
    Assume, Instance, LetIn, Module, NodeId, NodeKind, OpDef, OpDefKind, Subst, SubstIn, Theorem,
    ThmOrAssumpDef, UseOrHide, kind, levels,
};

/// Where the definitions a definition-making method creates go: SANY's `defs` vector, which
/// is `null` for top-level definitions
pub(super) type Defs<'v> = Option<&'v mut Vec<NodeId>>;

/// The fields of a `ThmOrAssumpDefNode` that differ between SANY's constructor calls
pub(super) struct ThmDef {
    pub(super) name: Rc<str>,
    pub(super) theorem: bool,
    pub(super) body: Option<NodeId>,
    /// `originallyDefinedInModule`
    pub(super) module: Option<NodeId>,
    pub(super) range: Range,
    pub(super) params: Vec<NodeId>,
    pub(super) source: Option<NodeId>,
}

impl Generator<'_> {
    /// `generateModule`: `ctx` is the module's context, already on the stack
    pub(super) fn generate_module(
        &mut self,
        module: &ast::Module,
        parent: Option<NodeId>,
        ctx: CtxId,
    ) -> Gen<NodeId> {
        self.module_nesting_level += 1;
        let node = self.add(
            Some(module.range),
            NodeKind::Module(Module {
                name: module.name.name.clone(),
                ..Module::default()
            }),
        );
        self.table.module_contexts.insert(node, ctx);
        self.recursive_decls.insert(node, Vec::new());
        if let Some(parent) = parent {
            self.module_mut(parent).mod_defs.push(node);
        }
        self.process_extends_list(&module.extends, node)?;
        for unit in &module.units {
            self.generate_unit(unit, node)?;
        }
        self.check_for_undefined_recursive_ops(node);
        self.module_nesting_level -= 1;
        self.finish_module(node, ctx);
        let scope = self.resolved_scope();
        self.module_mut(node).scope = scope;
        Ok(node)
    }

    /// What every non-built-in name resolves to through the symbol table's stack of module
    /// contexts (`SymbolTable.resolveSymbol`), with the module whose context holds it. An
    /// inner module's stack holds each enclosing module's context below its own, so EXTENDS,
    /// which merges into the top context alone, and INSTANCE, which adds only a name no
    /// context on the stack resolves, keep their distinct rules
    fn resolved_scope(&self) -> BTreeMap<Rc<str>, (NodeId, NodeId)> {
        let holders: HashMap<CtxId, NodeId> = self
            .table
            .module_contexts
            .iter()
            .map(|(&module, &ctx)| (ctx, module))
            .collect();
        let mut scope = BTreeMap::new();
        for ctx in self.stack.iter().rev() {
            let Some(&holder) = holders.get(ctx) else {
                continue;
            };
            let context = &self.table.contexts[ctx.0];
            for (space, name, _) in context.pairs() {
                let Some(sym) = context.symbol(name) else {
                    continue;
                };
                let builtin = matches!(
                    &self.graph[sym].kind,
                    NodeKind::OpDef(d) if d.kind == OpDefKind::BuiltIn
                );
                if *space == Space::Symbol && !builtin {
                    scope.entry(name.clone()).or_insert((sym, holder));
                }
            }
        }
        scope
    }

    fn generate_unit(&mut self, unit: &Unit, cm: NodeId) -> Gen<()> {
        match unit {
            Unit::Variables { names, range } => {
                self.check_if_in_recursive_section(*range, "A VARIABLE declaration");
                for name in names {
                    let decl = self.op_decl(
                        name.name.clone(),
                        kind::VARIABLE_DECL,
                        levels::VARIABLE,
                        0,
                        name.range,
                    );
                    self.add_symbol(name.name.clone(), decl);
                }
            }
            Unit::Constants { decls, range } => {
                self.check_if_in_recursive_section(*range, "A declaration");
                for decl in decls {
                    self.build_parameter(decl, kind::CONSTANT_DECL, levels::CONSTANT, true);
                }
            }
            Unit::Def(def) => {
                self.process_def(def, None, None, cm)?;
            }
            Unit::Module(inner) => {
                self.check_if_in_recursive_section(inner.range, "A MODULE ");
                // SANY gives the inner module a symbol table that sees the enclosing scopes
                let ctx = self.push_new_context();
                let mn = self.generate_module(inner, Some(cm), ctx)?;
                self.pop_context();
                self.add_module(inner.name.name.clone(), mn);
                let inner_decls = self.module(mn).op_defs_in_recursive_section.clone();
                self.module_mut(cm)
                    .op_defs_in_recursive_section
                    .extend(inner_decls);
            }
            Unit::Instance { local, instance } => {
                self.generate_instance(instance, *local, cm, true)?;
            }
            Unit::Theorem(theorem) => {
                self.check_if_in_recursive_section(theorem.range, "A THEOREM");
                self.process_theorem(theorem, cm)?;
            }
            Unit::Assume {
                name, expr, range, ..
            } => {
                self.check_if_in_recursive_section(*range, "An ASSUME");
                self.process_assumption(name.as_ref(), expr, *range, cm)?;
            }
            Unit::UseOrHide(uoh) => {
                self.check_if_in_recursive_section(uoh.range, "A USE or HIDE");
                let facts = self.generate_use_or_hide(uoh, cm)?;
                let hide = uoh.kind == ast::UseKind::Hide;
                self.fact_check(hide, &facts.facts);
                if facts.facts.len() + facts.defs.len() == 0 {
                    self.error(Some(uoh.range), "Empty USE or HIDE statement.".to_owned());
                }
                let node = self.add(
                    Some(uoh.range),
                    NodeKind::UseOrHide(UseOrHide {
                        hide,
                        facts: facts.facts,
                        defs: facts.defs,
                        only: facts.only,
                    }),
                );
                self.module_mut(cm).top_level.push(node);
            }
            Unit::Recursive(decls) => self.process_recursive(decls, cm),
            Unit::Separator => {}
        }
        Ok(())
    }

    /// Fills the module's views of its context (`getConstantDecls()` and friends), which
    /// SANY computes from the context on demand
    ///
    /// `ModuleNode` reverses each view it reads: the declarations come from the hash table,
    /// so they end up in reverse hash order, while the definitions come from the newest-first
    /// pair list, so they end up oldest first
    fn finish_module(&mut self, node: NodeId, ctx: CtxId) {
        let context = &self.table.contexts[ctx.0];
        let mut constants = Vec::new();
        let mut variables = Vec::new();
        for (space, _, sym) in context.current() {
            match &self.graph[sym].kind {
                NodeKind::OpDecl(decl) if space == Space::Symbol => match decl.kind {
                    kind::CONSTANT_DECL => constants.push(sym),
                    kind::VARIABLE_DECL => variables.push(sym),
                    _ => {}
                },
                _ => {}
            }
        }
        constants.reverse();
        variables.reverse();
        let mut op_defs = Vec::new();
        let mut context_defs = Vec::new();
        let mut thm_defs = Vec::new();
        for &(space, _, sym) in context.pairs() {
            if space != Space::Symbol {
                continue;
            }
            match &self.graph[sym].kind {
                NodeKind::OpDef(def) => match def.kind {
                    OpDefKind::UserDefined => {
                        op_defs.push(sym);
                        context_defs.push(sym);
                    }
                    OpDefKind::ModuleInstance => context_defs.push(sym),
                    OpDefKind::BuiltIn | OpDefKind::NumberedProofStep => {}
                },
                NodeKind::ThmOrAssumpDef(_) => thm_defs.push(sym),
                _ => {}
            }
        }
        let module = self.module_mut(node);
        module.constant_decls = constants;
        module.variable_decls = variables;
        module.op_defs = op_defs;
        module.context_defs = context_defs;
        module.thm_or_ass_defs = thm_defs;
    }

    /// `processExtendsList`
    fn process_extends_list(&mut self, extends: &[Ident], cm: NodeId) -> Gen<()> {
        let mut extendees = Vec::new();
        for id in extends {
            let Some(extendee) = self.resolve_module(&id.name) else {
                return Err(
                    self.abort(Some(id.range), format!("Could not find module {}", id.name))
                );
            };
            extendees.push(extendee);
            match self.module_context(&id.name) {
                Some(ctx) => self.merge_extend_context(ctx),
                None => self.error(
                    Some(id.range),
                    format!("Couldn't find context for module `{}'.", id.name),
                ),
            }
            let ext = self.module(extendee).clone();
            let module = self.module_mut(cm);
            module.assumptions.extend(ext.assumptions);
            module.theorems.extend(ext.theorems);
            module.top_level.extend(ext.top_level);
        }
        self.module_mut(cm).extendees = extendees;
        Ok(())
    }

    /// `buildParameter`
    pub(super) fn build_parameter(
        &mut self,
        decl: &Decl,
        decl_kind: i32,
        level: i32,
        declare: bool,
    ) -> NodeId {
        let node = self.op_decl(
            decl.name.name.clone(),
            decl_kind,
            level,
            decl.arity as i32,
            decl.range,
        );
        if declare {
            self.add_symbol(decl.name.name.clone(), node);
        }
        node
    }

    /// Dispatches a definition to `processOperator`, `processFunction` or
    /// `processModuleDefinition`, returning the definition made (none for a function SANY
    /// could not define)
    pub(super) fn process_def(
        &mut self,
        def: &Def,
        defs: Defs<'_>,
        insts: Defs<'_>,
        cm: NodeId,
    ) -> Gen<Option<NodeId>> {
        Ok(match &def.kind {
            DefKind::Op { params, body } => {
                Some(self.process_operator(def, params, body, defs, cm)?)
            }
            DefKind::Fcn { bounds, body } => self.process_function(def, bounds, body, defs, cm)?,
            DefKind::Instance { params, instance } => {
                Some(self.process_module_definition(def, params, instance, defs, insts, cm)?)
            }
        })
    }

    /// `processOperator`
    fn process_operator(
        &mut self,
        def: &Def,
        params: &[Decl],
        body: &Expr,
        defs: Defs<'_>,
        cm: NodeId,
    ) -> Gen<NodeId> {
        self.push_new_context();
        let params: Vec<NodeId> = params
            .iter()
            .map(|p| {
                self.formal_param(
                    p.op_param_name().clone(),
                    p.arity as i32,
                    Some(p.range),
                    true,
                )
            })
            .collect();
        let name = def.name.name.clone();
        let mut odn = None;
        let mut is_recursive = false;
        if let Some(symbol) = self.resolve_symbol(&name) {
            if matches!(self.graph[symbol].kind, NodeKind::OpDef(_)) {
                odn = Some(symbol);
            }
            match odn {
                Some(o) if self.op_def(o).in_recursive && !self.op_def(o).is_defined => {
                    if self.op_def(o).let_in_level == self.cur_level as i32 {
                        is_recursive = true;
                        let mut params_match = self.op_def(o).params.len() == params.len();
                        if params_match {
                            // SANY overwrites the flag for each parameter, so only the last
                            // parameter's arity counts
                            for &p in &params {
                                params_match = self.arity(p) == 0;
                            }
                        }
                        if !params_match {
                            self.error(
                                Some(def.range),
                                format!(
                                    "Definition of {name} has different arity than its RECURSIVE declaration."
                                ),
                            );
                        }
                        self.op_def_mut(o).params = params.clone();
                    } else {
                        self.error(
                            Some(def.range),
                            format!("Recursive operator {name} defined at wrong LET/IN level."),
                        );
                        odn = None;
                    }
                }
                _ => self.error(
                    Some(def.range),
                    format!("Operator {name} already defined or declared."),
                ),
            }
        }
        self.push_ls();
        let body = self.generate_expression(body, cm)?;
        self.pop_context();
        let result = match odn {
            Some(o) if is_recursive => {
                self.end_op_def_node(o, body, def.range)?;
                o
            }
            _ => {
                let o = self.user_op_def(UserOpDef {
                    name: name.clone(),
                    params,
                    local: def.local,
                    body,
                    module: Some(cm),
                    range: def.range,
                    defined: true,
                    source: None,
                });
                self.add_symbol(name, o);
                self.set_op_def_recursion_fields(o, cm);
                o
            }
        };
        let labels = self.pop_label_node_set();
        self.op_def_mut(result).labels = labels;
        if let Some(defs) = defs {
            defs.push(result);
        }
        Ok(result)
    }

    /// `processQuantBoundArgs`: every domain is generated before any bound name is declared
    pub(super) fn process_quant_bound_args(
        &mut self,
        bounds: &[QuantBound],
        cm: NodeId,
    ) -> Gen<Binders> {
        let mut domains = Vec::with_capacity(bounds.len());
        for bound in bounds {
            let set = self.generate_expression(&bound.set, cm)?;
            domains.push(self.or_null(set));
        }
        let mut params = Vec::with_capacity(bounds.len());
        let mut tuples = Vec::with_capacity(bounds.len());
        for bound in bounds {
            tuples.push(bound.tuple);
            params.push(
                bound
                    .names
                    .iter()
                    .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
                    .collect(),
            );
        }
        Ok(Binders::bounded(params, tuples, domains))
    }

    /// `processFunction`: returns the function's definition, none when SANY makes none
    fn process_function(
        &mut self,
        def: &Def,
        bounds: &[QuantBound],
        body: &Expr,
        defs: Defs<'_>,
        cm: NodeId,
    ) -> Gen<Option<NodeId>> {
        let new_ctx = self.push_new_context();
        let quants = self.process_quant_bound_args(bounds, cm)?;
        let name = def.name.name.clone();
        let symbol = self.resolve_symbol(&name);
        let fcn_decl = self.formal_param(name.clone(), 0, Some(def.range), symbol.is_none());
        self.pop_context();
        // the function's own name is the one unbounded symbol beside the bound parameters
        let oan = self.appl_bound(
            op::NON_RECURSIVE_FCN_SPEC,
            Vec::new(),
            Binders {
                unbounded: Some(vec![fcn_decl]),
                ..quants.clone()
            },
            def.range,
        );
        let mut odn = None;
        match symbol {
            None => {
                let o = self.user_op_def(UserOpDef {
                    name: name.clone(),
                    params: Vec::new(),
                    local: def.local,
                    body: Some(oan),
                    module: Some(cm),
                    range: def.range,
                    defined: true,
                    source: None,
                });
                self.add_symbol(name.clone(), o);
                self.set_op_def_recursion_fields(o, cm);
                odn = Some(o);
            }
            Some(symbol) => {
                if matches!(self.graph[symbol].kind, NodeKind::OpDef(_)) {
                    odn = Some(symbol);
                }
                match odn {
                    Some(o) if self.op_def(o).in_recursive && !self.op_def(o).is_defined => {
                        if self.op_def(o).let_in_level == self.cur_level as i32 {
                            if self.op_def(o).arity == 0 {
                                self.end_op_def_node(o, Some(oan), def.range)?;
                            } else {
                                self.error(
                                    Some(def.range),
                                    format!(
                                        "Function {name} has operator arguments in its RECURSIVE declaration."
                                    ),
                                );
                            }
                        } else {
                            self.error(
                                Some(def.range),
                                format!("Recursive function {name} defined at wrong LET/IN level."),
                            );
                            odn = None;
                        }
                    }
                    _ => self.error(
                        Some(def.range),
                        format!("Function name `{name}' already defined or declared."),
                    ),
                }
            }
        }
        if let Some(o) = odn {
            if let Some(defs) = defs {
                defs.push(o);
            }
            self.push_context(new_ctx);
        }
        self.functions.push((name, oan));
        self.push_ls();
        self.push_formal_params(quants.bounded_names());
        let body = self.generate_expression(body, cm)?;
        self.pop_formal_params();
        let labels = self.pop_label_node_set();
        if let Some(o) = odn {
            self.op_def_mut(o).labels = labels;
        }
        self.functions.pop();
        let nrfs = self.builtin(op::NON_RECURSIVE_FCN_SPEC);
        if let NodeKind::OpAppl(appl) = &mut self.graph[oan].kind {
            appl.operands = vec![body];
            // `makeNonRecursive`: a function that never calls itself binds no name
            if appl.operator == nrfs {
                appl.unbounded = None;
            }
        }
        if odn.is_some() {
            self.pop_context();
        }
        Ok(odn)
    }

    /// `processLetIn`
    pub(super) fn process_let_in(
        &mut self,
        items: &[LetItem],
        body: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<Option<NodeId>> {
        let mut defs = Vec::new();
        let mut insts = Vec::new();
        let let_ctx = self.push_new_context();
        if self.cur_level + 1 < MAX_LET_IN_LEVEL {
            self.cur_level += 1;
        } else {
            return Err(self.abort(
                Some(range),
                format!("LETs nested more than {MAX_LET_IN_LEVEL} deep."),
            ));
        }
        self.unresolved_cnt[self.cur_level] = 0;
        for item in items {
            match item {
                LetItem::Def(def) => {
                    self.process_def(def, Some(&mut defs), Some(&mut insts), cm)?;
                }
                LetItem::Recursive(decls) => self.process_recursive(decls, cm),
            }
        }
        self.check_for_undefined_recursive_ops(cm);
        self.cur_level = self.cur_level.saturating_sub(1);
        let body = self.generate_expression(body, cm)?;
        let body = self.or_null(body);
        let node = self.add(
            Some(range),
            NodeKind::LetIn(LetIn {
                op_defs: defs,
                insts,
                body,
            }),
        );
        self.table.let_contexts.insert(node, let_ctx);
        self.pop_context();
        Ok(Some(node))
    }

    /// `processRecursive`
    fn process_recursive(&mut self, decls: &[Decl], cm: NodeId) {
        if self.unresolved_sum == 0 {
            self.recursive_section_count += 1;
        }
        let count = decls.len() as i32;
        self.unresolved_cnt[self.cur_level] += count;
        self.unresolved_sum += count;
        for decl in decls {
            // SANY gives the declaration nameless placeholder parameters
            let params = (0..decl.arity)
                .map(|_| self.formal_param(Rc::from(""), 0, None, false))
                .collect();
            self.start_op_def_node(decl.name.name.clone(), decl.range, params, cm);
        }
    }

    /// `startOpDefNode`
    fn start_op_def_node(
        &mut self,
        name: Rc<str>,
        range: Range,
        params: Vec<NodeId>,
        cm: NodeId,
    ) -> NodeId {
        let odn = self.user_op_def(UserOpDef {
            name: name.clone(),
            params,
            local: false,
            body: None,
            module: Some(cm),
            range,
            defined: false,
            source: None,
        });
        self.add_symbol(name, odn);
        self.recursive_decls.entry(cm).or_default().push(odn);
        let cur_level = self.cur_level as i32;
        let section = self.recursive_section_count;
        let def = self.op_def_mut(odn);
        def.let_in_level = cur_level;
        def.in_recursive = true;
        def.in_recursive_section = true;
        def.recursive_section = section;
        self.module_mut(cm).op_defs_in_recursive_section.push(odn);
        odn
    }

    /// `endOpDefNode`: the definition of a RECURSIVE declaration, which takes the
    /// definition's location
    fn end_op_def_node(&mut self, odn: NodeId, body: Option<NodeId>, range: Range) -> Gen<()> {
        let loc = self.loc(range);
        self.graph[odn].loc = loc;
        let def = self.op_def_mut(odn);
        def.is_defined = true;
        def.body = body;
        if def.in_recursive {
            self.unresolved_cnt[self.cur_level] -= 1;
            self.unresolved_sum -= 1;
            if self.unresolved_sum < 0 {
                return Err(self.abort(
                    Some(range),
                    "Defined more recursive operators than were declared in RECURSIVE statements."
                        .to_owned(),
                ));
            }
        }
        Ok(())
    }

    /// `checkForUndefinedRecursiveOps`
    pub(super) fn check_for_undefined_recursive_ops(&mut self, cm: NodeId) {
        if self.unresolved_cnt[self.cur_level] <= 0 {
            return;
        }
        let decls = self.recursive_decls.get(&cm).cloned().unwrap_or_default();
        for odn in decls {
            let def = self.op_def(odn);
            if def.let_in_level == self.cur_level as i32 && def.in_recursive && !def.is_defined {
                let name = def.name.clone();
                self.error_at(
                    odn,
                    format!("Symbol {name} declared in RECURSIVE statement but not defined."),
                );
            }
        }
        self.unresolved_sum -= self.unresolved_cnt[self.cur_level];
    }

    /// The `OpDefNode` constructor for a module instance name
    fn module_instance_def(
        &mut self,
        name: Rc<str>,
        params: Vec<NodeId>,
        local: bool,
        module: Option<NodeId>,
        range: Range,
        source: Option<NodeId>,
    ) -> NodeId {
        let node = self.add(
            Some(range),
            NodeKind::OpDef(OpDef {
                kind: OpDefKind::ModuleInstance,
                name: name.clone(),
                arity: params.len() as i32,
                params,
                body: None,
                local,
                source,
                originally_defined_in: module,
                step_node: None,
                let_in_level: -1,
                in_recursive: false,
                in_recursive_section: false,
                recursive_section: -1,
                is_defined: false,
                labels: None,
                compound_id: None,
                levels: Default::default(),
            }),
        );
        self.add_symbol(name, node);
        node
    }

    /// The `ThmOrAssumpDefNode` constructor; the caller declares it when SANY passes the
    /// symbol table
    pub(super) fn thm_or_assump_def(&mut self, def: ThmDef) -> NodeId {
        let ThmDef {
            name,
            theorem,
            body,
            module,
            range,
            params,
            source,
        } = def;
        self.add(
            Some(range),
            NodeKind::ThmOrAssumpDef(ThmOrAssumpDef {
                name,
                theorem,
                body,
                thm_or_assump: None,
                originally_defined_in: module,
                suffices: false,
                labels: None,
                arity: params.len() as i32,
                params,
                source,
                local: false,
                levels: Default::default(),
            }),
        )
    }

    pub(super) fn thm_def_mut(&mut self, node: NodeId) -> &mut ThmOrAssumpDef {
        match &mut self.graph[node].kind {
            NodeKind::ThmOrAssumpDef(def) => def,
            other => unreachable!("expected a ThmOrAssumpDefNode, found {other:?}"),
        }
    }

    pub(super) fn thm_def(&self, node: NodeId) -> &ThmOrAssumpDef {
        match &self.graph[node].kind {
            NodeKind::ThmOrAssumpDef(def) => def,
            other => unreachable!("expected a ThmOrAssumpDefNode, found {other:?}"),
        }
    }

    /// `ThmOrAssumpDefNode.construct`: completes a theorem or step name made before its body
    pub(super) fn construct_thm(&mut self, tadn: NodeId, body: Option<NodeId>, cm: NodeId) {
        let def = self.thm_def_mut(tadn);
        def.theorem = true;
        def.body = body;
        def.originally_defined_in = Some(cm);
        let name = def.name.clone();
        self.add_symbol(name, tadn);
    }

    /// The symbols of the context `ctx` in `getByClass` order, which walks its hash table
    fn context_symbols(&self, ctx: CtxId) -> Vec<NodeId> {
        self.table.contexts[ctx.0]
            .current()
            .filter(|&(space, _, _)| space == Space::Symbol)
            .map(|(_, _, node)| node)
            .collect()
    }

    /// `processModuleDefinition`: `I(params) == INSTANCE M WITH ...`
    fn process_module_definition(
        &mut self,
        def: &Def,
        params: &[Decl],
        instance: &ast::Instance,
        mut defs: Defs<'_>,
        insts: Defs<'_>,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let local = def.local;
        let name = def.name.name.clone();
        let mut args = Vec::new();
        if !params.is_empty() {
            self.push_new_context();
            for p in params {
                args.push(self.formal_param(
                    p.instance_param_name().clone(),
                    p.arity as i32,
                    Some(p.range),
                    true,
                ));
            }
        }
        let module_name = &instance.module.name;
        let instancee_ctx = self.module_context(module_name);
        let instancee = self.resolve_module(module_name);
        // SANY returns without popping the parameters' context
        let Some(instancee_ctx) = instancee_ctx else {
            self.error(
                Some(instance.module.range),
                format!("Module {module_name} does not have a context."),
            );
            return Ok(self.nulls().odn);
        };
        let Some(instancee) = instancee else {
            self.error(
                Some(instance.module.range),
                format!("Module name {module_name} is not known in current context."),
            );
            return Ok(self.nulls().odn);
        };
        self.module_mut(instancee).is_instantiated = true;
        let substs = self.process_subst(instance, def.range, instancee_ctx, instancee, cm)?;
        if !params.is_empty() {
            self.pop_context();
        }
        let symbols = self.context_symbols(instancee_ctx);
        for &odn in &symbols {
            let NodeKind::OpDef(old) = &self.graph[odn].kind else {
                continue;
            };
            if old.local || !matches!(old.kind, OpDefKind::UserDefined | OpDefKind::ModuleInstance)
            {
                continue;
            }
            let old = old.clone();
            let qualified: Rc<str> = Rc::from(format!("{name}!{}", old.name));
            let new_params = [args.as_slice(), old.params.as_slice()].concat();
            let source = Some(self.source_of(odn));
            let new_odn = if old.kind == OpDefKind::UserDefined {
                let (body, compound_id) = if substs.is_empty() {
                    (old.body, None)
                } else {
                    let body = self.or_null(old.body);
                    let wrapped =
                        self.subst_in(false, substs.clone(), body, cm, instancee, def.range);
                    let mut cid = vec![name.clone()];
                    cid.extend(
                        old.compound_id
                            .clone()
                            .unwrap_or_else(|| vec![old.name.clone()]),
                    );
                    (Some(wrapped), Some(cid))
                };
                let n = self.user_op_def(UserOpDef {
                    name: qualified.clone(),
                    params: new_params,
                    local,
                    body,
                    module: Some(cm),
                    range: def.range,
                    defined: true,
                    source,
                });
                self.add_symbol(qualified, n);
                self.op_def_mut(n).compound_id = compound_id;
                self.set_op_def_recursion_fields(n, cm);
                self.op_def_mut(n).labels = old.labels.clone();
                n
            } else {
                self.module_instance_def(
                    qualified,
                    new_params,
                    local,
                    old.originally_defined_in,
                    def.range,
                    source,
                )
            };
            if let Some(defs) = defs.as_deref_mut() {
                defs.push(new_odn);
            }
        }
        for &ta in &symbols {
            let NodeKind::ThmOrAssumpDef(old) = &self.graph[ta].kind else {
                continue;
            };
            if old.local {
                continue;
            }
            let old = old.clone();
            let qualified: Rc<str> = Rc::from(format!("{name}!{}", old.name));
            let new_params = [args.as_slice(), old.params.as_slice()].concat();
            let body = if substs.is_empty() {
                old.body
            } else {
                let body = self.or_null(old.body);
                Some(self.subst_in(true, substs.clone(), body, cm, instancee, def.range))
            };
            let source = Some(self.source_of(ta));
            let n = self.thm_or_assump_def(ThmDef {
                name: qualified.clone(),
                theorem: old.theorem,
                body,
                module: Some(cm),
                range: def.range,
                params: new_params,
                source,
            });
            self.add_symbol(qualified, n);
            let new = self.thm_def_mut(n);
            new.local = local;
            new.labels = old.labels.clone();
            if let Some(defs) = defs.as_deref_mut() {
                defs.push(n);
            }
        }
        let inst = self.add(
            Some(def.range),
            NodeKind::Instance(Instance {
                name: Some(name.clone()),
                params: args.clone(),
                module: instancee,
                substs,
                local,
                step_name: None,
            }),
        );
        match insts {
            Some(insts) => insts.push(inst),
            None => {
                let module = self.module_mut(cm);
                module.instantiations.push(inst);
                module.top_level.push(inst);
            }
        }
        let module_def = self.module_instance_def(name, args, local, Some(cm), def.range, None);
        if let Some(defs) = defs {
            defs.push(module_def);
        }
        Ok(module_def)
    }

    /// A `SubstInNode` or `APSubstInNode` wrapping `body`
    pub(super) fn subst_in(
        &mut self,
        ap: bool,
        substs: Vec<Subst>,
        body: NodeId,
        instantiating: NodeId,
        instantiated: NodeId,
        range: Range,
    ) -> NodeId {
        self.add(
            Some(range),
            NodeKind::SubstIn(SubstIn {
                ap,
                substs,
                body,
                instantiating,
                instantiated,
            }),
        )
    }

    /// `generateSubst`: the replacement for one `target <- value`
    fn generate_subst(
        &mut self,
        instancee_ctx: CtxId,
        target: &Ident,
        value: &OpOrExpr,
        cm: NodeId,
    ) -> Gen<Option<NodeId>> {
        let symbol = self.table.contexts[instancee_ctx.0].symbol(&target.name);
        let Some(symbol) = symbol.filter(|&s| matches!(self.graph[s].kind, NodeKind::OpDecl(_)))
        else {
            self.error(
                Some(target.range),
                format!(
                    "Identifier '{}' is not a legal target of a substitution. \nA legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. \n(Also, check for warnings about multiple declarations of this same identifier.)",
                    target.name
                ),
            );
            return Ok(Some(self.null_oan()));
        };
        let result = if self.arity(symbol) == 0 {
            self.generate_arg_expr(value, cm)?
        } else {
            Some(self.generate_op_arg(symbol, value, cm)?)
        };
        self.check_substitution_for_correct_arity(symbol, result);
        Ok(result)
    }

    /// `checkSubstitutionForCorrectArity`
    fn check_substitution_for_correct_arity(&mut self, target: NodeId, value: Option<NodeId>) {
        let expected = self.arity(target);
        let actual = match value.map(|v| &self.graph[v].kind) {
            Some(NodeKind::OpArg(arg)) => arg.arity,
            _ => 0,
        };
        if actual != expected {
            // `nullOpArg`, which a failed `generateOpArg` gives, has no location
            let range = value.and_then(|v| self.range_of(v));
            let name = self.name(target);
            self.error(
                range,
                format!(
                    "An operator must be substituted for symbol '{name}', and it must have arity {expected}."
                ),
            );
        }
    }

    /// `generateOpArg`: an operator substituted for a constant operator
    fn generate_op_arg(&mut self, target: NodeId, value: &OpOrExpr, cm: NodeId) -> Gen<NodeId> {
        let arity = self.arity(target);
        let name = self.name(target);
        match value {
            OpOrExpr::Lambda(lambda) => {
                let def = self.generate_lambda(lambda, cm)?;
                Ok(self.op_arg(def, lambda.range))
            }
            OpOrExpr::Op(ident) => Ok(match self.gen_id(&ident.name, ident.range) {
                Some(op) => self.op_arg(op, ident.range),
                None => self.nulls().op_arg,
            }),
            OpOrExpr::Expr(expr) => {
                let Some(gid) = super::expr::general_id(expr) else {
                    self.error(
                        Some(expr.range),
                        format!(
                            "Arity {arity} operator (not an expression) is expected \nto substitute for CONSTANT '{name}'."
                        ),
                    );
                    return Ok(self.nulls().op_arg);
                };
                let sel = super::select::Selector::new(gid, self);
                let node = self.selector_to_node(&sel, arity, false, false, cm)?;
                if matches!(self.graph[node].kind, NodeKind::OpArg(_)) {
                    Ok(node)
                } else if !self.report.is_success() {
                    Ok(self.nulls().op_arg)
                } else {
                    Err(self.abort(
                        Some(expr.range),
                        "Internal error: Expected an operator argument but found something else."
                            .to_owned(),
                    ))
                }
            }
        }
    }

    /// `processSubst`: the substitutions of an INSTANCE, implicit ones first
    fn process_subst(
        &mut self,
        instance: &ast::Instance,
        range: Range,
        instancee_ctx: CtxId,
        _instancee: NodeId,
        cm: NodeId,
    ) -> Gen<Vec<Subst>> {
        let decls: Vec<NodeId> = self
            .context_symbols(instancee_ctx)
            .into_iter()
            .filter(|&s| matches!(self.graph[s].kind, NodeKind::OpDecl(_)))
            .collect();
        // `constructSubst`: each declaration the instancer has a symbol of the same name for
        let mut substs = Vec::new();
        for &decl in &decls {
            let name = self.name(decl);
            let Some(symbol) = self.resolve_symbol(&name) else {
                continue;
            };
            let decl_kind = self.kind_of(decl);
            let expr = if decl_kind == kind::VARIABLE_DECL
                || (decl_kind == kind::CONSTANT_DECL && self.arity(decl) == 0)
            {
                self.appl_checked(symbol, Vec::new(), range)?
            } else {
                self.op_arg(symbol, range)
            };
            substs.push(Subst {
                op: decl,
                expr,
                implicit: true,
            });
        }
        for subst in &instance.substs {
            let rhs = self.generate_subst(instancee_ctx, &subst.target, &subst.value, cm)?;
            self.add_explicit_substitute(
                &mut substs,
                instancee_ctx,
                &subst.target.name,
                subst.value.range(),
                rhs,
            );
        }
        for subst in substs.clone() {
            if subst.implicit {
                self.check_substitution_for_correct_arity(subst.op, Some(subst.expr));
            }
        }
        // `matchAll`
        for &decl in &decls {
            let name = self.name(decl);
            if !substs.iter().any(|s| self.name(s.op) == name) {
                let at = self.where_is(decl);
                let module = self.name(cm);
                self.error(
                    Some(range),
                    format!(
                        "Substitution missing for symbol {name} declared at {at} \nand instantiated in module {module}."
                    ),
                );
            }
        }
        Ok(substs)
    }

    /// `SubstInNode.addExplicitSubstitute`
    fn add_explicit_substitute(
        &mut self,
        substs: &mut Vec<Subst>,
        instancee_ctx: CtxId,
        lhs: &str,
        range: Range,
        sub: Option<NodeId>,
    ) {
        let sub = self.or_null(sub);
        if let Some(i) = substs.iter().position(|s| &*self.name(s.op) == lhs) {
            if substs[i].implicit {
                substs[i].expr = sub;
                substs[i].implicit = false;
            } else {
                self.error(
                    Some(range),
                    format!("Multiple substitutions for symbol '{lhs}' in substitution."),
                );
            }
        } else if let Some(symbol) = self.table.contexts[instancee_ctx.0].symbol(lhs)
            && matches!(self.graph[symbol].kind, NodeKind::OpDecl(_))
        {
            substs.push(Subst {
                op: symbol,
                expr: sub,
                implicit: false,
            });
        }
    }

    /// `generateInstance`: an unnamed INSTANCE, at top level or as a proof step
    pub(super) fn generate_instance(
        &mut self,
        instance: &ast::Instance,
        local: bool,
        cm: NodeId,
        top_level: bool,
    ) -> Gen<NodeId> {
        let module_id = &instance.module.name;
        let Some(ctx) = self.module_context(module_id) else {
            return Err(self.abort(
                Some(instance.module.range),
                format!("Internal error: No context available for module `{module_id}'."),
            ));
        };
        let Some(instancee) = self.resolve_module(module_id) else {
            return Err(self.abort(
                Some(instance.module.range),
                format!("Could not find module {module_id}"),
            ));
        };
        self.module_mut(instancee).is_instantiated = true;
        let range = instance.range;
        let substs = self.process_subst(instance, range, ctx, instancee, cm)?;
        let symbols = self.context_symbols(ctx);
        let instancee_free = self.is_parameter_free(instancee);
        for &odn in &symbols {
            let NodeKind::OpDef(old) = &self.graph[odn].kind else {
                continue;
            };
            if old.kind != OpDefKind::UserDefined || old.local {
                continue;
            }
            let old = old.clone();
            let source = Some(self.source_of(odn));
            let origin_free = old
                .originally_defined_in
                .is_none_or(|m| self.is_parameter_free(m));
            let new = if instancee_free || origin_free {
                let copy = if instancee_free {
                    local
                } else {
                    local && top_level
                };
                if copy {
                    let n = self.user_op_def(UserOpDef {
                        name: old.name.clone(),
                        params: old.params.clone(),
                        local,
                        body: old.body,
                        module: old.originally_defined_in,
                        range,
                        defined: true,
                        source,
                    });
                    self.add_symbol(old.name.clone(), n);
                    self.op_def_mut(n).labels = old.labels.clone();
                    n
                } else {
                    self.add_symbol(old.name.clone(), odn);
                    odn
                }
            } else {
                let body = self.or_null(old.body);
                let wrapped = self.subst_in(false, substs.clone(), body, cm, instancee, range);
                let n = self.user_op_def(UserOpDef {
                    name: old.name.clone(),
                    params: old.params.clone(),
                    local,
                    body: Some(wrapped),
                    module: Some(cm),
                    range,
                    defined: true,
                    source,
                });
                self.add_symbol(old.name.clone(), n);
                self.op_def_mut(n).labels = old.labels.clone();
                n
            };
            self.set_op_def_recursion_fields(new, cm);
        }
        for &ta in &symbols {
            let NodeKind::ThmOrAssumpDef(old) = &self.graph[ta].kind else {
                continue;
            };
            if old.local {
                continue;
            }
            let old = old.clone();
            let source = Some(self.source_of(ta));
            let origin_free = old
                .originally_defined_in
                .is_none_or(|m| self.is_parameter_free(m));
            if !instancee_free {
                if origin_free {
                    if local && top_level {
                        let n = self.thm_or_assump_def(ThmDef {
                            name: old.name.clone(),
                            theorem: old.theorem,
                            body: old.body,
                            module: Some(cm),
                            range,
                            params: old.params.clone(),
                            source,
                        });
                        self.add_symbol(old.name.clone(), n);
                        self.thm_def_mut(n).local = true;
                    }
                    // otherwise SANY keeps the old node without adding it to the symbol
                    // table, unlike the matching cases for operators
                } else {
                    let body = self.or_null(old.body);
                    let wrapped = self.subst_in(true, substs.clone(), body, cm, instancee, range);
                    let n = self.thm_or_assump_def(ThmDef {
                        name: old.name.clone(),
                        theorem: old.theorem,
                        body: Some(wrapped),
                        module: Some(cm),
                        range,
                        params: old.params.clone(),
                        source,
                    });
                    self.add_symbol(old.name.clone(), n);
                    let new = self.thm_def_mut(n);
                    new.local = local;
                    new.labels = old.labels.clone();
                }
            } else if local && top_level {
                let n = self.thm_or_assump_def(ThmDef {
                    name: old.name.clone(),
                    theorem: old.theorem,
                    body: old.body,
                    module: old.originally_defined_in,
                    range,
                    params: old.params.clone(),
                    source,
                });
                self.add_symbol(old.name.clone(), n);
                let new = self.thm_def_mut(n);
                new.local = local;
                new.labels = old.labels.clone();
            } else {
                self.add_symbol(old.name.clone(), ta);
            }
        }
        let inst = self.add(
            Some(range),
            NodeKind::Instance(Instance {
                name: None,
                params: Vec::new(),
                module: instancee,
                substs,
                local,
                step_name: None,
            }),
        );
        if top_level {
            let module = self.module_mut(cm);
            module.instantiations.push(inst);
            module.top_level.push(inst);
        }
        Ok(inst)
    }

    /// `processTheorem`
    fn process_theorem(&mut self, theorem: &ast::Theorem, cm: NodeId) -> Gen<()> {
        let tadn = theorem.name.as_ref().map(|name| {
            self.push_ls();
            self.unconstructed_thm(name.name.clone(), theorem.range)
        });
        let mut assume_prove = None;
        let body = match &theorem.body {
            ast::AssumeProveOrExpr::AssumeProve(ap) if ap.label.is_none() => {
                self.current_goal = tadn;
                self.push_new_context();
                let node = self.generate_assume_prove(ap, cm)?;
                self.current_goal = None;
                assume_prove = Some(node);
                Some(node)
            }
            ast::AssumeProveOrExpr::AssumeProve(ap) => self.generate_labeled_ap(ap, cm, false)?,
            ast::AssumeProveOrExpr::Expr(expr) => self.generate_expression(expr, cm)?,
        };
        if let Some(tadn) = tadn {
            let assume_ctx = assume_prove.map(|_| {
                let ctx = self.top();
                self.pop_context();
                ctx
            });
            self.construct_thm(tadn, body, cm);
            let labels = self.pop_label_node_set();
            self.thm_def_mut(tadn).labels = labels;
            if let Some(ctx) = assume_ctx {
                self.push_context(ctx);
            }
        }
        let proof = match &theorem.proof {
            Some(proof) => self.generate_proof(proof, cm)?,
            None => None,
        };
        if let Some(ap) = assume_prove {
            self.pop_context();
            self.set_in_proof(ap, false);
        }
        let expr = self.or_null(body);
        let node = self.add(
            Some(theorem.range),
            NodeKind::Theorem(Theorem {
                expr,
                def: tadn,
                suffices: false,
                proof,
            }),
        );
        if let Some(tadn) = tadn {
            self.thm_def_mut(tadn).thm_or_assump = Some(node);
        }
        let module = self.module_mut(cm);
        module.theorems.push(node);
        module.top_level.push(node);
        Ok(())
    }

    /// The `ThmOrAssumpDefNode(name, stn)` constructor: a name whose body comes later
    pub(super) fn unconstructed_thm(&mut self, name: Rc<str>, range: Range) -> NodeId {
        self.thm_or_assump_def(ThmDef {
            name,
            theorem: false,
            body: None,
            module: None,
            range,
            params: Vec::new(),
            source: None,
        })
    }

    /// `processAssumption`
    fn process_assumption(
        &mut self,
        name: Option<&Ident>,
        expr: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<()> {
        if name.is_some() {
            self.push_ls();
        }
        let expr = self.generate_expression(expr, cm)?;
        let tadn = name.map(|name| {
            let tadn = self.thm_or_assump_def(ThmDef {
                name: name.name.clone(),
                theorem: false,
                body: expr,
                module: Some(cm),
                range,
                params: Vec::new(),
                source: None,
            });
            self.add_symbol(name.name.clone(), tadn);
            let labels = self.pop_label_node_set();
            self.thm_def_mut(tadn).labels = labels;
            tadn
        });
        let expr = self.or_null(expr);
        let node = self.add(
            Some(range),
            NodeKind::Assume(Assume {
                expr,
                def: tadn,
                // the syntax tree does not record whether the keyword was AXIOM
            }),
        );
        if let Some(tadn) = tadn {
            self.thm_def_mut(tadn).thm_or_assump = Some(node);
        }
        let module = self.module_mut(cm);
        module.assumptions.push(node);
        module.top_level.push(node);
        Ok(())
    }
}
