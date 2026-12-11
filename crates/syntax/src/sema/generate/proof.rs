//! ASSUME/PROVE, NEW, proofs and USE/HIDE (`generateAssumeProve`, `generateNewSymb`,
//! `generateProof`, `generateLeafProof`, `generateUseOrHide`)

use std::rc::Rc;

use super::builtins::op;
use super::context::Space;
use super::expr::general_id;
use super::select::Selector;
use super::{Binders, Gen, Generator, MAX_AP_DEPTH};
use crate::ast::{
    self, AssumeProveOrExpr, Assumption, ExprKind, Fact, NewKind, PathKind, Proof, Step, StepBody,
    TakeOrPick, UseKind,
};
use crate::sema::graph::{
    AssumeProve, DefStep, LeafProof, NewSymb, NodeId, NodeKind, NonLeafProof, OpDef, OpDefKind,
    Theorem, UseOrHide, kind, levels,
};

/// What `generateUseOrHide` collects
pub(super) struct UseFacts {
    pub(super) facts: Vec<NodeId>,
    pub(super) defs: Vec<NodeId>,
    pub(super) only: bool,
}

/// The name a step defines, `None` for an unnumbered step such as `<2>` or `<2>.`
fn step_number(step: &Step) -> Option<Rc<str>> {
    let label = &step.label.name;
    let rest = &label[label.find('>')? + 1..];
    rest.chars()
        .next()
        .is_some_and(|c| c.is_alphanumeric() || c == '_')
        .then(|| label.clone())
}

/// The level a step's number names, `None` for `<*>` and `<+>`
fn step_level(step: &Step) -> Option<i32> {
    let label = &step.label.name;
    let close = label.find('>')?;
    label.get(1..close)?.parse().ok()
}

impl Generator<'_> {
    /// `generateAssumeProve`
    pub(super) fn generate_assume_prove(
        &mut self,
        ap: &ast::AssumeProve,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let goal = if self.assume_prove_depth == 0 {
            self.current_goal
        } else {
            None
        };
        self.assume_prove_depth += 1;
        let depth = self.assume_prove_depth.min(MAX_AP_DEPTH - 1);
        let keyword = ast_keyword_range(ap);
        if ap.boxed {
            if !ap.box_prove {
                self.error(
                    Some(keyword),
                    "[]ASSUME matched by PROVE instead of []PROVE".to_owned(),
                );
            }
        } else if ap.box_prove {
            self.error(
                Some(keyword),
                "ASSUME matched by []PROVE instead of PROVE".to_owned(),
            );
        }
        let mut in_scope = vec![false];
        self.in_scope_of_ap_decl[depth] = false;
        if self.assume_prove_depth != 1 {
            self.push_new_context();
        }
        if ap.boxed {
            if self.resolve_symbol("$$InAssume").is_some() {
                self.error(
                    Some(keyword),
                    "[]ASSUME used within the scope of an ordinary ASSUME's assumptions".to_owned(),
                );
            }
        } else if self.resolve_symbol("$$InAssume").is_none() {
            let marker = self.table.in_assume;
            self.add_symbol(Rc::from("$$InAssume"), marker);
        }
        if self.assume_prove_depth == 1 {
            self.current_goal_clause = 0;
        }
        let mut assumes = Vec::with_capacity(ap.assumes.len());
        for (i, assumption) in ap.assumes.iter().enumerate() {
            in_scope.push(in_scope[i]);
            let node = match assumption {
                Assumption::AssumeProve(inner) if inner.label.is_none() => {
                    Some(self.generate_assume_prove(inner, cm)?)
                }
                Assumption::AssumeProve(inner) => self.generate_labeled_ap(inner, cm, true)?,
                Assumption::New(new) => {
                    let node = self.generate_new_symb(new, cm)?;
                    in_scope[i + 1] = true;
                    self.in_scope_of_ap_decl[depth] = true;
                    Some(node)
                }
                Assumption::Expr(expr) => self.generate_expression(expr, cm)?,
            };
            assumes.push(self.or_null(node));
            if self.assume_prove_depth == 1 {
                self.current_goal_clause += 1;
            }
        }
        let prove = self.generate_expression(&ap.prove, cm)?;
        let prove = self.or_null(prove);
        if self.assume_prove_depth != 1 {
            self.pop_context();
        }
        self.assume_prove_depth -= 1;
        Ok(self.add(
            Some(ap.range),
            NodeKind::AssumeProve(AssumeProve {
                assumes,
                prove,
                in_scope_of_decl: in_scope,
                in_proof: true,
                suffices: false,
                is_box: ap.boxed,
                goal,
            }),
        ))
    }

    pub(super) fn set_in_proof(&mut self, ap: NodeId, in_proof: bool) {
        if let NodeKind::AssumeProve(ap) = &mut self.graph[ap].kind {
            ap.in_proof = in_proof;
        }
    }

    /// `generateNewSymb`: the set is generated before the name is declared
    fn generate_new_symb(&mut self, new: &ast::NewSymb, cm: NodeId) -> Gen<NodeId> {
        let set = match &new.set {
            Some(set) => self.generate_expression(set, cm)?,
            None => None,
        };
        let (decl_kind, level) = match new.kind {
            NewKind::Constant => (kind::NEW_CONSTANT, levels::CONSTANT),
            NewKind::Variable => (kind::NEW_VARIABLE, levels::VARIABLE),
            NewKind::State => (kind::NEW_STATE, levels::VARIABLE),
            NewKind::Action => (kind::NEW_ACTION, levels::ACTION),
            NewKind::Temporal => (kind::NEW_TEMPORAL, levels::TEMPORAL),
        };
        let decl = self.build_parameter(&new.decl, decl_kind, level, true);
        Ok(self.add(Some(new.range), NodeKind::NewSymb(NewSymb { decl, set })))
    }

    /// `generateProof`: `None` is SANY's `null`, which one error path returns
    pub(super) fn generate_proof(&mut self, proof: &Proof, cm: NodeId) -> Gen<Option<NodeId>> {
        let (steps, range) = match proof {
            Proof::Steps { steps, range } => (steps, *range),
            leaf => return self.generate_leaf_proof(leaf, cm).map(Some),
        };
        let pf_ctx = self.push_new_context();
        // the parser fixes a proof's level from its first step: `<*>` and `<+>` are one
        // deeper than the enclosing proof
        let enclosing = self.proof_levels.last().copied().unwrap_or(-1);
        let proof_level = steps.first().and_then(step_level).unwrap_or(enclosing + 1);
        self.proof_levels.push(proof_level);
        let mut step_nodes = Vec::with_capacity(steps.len());
        let mut insts = Vec::new();
        let mut prev_is_infix = false;
        let mut prev_rhs: Option<NodeId> = None;
        let mut number_of_pops = 0;
        for step in steps {
            let mut assume_ctx = None;
            let mut pick_ctx = None;
            let mut is_suffices = false;
            let step_num = step_number(step);
            if step_num.is_some() && matches!(step.written.as_bytes().get(1), Some(b'*' | b'+')) {
                self.error(
                    Some(step.label.range),
                    "<*> and <+> cannot be used for a named step.".to_owned(),
                );
            }
            if step_num.is_some() {
                self.push_ls();
            }
            let tadn = step_num
                .clone()
                .map(|name| self.unconstructed_thm(name, step.label.range));
            if !matches!(step.body, StepBody::Assert { .. }) {
                prev_is_infix = false;
            }
            // the node a numbered USE, HIDE, DEFINE or INSTANCE step's number names
            let numbered_node = match &step.body {
                StepBody::Define(defs) => {
                    let mut def_nodes = Vec::new();
                    for def in defs {
                        let mut made = Vec::new();
                        let mut discarded = Vec::new();
                        // a named instance's `I!Op` definitions go nowhere, as in SANY
                        let node = match &def.kind {
                            ast::DefKind::Instance { .. } => {
                                self.process_def(def, Some(&mut discarded), Some(&mut insts), cm)?
                            }
                            _ => self.process_def(def, Some(&mut made), None, cm)?,
                        };
                        match &def.kind {
                            ast::DefKind::Instance { .. } => def_nodes.extend(node),
                            _ => def_nodes.extend(made.first().copied()),
                        }
                    }
                    let node = self.add(
                        Some(step.range),
                        NodeKind::DefStep(DefStep { defs: def_nodes }),
                    );
                    step_nodes.push(node);
                    Some(node)
                }
                StepBody::UseOrHide(uoh) => {
                    let facts = self.generate_use_or_hide(uoh, cm)?;
                    let hide = uoh.kind == UseKind::Hide;
                    if facts.facts.len() + facts.defs.len() == 0 {
                        self.error(Some(uoh.range), "Empty USE or HIDE statement.".to_owned());
                    }
                    self.fact_check(hide, &facts.facts);
                    let node = self.add(
                        Some(step.range),
                        NodeKind::UseOrHide(UseOrHide {
                            hide,
                            facts: facts.facts,
                            defs: facts.defs,
                            only: facts.only,
                        }),
                    );
                    step_nodes.push(node);
                    Some(node)
                }
                StepBody::Instance(instance) => {
                    let node = self.generate_instance(instance, false, cm, false)?;
                    if let NodeKind::Instance(inst) = &mut self.graph[node].kind {
                        inst.step_name = step_num.clone();
                    }
                    step_nodes.push(node);
                    Some(node)
                }
                body => {
                    let mut assume_prove = None;
                    let mut is_pick = false;
                    let body_node = match body {
                        StepBody::Assert { suffices, body } => {
                            is_suffices = *suffices;
                            match body {
                                AssumeProveOrExpr::AssumeProve(ap) if ap.label.is_none() => {
                                    self.push_new_context();
                                    self.current_goal = tadn;
                                    let node = self.generate_assume_prove(ap, cm)?;
                                    if is_suffices
                                        && let NodeKind::AssumeProve(ap) =
                                            &mut self.graph[node].kind
                                    {
                                        ap.suffices = true;
                                    }
                                    self.current_goal = None;
                                    assume_ctx = Some(self.top());
                                    self.pop_context();
                                    prev_is_infix = false;
                                    assume_prove = Some(node);
                                    Some(node)
                                }
                                AssumeProveOrExpr::AssumeProve(ap) => {
                                    let node = self.generate_labeled_ap(ap, cm, false)?;
                                    if is_suffices {
                                        Some(self.appl(op::SUFFICES, vec![node], step.range))
                                    } else {
                                        prev_is_infix = false;
                                        node
                                    }
                                }
                                AssumeProveOrExpr::Expr(expr) if is_suffices => {
                                    let node = self.generate_expression(expr, cm)?;
                                    Some(self.appl(op::SUFFICES, vec![node], step.range))
                                }
                                AssumeProveOrExpr::Expr(expr) => {
                                    let cur_lhs = match &expr.kind {
                                        ExprKind::Infix(name, lhs, rhs) => Some((name, lhs, rhs)),
                                        _ => None,
                                    };
                                    let at_lhs = cur_lhs.is_some_and(|(_, lhs, _)| {
                                        general_id(lhs).is_some_and(|gid| {
                                            matches!(
                                                gid.path.as_slice(),
                                                [elem] if matches!(&elem.kind, PathKind::Name(id) if &*id.name == "@")
                                            )
                                        })
                                    });
                                    let node = if prev_is_infix
                                        && at_lhs
                                        && let Some((name, lhs, rhs)) = cur_lhs
                                    {
                                        // `@` at the start of a step continues the previous
                                        // step's infix formula: it stands for that formula's
                                        // right-hand side
                                        let Some(opn) = self.gen_id(&name.name, name.range) else {
                                            self.error(
                                                Some(expr.range),
                                                format!(
                                                    "Couldn't resolve infix operator symbol `{}'.",
                                                    name.name
                                                ),
                                            );
                                            // SANY returns here without popping its contexts
                                            return Ok(None);
                                        };
                                        let rhs = self.generate_expression(rhs, cm)?;
                                        let nop = self.appl(op::NOP, vec![prev_rhs], lhs.range);
                                        Some(self.appl_checked(
                                            opn,
                                            vec![Some(nop), rhs],
                                            expr.range,
                                        )?)
                                    } else {
                                        self.generate_expression(expr, cm)?
                                    };
                                    prev_is_infix = false;
                                    if cur_lhs.is_some()
                                        && let Some(node) = node
                                        && let NodeKind::OpAppl(appl) = &self.graph[node].kind
                                        && appl.operands.len() > 1
                                    {
                                        prev_is_infix = true;
                                        prev_rhs = appl.operands[1];
                                    }
                                    node
                                }
                            }
                        }
                        StepBody::Have(expr) | StepBody::Case(expr) => {
                            let name = if matches!(body, StepBody::Have(_)) {
                                op::HAVE
                            } else {
                                op::PFCASE
                            };
                            let arg = self.generate_expression(expr, cm)?;
                            Some(self.appl(name, vec![arg], step.range))
                        }
                        StepBody::Take(names) | StepBody::Pick(names, _) => {
                            let pred = match body {
                                StepBody::Pick(_, pred) => Some(pred),
                                _ => None,
                            };
                            let name = if pred.is_some() { op::PICK } else { op::TAKE };
                            if pred.is_some() {
                                is_pick = true;
                                self.push_new_context();
                            }
                            match names {
                                TakeOrPick::Bounded(bounds) => {
                                    let binders = self.process_quant_bound_args(bounds, cm)?;
                                    let args = match pred {
                                        Some(pred) => {
                                            pick_ctx = Some(self.top());
                                            self.push_formal_params(binders.bounded_names());
                                            let arg = self.generate_expression(pred, cm)?;
                                            self.pop_formal_params();
                                            self.pop_context();
                                            vec![arg]
                                        }
                                        None => Vec::new(),
                                    };
                                    Some(self.appl_bound(name, args, binders, step.range))
                                }
                                TakeOrPick::Unbounded(ids) => {
                                    let params: Vec<NodeId> = ids
                                        .iter()
                                        .map(|id| {
                                            self.formal_param(
                                                id.name.clone(),
                                                0,
                                                Some(id.range),
                                                true,
                                            )
                                        })
                                        .collect();
                                    let args = match pred {
                                        Some(pred) => {
                                            pick_ctx = Some(self.top());
                                            self.push_formal_params(params.clone());
                                            let arg = self.generate_expression(pred, cm)?;
                                            self.pop_formal_params();
                                            self.pop_context();
                                            vec![arg]
                                        }
                                        None => Vec::new(),
                                    };
                                    Some(self.appl_bound(
                                        name,
                                        args,
                                        Binders::unbounded(params),
                                        step.range,
                                    ))
                                }
                            }
                        }
                        StepBody::Witness(exprs) => {
                            let mut args = Vec::with_capacity(exprs.len());
                            for expr in exprs {
                                args.push(self.generate_expression(expr, cm)?);
                            }
                            Some(self.appl(op::WITNESS, args, step.range))
                        }
                        StepBody::Qed => Some(self.appl(op::QED, Vec::new(), step.range)),
                        StepBody::Define(_) | StepBody::UseOrHide(_) | StepBody::Instance(_) => {
                            unreachable!("handled above")
                        }
                    };
                    if let Some(tadn) = tadn {
                        self.construct_thm(tadn, body_node, cm);
                        let labels = self.pop_label_node_set();
                        let def = self.thm_def_mut(tadn);
                        def.labels = labels;
                        if is_suffices {
                            def.suffices = true;
                        }
                    }
                    let is_ap = assume_prove.is_some();
                    let proof = match &step.proof {
                        Some(proof) => {
                            if is_ap && !is_suffices {
                                self.push_context(assume_ctx.expect("an ASSUME/PROVE context"));
                            }
                            let proof = self.generate_proof(proof, cm)?;
                            if is_ap && !is_suffices {
                                self.pop_context();
                            }
                            proof
                        }
                        None => None,
                    };
                    if is_ap && is_suffices {
                        number_of_pops += 1;
                        self.push_context(assume_ctx.expect("an ASSUME/PROVE context"));
                    }
                    if let Some(ap) = assume_prove {
                        self.set_in_proof(ap, false);
                    }
                    let expr = self.or_null(body_node);
                    let thm = self.add(
                        Some(step.range),
                        NodeKind::Theorem(Theorem {
                            expr,
                            def: tadn,
                            suffices: is_suffices,
                            proof,
                        }),
                    );
                    if let Some(tadn) = tadn {
                        self.thm_def_mut(tadn).thm_or_assump = Some(thm);
                    }
                    step_nodes.push(thm);
                    if is_pick {
                        // the names PICK binds stay in scope for the rest of the proof
                        let ctx = pick_ctx.expect("a PICK context");
                        let symbols: Vec<(Rc<str>, NodeId)> = self.table.contexts[ctx.0]
                            .current()
                            .filter(|&(space, _, _)| space == Space::Symbol)
                            .map(|(_, name, node)| (name.clone(), node))
                            .collect();
                        for (name, node) in symbols {
                            self.add_symbol(name, node);
                        }
                    }
                    None
                }
            };
            if let (Some(node), Some(name)) = (numbered_node, step_num) {
                self.numbered_step(name, node, step, cm);
            }
        }
        for _ in 0..number_of_pops {
            let top = self.top();
            let symbols: Vec<(Rc<str>, NodeId)> = self.table.contexts[top.0]
                .current()
                .map(|(_, name, node)| (name.clone(), node))
                .collect();
            for (name, node) in symbols {
                self.table.contexts[pf_ctx.0].add(Space::Symbol, name, node);
            }
            self.pop_context();
        }
        self.pop_context();
        self.proof_levels.pop();
        Ok(Some(self.add(
            Some(range),
            NodeKind::NonLeafProof(NonLeafProof {
                proof_level,
                steps: step_nodes,
                insts,
            }),
        )))
    }

    /// The `NumberedProofStepKind` `OpDefNode` SANY makes only to put a step's number in the
    /// symbol table
    fn numbered_step(&mut self, name: Rc<str>, step_node: NodeId, step: &Step, cm: NodeId) {
        let node = self.add(
            Some(step.range),
            NodeKind::OpDef(OpDef {
                kind: OpDefKind::NumberedProofStep,
                name: name.clone(),
                arity: 0,
                params: Vec::new(),
                body: None,
                local: false,
                source: None,
                originally_defined_in: Some(cm),
                step_node: Some(step_node),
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
        let labels = self.pop_label_node_set();
        self.op_def_mut(node).labels = labels;
    }

    /// `generateLeafProof`
    fn generate_leaf_proof(&mut self, proof: &Proof, cm: NodeId) -> Gen<NodeId> {
        let (range, leaf) = match proof {
            Proof::By(uoh) => {
                let facts = self.generate_use_or_hide(uoh, cm)?;
                if facts.facts.len() + facts.defs.len() == 0 {
                    self.error(Some(uoh.range), "Empty BY".to_owned());
                }
                (
                    uoh.range,
                    LeafProof {
                        facts: facts.facts,
                        defs: facts.defs,
                        omitted: false,
                        only: facts.only,
                    },
                )
            }
            Proof::Obvious(range) | Proof::Omitted(range) => (
                *range,
                LeafProof {
                    facts: Vec::new(),
                    defs: Vec::new(),
                    omitted: matches!(proof, Proof::Omitted(_)),
                    only: false,
                },
            ),
            Proof::Steps { .. } => unreachable!("a leaf proof"),
        };
        Ok(self.add(Some(range), NodeKind::LeafProof(leaf)))
    }

    /// A `MODULE M` fact or DEF entry
    fn module_fact(&mut self, id: &ast::Ident, cm: NodeId) -> Option<NodeId> {
        let module = self
            .resolve_module(&id.name)
            .or_else(|| (self.name(cm) == id.name).then_some(cm));
        if module.is_none() {
            self.error(
                Some(id.range),
                format!(
                    "Module `{}' used without being extended or instantiated.",
                    id.name
                ),
            );
        }
        module
    }

    /// `generateUseOrHide`, for USE, HIDE and BY
    pub(super) fn generate_use_or_hide(
        &mut self,
        uoh: &ast::UseOrHide,
        cm: NodeId,
    ) -> Gen<UseFacts> {
        let mut facts = Vec::new();
        for fact in &uoh.facts {
            match fact {
                Fact::Module(id) => facts.extend(self.module_fact(id, cm)),
                Fact::Expr(expr) => {
                    let node = match general_id(expr) {
                        Some(gid) => {
                            let sel = Selector::new(gid, self);
                            Some(self.selector_to_node(&sel, 0, true, false, cm)?)
                        }
                        None => self.generate_expression(expr, cm)?,
                    };
                    facts.push(self.or_null(node));
                }
            }
        }
        let mut defs = Vec::new();
        for def in &uoh.defs {
            match def {
                Fact::Module(id) => defs.extend(self.module_fact(id, cm)),
                Fact::Expr(expr) => {
                    let node = match general_id(expr) {
                        Some(gid) => {
                            let sel = Selector::new(gid, self);
                            Some(self.selector_to_node(&sel, -1, false, true, cm)?)
                        }
                        None => None,
                    };
                    let is_def = node.is_some_and(|n| match &self.graph[n].kind {
                        NodeKind::OpDef(_) => true,
                        NodeKind::ThmOrAssumpDef(d) => !d.name.starts_with('<'),
                        _ => false,
                    });
                    match node {
                        Some(node) if is_def => defs.push(node),
                        _ => self.error(
                            Some(expr.range),
                            "DEF clause entry should describe a defined operator.".to_owned(),
                        ),
                    }
                }
            }
        }
        Ok(UseFacts {
            facts,
            defs,
            only: uoh.only,
        })
    }

    /// `UseOrHideNode.factCheck`: HIDE can hide only named facts
    pub(super) fn fact_check(&mut self, hide: bool, facts: &[NodeId]) {
        if !hide {
            return;
        }
        for &fact in facts {
            if let NodeKind::OpAppl(appl) = &self.graph[fact].kind
                && self.kind_of(appl.operator) != kind::THM_OR_ASSUMP_DEF
            {
                self.error_at(
                    fact,
                    "The only expression allowed as a fact in a HIDE is \nthe name of a theorem, assumption, or step.".to_owned(),
                );
            }
        }
    }
}

/// Where an ASSUME/PROVE's opening keyword is, which SANY reports box mismatches at
fn ast_keyword_range(ap: &ast::AssumeProve) -> crate::diag::Range {
    let len = if ap.boxed { 8 } else { 6 };
    crate::diag::Range {
        begin_line: ap.range.begin_line,
        begin_col: ap.range.begin_col,
        end_line: ap.range.begin_line,
        end_col: ap.range.begin_col + len - 1,
    }
}
