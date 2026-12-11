//! Expressions, operator arguments, LAMBDA and labels (`generateExpression` and the
//! `process*` methods it calls)

use std::collections::BTreeMap;
use std::rc::Rc;

use super::builtins::op;
use super::select::Selector;
use super::{Binders, Gen, Generator, UserOpDef, span};
use crate::ast::{
    self, ExceptSpec, Expr, ExprKind, GeneralId, Ident, Lambda, OpOrExpr, PathKind, Quant,
    QuantBound,
};
use crate::diag::Range;
use crate::sema::graph::{At, Decimal, Label, NodeId, NodeKind, Numeral, OpAppl, OpDefKind};

/// The body of a label: an expression or an ASSUME/PROVE
pub(super) enum LabelBody<'a> {
    Expr(&'a Expr),
    AssumeProve(&'a ast::AssumeProve),
}

/// The name of an expression SANY parses as `N_GeneralId`: a possibly qualified name whose
/// last element has no arguments (an `N_OpApplication` otherwise)
pub(super) fn general_id(expr: &Expr) -> Option<&GeneralId> {
    match &expr.kind {
        ExprKind::Name(gid) if !is_application(gid) => Some(gid),
        _ => None,
    }
}

/// Whether the name is applied to arguments, as `N_OpApplication`
fn is_application(gid: &GeneralId) -> bool {
    let last = gid.last();
    matches!(last.kind, PathKind::Name(_)) && last.args.is_some()
}

impl Generator<'_> {
    /// `generateExpression`; `None` is SANY's `null`, returned after an error
    pub(super) fn generate_expression(&mut self, expr: &Expr, cm: NodeId) -> Gen<Option<NodeId>> {
        let r = expr.range;
        let node = match &expr.kind {
            ExprKind::Decimal(int, frac) => self.decimal(int, frac, r),
            ExprKind::Number(digits) => self.numeral(digits, r)?,
            ExprKind::Str(s) => self.add(Some(r), NodeKind::Str(s.clone())),
            ExprKind::Paren(inner) => return self.generate_expression(inner, cm),
            ExprKind::Infix(name, a, b) => {
                let Some(opn) = self.gen_id(&name.name, name.range) else {
                    self.error(
                        Some(r),
                        format!("Couldn't resolve infix operator symbol `{}'.", name.name),
                    );
                    return Ok(None);
                };
                let a = self.generate_expression(a, cm)?;
                let b = self.generate_expression(b, cm)?;
                self.appl_checked(opn, vec![a, b], r)?
            }
            ExprKind::Prefix(name, a) | ExprKind::Postfix(name, a) => {
                let fixity = if matches!(expr.kind, ExprKind::Prefix(..)) {
                    "prefix"
                } else {
                    "postfix"
                };
                let Some(opn) = self.gen_id(&name.name, name.range) else {
                    self.error(
                        Some(r),
                        format!("Couldn't resolve {fixity} operator symbol `{}'.", name.name),
                    );
                    return Ok(None);
                };
                let a = self.generate_expression(a, cm)?;
                self.appl_checked(opn, vec![a], r)?
            }
            ExprKind::Times(es) => {
                let args = self.generate_all(es, cm)?;
                self.appl(op::CARTESIAN_PROD, args, r)
            }
            ExprKind::SetEnum(es) => {
                let args = self.generate_all(es, cm)?;
                self.appl(op::SET_ENUMERATE, args, r)
            }
            ExprKind::Tuple(es) => {
                let args = self.generate_all(es, cm)?;
                self.appl(op::TUPLE, args, r)
            }
            ExprKind::Name(gid) => {
                if is_application(gid) {
                    let sel = Selector::new(gid, self);
                    self.selector_to_node(&sel, 0, false, false, cm)?
                } else if let [elem] = gid.path.as_slice()
                    && let PathKind::Name(ident) = &elem.kind
                    && &*ident.name == "@"
                {
                    match (self.exc_stack.last(), self.exc_spec_stack.last()) {
                        (Some(&except_ref), Some(&except_component_ref)) => self.add(
                            Some(r),
                            NodeKind::At(At {
                                except_ref,
                                except_component_ref,
                            }),
                        ),
                        _ => {
                            self.error(
                                Some(r),
                                "@ used where its meaning is not defined.".to_owned(),
                            );
                            self.null_oan()
                        }
                    }
                } else {
                    let sel = Selector::new(gid, self);
                    let node = self.selector_to_node(&sel, 0, false, false, cm)?;
                    self.recursion_check_appl(node);
                    node
                }
            }
            ExprKind::FcnAppl(f, args) => {
                let num_args = args.len();
                let Some(fcn) = self.generate_expression(f, cm)? else {
                    return Ok(None);
                };
                self.recursion_check_appl(fcn);
                if let Some(params) = self.function_param_count(fcn)
                    && num_args >= 2
                    && params != num_args
                {
                    let name = match &self.graph[fcn].kind {
                        NodeKind::OpAppl(appl) => self.name(appl.operator),
                        _ => Rc::from(""),
                    };
                    self.error(
                        Some(r),
                        format!(
                            "Function '{name}' is defined with {params} parameters, but is applied to {num_args} arguments."
                        ),
                    );
                    return Ok(Some(self.null_oan()));
                }
                let arg = if num_args == 1 {
                    self.generate_expression(&args[0], cm)?
                } else {
                    let items = self.generate_all(args, cm)?;
                    Some(self.appl(op::TUPLE, items, r))
                };
                self.appl(op::FCN_APPLY, vec![Some(fcn), arg], r)
            }
            ExprKind::Choose {
                names,
                tuple,
                set,
                body,
            } => self.process_choose(names, *tuple, set.as_deref(), body, r, cm)?,
            ExprKind::Quant {
                quant,
                bounds,
                body,
            } => {
                let name = match quant {
                    Quant::Exists => op::BOUNDED_EXISTS,
                    Quant::Forall => op::BOUNDED_FORALL,
                };
                self.push_new_context();
                let binders = self.process_quant_bound_args(bounds, cm)?;
                self.push_formal_params(binders.bounded_names());
                let body = self.generate_expression(body, cm)?;
                self.pop_formal_params();
                self.pop_context();
                self.appl_bound(name, vec![body], binders, r)
            }
            ExprKind::UnboundQuant { quant, names, body } => {
                let name = match quant {
                    Quant::Exists => op::UNBOUNDED_EXISTS,
                    Quant::Forall => op::UNBOUNDED_FORALL,
                };
                self.process_unbound_quant(name, names, body, r, cm)?
            }
            ExprKind::TemporalQuant { quant, names, body } => {
                let name = match quant {
                    Quant::Exists => op::TEMPORAL_EXISTS,
                    Quant::Forall => op::TEMPORAL_FORALL,
                };
                self.process_unbound_quant(name, names, body, r, cm)?
            }
            ExprKind::If(c, a, b) => {
                let c = self.generate_expression(c, cm)?;
                let a = self.generate_expression(a, cm)?;
                let b = self.generate_expression(b, cm)?;
                self.appl(op::IF_THEN_ELSE, vec![c, a, b], r)
            }
            ExprKind::Case { arms, other } => {
                let mut pairs = Vec::new();
                for (guard, value) in arms {
                    let g = self.generate_expression(guard, cm)?;
                    let v = self.generate_expression(value, cm)?;
                    pairs.push(Some(self.appl(
                        op::PAIR,
                        vec![g, v],
                        span(guard.range, value.range),
                    )));
                }
                if let Some(value) = other {
                    let v = self.generate_expression(value, cm)?;
                    pairs.push(Some(self.appl(op::PAIR, vec![None, v], value.range)));
                }
                self.appl(op::CASE, pairs, r)
            }
            ExprKind::Conj(es) => {
                let args = self.generate_all(es, cm)?;
                self.appl(op::CONJ_LIST, args, r)
            }
            ExprKind::Disj(es) => {
                let args = self.generate_all(es, cm)?;
                self.appl(op::DISJ_LIST, args, r)
            }
            ExprKind::Select(record, field) => {
                let record = self.generate_expression(record, cm)?;
                let field = self.add(Some(field.range), NodeKind::Str(field.name.clone()));
                self.appl(op::RCD_SELECT, vec![record, Some(field)], r)
            }
            ExprKind::SetOfFcns(a, b) => {
                let a = self.generate_expression(a, cm)?;
                let b = self.generate_expression(b, cm)?;
                self.appl(op::SET_OF_FCNS, vec![a, b], r)
            }
            ExprKind::SubsetOf(bound, pred) => self.process_subset_of(bound, pred, r, cm)?,
            ExprKind::SetOfAll(body, bounds) => {
                self.process_bound_body(op::SET_OF_ALL, bounds, body, r, cm)?
            }
            ExprKind::FcnConst(bounds, body) => {
                self.process_bound_body(op::FCN_CONSTRUCTOR, bounds, body, r, cm)?
            }
            ExprKind::Record(fields) => {
                self.process_rcd_forms(op::RCD_CONSTRUCTOR, fields, r, cm)?
            }
            ExprKind::RecordSet(fields) => {
                self.process_rcd_forms(op::SET_OF_RCDS, fields, r, cm)?
            }
            ExprKind::Action {
                square,
                action,
                sub,
            } => {
                let a = self.generate_expression(action, cm)?;
                let s = self.generate_expression(sub, cm)?;
                let name = if *square {
                    op::SQUARE_ACT
                } else {
                    op::ANGLE_ACT
                };
                self.appl(name, vec![a, s], r)
            }
            ExprKind::Fairness {
                strong,
                sub,
                action,
            } => {
                let s = self.generate_expression(sub, cm)?;
                let a = self.generate_arg_expr(action, cm)?;
                let name = if *strong { op::SF } else { op::WF };
                self.appl(name, vec![s, a], r)
            }
            ExprKind::BareBracket { open, .. } => {
                // SANY's parser builds a function application with the `[` as its function,
                // which `generateExpression` rejects without looking at the arguments
                self.error(Some(*open), "Unsupported expression type `['.".to_owned());
                return Ok(None);
            }
            ExprKind::Except(f, specs) => self.process_except(f, specs, r, cm)?,
            ExprKind::Let(items, body) => return self.process_let_in(items, body, r, cm),
            ExprKind::Label { name, params, body } => {
                self.generate_label(name, params, LabelBody::Expr(body), r, cm)?
            }
        };
        Ok(Some(node))
    }

    /// A labelled ASSUME/PROVE where SANY expects an expression; only an assumption of an
    /// ASSUME/PROVE may be one (`generateExpressionOrLAP`)
    pub(super) fn generate_labeled_ap(
        &mut self,
        ap: &ast::AssumeProve,
        cm: NodeId,
        allow: bool,
    ) -> Gen<Option<NodeId>> {
        let label = ap.label.as_ref().expect("a labelled ASSUME/PROVE");
        let range = span(label.range, ap.range);
        let node = self.generate_label(label, &[], LabelBody::AssumeProve(ap), range, cm)?;
        let is_ap = matches!(&self.graph[node].kind, NodeKind::Label(l) if l.is_assume_prove);
        if is_ap && !allow {
            self.error(
                Some(range),
                "Labeled ASSUME/PROVE used where an expression is required.".to_owned(),
            );
        }
        Ok(Some(node))
    }

    fn generate_all(&mut self, exprs: &[Expr], cm: NodeId) -> Gen<Vec<Option<NodeId>>> {
        exprs
            .iter()
            .map(|e| self.generate_expression(e, cm))
            .collect()
    }

    /// An argument generated as an expression: SANY rejects a LAMBDA or a bare operator here
    pub(super) fn generate_arg_expr(&mut self, arg: &OpOrExpr, cm: NodeId) -> Gen<Option<NodeId>> {
        match arg {
            OpOrExpr::Expr(expr) => self.generate_expression(expr, cm),
            OpOrExpr::Lambda(lambda) => {
                self.error(
                    Some(lambda.range),
                    "LAMBDA expression used where an expression is required.".to_owned(),
                );
                Ok(None)
            }
            OpOrExpr::Op(ident) => {
                self.error(
                    Some(ident.range),
                    format!("Unsupported expression type `{}'.", ident.name),
                );
                Ok(None)
            }
        }
    }

    /// `GenID.finalAppend`'s lookup of an operator symbol
    pub(super) fn gen_id(&mut self, name: &str, range: Range) -> Option<NodeId> {
        let symbol = self.resolve_symbol(name);
        if symbol.is_none() && name != "@" {
            self.error(
                Some(range),
                format!("Could not find declaration or definition of symbol '{name}'."),
            );
        }
        symbol
    }

    /// `functions.recursionCheck` of an application's operator: a function that names
    /// itself in its body is recursive
    fn recursion_check_appl(&mut self, node: NodeId) {
        let NodeKind::OpAppl(appl) = &self.graph[node].kind else {
            return;
        };
        let name = self.name(appl.operator);
        let Some(&(_, oan)) = self.functions.iter().rev().find(|(n, _)| *n == name) else {
            return;
        };
        let rfs = self.builtin(op::RECURSIVE_FCN_SPEC);
        if let NodeKind::OpAppl(appl) = &mut self.graph[oan].kind {
            appl.operator = rfs;
        }
    }

    /// The number of bound names of the function a user definition `f[x \in S, ...] == ...`
    /// defines, when `fcn` applies one
    fn function_param_count(&self, fcn: NodeId) -> Option<usize> {
        let NodeKind::OpAppl(appl) = &self.graph[fcn].kind else {
            return None;
        };
        let NodeKind::OpDef(def) = &self.graph[appl.operator].kind else {
            return None;
        };
        if def.kind != OpDefKind::UserDefined {
            return None;
        }
        let NodeKind::OpAppl(body) = &self.graph[def.body?].kind else {
            return None;
        };
        let name = self.name(body.operator);
        (&*name == op::NON_RECURSIVE_FCN_SPEC || &*name == op::RECURSIVE_FCN_SPEC)
            .then(|| bounded_symbol_count(body))
    }

    /// `processChoose`
    fn process_choose(
        &mut self,
        names: &[Ident],
        tuple: bool,
        set: Option<&Expr>,
        body: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        self.push_new_context();
        let result = match set {
            None => {
                let params: Vec<NodeId> = if tuple {
                    names
                        .iter()
                        .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
                        .collect()
                } else {
                    // SANY locates the bound name at the CHOOSE keyword
                    let keyword = Range {
                        begin_line: range.begin_line,
                        begin_col: range.begin_col,
                        end_line: range.begin_line,
                        end_col: range.begin_col + 5,
                    };
                    vec![self.formal_param(names[0].name.clone(), 0, Some(keyword), true)]
                };
                self.push_formal_params(params.clone());
                let body = self.generate_expression(body, cm)?;
                self.pop_formal_params();
                self.appl_bound(
                    op::UNBOUNDED_CHOOSE,
                    vec![body],
                    Binders::unbounded(params),
                    range,
                )
            }
            Some(set) => {
                let set = self.generate_expression(set, cm)?;
                let set = self.or_null(set);
                let params: Vec<NodeId> = names
                    .iter()
                    .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
                    .collect();
                self.push_formal_params(params.clone());
                let body = self.generate_expression(body, cm)?;
                self.pop_formal_params();
                self.appl_bound(
                    op::BOUNDED_CHOOSE,
                    vec![body],
                    Binders::bounded(vec![params], vec![tuple], vec![set]),
                    range,
                )
            }
        };
        self.pop_context();
        Ok(result)
    }

    /// `processUnboundQuant`
    fn process_unbound_quant(
        &mut self,
        name: &str,
        names: &[Ident],
        body: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        self.push_new_context();
        let params: Vec<NodeId> = names
            .iter()
            .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
            .collect();
        self.push_formal_params(params.clone());
        let body = self.generate_expression(body, cm)?;
        self.pop_formal_params();
        self.pop_context();
        Ok(self.appl_bound(name, vec![body], Binders::unbounded(params), range))
    }

    /// `processSubsetOf`: the set is generated before the bound name is declared
    fn process_subset_of(
        &mut self,
        bound: &QuantBound,
        pred: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let set = self.generate_expression(&bound.set, cm)?;
        let set = self.or_null(set);
        self.push_new_context();
        let params: Vec<NodeId> = bound
            .names
            .iter()
            .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
            .collect();
        self.push_formal_params(params.clone());
        let pred = self.generate_expression(pred, cm)?;
        self.pop_formal_params();
        self.pop_context();
        Ok(self.appl_bound(
            op::SUBSET_OF,
            vec![pred],
            Binders::bounded(vec![params], vec![bound.tuple], vec![set]),
            range,
        ))
    }

    /// `processSetOfAll` and `processFcnConst`
    fn process_bound_body(
        &mut self,
        name: &str,
        bounds: &[QuantBound],
        body: &Expr,
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        self.push_new_context();
        let binders = self.process_quant_bound_args(bounds, cm)?;
        self.push_formal_params(binders.bounded_names());
        let body = self.generate_expression(body, cm)?;
        self.pop_formal_params();
        self.pop_context();
        Ok(self.appl_bound(name, vec![body], binders, range))
    }

    /// `processRcdForms`
    fn process_rcd_forms(
        &mut self,
        name: &str,
        fields: &[(Ident, Expr)],
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let mut pairs = Vec::new();
        for (i, (field, value)) in fields.iter().enumerate() {
            let label = self.add(Some(field.range), NodeKind::Str(field.name.clone()));
            for (other, _) in &fields[..i] {
                if other.name == field.name {
                    self.error(
                        Some(field.range),
                        "Non-unique fields in constructor.".to_owned(),
                    );
                }
            }
            let v = self.generate_expression(value, cm)?;
            pairs.push(Some(self.appl(
                op::PAIR,
                vec![Some(label), v],
                span(field.range, value.range),
            )));
        }
        Ok(self.appl(name, pairs, range))
    }

    /// `processExcept`: `@` in a clause's value refers to the `$Except` and the clause's
    /// `$Pair`
    fn process_except(
        &mut self,
        f: &Expr,
        specs: &[ExceptSpec],
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let fcn = self.generate_expression(f, cm)?;
        let exc = self.appl(op::EXCEPT, vec![fcn], range);
        let mut operands = vec![fcn];
        for spec in specs {
            let mut path = Vec::new();
            for component in &spec.path {
                match component {
                    ast::ExceptComponent::Index(es) if es.len() > 1 => {
                        let items = self.generate_all(es, cm)?;
                        path.push(Some(self.appl(op::TUPLE, items, spec.range)));
                    }
                    ast::ExceptComponent::Index(es) => {
                        path.push(self.generate_expression(&es[0], cm)?);
                    }
                    ast::ExceptComponent::Field(field) => {
                        path.push(Some(
                            self.add(Some(field.range), NodeKind::Str(field.name.clone())),
                        ));
                    }
                }
            }
            let seq = self.appl(op::SEQ, path, spec.range);
            let pair = self.appl(op::PAIR, vec![Some(seq), None], spec.range);
            self.exc_spec_stack.push(pair);
            self.exc_stack.push(exc);
            let value = self.generate_expression(&spec.value, cm)?;
            self.exc_spec_stack.pop();
            self.exc_stack.pop();
            if let NodeKind::OpAppl(appl) = &mut self.graph[pair].kind {
                appl.operands[1] = value;
            }
            operands.push(Some(pair));
        }
        if let NodeKind::OpAppl(appl) = &mut self.graph[exc].kind {
            appl.operands = operands;
        }
        Ok(exc)
    }

    /// `generateExprOrOpArg`: argument `pos` of `main_op`, an operator when the matching
    /// parameter takes arguments
    pub(super) fn generate_expr_or_op_arg(
        &mut self,
        main_op: Option<NodeId>,
        main_range: Range,
        pos: usize,
        arg: &OpOrExpr,
        cm: NodeId,
    ) -> Gen<Option<NodeId>> {
        let Some(main) = main_op else {
            self.error(
                Some(main_range),
                "Unable to generate expression or operator argument; this is probably because of previously reported errors.".to_owned(),
            );
            return Ok(Some(self.null_oan()));
        };
        let main_arity = self.arity(main);
        let main_name = self.name(main);
        if pos as i64 + 1 > main_arity as i64 {
            self.error(
                Some(main_range),
                format!(
                    "Too many arguments for operator '{main_name}'.  There should be only {main_arity}."
                ),
            );
            return Ok(Some(self.null_oan()));
        }
        let expected = match &self.graph[main].kind {
            NodeKind::OpDef(def)
                if matches!(def.kind, OpDefKind::UserDefined | OpDefKind::ModuleInstance) =>
            {
                let Some(&param) = def.params.get(pos) else {
                    return Ok(Some(self.null_oan()));
                };
                self.arity(param)
            }
            _ => 0,
        };
        if expected == 0 {
            return self.generate_arg_expr(arg, cm);
        }
        let position = pos + 1;
        Ok(Some(match arg {
            OpOrExpr::Lambda(lambda) => {
                let def = self.generate_lambda(lambda, cm)?;
                let arity = self.arity(def);
                if arity == expected {
                    self.op_arg(def, lambda.range)
                } else {
                    self.error(
                        Some(main_range),
                        format!(
                            "Lambda expression with arity {arity} used as argument {position} of operator `{main_name}', \nbut an operator of arity {expected} is required."
                        ),
                    );
                    self.nulls().op_arg
                }
            }
            OpOrExpr::Op(ident) => {
                let Some(op) = self.gen_id(&ident.name, ident.range) else {
                    return Ok(Some(self.null_oan()));
                };
                let arity = self.arity(op);
                if arity == expected {
                    self.op_arg(op, ident.range)
                } else {
                    self.error(
                        Some(main_range),
                        format!(
                            "Operator with incorrect arity passed as argument. \nOperator '{}' of arity {arity} is argument number {position} (counting from 1) to operator `{main_name}', \nbut an operator of arity {expected} was expected.",
                            ident.name
                        ),
                    );
                    self.nulls().op_arg
                }
            }
            OpOrExpr::Expr(expr) => match general_id(expr) {
                Some(gid) => {
                    let sel = Selector::new(gid, self);
                    self.selector_to_node(&sel, expected, false, false, cm)?
                }
                None => {
                    self.error(
                        Some(expr.range),
                        format!(
                            "An expression appears as argument number {position} (counting from 1) to operator '{main_name}', in a position an operator is required."
                        ),
                    );
                    self.null_oan()
                }
            },
        }))
    }

    /// `generateLambda`
    pub(super) fn generate_lambda(&mut self, lambda: &Lambda, cm: NodeId) -> Gen<NodeId> {
        self.push_new_context();
        let params: Vec<NodeId> = lambda
            .params
            .iter()
            .map(|n| self.formal_param(n.name.clone(), 0, Some(n.range), true))
            .collect();
        self.push_formal_params(params.clone());
        let body = self.generate_expression(&lambda.body, cm)?;
        self.pop_formal_params();
        self.pop_context();
        Ok(self.user_op_def(UserOpDef {
            name: Rc::from("LAMBDA"),
            params,
            local: false,
            body,
            module: Some(cm),
            range: lambda.range,
            defined: true,
            source: None,
        }))
    }

    /// `noLabelsAllowed`
    fn no_labels_allowed(&self) -> bool {
        (2..=self
            .assume_prove_depth
            .min(self.in_scope_of_ap_decl.len() - 1))
            .any(|i| self.in_scope_of_ap_decl[i])
    }

    /// `generateLabel`
    pub(super) fn generate_label(
        &mut self,
        name: &Ident,
        params: &[Ident],
        body: LabelBody<'_>,
        range: Range,
        cm: NodeId,
    ) -> Gen<NodeId> {
        if !self.in_op_def_node() {
            self.error(
                Some(range),
                "Label not in definition or proof step.".to_owned(),
            );
            return Ok(self.nulls().label);
        }
        if self.no_labels_allowed() {
            self.error(
                Some(range),
                "Label not allowed within scope of declaration in nested ASSUME/PROVE.".to_owned(),
            );
            return Ok(self.nulls().label);
        }
        if !(self.exc_stack.is_empty() || self.exc_spec_stack.is_empty()) {
            self.error(
                Some(range),
                "Labels inside EXCEPT clauses are not yet implemented.".to_owned(),
            );
            return Ok(self.nulls().label);
        }
        self.push_ls();
        let (body, is_assume_prove) = match body {
            LabelBody::Expr(expr) => (self.generate_expression(expr, cm)?, false),
            LabelBody::AssumeProve(ap) => (Some(self.generate_assume_prove(ap, cm)?), true),
        };
        let labels = self.pop_label_node_set();
        let mut label_params = Vec::new();
        for param in params {
            match self.resolve_symbol(&param.name) {
                Some(p) if matches!(self.graph[p].kind, NodeKind::FormalParam(_)) => {
                    label_params.push(p);
                }
                _ => {
                    self.error(
                        Some(param.range),
                        format!("Illegal parameter {} of label `{}'.", param.name, name.name),
                    );
                    label_params.push(self.formal_param(
                        param.name.clone(),
                        0,
                        Some(param.range),
                        false,
                    ));
                }
            }
        }
        let body = self.or_null(body);
        let node = self.add(
            Some(range),
            NodeKind::Label(Label {
                name: name.name.clone(),
                arity: label_params.len() as i32,
                params: label_params.clone(),
                is_assume_prove,
                body,
                labels,
                goal: self.current_goal,
                goal_clause: self.current_goal_clause,
            }),
        );
        self.formal_params_equal(&name.name, &label_params, range);
        if !self.add_label_node_to_set(&name.name, node) {
            self.error(Some(range), format!("Duplicate label `{}'.", name.name));
        }
        Ok(node)
    }

    /// `formalParamsEqual`: a label's parameters must be exactly the bound names in scope
    /// within the definition
    fn formal_params_equal(&mut self, name: &str, params: &[NodeId], range: Range) {
        let mut set: Vec<NodeId> = Vec::new();
        for &p in params {
            if set.contains(&p) {
                let pname = self.name(p);
                self.error(
                    Some(range),
                    format!("Repeated formal parameter {pname} \nin label `{name}'."),
                );
            } else {
                set.push(p);
            }
        }
        let scope: Vec<NodeId> = self
            .ls_params
            .last()
            .map(|seq| seq.concat())
            .unwrap_or_default();
        for p in scope {
            if let Some(i) = set.iter().position(|&q| q == p) {
                set.remove(i);
            } else {
                let pname = self.name(p);
                self.error(
                    Some(range),
                    format!("Label {name} must contain formal parameter `{pname}'."),
                );
            }
        }
        if !set.is_empty() {
            let mut message = format!("Label {name} declares extra parameter(s)  ");
            for p in set {
                message.push_str(&self.name(p));
                message.push_str("  ");
            }
            self.error(Some(range), message);
        }
    }

    /// `addLabelNodeToSet`
    fn add_label_node_to_set(&mut self, name: &Rc<str>, node: NodeId) -> bool {
        let Some(top) = self.ls_labels.last_mut() else {
            return false;
        };
        let labels = top.get_or_insert_with(BTreeMap::new);
        if labels.contains_key(name) {
            return false;
        }
        labels.insert(name.clone(), node);
        true
    }

    /// The `NumeralNode` constructor
    fn numeral(&mut self, image: &str, range: Range) -> Gen<NodeId> {
        let lower = image.to_lowercase();
        let (radix, digits) = match lower.strip_prefix('\\') {
            Some(rest) => {
                let radix = match rest.as_bytes().first() {
                    Some(b'b') => 2,
                    Some(b'o') => 8,
                    Some(b'h') => 16,
                    _ => {
                        return Err(
                            self.abort(Some(range), format!("Unknown numeral format: {lower}"))
                        );
                    }
                };
                (radix, &rest[1..])
            }
            None => (10, lower.as_str()),
        };
        let value = to_decimal(digits, radix);
        Ok(self.add(
            Some(range),
            NodeKind::Numeral(Numeral {
                value: Rc::from(value),
            }),
        ))
    }

    /// The `DecimalNode` constructor: a value too large for a `long` keeps SANY's
    /// `BigDecimal` mantissa and scale
    fn decimal(&mut self, int: &str, frac: &str, range: Range) -> NodeId {
        let digits = format!("{int}{frac}");
        let (mantissa, exponent) = match digits.parse::<i64>() {
            Ok(value) => (value.to_string(), -(frac.len() as i32)),
            Err(_) => {
                let trimmed = digits.trim_start_matches('0');
                let mantissa = if trimmed.is_empty() { "0" } else { trimmed };
                (mantissa.to_owned(), frac.len() as i32)
            }
        };
        self.add(
            Some(range),
            NodeKind::Decimal(Decimal {
                mantissa: Rc::from(mantissa),
                exponent,
                integral_part: Rc::from(int),
                fractional_part: Rc::from(frac),
            }),
        )
    }
}

/// `getNumberOfBoundedBoundSymbols`: a tuple counts as one symbol
pub(super) fn bounded_symbol_count(appl: &OpAppl) -> usize {
    appl.bounded.as_ref().map_or(0, |groups| {
        groups
            .iter()
            .zip(&appl.tuple_ors)
            .map(|(group, &tuple)| if tuple { 1 } else { group.len() })
            .sum()
    })
}

/// The decimal spelling of a natural number written in `radix`
fn to_decimal(digits: &str, radix: u32) -> String {
    // little-endian limbs of nine decimal digits each
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u64> = vec![0];
    for c in digits.chars() {
        let mut carry = u64::from(c.to_digit(radix).unwrap_or(0));
        for limb in &mut limbs {
            let v = *limb * u64::from(radix) + carry;
            *limb = v % BASE;
            carry = v / BASE;
        }
        while carry > 0 {
            limbs.push(carry % BASE);
            carry /= BASE;
        }
    }
    let mut out = limbs.last().copied().unwrap_or(0).to_string();
    for limb in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{limb:09}"));
    }
    out
}
