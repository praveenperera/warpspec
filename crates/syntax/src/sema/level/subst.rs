//! `SubstInNode`, `APSubstInNode` and `InstanceNode` level checking, and `Subst`'s helpers

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Checker, all_params_of, alp_occurs, arg_level_constraints_of, arg_level_params_of, arity_len,
    level_constraints_of, level_of, level_params_of, max_level, name_of, non_leibniz_params_of,
    put_arg_level_constraint, put_level_constraint,
};
use crate::sema::graph::{
    ArgLevelParam, Graph, NodeId, NodeKind, OpDefKind, ParamAndPosition, Subst, kind, levels,
};

/// `Subst.getSub(param, subs)`: the expression substituted for `param`
fn sub_for(substs: &[Subst], param: NodeId) -> Option<NodeId> {
    substs.iter().find(|s| s.op == param).map(|s| s.expr)
}

/// `Subst.paramSet(param, subs)`: the level params of what replaces `param`
fn param_set(graph: &Graph, param: NodeId, substs: &[Subst]) -> BTreeSet<NodeId> {
    match sub_for(substs, param) {
        Some(expr) => level_params_of(graph, expr).clone(),
        None => BTreeSet::from([param]),
    }
}

/// `Subst.allParamSet(param, subs)`: the params of what replaces `param`
fn all_param_set(graph: &Graph, param: NodeId, substs: &[Subst]) -> BTreeSet<NodeId> {
    match sub_for(substs, param) {
        Some(expr) => all_params_of(graph, expr).clone(),
        None => BTreeSet::from([param]),
    }
}

/// The operator of an `OpArgNode` substitution (SANY casts the substitution to `OpArgNode`
/// wherever it is used for an operator parameter)
fn op_arg_op(graph: &Graph, expr: NodeId) -> Option<NodeId> {
    match &graph[expr].kind {
        NodeKind::OpArg(arg) => Some(arg.op),
        _ => None,
    }
}

fn is_op_def(graph: &Graph, id: NodeId) -> bool {
    matches!(graph[id].kind, NodeKind::OpDef(_))
}

impl Checker<'_> {
    /// `Subst.getSubLCSet`: `body`'s level constraints carried through the substitutions
    ///
    /// When the instantiated module is not constant, a constraint on one of its CONSTANTs is
    /// tightened to constant level, and one on a VARIABLE to state level
    fn sub_level_constraints(
        &mut self,
        body: NodeId,
        substs: &[Subst],
        is_constant: bool,
        itr: i32,
    ) -> BTreeMap<NodeId, i32> {
        let mut res = BTreeMap::new();
        let lc: Vec<(NodeId, i32)> = level_constraints_of(self.g, body)
            .iter()
            .map(|(&p, &l)| (p, l))
            .collect();
        for (param, mut plevel) in lc {
            if !is_constant {
                match self.g[param].kind_number() {
                    kind::CONSTANT_DECL => plevel = levels::CONSTANT,
                    kind::VARIABLE_DECL => plevel = levels::VARIABLE,
                    _ => {}
                }
            }
            for p in param_set(self.g, param, substs) {
                put_level_constraint(&mut res, p, plevel);
            }
        }
        let alps: Vec<ArgLevelParam> = arg_level_params_of(self.g, body).iter().copied().collect();
        for alp in alps {
            let Some(sub_def) = sub_for(substs, alp.op)
                .and_then(|sub| op_arg_op(self.g, sub))
                .filter(|&op| is_op_def(self.g, op))
            else {
                continue;
            };
            // the definition came from a symbol table, so it may not have been checked yet
            self.check(sub_def, itr);
            let mlevel = max_level(self.g, sub_def, alp.i);
            for p in param_set(self.g, alp.param, substs) {
                put_level_constraint(&mut res, p, mlevel);
            }
        }
        res
    }

    /// `Subst.getSubALCSet`: `body`'s argument level constraints carried through the
    /// substitutions
    fn sub_arg_level_constraints(
        &mut self,
        body: NodeId,
        substs: &[Subst],
        itr: i32,
    ) -> BTreeMap<ParamAndPosition, i32> {
        let mut res = BTreeMap::new();
        let alc: Vec<(ParamAndPosition, i32)> = arg_level_constraints_of(self.g, body)
            .iter()
            .map(|(&p, &l)| (p, l))
            .collect();
        for (pap, plevel) in alc {
            match sub_for(substs, pap.param) {
                None => put_arg_level_constraint(&mut res, pap, plevel),
                Some(sub) => {
                    if let Some(sub_op) = op_arg_op(self.g, sub)
                        && super::is_param(self.g, sub_op)
                    {
                        let pap = ParamAndPosition {
                            param: sub_op,
                            position: pap.position,
                        };
                        put_arg_level_constraint(&mut res, pap, plevel);
                    }
                }
            }
        }
        let alps: Vec<ArgLevelParam> = arg_level_params_of(self.g, body).iter().copied().collect();
        for alp in alps {
            let Some(sub_param) = sub_for(substs, alp.param) else {
                continue;
            };
            let op = match sub_for(substs, alp.op) {
                None => Some(alp.op),
                Some(sub_op) => op_arg_op(self.g, sub_op),
            };
            if let Some(op) = op
                && super::is_param(self.g, op)
            {
                self.check(sub_param, itr);
                let pap = ParamAndPosition {
                    param: op,
                    position: alp.i,
                };
                let level = level_of(self.g, sub_param);
                put_arg_level_constraint(&mut res, pap, level);
            }
        }
        res
    }

    /// `Subst.getSubALPSet`: `body`'s argument level params carried through the
    /// substitutions
    fn sub_arg_level_params(&self, body: NodeId, substs: &[Subst]) -> BTreeSet<ArgLevelParam> {
        let mut res = BTreeSet::new();
        for alp in arg_level_params_of(self.g, body) {
            match sub_for(substs, alp.op) {
                None => {
                    res.insert(*alp);
                }
                Some(sub) => {
                    if let Some(sub_op) = op_arg_op(self.g, sub)
                        && super::is_param(self.g, sub_op)
                    {
                        res.extend(
                            param_set(self.g, alp.param, substs)
                                .into_iter()
                                .map(|param| ArgLevelParam {
                                    op: sub_op,
                                    i: alp.i,
                                    param,
                                }),
                        );
                    }
                }
            }
        }
        res
    }

    /// `SubstInNode.levelCheck` and `APSubstInNode.levelCheck`
    pub(super) fn check_subst_in(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::SubstIn(subst_in) = &self.g[id].kind else {
            unreachable!()
        };
        let subst_in = subst_in.clone();
        let body = subst_in.body;
        let substs = &subst_in.substs;

        let mut correct = true;
        if !self.check(body, itr) {
            correct = false;
        }
        for s in substs {
            if !self.check(s.expr, itr) {
                correct = false;
            }
        }
        self.data(id).correct = correct;

        let mut level = level_of(self.g, body);
        let body_level_params = level_params_of(self.g, body).clone();
        for s in substs {
            if body_level_params.contains(&s.op) {
                level = level.max(level_of(self.g, s.expr));
            }
        }
        self.data(id).level = level;
        for &param in &body_level_params {
            let add = param_set(self.g, param, substs);
            self.data(id).level_params.extend(add);
        }

        if subst_in.ap {
            // an APSubstInNode carries allParams through the substitutions and never sets
            // nonLeibnizParams
            let body_all_params = all_params_of(self.g, body).clone();
            for param in body_all_params {
                let add = all_param_set(self.g, param, substs);
                self.data(id).all_params.extend(add);
            }
        } else {
            let mut all_params = all_params_of(self.g, body).clone();
            let mut non_leibniz = non_leibniz_params_of(self.g, body).clone();
            for s in substs {
                if all_params.remove(&s.op) {
                    all_params.extend(all_params_of(self.g, s.expr));
                    non_leibniz.extend(non_leibniz_params_of(self.g, s.expr));
                    // a non-Leibniz param makes every param of its substitution non-Leibniz
                    if non_leibniz.remove(&s.op) {
                        non_leibniz.extend(all_params_of(self.g, s.expr));
                    }
                }
            }
            let data = self.data(id);
            data.all_params = all_params;
            data.non_leibniz_params = non_leibniz;
        }

        let is_constant = self.is_constant(subst_in.instantiated);
        let lc = self.sub_level_constraints(body, substs, is_constant, itr);
        let alc = self.sub_arg_level_constraints(body, substs, itr);
        let alp = self.sub_arg_level_params(body, substs);
        let data = self.data(id);
        data.level_constraints = lc;
        data.arg_level_constraints = alc;
        data.arg_level_params = alp;
        correct
    }

    /// `InstanceNode.levelCheck`: checks each substitution against the instantiated module's
    /// levels and constraints
    pub(super) fn check_instance(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        let data = self.data(id);
        data.checked = itr;
        data.level_params.clear();
        let NodeKind::Instance(instance) = &self.g[id].kind else {
            unreachable!()
        };
        let instance = instance.clone();
        let module = instance.module;
        let substs = &instance.substs;
        let module_name = name_of(self.g, module).to_owned();

        let mut correct = true;
        if !self.check(module, itr) {
            correct = false;
        }
        for s in substs {
            if !self.check(s.expr, itr) {
                correct = false;
            }
        }

        for s in substs {
            let (mparam, mexp) = (s.op, s.expr);
            self.check(mexp, itr);
            self.check(mparam, itr);
            if !self.is_constant(module) {
                let param_level = level_of(self.g, mparam);
                if level_of(self.g, mexp) > param_level {
                    if self.check(mexp, itr) && self.check(mparam, itr) {
                        let param_name = name_of(self.g, mparam).to_owned();
                        self.error(
                            id,
                            format!(
                                "Level error in instantiating module '{module_name}':\nThe level of the expression or operator substituted for '{param_name}' \nmust be at most {param_level}."
                            ),
                        );
                    }
                    correct = false;
                }
            }
            if let NodeKind::OpArg(arg) = &self.g[mexp].kind {
                let op = arg.op;
                let non_leibniz_def = matches!(
                    &self.g[op].kind,
                    NodeKind::OpDef(d)
                        if matches!(d.kind, OpDefKind::UserDefined | OpDefKind::BuiltIn)
                            && !d.levels.is_leibniz
                );
                if non_leibniz_def {
                    // SANY leaves levelCorrect alone for this error
                    let param_name = name_of(self.g, mparam).to_owned();
                    self.error(
                        id,
                        format!(
                            "Error in instantiating module '{module_name}':\n A non-Leibniz operator substituted for '{param_name}'."
                        ),
                    );
                }
            }
        }

        let module_lc = level_constraints_of(self.g, module).clone();
        let module_alc = arg_level_constraints_of(self.g, module).clone();
        for s in substs {
            let (mparam, mexp) = (s.op, s.expr);
            if let Some(&plevel) = module_lc.get(&mparam)
                && level_of(self.g, mexp) > plevel
            {
                if self.check(mexp, itr) {
                    let param_name = name_of(self.g, mparam).to_owned();
                    self.error(
                        id,
                        format!(
                            "Level error in instantiating module '{module_name}':\nThe level of the expression or operator substituted for '{param_name}' \nmust be at most {plevel}."
                        ),
                    );
                }
                correct = false;
            }
            let alen = arity_len(self.g, mparam);
            let Some(op_def) = op_arg_op(self.g, mexp).filter(|&op| is_op_def(self.g, op)) else {
                continue;
            };
            for j in 0..alen {
                let pap = ParamAndPosition {
                    param: mparam,
                    position: j,
                };
                let alevel = module_alc.get(&pap).copied();
                let op_def_check = self.check(op_def, itr);
                if let Some(alevel) = alevel
                    && max_level(self.g, op_def, j) < alevel
                {
                    if op_def_check {
                        let def_name = name_of(self.g, op_def).to_owned();
                        self.error(
                            id,
                            format!(
                                "Level error in instantiating module '{module_name}':\nThe level of the argument {} of the operator {def_name} \nmust be at least {alevel}.",
                                j + 1
                            ),
                        );
                    }
                    correct = false;
                }
            }
        }

        let module_alps: Vec<ArgLevelParam> = arg_level_params_of(self.g, module)
            .iter()
            .copied()
            .collect();
        for alp in &module_alps {
            for si in substs {
                for sj in substs {
                    if alp.op != si.op || alp.param != sj.op {
                        continue;
                    }
                    let Some(op) = op_arg_op(self.g, si.expr) else {
                        continue;
                    };
                    let op_check = self.check(op, itr);
                    if is_op_def(self.g, op) {
                        let mlevel = max_level(self.g, op, alp.i);
                        if level_of(self.g, sj.expr) > mlevel {
                            if op_check && self.check(sj.expr, itr) {
                                // SANY prints the 0-based argument index here
                                let param_name = name_of(self.g, si.op).to_owned();
                                self.error(
                                    id,
                                    format!(
                                        "Level error when instantiating module '{module_name}':\nThe level of the argument {} of the operator {param_name}' \nmust be at most {mlevel}.",
                                        alp.i
                                    ),
                                );
                            }
                            correct = false;
                        }
                    }
                }
            }
        }

        let is_constant = self.is_constant(module);
        let lc = self.sub_level_constraints(module, substs, is_constant, itr);
        let params = &instance.params;
        for (param, level) in lc {
            if !params.contains(&param) {
                put_level_constraint(&mut self.data(id).level_constraints, param, level);
            }
        }
        for s in substs {
            let add: Vec<(NodeId, i32)> = level_constraints_of(self.g, s.expr)
                .iter()
                .filter(|(p, _)| !params.contains(p))
                .map(|(&p, &l)| (p, l))
                .collect();
            for (param, level) in add {
                put_level_constraint(&mut self.data(id).level_constraints, param, level);
            }
        }
        let alc = self.sub_arg_level_constraints(module, substs, itr);
        for (pap, level) in alc {
            if !params.contains(&pap.param) {
                put_arg_level_constraint(&mut self.data(id).arg_level_constraints, pap, level);
            }
        }
        for s in substs {
            let add: Vec<(ParamAndPosition, i32)> = arg_level_constraints_of(self.g, s.expr)
                .iter()
                .filter(|(pap, _)| !params.contains(&pap.param))
                .map(|(&pap, &l)| (pap, l))
                .collect();
            for (pap, level) in add {
                put_arg_level_constraint(&mut self.data(id).arg_level_constraints, pap, level);
            }
        }
        let alps = self.sub_arg_level_params(module, substs);
        let data = self.data(id);
        data.arg_level_params
            .extend(alps.into_iter().filter(|alp| !alp_occurs(alp, params)));
        for s in substs {
            let add: Vec<ArgLevelParam> = arg_level_params_of(self.g, s.expr)
                .iter()
                .filter(|alp| !alp_occurs(alp, params))
                .copied()
                .collect();
            self.data(id).arg_level_params.extend(add);
        }
        self.data(id).correct = correct;
        correct
    }
}
