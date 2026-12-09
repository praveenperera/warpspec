//! `OpDefNode`, `ThmOrAssumpDefNode`, `ModuleNode` and `LetInNode` level checking

use std::collections::{BTreeMap, BTreeSet};

use super::{
    Checker, all_params_of, alp_occurs, arg_level_constraints_of, arg_level_params_of, arity_len,
    level_constraints_of, level_of, level_params_of, non_leibniz_params_of, put_level_constraint,
};
use crate::sema::graph::{
    ArgLevelParam, DefLevels, Graph, NodeId, NodeKind, OpDefKind, ParamAndPosition, levels,
};

/// What a definition's body tells about its params: the part of `OpDefNode.levelCheck` and
/// `ThmOrAssumpDefNode.levelCheck` the two share
struct BodyFacts {
    level: i32,
    /// The body's `levelConstraints` on each param, by param index
    param_constraints: Vec<Option<i32>>,
    /// Whether each param is among the body's `levelParams`
    param_in_level_params: Vec<bool>,
    min_max_level: Vec<Vec<i32>>,
    op_level_cond: Vec<Vec<Vec<bool>>>,
    rest: BodyRest,
}

impl BodyFacts {
    fn of(graph: &Graph, body: NodeId, params: &[NodeId]) -> Self {
        let lc = level_constraints_of(graph, body);
        let lp = level_params_of(graph, body);
        let alc = arg_level_constraints_of(graph, body);
        let alps = arg_level_params_of(graph, body);
        let min_max_level = params
            .iter()
            .map(|&param| {
                (0..arity_len(graph, param))
                    .map(|j| {
                        let pap = ParamAndPosition { param, position: j };
                        alc.get(&pap).copied().unwrap_or(levels::MIN)
                    })
                    .collect()
            })
            .collect();
        let op_level_cond = params
            .iter()
            .map(|&pi| {
                params
                    .iter()
                    .map(|&pj| {
                        (0..arity_len(graph, pi))
                            .map(|k| {
                                alps.contains(&ArgLevelParam {
                                    op: pi,
                                    i: k,
                                    param: pj,
                                })
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        Self {
            level: level_of(graph, body),
            param_constraints: params.iter().map(|p| lc.get(p).copied()).collect(),
            param_in_level_params: params.iter().map(|p| lp.contains(p)).collect(),
            min_max_level,
            op_level_cond,
            rest: BodyRest {
                level_params: lp.clone(),
                all_params: all_params_of(graph, body).clone(),
                non_leibniz_params: non_leibniz_params_of(graph, body).clone(),
                // the definition's own params are not constrained from outside
                level_constraints: lc
                    .iter()
                    .filter(|(p, _)| !params.contains(p))
                    .map(|(&p, &l)| (p, l))
                    .collect(),
                arg_level_constraints: alc
                    .iter()
                    .filter(|(pap, _)| {
                        !params.contains(&pap.param) || pap.position >= arity_len(graph, pap.param)
                    })
                    .map(|(&pap, &l)| (pap, l))
                    .collect(),
                arg_level_params: alps.clone(),
            },
        }
    }
}

impl Checker<'_> {
    /// `OpDefNode.levelCheck`
    pub(super) fn check_op_def(&mut self, id: NodeId, itr: i32) -> bool {
        let NodeKind::OpDef(def) = &self.g[id].kind else {
            unreachable!()
        };
        let checked = self.g[id].level.checked;
        // a definition outside a recursive section is checked only once
        if checked >= itr || (!def.in_recursive_section && checked > 0) {
            return self.g[id].level.correct;
        }
        let Some(body) = def.body else {
            // SANY dereferences the null body of a module instance name or an undefined
            // RECURSIVE operator here; neither is ever level-checked in a spec without
            // semantic errors
            return self.g[id].level.correct;
        };
        let params = def.params.clone();
        self.data(id).checked = itr;

        let correct = self.check(body, itr);
        self.data(id).correct = correct;
        let facts = BodyFacts::of(self.g, body, &params);

        let node = &mut self.g[id];
        // repeated checks of a recursive definition never lower its level, raise a maxLevel,
        // lower a weight or shrink its param sets
        node.level.level = node.level.level.max(facts.level);
        let NodeKind::OpDef(def) = &mut node.kind else {
            unreachable!()
        };
        let levels = &mut def.levels;
        for (i, constraint) in facts.param_constraints.iter().enumerate() {
            if let Some(c) = constraint
                && let Some(max) = levels.max_levels.get_mut(i)
            {
                *max = (*max).min(*c);
            }
        }
        for (i, &used) in facts.param_in_level_params.iter().enumerate() {
            if used && let Some(w) = levels.weights.get_mut(i) {
                *w = (*w).max(1);
            }
        }
        levels.min_max_level = facts.min_max_level;
        levels.op_level_cond = facts.op_level_cond;
        finish_def(&mut node.level, levels, &params, facts.rest);
        correct
    }

    /// `ThmOrAssumpDefNode.levelCheck`, which unlike `OpDefNode`'s recomputes `maxLevels`
    /// and `weights` from scratch
    pub(super) fn check_thm_or_assump_def(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::ThmOrAssumpDef(def) = &mut self.g[id].kind else {
            unreachable!()
        };
        let params = def.params.clone();
        let n = params.len();
        def.levels.max_levels = vec![levels::MAX; n];
        def.levels.weights = vec![0; n];
        if n > 0 {
            // SANY allocates a fresh isLeibnizArg inside its loop over the params, so only the
            // last one starts out Leibniz; with no params both fields keep Java's defaults
            // (null and false)
            def.levels.is_leibniz = true;
            def.levels.is_leibniz_arg = vec![false; n];
            def.levels.is_leibniz_arg[n - 1] = true;
        }
        let body = def
            .body
            .expect("a ThmOrAssumpDefNode being checked has a body");

        let correct = self.check(body, itr);
        self.data(id).correct = correct;
        let facts = BodyFacts::of(self.g, body, &params);

        let node = &mut self.g[id];
        node.level.level = facts.level;
        let NodeKind::ThmOrAssumpDef(def) = &mut node.kind else {
            unreachable!()
        };
        let levels = &mut def.levels;
        for (i, constraint) in facts.param_constraints.iter().enumerate() {
            if let Some(c) = constraint {
                levels.max_levels[i] = *c;
            }
        }
        // SANY sets `weights[i] = weights[i]` here, so every weight stays 0
        levels.min_max_level = facts.min_max_level;
        levels.op_level_cond = facts.op_level_cond;
        finish_def(&mut node.level, levels, &params, facts.rest);
        correct
    }

    /// `ModuleNode.levelCheck`
    pub(super) fn check_module(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::Module(module) = &self.g[id].kind else {
            unreachable!()
        };
        let module = module.clone();

        self.check_recursive_sections(&module.op_defs_in_recursive_section);

        let mut correct = true;
        for &inner in &module.mod_defs {
            if !self.check(inner, 1) {
                correct = false;
            }
        }
        let op_defs = self.module_op_defs(id);
        for &def in &op_defs {
            if !self.check(def, 1) {
                correct = false;
            }
        }
        for &def in &module.thm_or_ass_defs {
            if !self.check(def, 1) {
                correct = false;
            }
        }
        for &unit in &module.top_level {
            if !self.check(unit, 1) {
                correct = false;
            }
        }
        self.data(id).correct = correct;

        let data = self.data(id);
        for &decl in &module.constant_decls {
            data.level_params.insert(decl);
            data.all_params.insert(decl);
        }
        if !self.is_constant(id) {
            let data = self.data(id);
            for &decl in &module.constant_decls {
                put_level_constraint(&mut data.level_constraints, decl, levels::CONSTANT);
            }
        }
        for &def in &op_defs {
            self.put_all_level_constraints(id, def);
            self.put_all_arg_level_constraints(id, def);
            let NodeKind::OpDef(d) = &self.g[def].kind else {
                unreachable!()
            };
            let add: Vec<ArgLevelParam> = arg_level_params_of(self.g, def)
                .iter()
                .filter(|alp| !alp_occurs(alp, &d.params))
                .copied()
                .collect();
            self.data(id).arg_level_params.extend(add);
        }
        for &unit in &module.top_level {
            self.put_all_level_constraints(id, unit);
            self.put_all_arg_level_constraints(id, unit);
            self.add_arg_level_params(id, unit);
        }
        correct
    }

    /// The first part of `ModuleNode.levelCheck`: checks each recursive section twice, the
    /// second time with every recursive operator raised to the level and params of all the
    /// recursive operators of its section
    fn check_recursive_sections(&mut self, in_sections: &[NodeId]) {
        let mut first = 0;
        while first < in_sections.len() {
            let section = self.op_def(in_sections[first]).recursive_section;
            let end = in_sections[first..]
                .iter()
                .position(|&def| self.op_def(def).recursive_section != section)
                .map_or(in_sections.len(), |len| first + len);
            let members = &in_sections[first..end];

            for &def in members {
                if self.op_def(def).in_recursive {
                    self.data(def).checked = 1;
                    let arity = arity_len(self.g, def);
                    let levels = &mut self.op_def_mut(def).levels;
                    for i in 0..arity {
                        levels.max_levels[i] = levels::ACTION;
                        levels.weights[i] = 1;
                    }
                } else {
                    self.data(def).checked = 0;
                }
            }

            let mut max_recursive_level = levels::CONSTANT;
            let mut recursive_level_params = BTreeSet::new();
            let mut recursive_all_params = BTreeSet::new();
            for &def in members {
                let in_recursive = self.op_def(def).in_recursive;
                if in_recursive {
                    self.data(def).checked = 0;
                }
                self.check(def, 1);
                if in_recursive {
                    for j in 0..arity_len(self.g, def) {
                        if self.op_def(def).levels.max_levels[j] < levels::ACTION {
                            let name = self.op_def(def).name.clone();
                            self.error(
                                def,
                                format!(
                                    "Argument {} of recursive operator {name} is primed",
                                    j + 1
                                ),
                            );
                        }
                    }
                    let data = &self.g[def].level;
                    max_recursive_level = max_recursive_level.max(data.level);
                    recursive_level_params.extend(data.level_params.iter().copied());
                    recursive_all_params.extend(data.all_params.iter().copied());
                }
            }

            for &def in members {
                let in_recursive = self.op_def(def).in_recursive;
                let data = self.data(def);
                if in_recursive {
                    data.checked = 2;
                }
                data.level = data.level.max(max_recursive_level);
                data.level_params
                    .extend(recursive_level_params.iter().copied());
                data.all_params.extend(recursive_all_params.iter().copied());
            }

            for &def in members {
                if self.op_def(def).in_recursive {
                    self.data(def).checked = 1;
                }
                self.check(def, 2);
            }

            first = end;
        }
    }

    /// `ModuleNode.isConstant`: no VARIABLE, and no definition body or theorem above constant
    /// level
    pub(super) fn is_constant(&mut self, module: NodeId) -> bool {
        let NodeKind::Module(m) = &self.g[module].kind else {
            panic!("isConstant of a node that is not a ModuleNode");
        };
        if !m.variable_decls.is_empty() {
            return false;
        }
        let theorems = m.theorems.clone();
        self.check(module, 1);
        for def in self.module_op_defs(module) {
            let body = self
                .op_def(def)
                .body
                .expect("a module's definition has a body");
            if level_of(self.g, body) != levels::CONSTANT {
                return false;
            }
        }
        theorems
            .iter()
            .all(|&theorem| level_of(self.g, theorem) == levels::CONSTANT)
    }

    /// `ModuleNode.getOpDefs()`: the module's user-defined `OpDefNode`s, without module
    /// instance names or built-ins
    fn module_op_defs(&self, module: NodeId) -> Vec<NodeId> {
        let NodeKind::Module(m) = &self.g[module].kind else {
            unreachable!()
        };
        m.op_defs
            .iter()
            .copied()
            .filter(|&def| {
                matches!(&self.g[def].kind, NodeKind::OpDef(d) if d.kind == OpDefKind::UserDefined)
            })
            .collect()
    }

    fn op_def(&self, id: NodeId) -> &crate::sema::graph::OpDef {
        match &self.g[id].kind {
            NodeKind::OpDef(def) => def,
            _ => panic!("not an OpDefNode"),
        }
    }

    fn op_def_mut(&mut self, id: NodeId) -> &mut crate::sema::graph::OpDef {
        match &mut self.g[id].kind {
            NodeKind::OpDef(def) => def,
            _ => panic!("not an OpDefNode"),
        }
    }

    /// `LetInNode.levelCheck`
    pub(super) fn check_let_in(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::LetIn(let_in) = &self.g[id].kind else {
            unreachable!()
        };
        let let_in = let_in.clone();
        // module instance names have nothing to check
        let defs: Vec<NodeId> = let_in
            .op_defs
            .iter()
            .copied()
            .filter(|&def| {
                !matches!(&self.g[def].kind, NodeKind::OpDef(d) if d.kind == OpDefKind::ModuleInstance)
            })
            .collect();

        let mut correct = true;
        for &def in &defs {
            if !self.check(def, itr) {
                correct = false;
            }
        }
        if !self.check(let_in.body, itr) {
            correct = false;
        }
        for &inst in &let_in.insts {
            if !self.check(inst, itr) {
                correct = false;
            }
        }

        let level = level_of(self.g, let_in.body);
        let lp = level_params_of(self.g, let_in.body).clone();
        let ap = all_params_of(self.g, let_in.body).clone();
        let data = self.data(id);
        data.correct = correct;
        data.level = level;
        // SANY replaces these two sets but never sets nonLeibnizParams, so a LET drops its
        // body's non-Leibniz params
        data.level_params = lp;
        data.all_params = ap;

        self.put_all_level_constraints(id, let_in.body);
        for &def in &defs {
            self.put_all_level_constraints(id, def);
        }
        self.put_all_arg_level_constraints(id, let_in.body);
        for &def in &defs {
            self.put_all_arg_level_constraints(id, def);
        }
        self.add_arg_level_params(id, let_in.body);
        for &def in &defs {
            let params: Vec<NodeId> = match &self.g[def].kind {
                NodeKind::OpDef(d) => d.params.clone(),
                _ => Vec::new(),
            };
            let add: Vec<ArgLevelParam> = arg_level_params_of(self.g, def)
                .iter()
                .filter(|alp| !alp_occurs(alp, &params))
                .copied()
                .collect();
            self.data(id).arg_level_params.extend(add);
        }
        for &inst in &let_in.insts {
            self.add_arg_level_params(id, inst);
        }
        correct
    }
}

/// The body data a definition keeps once its own params are taken out
struct BodyRest {
    level_params: BTreeSet<NodeId>,
    all_params: BTreeSet<NodeId>,
    non_leibniz_params: BTreeSet<NodeId>,
    level_constraints: BTreeMap<NodeId, i32>,
    arg_level_constraints: BTreeMap<ParamAndPosition, i32>,
    arg_level_params: BTreeSet<ArgLevelParam>,
}

/// The end of `OpDefNode.levelCheck` and `ThmOrAssumpDefNode.levelCheck`: adds the body's
/// param sets (never shrinking them, for recursive definitions), takes the definition's own
/// params out, marks the params the body uses non-Leibniz, and replaces the constraints
fn finish_def(
    data: &mut crate::sema::graph::LevelData,
    levels: &mut DefLevels,
    params: &[NodeId],
    body: BodyRest,
) {
    data.level_params.extend(body.level_params);
    data.all_params.extend(body.all_params);
    data.non_leibniz_params.extend(body.non_leibniz_params);
    for (i, param) in params.iter().enumerate() {
        data.level_params.remove(param);
        data.all_params.remove(param);
        if data.non_leibniz_params.remove(param) {
            if let Some(leibniz) = levels.is_leibniz_arg.get_mut(i) {
                *leibniz = false;
            }
            levels.is_leibniz = false;
        }
    }
    data.level_constraints = body.level_constraints;
    data.arg_level_constraints = body.arg_level_constraints;
    data.arg_level_params.extend(
        body.arg_level_params
            .into_iter()
            .filter(|alp| !params.contains(&alp.op) || !params.contains(&alp.param)),
    );
}
