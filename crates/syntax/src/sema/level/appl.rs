//! `OpApplNode.levelCheck`

use std::collections::BTreeSet;

use super::{
    Checker, all_params_of, any_def, arg_level_params_of, arity_len, is_any_def, is_leibniz_arg,
    is_param, level_constraints_of, level_of, level_params_of, max_level, min_max_level, name_of,
    op_level_cond, put_arg_level_constraint, put_level_constraint, weight,
};
use crate::sema::graph::{ArgLevelParam, NodeId, NodeKind, OpAppl, ParamAndPosition, levels};

impl Checker<'_> {
    /// `OpApplNode.levelCheck`
    pub(super) fn check_op_appl(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        let data = self.data(id);
        data.checked = itr;
        data.correct = true;
        let NodeKind::OpAppl(appl) = &self.g[id].kind else {
            unreachable!()
        };
        let appl = appl.clone();

        let mut correct = true;
        for &opd in appl.operands.iter().flatten() {
            if !self.check(opd, itr) {
                correct = false;
            }
        }
        for &range in &appl.ranges {
            if !self.check(range, itr) {
                correct = false;
            }
        }

        if is_any_def(self.g, appl.operator) {
            correct &= self.check_def_appl(id, itr, &appl);
        } else {
            self.check_decl_appl(id, itr, &appl);
        }
        correct &= self.check_temporal_rules(id, &appl);
        self.data(id).correct = correct;
        correct
    }

    /// The application of a built-in or defined operator; returns false on a level error
    fn check_def_appl(&mut self, id: NodeId, itr: i32, appl: &OpAppl) -> bool {
        let op = appl.operator;
        let operands = &appl.operands;
        let mut correct = true;
        let op_def_check = self.check(op, itr);
        let op_name = name_of(self.g, op).to_owned();

        for (i, opd) in operands.iter().enumerate() {
            let Some(opd) = *opd else { continue };
            if level_of(self.g, opd) > max_level(self.g, op, i) {
                if op_def_check && self.check(opd, itr) {
                    self.error(
                        id,
                        format!(
                            "Level error in applying operator {op_name}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                            i + 1
                        ),
                    );
                }
                correct = false;
            }
            let Some(opd_def) = self.op_arg_def(opd) else {
                continue;
            };
            self.check(opd_def, itr);
            let alen = arity_len(self.g, opd_def);
            for j in 0..alen {
                let required = min_max_level(self.g, op, i, j);
                if max_level(self.g, opd_def, j) < required {
                    if op_def_check && self.check(opd, itr) {
                        self.error(
                            id,
                            format!(
                                "Level error in applying operator {op_name}:\nThe permitted level of argument {} of the operator argument {} \nmust be at least {required}.",
                                j + 1,
                                i + 1
                            ),
                        );
                    }
                    correct = false;
                }
            }
            for (j, opd_j) in operands.iter().enumerate() {
                for k in 0..alen {
                    if !op_level_cond(self.g, op, i, j, k) {
                        continue;
                    }
                    let opd_j = opd_j.expect("an operand an operator argument constrains");
                    if level_of(self.g, opd_j) > max_level(self.g, opd_def, k) {
                        if self.check(opd, itr) && self.check(opd_j, itr) {
                            self.error(
                                id,
                                format!(
                                    "Level error in applying operator {op_name}:\nThe level of argument {} exceeds the maximum level allowed by the operator.",
                                    j + 1
                                ),
                            );
                        }
                        correct = false;
                    }
                }
            }
        }

        for (i, &range) in appl.ranges.iter().enumerate() {
            let range_check = self.check(range, itr);
            if level_of(self.g, range) > levels::ACTION {
                if range_check {
                    let bound = appl
                        .bounded
                        .as_ref()
                        .and_then(|groups| groups.get(i))
                        .and_then(|group| group.first())
                        .map_or_else(String::new, |&b| name_of(self.g, b).to_owned());
                    self.error(
                        id,
                        format!(
                            "Level error in applying operator {op_name}:\nThe level of the range for the bounded variable {bound} \nexceeds the maximum level allowed by the operator."
                        ),
                    );
                }
                correct = false;
            }
        }

        // the level
        let mut level = level_of(self.g, op);
        for (i, opd) in operands.iter().enumerate() {
            if let Some(opd) = *opd
                && weight(self.g, op, i) == 1
            {
                level = level.max(level_of(self.g, opd));
            }
        }
        for &range in &appl.ranges {
            level = level.max(level_of(self.g, range));
        }
        self.data(id).level = level;

        // levelParams, allParams and nonLeibnizParams
        self.add_level_params(id, op);
        self.add_all_params(id, op);
        self.add_non_leibniz_params(id, op);
        let (_, _, ar) = any_def(self.g, op);
        for (i, opd) in operands.iter().enumerate() {
            let Some(opd) = *opd else { continue };
            if weight(self.g, op, i) == 1 {
                self.add_level_params(id, opd);
            }
            self.add_all_params(id, opd);
            self.add_non_leibniz_params(id, opd);
            let ii = if ar == -1 { 0 } else { i };
            if !is_leibniz_arg(self.g, op, ii) {
                let add: Vec<NodeId> = all_params_of(self.g, opd).iter().copied().collect();
                self.data(id).non_leibniz_params.extend(add);
            }
        }
        for &range in &appl.ranges {
            self.add_level_params(id, range);
            self.add_all_params(id, range);
            self.add_non_leibniz_params(id, range);
        }

        let mut bound: BTreeSet<NodeId> = BTreeSet::new();
        if let Some(unbounded) = &appl.unbounded {
            bound.extend(unbounded);
        }
        if let Some(bounded) = &appl.bounded {
            for group in bounded {
                bound.extend(group);
            }
        }
        // the bound identifiers are not parameters of the application
        let data = self.data(id);
        for b in &bound {
            data.level_params.remove(b);
            data.all_params.remove(b);
            data.non_leibniz_params.remove(b);
        }

        // levelConstraints
        self.put_all_level_constraints(id, op);
        for opd in operands.iter().flatten() {
            if bound.is_empty() {
                self.put_all_level_constraints(id, *opd);
            } else {
                let add: Vec<(NodeId, i32)> = level_constraints_of(self.g, *opd)
                    .iter()
                    .filter(|(p, _)| !bound.contains(p))
                    .map(|(&p, &l)| (p, l))
                    .collect();
                let set = &mut self.data(id).level_constraints;
                for (param, level) in add {
                    put_level_constraint(set, param, level);
                }
            }
        }
        for &range in &appl.ranges {
            self.put_all_level_constraints(id, range);
        }
        for (i, opd) in operands.iter().enumerate() {
            let mlevel = max_level(self.g, op, i);
            if let Some(opd) = *opd {
                self.constrain_level_params(id, opd, mlevel);
            }
        }
        // the constraints this application puts on an operator argument's parameters
        for (i, opd) in operands.iter().enumerate() {
            let Some(arg_def) = opd.and_then(|opd| self.op_arg_def(opd)) else {
                continue;
            };
            self.check(arg_def, itr);
            let alen = arity_len(self.g, arg_def);
            for (j, opd_j) in operands.iter().enumerate() {
                for k in 0..alen {
                    if op_level_cond(self.g, op, i, j, k) {
                        let mlevel = max_level(self.g, arg_def, k);
                        let opd_j = opd_j.expect("an operand an operator argument constrains");
                        self.constrain_level_params(id, opd_j, mlevel);
                    }
                }
            }
            let (arg_levels, _, _) = any_def(self.g, arg_def);
            if !arg_levels.is_leibniz {
                for (j, opd_j) in operands.iter().enumerate() {
                    for k in 0..alen {
                        if op_level_cond(self.g, op, i, j, k) && !is_leibniz_arg(self.g, arg_def, k)
                        {
                            let opd_j = opd_j.expect("an operand an operator argument constrains");
                            let add: Vec<NodeId> =
                                all_params_of(self.g, opd_j).iter().copied().collect();
                            self.data(id).non_leibniz_params.extend(add);
                        }
                    }
                }
            }
        }
        let alp_set: Vec<ArgLevelParam> = arg_level_params_of(self.g, op).iter().copied().collect();
        for alp in &alp_set {
            let Some(arg_def) = self
                .arg_for(op, operands, alp.op)
                .and_then(|arg| self.op_arg_def(arg))
            else {
                continue;
            };
            self.check(arg_def, itr);
            let mlevel = max_level(self.g, arg_def, alp.i);
            put_level_constraint(&mut self.data(id).level_constraints, alp.param, mlevel);
        }

        // argLevelConstraints
        self.put_all_arg_level_constraints(id, op);
        for opd in operands.iter().flatten() {
            self.put_all_arg_level_constraints(id, *opd);
        }
        for &range in &appl.ranges {
            self.put_all_arg_level_constraints(id, range);
        }
        for (i, opd) in operands.iter().enumerate() {
            let Some(op_arg) = opd.and_then(|opd| self.op_arg_param(opd)) else {
                continue;
            };
            let alen = arity_len(self.g, op_arg);
            for j in 0..alen {
                let mlevel = min_max_level(self.g, op, i, j);
                let pap = ParamAndPosition {
                    param: op_arg,
                    position: j,
                };
                put_arg_level_constraint(&mut self.data(id).arg_level_constraints, pap, mlevel);
            }
            for (j, opd_j) in operands.iter().enumerate() {
                for k in 0..alen {
                    if op_level_cond(self.g, op, i, j, k) {
                        let opd_j = opd_j.expect("an operand an operator argument constrains");
                        let mlevel = level_of(self.g, opd_j);
                        let pap = ParamAndPosition {
                            param: op_arg,
                            position: k,
                        };
                        put_arg_level_constraint(
                            &mut self.data(id).arg_level_constraints,
                            pap,
                            mlevel,
                        );
                    }
                }
            }
        }
        for alp in &alp_set {
            let Some(arg) = self.arg_for(op, operands, alp.op) else {
                continue;
            };
            self.check(arg, itr);
            let pap = ParamAndPosition {
                param: alp.op,
                position: alp.i,
            };
            let level = level_of(self.g, arg);
            put_arg_level_constraint(&mut self.data(id).arg_level_constraints, pap, level);
        }

        // argLevelParams, recomputed from scratch
        let mut alps: BTreeSet<ArgLevelParam> = BTreeSet::new();
        for opd in operands.iter().flatten() {
            let from = arg_level_params_of(self.g, *opd);
            alps.extend(from.iter().filter(|alp| !bound.contains(&alp.param)));
        }
        for &range in &appl.ranges {
            alps.extend(arg_level_params_of(self.g, range));
        }
        for alp in &alp_set {
            match self.arg_for(op, operands, alp.op) {
                None => match self.arg_for(op, operands, alp.param) {
                    None => {
                        alps.insert(*alp);
                    }
                    Some(arg) => {
                        self.check(arg, itr);
                        alps.extend(level_params_of(self.g, arg).iter().map(|&param| {
                            ArgLevelParam {
                                op: alp.op,
                                i: alp.i,
                                param,
                            }
                        }));
                    }
                },
                Some(arg) => {
                    if let Some(arg_op) = self.op_arg_param(arg) {
                        alps.insert(ArgLevelParam {
                            op: arg_op,
                            i: alp.i,
                            param: alp.param,
                        });
                    }
                }
            }
        }
        for (i, opd) in operands.iter().enumerate() {
            let Some(op_arg) = opd.and_then(|opd| self.op_arg_param(opd)) else {
                continue;
            };
            let alen = arity_len(self.g, op_arg);
            for (j, opd_j) in operands.iter().enumerate() {
                for k in 0..alen {
                    if op_level_cond(self.g, op, i, j, k) {
                        let opd_j = opd_j.expect("an operand an operator argument constrains");
                        alps.extend(level_params_of(self.g, opd_j).iter().map(|&param| {
                            ArgLevelParam {
                                op: op_arg,
                                i: k,
                                param,
                            }
                        }));
                    }
                }
            }
        }
        self.data(id).arg_level_params = alps;
        correct
    }

    /// The application of a declared operator or operator parameter
    fn check_decl_appl(&mut self, id: NodeId, itr: i32, appl: &OpAppl) {
        let op = appl.operator;
        let operands: Vec<NodeId> = appl
            .operands
            .iter()
            .map(|opd| opd.expect("a declared operator's operands are not null"))
            .collect();
        self.check(op, itr);
        let mut level = level_of(self.g, op);
        for &opd in &operands {
            self.check(opd, itr);
            level = level.max(level_of(self.g, opd));
        }
        let data = self.data(id);
        data.level = level;
        // only the operator itself, not its own params, is a param of the application
        data.level_params = BTreeSet::from([op]);
        data.all_params.insert(op);
        for &opd in &operands {
            self.add_level_params(id, opd);
            self.add_all_params(id, opd);
            self.add_non_leibniz_params(id, opd);
        }
        self.data(id).level_constraints.clear();
        for &opd in &operands {
            self.put_all_level_constraints(id, opd);
        }
        self.data(id).arg_level_constraints.clear();
        for (i, &opd) in operands.iter().enumerate() {
            // the operator must accept an i-th argument of the operand's level
            let pap = ParamAndPosition {
                param: op,
                position: i,
            };
            let level = level_of(self.g, opd);
            put_arg_level_constraint(&mut self.data(id).arg_level_constraints, pap, level);
            self.put_all_arg_level_constraints(id, opd);
        }
        let mut alps: BTreeSet<ArgLevelParam> = BTreeSet::new();
        for (i, &opd) in operands.iter().enumerate() {
            alps.extend(
                level_params_of(self.g, opd)
                    .iter()
                    .map(|&param| ArgLevelParam { op, i, param }),
            );
            alps.extend(arg_level_params_of(self.g, opd));
        }
        self.data(id).arg_level_params = alps;
    }

    /// SANY's checks of `[]`, `<>`, `~>`, `-+->`, the propositional connectives and bounded
    /// quantifiers against action-level arguments; returns false on an error
    fn check_temporal_rules(&mut self, id: NodeId, appl: &OpAppl) -> bool {
        let op_name = name_of(self.g, appl.operator).to_owned();
        let args: Vec<Option<NodeId>> = appl.operands.clone();
        let arg_level = |checker: &Self, i: usize| {
            args.get(i)
                .copied()
                .flatten()
                .map(|arg| level_of(checker.g, arg))
        };
        let mut correct = true;
        match op_name.as_str() {
            "[]" | "<>" => {
                let (required, message) = if op_name == "[]" {
                    ("$SquareAct", "[] followed by action not of form [A]_v.")
                } else {
                    ("$AngleAct", "<> followed by action not of form <<A>>_v.")
                };
                // a non-OpApplNode argument (a label, LET or instantiated body) is never
                // flagged, as in SANY
                let unguarded_action = match args.first() {
                    Some(Some(arg)) => {
                        level_of(self.g, *arg) == levels::ACTION
                            && matches!(
                                &self.g[*arg].kind,
                                NodeKind::OpAppl(inner) if name_of(self.g, inner.operator) != required
                            )
                    }
                    _ => false,
                };
                if unguarded_action {
                    self.error(id, message.to_owned());
                    correct = false;
                }
            }
            "~>" | "-+->" => {
                if arg_level(self, 0) == Some(levels::ACTION)
                    || arg_level(self, 1) == Some(levels::ACTION)
                {
                    self.error(
                        id,
                        "Action used where only temporal formula or state predicate allowed."
                            .to_owned(),
                    );
                    correct = false;
                }
            }
            "\\land" | "\\lor" | "=>" | "\\equiv" | "$ConjList" | "$DisjList" => {
                let levels: Vec<Option<i32>> =
                    (0..args.len()).map(|i| arg_level(self, i)).collect();
                let has_temporal = levels.contains(&Some(levels::TEMPORAL));
                let has_action = levels.contains(&Some(levels::ACTION));
                if has_temporal && has_action {
                    let what = match op_name.as_str() {
                        "$ConjList" => "Conjunction list",
                        "$DisjList" => "Disjunction list",
                        other => other,
                    };
                    self.error(
                        id,
                        format!("{what} has both temporal formula and action as arguments."),
                    );
                    correct = false;
                }
            }
            _ => {}
        }
        if self.g[id].level.level == levels::TEMPORAL
            && (op_name == "$BoundedExists" || op_name == "$BoundedForall")
        {
            for &range in &appl.ranges {
                if level_of(self.g, range) == levels::ACTION {
                    // reported at the range, not the quantifier
                    self.error(
                        range,
                        "Action-level bound of quantified temporal formula.".to_owned(),
                    );
                    correct = false;
                }
            }
        }
        correct
    }

    /// The `AnyDefNode` an operand passes as an operator argument, if it is one
    fn op_arg_def(&self, opd: NodeId) -> Option<NodeId> {
        match &self.g[opd].kind {
            NodeKind::OpArg(arg) if is_any_def(self.g, arg.op) => Some(arg.op),
            _ => None,
        }
    }

    /// The operator parameter or declared operator an operand passes as an operator argument,
    /// if it is one
    fn op_arg_param(&self, opd: NodeId) -> Option<NodeId> {
        match &self.g[opd].kind {
            NodeKind::OpArg(arg) if is_param(self.g, arg.op) => Some(arg.op),
            _ => None,
        }
    }

    /// `OpApplNode.getArg(param)`: the operand substituted for formal parameter `param` of the
    /// applied definition `op`
    fn arg_for(&self, op: NodeId, operands: &[Option<NodeId>], param: NodeId) -> Option<NodeId> {
        let (_, formals, _) = any_def(self.g, op);
        operands
            .iter()
            .enumerate()
            .find(|(i, _)| formals.get(*i) == Some(&param))
            .and_then(|(_, opd)| *opd)
    }

    /// Constrains every level param of `opd` to at most `mlevel` in `id`'s constraints
    fn constrain_level_params(&mut self, id: NodeId, opd: NodeId, mlevel: i32) {
        let params: Vec<NodeId> = level_params_of(self.g, opd).iter().copied().collect();
        let set = &mut self.data(id).level_constraints;
        for param in params {
            put_level_constraint(set, param, mlevel);
        }
    }
}
