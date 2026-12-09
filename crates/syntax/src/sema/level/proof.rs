//! `TheoremNode`, `AssumeNode`, `AssumeProveNode` and `NewSymbNode` level checking

use super::{Checker, add_temporal_level_constraint_to_constants, level_of, name_of};
use crate::sema::graph::{NodeId, NodeKind, levels};

impl Checker<'_> {
    /// `AssumeNode.levelCheck`: an assumption must be constant
    ///
    /// SANY reports the error without making the check fail, and its
    /// `addTemporalLevelConstraintToConstants` call works on the node's own (always empty)
    /// `levelParams`, since the getters return the expression's
    pub(super) fn check_assume(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return true;
        }
        self.data(id).checked = itr;
        let NodeKind::Assume(assume) = &self.g[id].kind else {
            unreachable!()
        };
        let (expr, def) = (assume.expr, assume.def);
        let mut res = self.check(expr, itr);
        if let Some(def) = def {
            res = self.check(def, itr) && res;
        }
        let level = level_of(self.g, expr);
        if level != levels::CONSTANT {
            self.error(
                id,
                format!(
                    "Level error: assumptions must be level 0 (Constant), \nbut this one has level {level}."
                ),
            );
        }
        if res {
            let node = &self.g[id];
            let params = node.level.level_params.clone();
            let mut constraints = node.level.level_constraints.clone();
            add_temporal_level_constraint_to_constants(self.g, &params, &mut constraints);
            self.data(id).level_constraints = constraints;
        }
        res
    }

    /// `TheoremNode.levelCheck`: combines the definition (or the statement) and the proof,
    /// then applies the rules for temporal theorems
    pub(super) fn check_theorem(&mut self, id: NodeId, itr: i32) -> bool {
        // SANY's TheoremNode shadows `levelChecked` with its own field, so this test uses the
        // shadow while the `levelCheckSubnodes` call below sees the inherited field; both are
        // only ever set together, so one field stands for both
        if self.g[id].level.checked >= itr {
            return true;
        }
        let NodeKind::Theorem(theorem) = &self.g[id].kind else {
            unreachable!()
        };
        let expr = theorem.expr;
        let proof = theorem.proof;
        let mut subs = vec![theorem.def.unwrap_or(expr)];
        subs.extend(proof);
        let ret = self.combine_subnodes(id, itr, &subs);

        // SANY reads the statement's `level` field here, not `getLevel()`, so a labeled
        // statement counts as level 0
        let statement_level = self.g[expr].level.level;
        if let NodeKind::OpAppl(appl) = &self.g[expr].kind
            && name_of(self.g, appl.operator) == "$Pick"
            && statement_level == levels::TEMPORAL
        {
            let ranges = appl.ranges.clone();
            for range in ranges {
                if level_of(self.g, range) != levels::CONSTANT {
                    self.error(range, "Non-constant bound of temporal PICK.".to_owned());
                }
            }
        }
        if statement_level == levels::TEMPORAL {
            self.check_temporal_proof(proof);
        }
        ret
    }

    /// `TheoremNode.LevelCheckTemporal`: the TAKE, WITNESS, HAVE and CASE steps of the proof
    /// of a temporal goal must be constant
    fn check_temporal_proof(&mut self, proof: Option<NodeId>) {
        let Some(proof) = proof else { return };
        let NodeKind::NonLeafProof(proof) = &self.g[proof].kind else {
            return;
        };
        for step in proof.steps.clone() {
            let NodeKind::Theorem(theorem) = &self.g[step].kind else {
                continue;
            };
            let step_proof = theorem.proof;
            let stmt = theorem.expr;
            let NodeKind::OpAppl(appl) = &self.g[stmt].kind else {
                continue;
            };
            let name = name_of(self.g, appl.operator);
            match name {
                "$Take" | "$Witness" | "$Have" => {
                    if level_of(self.g, stmt) != levels::CONSTANT {
                        self.error(
                            stmt,
                            "Non-constant TAKE, WITNESS, or HAVE for temporal goal.".to_owned(),
                        );
                    }
                }
                "$Pfcase" => {
                    if level_of(self.g, stmt) != levels::CONSTANT {
                        self.error(stmt, "Non-constant CASE for temporal goal.".to_owned());
                    }
                    self.check_temporal_proof(step_proof);
                }
                "$Qed" => self.check_temporal_proof(step_proof),
                _ => {}
            }
        }
    }

    /// `AssumeProveNode.levelCheck`
    pub(super) fn check_assume_prove(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        let data = self.data(id);
        data.checked = itr;
        data.correct = true;
        let NodeKind::AssumeProve(ap) = &self.g[id].kind else {
            unreachable!()
        };
        let assumes = ap.assumes.clone();
        let prove = ap.prove;

        let mut correct = true;
        for &assume in &assumes {
            if !self.check(assume, itr) {
                correct = false;
            }
        }
        self.data(id).correct = correct;
        // the PROVE's verdict does not count
        self.check(prove, itr);
        let mut level = level_of(self.g, prove);
        for &assume in &assumes {
            self.check(assume, itr);
            level = level.max(level_of(self.g, assume));
        }
        self.data(id).level = level;
        self.add_level_params(id, prove);
        self.add_all_params(id, prove);
        for &assume in &assumes {
            self.add_level_params(id, assume);
            self.add_all_params(id, assume);
        }
        self.put_all_level_constraints(id, prove);
        for &assume in &assumes {
            self.put_all_level_constraints(id, assume);
        }
        self.put_all_arg_level_constraints(id, prove);
        for &assume in &assumes {
            self.put_all_arg_level_constraints(id, assume);
        }
        self.add_arg_level_params(id, prove);
        for &assume in &assumes {
            self.add_arg_level_params(id, assume);
        }
        if correct {
            let node = &self.g[id];
            let params = node.level.level_params.clone();
            let mut constraints = node.level.level_constraints.clone();
            add_temporal_level_constraint_to_constants(self.g, &params, &mut constraints);
            self.data(id).level_constraints = constraints;
        }
        correct
    }

    /// `NewSymbNode.levelCheck`: the declaration's level, raised to its set's; a temporal
    /// set is an error. The node's param sets are its set's (see `owner`)
    pub(super) fn check_new_symb(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::NewSymb(new) = &self.g[id].kind else {
            unreachable!()
        };
        let (decl, set) = (new.decl, new.set);
        let decl_check = self.check(decl, itr);
        let mut level = level_of(self.g, decl);
        let mut correct = self.g[id].level.correct;
        if let Some(set) = set {
            correct = self.check(set, itr);
            level = level.max(level_of(self.g, set));
            if level == levels::TEMPORAL {
                correct = false;
                self.error(id, "Level error:\nTemporal formula used as set.".to_owned());
            }
        }
        let data = self.data(id);
        data.level = level;
        data.correct = correct && decl_check;
        data.correct
    }
}
