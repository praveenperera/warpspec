//! Where an algorithm needs labels, the labels added to it and the control flow they split

use super::macros::expand_macros_in_stmt_seq;
use super::{PErr, PResult, Parser, naming, origin_begin, origin_end, plain, positioned};
use crate::ast::{Either, If, LabeledStmt, Macro, Meta, Stmt};
use crate::error::{ErrorKind, PcalError};
use crate::token::Region;

/// The strongest control-flow requirement of a statement sequence.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Flow {
    FallThrough,
    Transfer,
    Labeled,
}

/// `ParseAlgorithm.InnerMakeLabeledStmtSeq`: splits a sequence whose first statement is
/// labeled into labeled statements, one per label
fn inner_make_labeled_stmt_seq(stmtseq: Vec<Stmt>) -> PResult<Vec<Stmt>> {
    let mut result = Vec::new();
    let mut iter = stmtseq.into_iter().peekable();
    while let Some(stmt) = iter.next() {
        let m = stmt.meta();
        if m.lbl.is_empty() {
            return Err(PcalError::bug(
                "Failure of assertion: Missing Label in MakeLabeledStmtSeq",
            )
            .into());
        }
        let mut lstmt = LabeledStmt {
            meta: Meta {
                col: m.col,
                line: m.line,
                macro_col: m.macro_col,
                macro_line: m.macro_line,
                ..Meta::default()
            },
            label: m.lbl.clone(),
            stmts: Vec::new(),
        };
        let mut lstmt_begin = m.lbl_location;
        lstmt.stmts.push(stmt);
        while let Some(next) = iter.next_if(|s| s.meta().lbl.is_empty()) {
            lstmt.stmts.push(next);
        }
        fix_stmt_seq(&mut lstmt.stmts)?;
        if lstmt_begin.is_none() {
            lstmt_begin = Some(origin_begin(lstmt.stmts[0].meta())?);
        }
        let lstmt_end = origin_end(lstmt.stmts[lstmt.stmts.len() - 1].meta())?;
        lstmt.meta.origin = Some(Region::new(lstmt_begin.unwrap_or_default(), lstmt_end));
        result.push(Stmt::LabeledStmt(lstmt));
    }
    Ok(result)
}

/// Moves the unlabeled statements that start `curr` into a new vector, leaving the rest
fn split_unlabeled_prefix(curr: &mut Vec<Stmt>) -> Vec<Stmt> {
    let n = curr.iter().take_while(|s| s.meta().lbl.is_empty()).count();
    curr.drain(..n).collect()
}

/// `ParseAlgorithm.FixStmtSeq`: splits the bodies of the `LabelIf`, `LabelEither` and `While`
/// statements in the sequence into an unlabeled prefix and labeled statements
fn fix_stmt_seq(stmtseq: &mut [Stmt]) -> PResult<()> {
    for stmt in stmtseq {
        match stmt {
            Stmt::LabelIf(obj) => {
                let mut curr = std::mem::take(&mut obj.unlab_then);
                obj.unlab_then = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_then)?;
                obj.lab_then = inner_make_labeled_stmt_seq(curr)?;
                let mut curr = std::mem::take(&mut obj.unlab_else);
                obj.unlab_else = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_else)?;
                obj.lab_else = inner_make_labeled_stmt_seq(curr)?;
            }
            Stmt::LabelEither(obj) => {
                for clause in &mut obj.clauses {
                    let mut curr = std::mem::take(&mut clause.unlab_or);
                    clause.unlab_or = split_unlabeled_prefix(&mut curr);
                    fix_stmt_seq(&mut clause.unlab_or)?;
                    clause.lab_or = inner_make_labeled_stmt_seq(curr)?;
                }
            }
            Stmt::While(obj) => {
                let mut curr = std::mem::take(&mut obj.unlab_do);
                obj.unlab_do = split_unlabeled_prefix(&mut curr);
                fix_stmt_seq(&mut obj.unlab_do)?;
                obj.lab_do = inner_make_labeled_stmt_seq(curr)?;
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn copy(input: &[String], out: &mut Vec<String>) {
    out.clear();
    out.extend_from_slice(input);
}

/// `ParseAlgorithm.HasEmptyIntersection`
fn has_empty_intersection(s: &[String], t: &[String]) -> bool {
    !t.iter().any(|x| s.contains(x))
}

/// `ParseAlgorithm.Union`: `s` followed by the elements of `t` not already present
pub(super) fn union(s: &[String], t: &[String]) -> Vec<String> {
    let mut result = s.to_vec();
    for x in t {
        if !result.contains(x) {
            result.push(x.clone());
        }
    }
    result
}

impl<'a> Parser<'a> {
    /// Expands macros in, labels, and groups into labeled statements each procedure's body,
    /// leaving `current_procedure` at the last procedure as Java does
    pub(super) fn label_procedures(&mut self, macros: &[Macro]) -> PResult<()> {
        for i in 0..self.procedures.len() {
            self.current_procedure = Some(self.procedures[i].name.clone());
            // the label pass reads every procedure's parameters, never a body
            let mut body = std::mem::take(&mut self.procedures[i].body);
            expand_macros_in_stmt_seq(&mut body, macros)?;
            self.add_labels_to_stmt_seq(&mut body)?;
            self.procedures[i].body = self.make_labeled_stmt_seq(body)?;
        }
        Ok(())
    }

    /// In Java the last procedure's `plusLabels`, `minusLabels` and `proceduresCalled` are
    /// the statics themselves, so the `+`/`-` labels and calls of a uniprocess body after the
    /// procedures land in the last procedure
    pub(super) fn sync_last_procedure_labels(&mut self) {
        if let Some(last) = self.procedures.last_mut() {
            last.plus_labels = self.plus_labels.clone();
            last.minus_labels = self.minus_labels.clone();
            last.procedures_called = self.procedures_called.clone();
        }
    }

    /// The `-reportLabels` listing, or just "Labels added."
    pub(super) fn report_added_labels(&mut self) {
        if self.params.report_labels_flag {
            self.report_labels();
        } else {
            self.messages.push("Labels added.".to_string());
        }
    }

    /// `ParseAlgorithm.checkBody`: whether the body is a single `while TRUE` loop that lets
    /// the translation omit `pc` and the stuttering-when-done disjunct
    pub(super) fn check_body(&mut self, body: &[Stmt]) {
        if body.is_empty() {
            return;
        }
        let Stmt::LabeledStmt(lbl_stmt) = &body[0] else {
            self.clear_omit_flags();
            return;
        };
        if body.len() > 1 {
            self.clear_omit_flags();
            return;
        }
        if lbl_stmt.stmts.is_empty() {
            return;
        }
        let Stmt::While(while_stmt) = &lbl_stmt.stmts[0] else {
            self.clear_omit_flags();
            return;
        };
        if lbl_stmt.stmts.len() > 1 {
            self.clear_omit_flags();
            return;
        }
        let tokens = &while_stmt.test.tokens;
        if tokens.len() != 1 || tokens[0].len() != 1 || tokens[0][0].borrow().string != "TRUE" {
            self.clear_omit_flags();
            return;
        }
        if !while_stmt.lab_do.is_empty() {
            self.flags.omit_pc = false;
        }
        for obj in &while_stmt.unlab_do {
            if matches!(
                obj,
                Stmt::LabelIf(_) | Stmt::LabelEither(_) | Stmt::LabeledStmt(_)
            ) {
                self.flags.omit_pc = false;
                return;
            }
        }
    }

    fn clear_omit_flags(&mut self) {
        self.flags.omit_pc = false;
        self.flags.omit_stuttering_when_done = false;
    }

    /// `ParseAlgorithm.AddedMessagesError`
    pub(super) fn added_messages_error(&self) -> PErr {
        let mut msg = if self.added_labels.len() > 1 {
            "Missing labels at the following locations:".to_string()
        } else {
            "Missing label at the following location:".to_string()
        };
        for loc in &self.added_labels_locs {
            msg.push_str("\n     ");
            msg.push_str(loc);
        }
        match self.added_labels_pos.first() {
            Some(&(line, col)) => PErr::Pcal(PcalError::at(ErrorKind::Parse, msg, line, col)),
            None => plain(msg),
        }
    }

    /// `ParseAlgorithm.ReportLabels`
    fn report_labels(&mut self) {
        if self.added_labels.len() > 1 {
            self.messages
                .push("The following labels were added:".to_string());
        } else {
            self.messages
                .push("The following label was added:".to_string());
        }
        for (lbl, loc) in self.added_labels.iter().zip(&self.added_labels_locs) {
            self.messages.push(format!("  {lbl} at {loc}"));
        }
    }

    /// `ParseAlgorithm.AddLabelsToStmtSeq`: labels every statement that must be labeled
    pub(super) fn add_labels_to_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<()> {
        let mut out_assigned = Vec::new();
        self.inner_add_labels(stmtseq, true, false, &[], &mut out_assigned)?;
        Ok(())
    }

    /// `ParseAlgorithm.InnerAddLabels`: labels the statements of `stmtseq` that need one,
    /// given the variables `in_assigned` assigned since the last label, and sets
    /// `out_assigned` to those assigned at its end. Returns whether the sequence had or got a
    /// label or the statement after it needs one. `in_assigned` is never mutated in Java, so
    /// passing the caller's current set by value matches its sharing
    fn inner_add_labels(
        &mut self,
        stmtseq: &mut [Stmt],
        first_labeled: bool,
        in_with: bool,
        in_assigned: &[String],
        out_assigned: &mut Vec<String>,
    ) -> PResult<bool> {
        copy(in_assigned, out_assigned);
        let mut next_step_needs_label = first_labeled;
        let mut had_or_added_label = false;
        for stmt in stmtseq.iter_mut() {
            if !stmt.meta().lbl.is_empty() {
                had_or_added_label = true;
                out_assigned.clear();
                if in_with {
                    return Err(positioned("Label in `with' statement", stmt.meta()));
                }
            }
            if next_step_needs_label {
                if in_with {
                    return Err(positioned(
                        "Statement follows `call' or `return' inside a `with' statement.",
                        stmt.meta(),
                    ));
                }
                self.needs_label(stmt.meta_mut());
                next_step_needs_label = false;
                had_or_added_label = true;
                out_assigned.clear();
            }
            match stmt {
                Stmt::LabelIf(obj) => {
                    let cur = out_assigned.clone();
                    let mut then_assigned = Vec::new();
                    let mut else_assigned = Vec::new();
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.unlab_then,
                        false,
                        in_with,
                        &cur,
                        &mut then_assigned,
                    )?;
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.unlab_else,
                        false,
                        in_with,
                        &cur,
                        &mut else_assigned,
                    )? || next_step_needs_label;
                    copy(&union(&then_assigned, &else_assigned), out_assigned);
                }
                Stmt::LabelEither(obj) => {
                    let cur = out_assigned.clone();
                    let mut new_out_assigned = Vec::new();
                    for clause in &mut obj.clauses {
                        let mut or_assigned = Vec::new();
                        next_step_needs_label = self.inner_add_labels(
                            &mut clause.unlab_or,
                            false,
                            in_with,
                            &cur,
                            &mut or_assigned,
                        )? || next_step_needs_label;
                        new_out_assigned = union(&or_assigned, &new_out_assigned);
                    }
                    copy(&new_out_assigned, out_assigned);
                }
                Stmt::While(obj) => {
                    if in_with {
                        return Err(positioned("`while' inside a `with' statement", &obj.meta));
                    }
                    self.needs_label(&mut obj.meta);
                    had_or_added_label = true;
                    out_assigned.clear();
                    let mut new_out_assigned = Vec::new();
                    self.inner_add_labels(
                        &mut obj.unlab_do,
                        false,
                        false,
                        &[],
                        &mut new_out_assigned,
                    )?;
                    next_step_needs_label = false;
                }
                Stmt::With(obj) => {
                    let new_in_assigned = if in_with {
                        in_assigned.to_vec()
                    } else {
                        Vec::new()
                    };
                    let mut new_out_assigned = Vec::new();
                    next_step_needs_label = self.inner_add_labels(
                        &mut obj.do_,
                        false,
                        true,
                        &new_in_assigned,
                        &mut new_out_assigned,
                    )?;
                    copy(&new_out_assigned, out_assigned);
                    if !in_with && !has_empty_intersection(in_assigned, out_assigned) {
                        self.needs_label(&mut obj.meta);
                        had_or_added_label = true;
                        out_assigned.clear();
                    }
                }
                Stmt::Assign(obj) => {
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    for assgn in &obj.ass {
                        if !assigned_vbls.contains(&assgn.lhs.var) {
                            assigned_vbls.push(assgn.lhs.var.clone());
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        let u = union(out_assigned, &assigned_vbls);
                        copy(&u, out_assigned);
                    } else {
                        if in_with {
                            return Err(positioned(
                                "Second assignment to same variable inside a `with' statement",
                                &obj.meta,
                            ));
                        }
                        self.needs_label(&mut obj.meta);
                        had_or_added_label = true;
                        copy(&assigned_vbls, out_assigned);
                    }
                    next_step_needs_label = false;
                }
                _ => {
                    next_step_needs_label = false;
                    let mut assigned_vbls: Vec<String> = Vec::new();
                    let mut is_call_or_return = false;
                    let mut sets_prcd_vbls = false;
                    match &*stmt {
                        Stmt::Call(obj) => {
                            is_call_or_return = true;
                            if Some(&obj.to) == self.current_procedure.as_ref() {
                                sets_prcd_vbls = true;
                            }
                        }
                        Stmt::CallGoto(obj) => {
                            is_call_or_return = true;
                            if Some(&obj.to) == self.current_procedure.as_ref() {
                                sets_prcd_vbls = true;
                            }
                        }
                        Stmt::Return(_) | Stmt::CallReturn(_) => {
                            is_call_or_return = true;
                            sets_prcd_vbls = true;
                        }
                        Stmt::Goto(_) => next_step_needs_label = true,
                        _ => {}
                    }
                    if is_call_or_return {
                        next_step_needs_label = true;
                        assigned_vbls.push("stack".to_string());
                        if sets_prcd_vbls {
                            for prcd in &self.procedures {
                                for decl in &prcd.params {
                                    assigned_vbls.push(decl.var.clone());
                                }
                                for decl in &prcd.decls {
                                    assigned_vbls.push(decl.var.clone());
                                }
                            }
                        }
                    }
                    if has_empty_intersection(out_assigned, &assigned_vbls) {
                        let u = union(out_assigned, &assigned_vbls);
                        copy(&u, out_assigned);
                    } else {
                        if in_with {
                            return Err(positioned(
                                "Call or return makes second assignment to a variable inside a `with' statement",
                                stmt.meta(),
                            ));
                        }
                        self.needs_label(stmt.meta_mut());
                        had_or_added_label = true;
                        copy(&assigned_vbls, out_assigned);
                    }
                }
            }
        }
        Ok(had_or_added_label || next_step_needs_label)
    }

    /// `ParseAlgorithm.NeedsLabel`: gives an unlabeled statement the next free label
    fn needs_label(&mut self, meta: &mut Meta) {
        if !meta.lbl.is_empty() {
            return;
        }
        let mut lbl = format!("{}{}", self.params.label_root, self.next_label_num);
        self.next_label_num += 1;
        while self.all_labels.contains(&lbl) {
            lbl = format!("{}{}", self.params.label_root, self.next_label_num);
            self.next_label_num += 1;
        }
        meta.lbl = lbl.clone();
        self.added_labels.push(lbl);
        self.added_labels_locs.push(meta.location());
        self.added_labels_pos.push((meta.line, meta.col));
    }

    /// `ParseAlgorithm.MakeLabeledStmtSeq`: groups a labeled body into labeled statements
    /// and checks where labels may not be
    pub(super) fn make_labeled_stmt_seq(&mut self, stmtseq: Vec<Stmt>) -> PResult<Vec<Stmt>> {
        let mut result = inner_make_labeled_stmt_seq(stmtseq)?;
        self.check_labeled_stmt_seq(&mut result)?;
        Ok(result)
    }

    /// `ParseAlgorithm.CheckLabeledStmtSeq`
    fn check_labeled_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<()> {
        for stmt in stmtseq {
            let Stmt::LabeledStmt(stmt) = stmt else {
                // a `ClassCastException` in Java
                return Err(PErr::Runtime);
            };
            self.classify_stmt_seq(&mut stmt.stmts)?;
        }
        Ok(())
    }

    /// Collapse label-free conditionals and require a label after any transfer.
    fn classify_stmt_seq(&mut self, stmtseq: &mut [Stmt]) -> PResult<Flow> {
        let mut stmts = stmtseq.iter_mut().enumerate().peekable();
        while let Some((i, stmt)) = stmts.next() {
            let flow = match stmt {
                Stmt::LabelIf(if_node) => {
                    let flow = self
                        .branch(&mut if_node.unlab_then, &mut if_node.lab_then)?
                        .max(self.branch(&mut if_node.unlab_else, &mut if_node.lab_else)?);
                    if flow != Flow::Labeled {
                        *stmt = Stmt::If(If {
                            meta: Meta {
                                origin: if_node.meta.origin,
                                ..Meta::default()
                            },
                            test: std::mem::take(&mut if_node.test),
                            then: std::mem::take(&mut if_node.unlab_then),
                            else_: std::mem::take(&mut if_node.unlab_else),
                            source: 0,
                        });
                    }
                    flow
                }
                Stmt::LabelEither(either_node) => {
                    let mut flow = Flow::FallThrough;
                    for clause in &mut either_node.clauses {
                        flow = flow.max(self.branch(&mut clause.unlab_or, &mut clause.lab_or)?);
                    }
                    if flow != Flow::Labeled {
                        *stmt = Stmt::Either(Either {
                            meta: Meta {
                                origin: either_node.meta.origin,
                                ..Meta::default()
                            },
                            ors: either_node
                                .clauses
                                .iter_mut()
                                .map(|c| std::mem::take(&mut c.unlab_or))
                                .collect(),
                        });
                    }
                    flow
                }
                Stmt::With(node) => {
                    let flow = self.classify_stmt_seq(&mut node.do_)?;
                    if flow == Flow::Labeled {
                        return Err(naming(
                            format!(
                                "with statement at {} contains a labeled statement",
                                node.meta.location()
                            ),
                            &node.meta,
                        ));
                    }
                    flow
                }
                Stmt::While(node) => {
                    if i != 0 {
                        return Err(PcalError::bug(
                            "ParseAlgorithm.ClassifyStmtSeq encountered `while' not at beginning of StmtSeq.",
                        )
                        .into());
                    }
                    self.classify_stmt_seq(&mut node.unlab_do)?;
                    self.check_labeled_stmt_seq(&mut node.lab_do)?;
                    Flow::FallThrough
                }
                Stmt::Call(_) if matches!(stmts.peek(), Some((_, Stmt::Return(_)))) => {
                    Flow::FallThrough
                }
                Stmt::Return(_) | Stmt::CallReturn(_) => {
                    self.check_return_in_procedure(stmt.meta())?;
                    Flow::Transfer
                }
                Stmt::Call(_) | Stmt::Goto(_) | Stmt::CallGoto(_) => Flow::Transfer,
                Stmt::Assign(_)
                | Stmt::When(_)
                | Stmt::PrintS(_)
                | Stmt::Assert(_)
                | Stmt::Skip(_)
                | Stmt::MacroCall(_) => Flow::FallThrough,
                Stmt::LabeledStmt(_) | Stmt::If(_) | Stmt::Either(_) => {
                    return Err(PcalError::bug(format!(
                        "ParseAlgorithm.ClassifyStmtSeq encountered the unexpected statement type {}",
                        stmt.java_class()
                    ))
                    .into());
                }
            };
            if flow != Flow::FallThrough {
                let Some((_, next)) = stmts.peek() else {
                    return Ok(flow);
                };
                return Err(PcalError::bug(format!(
                    "Translator discovered later than it should have  that\n  Statement at {} must have a label",
                    next.meta().location()
                )).into());
            }
        }
        Ok(Flow::FallThrough)
    }

    fn check_return_in_procedure(&self, meta: &Meta) -> PResult<()> {
        if self.current_procedure.is_none() {
            return Err(naming(
                format!("return statement not in a procedure at {}", meta.location()),
                meta,
            ));
        }
        Ok(())
    }

    pub(super) fn branch(&mut self, prefix: &mut [Stmt], labels: &mut [Stmt]) -> PResult<Flow> {
        let flow = self.classify_stmt_seq(prefix)?;
        if labels.is_empty() {
            return Ok(flow);
        }
        self.check_labeled_stmt_seq(labels)?;
        Ok(Flow::Labeled)
    }
}
