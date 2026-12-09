//! Explodes the AST: turns `while`, labeled `if` and `either`, `call` and `return` into plain
//! statements and explicit `pc` and `stack` assignments (pcal.trans's `PcalTranslate`)
//!
//! pcal.trans's exploded AST shares most of its nodes with the AST it was given, and
//! `Explode` mutates some of the shared nodes in place: the branches of an `if`, `either` or
//! `with` that ends a step get the exploded form of their last statement and the `pc`
//! assignment, a labeled `if`'s or `either`'s unlabeled branches likewise, and a `return`
//! from a macro gets the name of its procedure. `PcalTLAGen` later sorts the assignments of
//! every `Assign` node it translates, including the shared ones. The PlusCal checksum covers
//! the original AST after all of that, so this port explodes in place where pcal.trans
//! mutates, copies where it builds new vectors, and afterwards sorts the shared assignments of
//! the original AST the way `PcalTLAGen` will (see `sort_shared_assigns`)

use crate::ast::{
    Algorithm, Assign, Call, CallGoto, CallReturn, Either, If, LabelEither, LabelIf, LabeledStmt,
    Lhs, Meta, Multiprocess, Procedure, Process, Return, SingleAssign, Stmt, Uniprocess, When,
    if_source,
};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::params::ParseFlags;
use crate::symtab::{PcalSymTab, ProcedureEntry, SymType, as_labeled_mut};
use crate::token::{PCalLocation, Region, TLAToken, TokenType};

#[cfg(test)]
mod tests;

/// `PcalTranslate.Explode`: the exploded AST. pcal.trans also mutates parts of the AST it is
/// given, and the PlusCal checksum covers the AST after that, so `ast` is taken mutably
///
/// On success `ast` is left as pcal.trans leaves it once `PcalTLAGen` has also run, so the
/// translation's code generation must not fail afterwards for the checksum to match; when it
/// does fail pcal.trans writes nothing anyway
pub fn explode(ast: &mut Algorithm, st: &PcalSymTab, flags: &ParseFlags) -> PcalResult<Algorithm> {
    let mut ex = Exploder {
        st,
        current_procedure: None,
        omit_pc: flags.omit_pc,
    };
    let xast = match ast {
        Algorithm::Uniprocess(u) => Algorithm::Uniprocess(ex.explode_uniprocess(u)?),
        Algorithm::Multiprocess(m) => Algorithm::Multiprocess(ex.explode_multiprocess(m)?),
    };
    sort_shared_assigns(ast, flags.omit_pc)?;
    Ok(xast)
}

/// pcal.trans's static `PcalTranslate` state
struct Exploder<'a> {
    st: &'a PcalSymTab,
    /// The (renamed) procedure being exploded, which a `return` without one returns from
    current_procedure: Option<String>,
    /// `ParseAlgorithm.omitPC`
    omit_pc: bool,
}

/// What exploding the last statement of a sequence gives (`CopyAndExplodeLastStmt`'s triple)
struct LastExploded {
    /// The statements that replace the last one, if it is replaced
    replacement: Option<Vec<Stmt>>,
    /// The labeled statements the last statement contained, exploded
    labeled: Vec<Stmt>,
    /// Whether the sequence still needs a `pc` assignment at its end
    needs_goto: bool,
}

fn string_token(s: &str) -> TLAToken {
    TLAToken::new(s, 0, TokenType::String)
}

fn added_token(s: &str) -> TLAToken {
    TLAToken::new(s, 0, TokenType::Added)
}

fn builtin_token(s: &str) -> TLAToken {
    TLAToken::new(s, 0, TokenType::Builtin)
}

fn ident_token(s: &str) -> TLAToken {
    TLAToken::new(s, 0, TokenType::Ident)
}

/// `MakeExpr`: the normalized expression of these lines
fn make_expr(lines: Vec<Vec<TLAToken>>) -> TLAExpr {
    let mut result = TLAExpr::from_lines(lines);
    result.normalize();
    result
}

/// `TokVectorToExpr`: one line of these tokens, `spaces` apart
fn tok_vector_to_expr(toks: Vec<TLAToken>, spaces: i32) -> TLAExpr {
    let mut next_col = 0;
    let first_line = toks
        .into_iter()
        .map(|mut tok| {
            tok.column = next_col;
            next_col += tok.width() + spaces;
            tok
        })
        .collect();
    make_expr(vec![first_line])
}

/// `MakeNewStackTopExprPretty`: lays out the record a call pushes on the stack
fn make_new_stack_top_expr_pretty(expr: &TLAExpr) {
    let n = expr.tokens.len();
    for (i, line) in expr.tokens.iter().enumerate() {
        let mut next_col = if i == 0 || i == n - 1 { 1 } else { 6 };
        for tok in line {
            let mut tok = tok.borrow_mut();
            tok.column = next_col;
            next_col += tok.width();
            if tok.ty != TokenType::Builtin {
                continue;
            }
            match tok.string.as_str() {
                "|->" | "↦" => {
                    tok.column += 1;
                    if tok.column < 16 {
                        tok.column = 16;
                    }
                    next_col = tok.column + 5;
                }
                "[" | "<<" => next_col += 1,
                "]" | ">>" => {
                    tok.column += 1;
                    next_col += 1;
                }
                "\\o" => {
                    tok.column += 1;
                    next_col += 2;
                }
                _ => {}
            }
        }
    }
}

/// `MakeAssign`: `id := exp`
fn make_assign(id: &str, exp: TLAExpr) -> Assign {
    Assign {
        meta: Meta::default(),
        ass: vec![SingleAssign {
            meta: Meta::default(),
            lhs: Lhs {
                meta: Meta::default(),
                var: id.to_string(),
                sub: make_expr(Vec::new()),
            },
            rhs: exp,
        }],
    }
}

/// `IsTRUE`: whether the expression is `TRUE` or `(TRUE)`
fn is_true(expr: &TLAExpr) -> PcalResult<bool> {
    if expr.tokens.len() > 1 {
        return Ok(false);
    }
    let line = expr
        .tokens
        .first()
        .ok_or_else(|| PcalError::bug("IsTRUE of an empty expression"))?;
    let s = |i: usize| line[i].borrow().string.clone();
    Ok(match line.len() {
        1 => s(0) == "TRUE",
        3 => s(0) == "(" && s(1) == "TRUE" && s(2) == ")",
        _ => false,
    })
}

/// `CheckPC`: `when pc = "label"`
fn check_pc(label: &str) -> Stmt {
    Stmt::When(When {
        meta: Meta::default(),
        exp: tok_vector_to_expr(
            vec![added_token("pc"), builtin_token("="), string_token(label)],
            1,
        ),
    })
}

/// `UpdatePC`: `pc := "next"`
fn update_pc(next: &str) -> Stmt {
    Stmt::Assign(make_assign("pc", make_expr(vec![vec![string_token(next)]])))
}

/// A node with only a position, as pcal.trans sets `line` and `col` on a new node
fn meta_at(line: i32, col: i32) -> Meta {
    Meta {
        line,
        col,
        ..Meta::default()
    }
}

/// `PcalTranslateException(msg, ast)` as pcal.trans reports it: the node's location follows
/// the message unless the node has no line
fn positioned(msg: impl Into<String>, meta: &Meta) -> PcalError {
    let msg = msg.into();
    if meta.line == 0 {
        PcalError::new(ErrorKind::Translate, msg)
    } else {
        PcalError::at(
            ErrorKind::Translate,
            format!("{msg}\n    at {}", meta.location()),
            meta.line,
            meta.col,
        )
    }
}

/// `getOrigin()`, which pcal.trans dereferences without a null check
fn origin_of(meta: &Meta) -> PcalResult<Region> {
    meta.origin
        .ok_or_else(|| PcalError::bug("node without an origin"))
}

fn expr_origin(expr: &TLAExpr) -> PcalResult<Region> {
    expr.origin
        .ok_or_else(|| PcalError::bug("expression without an origin"))
}

fn label_of(s: &Stmt) -> PcalResult<String> {
    match s {
        Stmt::LabeledStmt(ls) => Ok(ls.label.clone()),
        _ => Err(PcalError::bug("expected a labeled statement")),
    }
}

/// `Head(stack).field`
fn head_of_stack(field: &str) -> TLAExpr {
    let mut expr = TLAExpr::new();
    expr.add_line();
    expr.add_token(ident_token("Head"));
    expr.add_token(builtin_token("("));
    expr.add_token(added_token("stack"));
    expr.add_token(builtin_token(")"));
    expr.add_token(builtin_token("."));
    expr.add_token(ident_token(field));
    expr.normalize();
    expr
}

/// The `field |-> field` entries of the record a call pushes, one per line
fn add_saved_vars(expr: &mut TLAExpr, pe: &ProcedureEntry) {
    for decl in pe.decls.iter().chain(&pe.params) {
        expr.add_token(builtin_token(","));
        expr.add_line();
        expr.add_token(ident_token(&decl.var));
        expr.add_token(builtin_token("|->"));
        expr.add_token(ident_token(&decl.var));
    }
}

impl Exploder<'_> {
    fn explode_uniprocess(&mut self, ast: &mut Uniprocess) -> PcalResult<Uniprocess> {
        let mut newast = Uniprocess {
            meta: Meta {
                col: ast.meta.col,
                line: ast.meta.line,
                origin: ast.meta.origin,
                ..Meta::default()
            },
            name: ast.name.clone(),
            decls: ast.decls.clone(),
            defs: ast.defs.clone(),
            ..Uniprocess::default()
        };
        for prcd in &mut ast.prcds {
            newast.prcds.push(self.explode_procedure(prcd)?);
        }
        newast.body = self.explode_body(&mut ast.body, |_| "Done".to_string())?;
        Ok(newast)
    }

    fn explode_multiprocess(&mut self, ast: &mut Multiprocess) -> PcalResult<Multiprocess> {
        let mut newast = Multiprocess {
            meta: Meta {
                col: ast.meta.col,
                line: ast.meta.line,
                origin: ast.meta.origin,
                ..Meta::default()
            },
            name: ast.name.clone(),
            decls: ast.decls.clone(),
            defs: ast.defs.clone(),
            ..Multiprocess::default()
        };
        for prcd in &mut ast.prcds {
            newast.prcds.push(self.explode_procedure(prcd)?);
        }
        for proc in &mut ast.procs {
            newast.procs.push(self.explode_process(proc)?);
        }
        Ok(newast)
    }

    /// Explodes each labeled statement of a body with the next one's label as its successor,
    /// and `last_next` after the last
    fn explode_body(
        &mut self,
        body: &mut [Stmt],
        last_next: impl Fn(&PcalSymTab) -> String,
    ) -> PcalResult<Vec<Stmt>> {
        let mut result = Vec::new();
        for i in 0..body.len() {
            let next = match body.get(i + 1) {
                Some(s) => label_of(s)?,
                None => last_next(self.st),
            };
            result.extend(self.explode_labeled_stmt(as_labeled_mut(&mut body[i])?, &next)?);
        }
        Ok(result)
    }

    fn explode_procedure(&mut self, ast: &mut Procedure) -> PcalResult<Procedure> {
        let mut newast = Procedure {
            meta: Meta {
                origin: ast.meta.origin,
                col: ast.meta.col,
                line: ast.meta.line,
                ..Meta::default()
            },
            name: ast.name.clone(),
            params: ast.params.clone(),
            decls: ast.decls.clone(),
            ..Procedure::default()
        };
        self.current_procedure = Some(ast.name.clone());
        newast.body =
            self.explode_body(&mut ast.body, |st| st.use_this(SymType::Label, "Error", ""))?;
        self.current_procedure = None;
        Ok(newast)
    }

    fn explode_process(&mut self, ast: &mut Process) -> PcalResult<Process> {
        let mut newast = Process {
            meta: Meta {
                origin: ast.meta.origin,
                col: ast.meta.col,
                line: ast.meta.line,
                ..Meta::default()
            },
            name: ast.name.clone(),
            is_eq: ast.is_eq,
            id: ast.id.clone(),
            decls: ast.decls.clone(),
            ..Process::default()
        };
        newast.body = self.explode_body(&mut ast.body, |_| "Done".to_string())?;
        Ok(newast)
    }

    /// The type-specific part of `CopyAndExplodeLastStmt`: explodes `last` in place where
    /// pcal.trans mutates the node, and gives the statements that replace it in the sequence
    fn explode_last(&mut self, last: &mut Stmt, next: &str) -> PcalResult<LastExploded> {
        let mut labeled = Vec::new();
        let mut needs_goto = false;
        let replacement = match last {
            Stmt::LabelIf(s) => {
                let (r1, r2) = self.explode_label_if(s, next)?;
                labeled = r2;
                Some(r1)
            }
            Stmt::LabelEither(s) => {
                let (r1, r2) = self.explode_label_either(s, next)?;
                labeled = r2;
                Some(r1)
            }
            Stmt::Goto(g) => Some(vec![update_pc(&g.to)]),
            Stmt::Call(c) => Some(self.explode_call(c, next)?),
            Stmt::Return(r) => Some(self.explode_return(r)?),
            Stmt::CallReturn(c) => Some(self.explode_call_return(c)?),
            Stmt::CallGoto(c) => Some(self.explode_call_goto(c)?),
            Stmt::If(s) => {
                let (then_labeled, then_needs_goto) =
                    self.explode_last_in_place(&mut s.then, next)?;
                let (else_labeled, else_needs_goto) =
                    self.explode_last_in_place(&mut s.else_, next)?;
                labeled.extend(then_labeled);
                labeled.extend(else_labeled);
                if !self.omit_pc {
                    needs_goto = then_needs_goto && else_needs_goto;
                    if !needs_goto {
                        if then_needs_goto {
                            s.then.push(update_pc(next));
                        }
                        if else_needs_goto {
                            s.else_.push(update_pc(next));
                        }
                    }
                }
                None
            }
            Stmt::Either(s) => {
                needs_goto = true;
                let mut needs_goto_vec = Vec::with_capacity(s.ors.len());
                for or_clause in &mut s.ors {
                    let (or_labeled, or_needs_goto) =
                        self.explode_last_in_place(or_clause, next)?;
                    labeled.extend(or_labeled);
                    needs_goto = needs_goto && or_needs_goto;
                    needs_goto_vec.push(or_needs_goto);
                }
                if !self.omit_pc && !needs_goto {
                    for (or_clause, or_needs_goto) in s.ors.iter_mut().zip(needs_goto_vec) {
                        if or_needs_goto {
                            or_clause.push(update_pc(next));
                        }
                    }
                }
                None
            }
            Stmt::With(w) => {
                let (do_labeled, do_needs_goto) = self.explode_last_in_place(&mut w.do_, next)?;
                labeled = do_labeled;
                needs_goto = do_needs_goto;
                None
            }
            _ => {
                needs_goto = true;
                None
            }
        };
        Ok(LastExploded {
            replacement,
            labeled,
            needs_goto,
        })
    }

    /// `CopyAndExplodeLastStmt` on a sequence the AST holds (a branch of an `if`, `either` or
    /// `with`, or a labeled `if`'s or `either`'s unlabeled part), which pcal.trans passes
    /// without copying and so mutates in place: the labeled statements and whether a `pc`
    /// assignment is still needed. For an empty sequence pcal.trans starts a new vector,
    /// which the `if`, `either` and `with` cases store back into the node, so for them working
    /// in place is the same
    fn explode_last_in_place(
        &mut self,
        stmts: &mut Vec<Stmt>,
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, bool)> {
        let (labeled, needs_goto) = match stmts.last_mut() {
            Some(last) => {
                let ex = self.explode_last(last, next)?;
                if let Some(replacement) = ex.replacement {
                    stmts.pop();
                    stmts.extend(replacement);
                }
                (ex.labeled, ex.needs_goto)
            }
            None => (Vec::new(), true),
        };
        Ok((labeled, needs_goto && !self.omit_pc))
    }

    /// `CopyAndExplodeLastStmt` on a copy of a sequence the AST holds (a labeled statement's
    /// statements, a `while`'s body or what follows the `while`): the copy changes, but its
    /// last statement is still the AST's node and is exploded in place. Gives the exploded
    /// copy, the labeled statements and whether a `pc` assignment is still needed
    fn explode_last_of_copy(
        &mut self,
        stmts: &mut [Stmt],
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, Vec<Stmt>, bool)> {
        let (copy, labeled, needs_goto) = match stmts.last_mut() {
            Some(last) => {
                let ex = self.explode_last(last, next)?;
                let mut copy = stmts.to_vec();
                if let Some(replacement) = ex.replacement {
                    copy.pop();
                    copy.extend(replacement);
                }
                (copy, ex.labeled, ex.needs_goto)
            }
            None => (Vec::new(), Vec::new(), true),
        };
        Ok((copy, labeled, needs_goto && !self.omit_pc))
    }

    /// `CopyAndExplodeLastStmtWithGoto` on a sequence the AST holds: the exploded sequence,
    /// ending with the `pc` assignment when needed, and the labeled statements. pcal.trans
    /// works on the AST's own vector, except that for an empty sequence it starts a new one,
    /// so the AST's empty sequence stays empty
    fn explode_last_in_place_with_goto(
        &mut self,
        stmts: &mut Vec<Stmt>,
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, Vec<Stmt>)> {
        let was_empty = stmts.is_empty();
        let (labeled, needs_goto) = self.explode_last_in_place(stmts, next)?;
        let mut result = Vec::new();
        if was_empty {
            if needs_goto {
                result.push(update_pc(next));
            }
        } else {
            if needs_goto {
                stmts.push(update_pc(next));
            }
            result.clone_from(stmts);
        }
        Ok((result, labeled))
    }

    /// `CopyAndExplodeLastStmtWithGoto` on a copy: the exploded copy, ending with the `pc`
    /// assignment when needed, and the labeled statements
    fn explode_last_of_copy_with_goto(
        &mut self,
        stmts: &mut [Stmt],
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, Vec<Stmt>)> {
        let (mut copy, labeled, needs_goto) = self.explode_last_of_copy(stmts, next)?;
        if needs_goto {
            copy.push(update_pc(next));
        }
        Ok((copy, labeled))
    }

    /// `ExplodeLabeledStmt`: the exploded statement, unless the `pc` is omitted, followed by
    /// the labeled statements it contained, exploded
    fn explode_labeled_stmt(&mut self, ast: &mut LabeledStmt, next: &str) -> PcalResult<Vec<Stmt>> {
        if matches!(ast.stmts.first(), Some(Stmt::While(_))) {
            return self.explode_while(ast, next);
        }
        let (mut stmts, labeled) = self.explode_last_of_copy_with_goto(&mut ast.stmts, next)?;
        let mut result = Vec::new();
        if !self.omit_pc {
            stmts.insert(0, check_pc(&ast.label));
            result.push(Stmt::LabeledStmt(LabeledStmt {
                meta: Meta {
                    origin: ast.meta.origin,
                    col: ast.meta.col,
                    line: ast.meta.line,
                    ..Meta::default()
                },
                label: ast.label.clone(),
                stmts,
            }));
        }
        result.extend(labeled);
        Ok(result)
    }

    /// `ExplodeLabeledStmtSeq`: each labeled statement with the next one's label as its
    /// successor, and `next` after the last
    fn explode_labeled_stmt_seq(&mut self, seq: &mut [Stmt], next: &str) -> PcalResult<Vec<Stmt>> {
        let mut result = Vec::new();
        for i in 0..seq.len() {
            let nxt = match seq.get(i + 1) {
                Some(s) => label_of(s)?,
                None => next.to_string(),
            };
            result.extend(self.explode_labeled_stmt(as_labeled_mut(&mut seq[i])?, &nxt)?);
        }
        Ok(result)
    }

    /// `ExplodeWhile`: a labeled statement that starts with a `while`
    fn explode_while(&mut self, ast: &mut LabeledStmt, next: &str) -> PcalResult<Vec<Stmt>> {
        let label = ast.label.clone();
        let ast_origin = origin_of(&ast.meta);
        let stmts_len = ast.stmts.len();
        let Some((Stmt::While(w), rest)) = ast.stmts.split_first_mut() else {
            return Err(PcalError::bug("ExplodeWhile without a while"));
        };
        let newast_begin_loc: PCalLocation = ast_origin.clone()?.begin;
        let while_begin_loc = origin_of(&w.meta)?.begin;
        // pcal.trans computes the begin of the unlabeled body without using it
        let _while_begin_unlab_do_loc = match w.unlab_do.first() {
            Some(s) => origin_of(s.meta())?.begin,
            None => expr_origin(&w.test)?.end,
        };
        let while_end_unlab_do_loc = match w.unlab_do.last() {
            Some(s) => origin_of(s.meta())?.end,
            None => expr_origin(&w.test)?.end,
        };
        let while_end_loc = if stmts_len != 1 {
            ast_origin?.end
        } else {
            while_end_unlab_do_loc
        };
        let mut newast = LabeledStmt {
            meta: Meta {
                origin: Some(Region::new(newast_begin_loc, while_end_loc)),
                col: ast.meta.col,
                line: ast.meta.line,
                ..Meta::default()
            },
            label: label.clone(),
            stmts: Vec::new(),
        };
        if !self.omit_pc {
            newast.stmts.push(check_pc(&label));
        }
        let unlab_do_next = match w.lab_do.first() {
            Some(s) => label_of(s)?,
            None => label.clone(),
        };
        let (unlab_do, unlab_do_labeled) =
            self.explode_last_of_copy_with_goto(&mut w.unlab_do, &unlab_do_next)?;
        let (rest, rest_labeled) = self.explode_last_of_copy_with_goto(rest, next)?;
        let test_is_true = is_true(&w.test)?;
        if test_is_true {
            newast.stmts.extend(unlab_do);
        } else {
            newast.stmts.push(Stmt::If(If {
                meta: Meta {
                    origin: Some(Region::new(while_begin_loc, while_end_loc)),
                    ..Meta::default()
                },
                test: w.test.clone(),
                then: unlab_do,
                else_: rest,
                source: if_source::UNBROKEN,
            }));
        }
        let mut result = vec![Stmt::LabeledStmt(newast)];
        let lab_do_len = w.lab_do.len();
        for i in 0..lab_do_len {
            let next_lsl = match w.lab_do.get(i + 1) {
                Some(s) => label_of(s)?,
                None => label.clone(),
            };
            result.extend(self.explode_labeled_stmt(as_labeled_mut(&mut w.lab_do[i])?, &next_lsl)?);
        }
        result.extend(unlab_do_labeled);
        if !test_is_true {
            result.extend(rest_labeled);
        }
        Ok(result)
    }

    /// `ExplodeLabelIf`: the `if` that replaces the labeled `if`, and the labeled statements
    /// of its branches, exploded. The unlabeled branches are exploded in place
    fn explode_label_if(
        &mut self,
        ast: &mut LabelIf,
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, Vec<Stmt>)> {
        let then_next = match ast.lab_then.first() {
            Some(s) => label_of(s)?,
            None => next.to_string(),
        };
        let else_next = match ast.lab_else.first() {
            Some(s) => label_of(s)?,
            None => next.to_string(),
        };
        let (then, then_labeled) =
            self.explode_last_in_place_with_goto(&mut ast.unlab_then, &then_next)?;
        let (else_, else_labeled) =
            self.explode_last_in_place_with_goto(&mut ast.unlab_else, &else_next)?;
        let broken_then = if !ast.lab_then.is_empty() || !then_labeled.is_empty() {
            if_source::BROKEN_THEN
        } else {
            0
        };
        let broken_else = if !ast.lab_else.is_empty() || !else_labeled.is_empty() {
            if_source::BROKEN_ELSE
        } else {
            0
        };
        let newif = If {
            meta: Meta {
                col: ast.meta.col,
                line: ast.meta.line,
                origin: ast.meta.origin,
                ..Meta::default()
            },
            test: ast.test.clone(),
            then,
            else_,
            source: broken_then + broken_else,
        };
        let mut result2 = self.explode_labeled_stmt_seq(&mut ast.lab_then, next)?;
        result2.extend(self.explode_labeled_stmt_seq(&mut ast.lab_else, next)?);
        result2.extend(then_labeled);
        result2.extend(else_labeled);
        Ok((vec![Stmt::If(newif)], result2))
    }

    /// `ExplodeLabelEither`: the `either` that replaces the labeled `either`, and the
    /// labeled statements of its clauses, exploded. The clauses' unlabeled parts are exploded
    /// in place
    fn explode_label_either(
        &mut self,
        ast: &mut LabelEither,
        next: &str,
    ) -> PcalResult<(Vec<Stmt>, Vec<Stmt>)> {
        let mut new_either = Either {
            meta: Meta {
                col: ast.meta.col,
                line: ast.meta.line,
                origin: ast.meta.origin,
                ..Meta::default()
            },
            ors: Vec::new(),
        };
        let mut result2 = Vec::new();
        for clause in &mut ast.clauses {
            let clause_next = match clause.lab_or.first() {
                Some(s) => label_of(s)?,
                None => next.to_string(),
            };
            let (or_clause, labeled) =
                self.explode_last_in_place_with_goto(&mut clause.unlab_or, &clause_next)?;
            if !clause.lab_or.is_empty() || !labeled.is_empty() {
                clause.broken = true;
            }
            new_either.ors.push(or_clause);
            result2.extend(labeled);
            result2.extend(self.explode_labeled_stmt_seq(&mut clause.lab_or, next)?);
        }
        Ok((vec![Stmt::Either(new_either)], result2))
    }

    /// The procedure entry a call names, or the error pcal.trans reports
    fn called_procedure(&self, to: &str, meta: &Meta) -> PcalResult<&ProcedureEntry> {
        self.st
            .procs
            .get(self.st.find_proc(to))
            .ok_or_else(|| positioned(format!("Call of non-existent procedure {to}"), meta))
    }

    /// The assignment of the arguments to the parameters that follows the stack push, with
    /// the parameters' span as its origin
    fn assign_args(
        &self,
        ass: &mut Assign,
        pe: &ProcedureEntry,
        args: &[TLAExpr],
        meta: &Meta,
        to: &str,
        param_origins: bool,
    ) -> PcalResult<()> {
        if pe.params.len() != args.len() {
            return Err(positioned(
                format!("Procedure {to} called with wrong number of arguments"),
                meta,
            ));
        }
        let mut begin_loc = None;
        let mut end_loc = None;
        let n = pe.params.len();
        for (i, decl) in pe.params.iter().enumerate() {
            if i == 0 {
                begin_loc = Some(origin_of(&decl.meta)?.begin);
            }
            if i == n - 1 {
                end_loc = Some(origin_of(&decl.meta)?.end);
            }
            let mut sass_meta = meta_at(meta.line, meta.col);
            if param_origins {
                sass_meta.origin = decl.meta.origin;
            }
            ass.ass.push(SingleAssign {
                meta: sass_meta,
                lhs: Lhs {
                    meta: Meta::default(),
                    var: decl.var.clone(),
                    sub: make_expr(Vec::new()),
                },
                rhs: args[i].clone(),
            });
        }
        if let (Some(begin), Some(end)) = (begin_loc, end_loc) {
            ass.meta.origin = Some(Region::new(begin, end));
        }
        Ok(())
    }

    /// The initialization of the called procedure's variables and the jump to its first
    /// label, which end every call
    fn init_locals_and_jump(&self, result: &mut Vec<Stmt>, pe: &ProcedureEntry, meta: &Meta) {
        for decl in &pe.decls {
            let mut sass_meta = meta_at(meta.line, meta.col);
            sass_meta.origin = decl.meta.origin;
            let mut ass_meta = meta_at(meta.line, meta.col);
            ass_meta.origin = decl.meta.origin;
            result.push(Stmt::Assign(Assign {
                meta: ass_meta,
                ass: vec![SingleAssign {
                    meta: sass_meta,
                    lhs: Lhs {
                        meta: Meta::default(),
                        var: decl.var.clone(),
                        sub: make_expr(Vec::new()),
                    },
                    rhs: decl.val.clone(),
                }],
            }));
        }
        // pcal.trans concatenates a null initial label as "null"
        result.push(update_pc(pe.i_pc.as_deref().unwrap_or("null")));
    }

    /// `ExplodeCall`
    fn explode_call(&self, ast: &Call, next: &str) -> PcalResult<Vec<Stmt>> {
        let pe = self.called_procedure(&ast.to, &ast.meta)?;
        let mut ass = Assign {
            meta: meta_at(ast.meta.line, ast.meta.col),
            ass: Vec::new(),
        };
        let mut expr = TLAExpr::new();
        expr.add_line();
        expr.add_token(builtin_token("<<"));
        expr.add_token(builtin_token("["));
        expr.add_token(ident_token("procedure"));
        expr.add_token(builtin_token("|->"));
        expr.add_token(string_token(&ast.to));
        expr.add_token(builtin_token(","));
        expr.add_line();
        expr.add_token(ident_token("pc"));
        expr.add_token(builtin_token("|->"));
        expr.add_token(string_token(next));
        add_saved_vars(&mut expr, pe);
        expr.add_token(builtin_token("]"));
        expr.add_token(builtin_token(">>"));
        expr.add_line();
        expr.add_token(builtin_token("\\o"));
        expr.add_token(added_token("stack"));
        make_new_stack_top_expr_pretty(&expr);
        expr.normalize();
        ass.ass.push(SingleAssign {
            meta: meta_at(ast.meta.line, ast.meta.col),
            lhs: Lhs {
                meta: Meta::default(),
                var: "stack".to_string(),
                sub: make_expr(Vec::new()),
            },
            rhs: expr,
        });
        self.assign_args(&mut ass, pe, &ast.args, &ast.meta, &ast.to, true)?;
        let mut result = vec![Stmt::Assign(ass)];
        self.init_locals_and_jump(&mut result, pe, &ast.meta);
        Ok(result)
    }

    /// `ExplodeReturn`. A `return` from a macro has no procedure until here, where it gets
    /// the one being exploded; pcal.trans's null is the port's empty name
    fn explode_return(&self, ast: &mut Return) -> PcalResult<Vec<Stmt>> {
        if ast.from.is_empty()
            && let Some(cp) = &self.current_procedure
        {
            ast.from.clone_from(cp);
        }
        if ast.from.is_empty() {
            return Err(positioned("`return' statement not in procedure", &ast.meta));
        }
        let pe = self
            .st
            .procs
            .get(self.st.find_proc(&ast.from))
            .ok_or_else(|| {
                positioned(
                    "Error in procedure (perhaps name used elsewhere)",
                    &ast.meta,
                )
            })?;
        let (line, col) = (ast.meta.line, ast.meta.col);
        let restore = |var: &str, rhs: TLAExpr, origin: Option<Region>| {
            let mut meta = meta_at(line, col);
            meta.origin = origin;
            Stmt::Assign(Assign {
                meta: meta.clone(),
                ass: vec![SingleAssign {
                    meta,
                    lhs: Lhs {
                        meta: Meta::default(),
                        var: var.to_string(),
                        sub: TLAExpr::new(),
                    },
                    rhs,
                }],
            })
        };
        let mut result = vec![restore("pc", head_of_stack("pc"), None)];
        for decl in pe.decls.iter().chain(&pe.params) {
            result.push(restore(
                &decl.var,
                head_of_stack(&decl.var),
                ast.meta.origin,
            ));
        }
        let mut tail = TLAExpr::new();
        tail.add_line();
        tail.add_token(ident_token("Tail"));
        tail.add_token(builtin_token("("));
        tail.add_token(added_token("stack"));
        tail.add_token(builtin_token(")"));
        tail.normalize();
        result.push(restore("stack", tail, ast.meta.origin));
        Ok(result)
    }

    /// `ExplodeCallReturn`: a call whose return goes straight back to the caller's caller
    fn explode_call_return(&self, ast: &CallReturn) -> PcalResult<Vec<Stmt>> {
        if ast.from.is_empty() {
            return Err(PcalError::at(
                ErrorKind::Translate,
                format!(
                    "`return' statement following `call' at {} not in a procedure",
                    ast.meta.location()
                ),
                ast.meta.line,
                ast.meta.col,
            ));
        }
        let pe_from = self
            .st
            .procs
            .get(self.st.find_proc(&ast.from))
            .ok_or_else(|| PcalError::bug(format!("no procedure {}", ast.from)))?;
        let pe_to = self.called_procedure(&ast.to, &ast.meta)?;
        let mut ass = Assign {
            meta: meta_at(ast.meta.line, ast.meta.col),
            ass: Vec::new(),
        };
        if ast.from != ast.to {
            for decl in &pe_from.decls {
                ass.ass.push(SingleAssign {
                    meta: meta_at(ast.meta.line, ast.meta.col),
                    lhs: Lhs {
                        meta: Meta::default(),
                        var: decl.var.clone(),
                        sub: TLAExpr::new(),
                    },
                    rhs: head_of_stack(&decl.var),
                });
            }
            let mut expr = TLAExpr::new();
            expr.add_line();
            expr.add_token(builtin_token("<<"));
            expr.add_token(builtin_token("["));
            expr.add_token(ident_token("procedure"));
            expr.add_token(builtin_token("|->"));
            expr.add_token(string_token(&ast.to));
            expr.add_token(builtin_token(","));
            expr.add_line();
            expr.add_token(ident_token("pc"));
            expr.add_token(builtin_token("|->"));
            expr.add_token(ident_token("Head"));
            expr.add_token(builtin_token("("));
            expr.add_token(added_token("stack"));
            expr.add_token(builtin_token(")"));
            expr.add_token(builtin_token("."));
            expr.add_token(ident_token("pc"));
            add_saved_vars(&mut expr, pe_to);
            expr.add_token(builtin_token("]"));
            expr.add_token(builtin_token(">>"));
            expr.add_line();
            expr.add_token(builtin_token("\\o"));
            expr.add_token(ident_token("Tail"));
            expr.add_token(builtin_token("("));
            expr.add_token(added_token("stack"));
            expr.add_token(builtin_token(")"));
            make_new_stack_top_expr_pretty(&expr);
            expr.normalize();
            ass.ass.push(SingleAssign {
                meta: meta_at(ast.meta.line, ast.meta.col),
                lhs: Lhs {
                    meta: Meta::default(),
                    var: "stack".to_string(),
                    sub: make_expr(Vec::new()),
                },
                rhs: expr,
            });
        }
        self.assign_args(&mut ass, pe_to, &ast.args, &ast.meta, &ast.to, false)?;
        let mut result = vec![Stmt::Assign(ass)];
        self.init_locals_and_jump(&mut result, pe_to, &ast.meta);
        Ok(result)
    }

    /// `ExplodeCallGoto`: a call that returns to the label it names
    fn explode_call_goto(&self, ast: &CallGoto) -> PcalResult<Vec<Stmt>> {
        let call = Call {
            meta: Meta {
                line: ast.meta.line,
                col: ast.meta.col,
                origin: ast.meta.origin,
                ..Meta::default()
            },
            return_to: String::new(),
            to: ast.to.clone(),
            args: ast.args.clone(),
        };
        self.explode_call(&call, &ast.after)
    }
}

/// `PcalTLAGen.SortSass`: the assignments sorted by variable, keeping the order of
/// assignments to the same variable
pub(crate) fn sort_sass(ass: &mut Vec<SingleAssign>) {
    let mut v = std::mem::take(ass);
    while !v.is_empty() {
        let mut index_c = 0;
        for i in 1..v.len() {
            if v[index_c].lhs.var > v[i].lhs.var {
                index_c = i;
            }
        }
        ass.push(v.remove(index_c));
    }
}

/// Sorts the assignments of every `Assign` node that the exploded AST shares with `ast`, as
/// `PcalTLAGen.GenAssign` does when it translates them. Every statement the exploded AST
/// shares with the original is translated, except in the two places where `Explode` drops a
/// part it has already built: the statements after a `while TRUE` in the same labeled
/// statement, and a labeled statement's own statements when the `pc` is omitted
fn sort_shared_assigns(ast: &mut Algorithm, omit_pc: bool) -> PcalResult<()> {
    let sorter = Sorter { omit_pc };
    let (prcds, bodies): (&mut [Procedure], Vec<&mut Vec<Stmt>>) = match ast {
        Algorithm::Uniprocess(u) => (&mut u.prcds, vec![&mut u.body]),
        Algorithm::Multiprocess(m) => (
            &mut m.prcds,
            m.procs.iter_mut().map(|p| &mut p.body).collect(),
        ),
    };
    for prcd in prcds {
        sorter.body(&mut prcd.body)?;
    }
    for body in bodies {
        sorter.body(body)?;
    }
    Ok(())
}

/// The traversal of `sort_shared_assigns`
struct Sorter {
    omit_pc: bool,
}

impl Sorter {
    fn body(&self, body: &mut [Stmt]) -> PcalResult<()> {
        for s in body {
            self.labeled_stmt(as_labeled_mut(s)?, true)?;
        }
        Ok(())
    }

    /// A labeled statement that `ExplodeLabeledStmt` explodes; `kept` is whether the result
    /// stays in the exploded AST
    fn labeled_stmt(&self, ls: &mut LabeledStmt, kept: bool) -> PcalResult<()> {
        if let Some((Stmt::While(w), rest)) = ls.stmts.split_first_mut() {
            self.seq(&mut w.unlab_do, kept, kept)?;
            for s in &mut w.lab_do {
                self.labeled_stmt(as_labeled_mut(s)?, kept)?;
            }
            let rest_kept = kept && !is_true(&w.test)?;
            return self.seq(rest, rest_kept, rest_kept);
        }
        self.seq(&mut ls.stmts, kept && !self.omit_pc, kept)
    }

    /// Statements whose unlabeled parts stay in the exploded AST iff `unlab_kept`, and whose
    /// labeled statements are exploded into it iff `lab_kept`
    fn seq(&self, stmts: &mut [Stmt], unlab_kept: bool, lab_kept: bool) -> PcalResult<()> {
        for s in stmts {
            match s {
                Stmt::Assign(a) => {
                    if unlab_kept {
                        sort_sass(&mut a.ass);
                    }
                }
                Stmt::If(s) => {
                    self.seq(&mut s.then, unlab_kept, lab_kept)?;
                    self.seq(&mut s.else_, unlab_kept, lab_kept)?;
                }
                Stmt::Either(s) => {
                    for or_clause in &mut s.ors {
                        self.seq(or_clause, unlab_kept, lab_kept)?;
                    }
                }
                Stmt::With(s) => self.seq(&mut s.do_, unlab_kept, lab_kept)?,
                Stmt::LabelIf(s) => {
                    self.seq(&mut s.unlab_then, unlab_kept, lab_kept)?;
                    self.seq(&mut s.unlab_else, unlab_kept, lab_kept)?;
                    for ls in s.lab_then.iter_mut().chain(&mut s.lab_else) {
                        self.labeled_stmt(as_labeled_mut(ls)?, lab_kept)?;
                    }
                }
                Stmt::LabelEither(s) => {
                    for clause in &mut s.clauses {
                        self.seq(&mut clause.unlab_or, unlab_kept, lab_kept)?;
                        for ls in &mut clause.lab_or {
                            self.labeled_stmt(as_labeled_mut(ls)?, lab_kept)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
