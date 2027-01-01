//! The statements of an algorithm in both of its syntaxes

use super::{
    PErr, PResult, Parser, Syntax, expr_end, meta_at, non_null, origin_begin, origin_end,
    positioned, rewrap,
};
use crate::ast::{
    Assert, Assign, Call, CallGoto, CallReturn, Clause, Goto, LabelEither, LabelIf, Lhs, Meta,
    PrintS, Return, SingleAssign, Skip, Stmt, When, While, With,
};
use crate::char_reader::PcalCharReader;
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::token::{PCalLocation, Region, jlen};
use crate::tokenize::Tokenizer;

impl<'a> Parser<'a> {
    /// `ParseAlgorithm.GetExpr`
    pub(super) fn get_expr(&mut self) -> PResult<TLAExpr> {
        self.read_expr(Tokenizer::tokenize_expr)
    }

    /// The expression's delimiter becomes the next lookahead token.
    pub(super) fn read_expr(
        &mut self,
        read: fn(&mut Tokenizer, &mut PcalCharReader) -> PcalResult<TLAExpr>,
    ) -> PResult<TLAExpr> {
        if self.lat_size != 0 {
            return Err(PcalError::bug("ParseAlgorithm: GetExpr called after lookahead").into());
        }
        let mut result = read(&mut self.tokenizer, &mut self.reader).map_err(rewrap)?;
        self.lat[self.lat_size] = self.tokenizer.delimiter.clone();
        self.cur_tok_col[self.lat_size] = self.tokenizer.delimiter_col;
        self.cur_tok_line[self.lat_size] = self.tokenizer.delimiter_line;
        self.lat_size += 1;
        if !result.tokens.is_empty() {
            let first = result.tokens[0].first().ok_or(PErr::Runtime)?;
            let begin = non_null(first.borrow().source)?.begin;
            let last_line = &result.tokens[result.tokens.len() - 1];
            let Some(last) = last_line.last() else {
                return Err(PcalError::bug("Unexpected Event in ParseAlgorithm.GetExpr").into());
            };
            let end = non_null(last.borrow().source)?.end;
            result.origin = Some(Region::new(begin, end));
        } else {
            result.origin = None;
        }
        Ok(result)
    }

    fn condition(&mut self, keyword: &str) -> PResult<TLAExpr> {
        if self.syntax == Syntax::C {
            self.gobble_this("(")?;
        }
        let test = self.get_expr()?;
        if self.syntax == Syntax::C {
            self.gobble_this(")")?;
        }
        if test.tokens.is_empty() {
            return self.parsing_error(&format!("Empty {keyword} test at "));
        }
        Ok(test)
    }

    /// `ParseAlgorithm.GetWhile`
    fn get_while(&mut self) -> PResult<While> {
        self.must_gobble_this("while")?;
        let begin_loc = self.last_location_start();
        let mut result = While {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..While::default()
        };
        result.test = self.condition("while")?;
        if self.syntax == Syntax::Pascal {
            self.gobble_this("do")?;
            result.unlab_do = self.get_stmt_seq()?;
            self.gobble_this("end")?;
            self.gobble_this("while")?;
            self.gobble_this(";")?;
        } else {
            result.unlab_do = self.get_c_stmt()?;
        }
        let Some(last) = result.unlab_do.last() else {
            return self.parsing_error("Missing body of while statement at");
        };
        let end = origin_end(last.meta())?;
        result.lab_do = Vec::new();
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetLabel`: the label at the reader followed by its `:` (and `+` or
    /// `-`), or "" if there is none
    fn get_label(&mut self) -> PResult<String> {
        let mut next_label = String::new();
        if self.is_label_next()? {
            next_label = self.get_alg_token()?;
            self.get_label_location = Some(PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1,
            ));
            if self.in_get_macro {
                return self.parsing_error("A label may not appear in a macro.");
            }
            if next_label == "Done" {
                return self.parsing_error("Cannot use `Done' as a label.");
            }
            if next_label == "Error" {
                return self.parsing_error("Cannot use `Error' as a label.");
            }
            self.gobble_this(":")?;
            self.has_label = true;
            self.all_labels.insert(next_label.clone());
            if self.peek_at_alg_token(1)? == "+" {
                self.gobble_this("+")?;
                self.plus_labels.push(next_label.clone());
                self.flags.omit_pc = false;
            } else if self.peek_at_alg_token(1)? == "-" {
                self.gobble_this("-")?;
                self.minus_labels.push(next_label.clone());
                self.flags.omit_pc = false;
            }
        }
        Ok(next_label)
    }

    /// `ParseAlgorithm.GetStmtSeq`
    pub(super) fn get_stmt_seq(&mut self) -> PResult<Vec<Stmt>> {
        let mut result = Vec::new();
        let mut tok = self.peek_at_alg_token(1)?;
        while !self.syntax.ends_sequence(&tok) {
            let next_label = self.get_label()?;
            let label_loc = self.get_label_location;
            if self.syntax == Syntax::C && self.peek_at_alg_token(1)? == "{" {
                let seq = self.get_c_stmt_seq(&next_label)?;
                result.extend(seq);
            } else {
                let mut stmt = self.get_stmt()?;
                let meta = stmt.meta_mut();
                meta.lbl = next_label;
                meta.lbl_location = label_loc;
                result.push(stmt);
            }
            tok = self.peek_at_alg_token(1)?;
        }
        if self.syntax == Syntax::C && result.is_empty() {
            return self.parsing_error("Empty statement list");
        }
        Ok(result)
    }

    /// `ParseAlgorithm.GetStmt`
    fn get_stmt(&mut self) -> PResult<Stmt> {
        let next_tok = self.peek_at_alg_token(1)?;
        Ok(match next_tok.as_str() {
            "if" => Stmt::LabelIf(self.get_if(0)?),
            "either" => Stmt::LabelEither(self.get_either()?),
            "with" => Stmt::With(self.get_with(0)?),
            "when" | "await" => {
                let (meta, exp) = self.expression_stmt(&next_tok)?;
                Stmt::When(When { meta, exp })
            }
            "print" => {
                let (meta, exp) = self.expression_stmt("print")?;
                Stmt::PrintS(PrintS { meta, exp })
            }
            "assert" => {
                let (meta, exp) = self.expression_stmt("assert")?;
                Stmt::Assert(Assert { meta, exp })
            }
            "skip" => Stmt::Skip(self.get_skip()?),
            "call" => return self.get_call_or_call_return_or_call_goto(),
            "return" => Stmt::Return(self.get_return()?),
            "goto" => Stmt::Goto(self.get_goto()?),
            "while" => Stmt::While(self.get_while()?),
            _ if self.peek_past_alg_token(1)?.starts_with('(') => {
                Stmt::MacroCall(self.get_macro_call()?)
            }
            _ => Stmt::Assign(self.get_assign()?),
        })
    }

    /// `ParseAlgorithm.GetCStmtSeq`: a braced statement sequence, its first statement given
    /// the label `lbl` that preceded the brace
    fn get_c_stmt_seq(&mut self, lbl: &str) -> PResult<Vec<Stmt>> {
        let lbl_location = self.get_label_location;
        self.must_gobble_this("{")?;
        let mut sseq = self.get_stmt_seq()?;
        self.gobble_this("}")?;
        self.gobble_this(";")?;
        if !lbl.is_empty() {
            let first = non_null(sseq.first_mut())?.meta_mut();
            if !first.lbl.is_empty() {
                return Err(positioned("Duplicate labeling of statement", first));
            }
            first.lbl = lbl.to_string();
            first.lbl_location = lbl_location;
        }
        Ok(sseq)
    }

    /// `ParseAlgorithm.GetCStmt`: one statement or a braced sequence
    fn get_c_stmt(&mut self) -> PResult<Vec<Stmt>> {
        let label = self.get_label()?;
        let label_location = self.get_label_location;
        if self.peek_at_alg_token(1)? == "{" {
            return self.get_c_stmt_seq(&label);
        }
        let mut stmt = self.get_stmt()?;
        let meta = stmt.meta_mut();
        meta.lbl = label;
        meta.lbl_location = label_location;
        Ok(vec![stmt])
    }

    /// `ParseAlgorithm.IsLabelNext`: whether the next token is an identifier followed by `:`
    /// (not `:=`)
    fn is_label_next(&mut self) -> PResult<bool> {
        let tok = self.peek_at_alg_token(1)?;
        if matches!(
            tok.as_str(),
            "while"
                | "if"
                | "assert"
                | "print"
                | "else"
                | "elsif"
                | "either"
                | "or"
                | "end"
                | "with"
                | "when"
                | "await"
                | "skip"
                | "call"
                | "return"
                | "goto"
        ) {
            return Ok(false);
        }
        let rest: Vec<char> = self.reader.peek().chars().take(2).collect();
        let is_label = !rest.is_empty() && rest[0] == ':' && !(rest.len() > 1 && rest[1] == '=');
        Ok(is_label)
    }

    /// `ParseAlgorithm.GetIf`: an `if`, or at `depth` > 0 an `elsif` and what follows it
    fn get_if(&mut self, depth: i32) -> PResult<LabelIf> {
        if depth == 0 {
            self.must_gobble_this("if")?;
        } else {
            self.must_gobble_this("elsif")?;
        }
        let begin_loc = self.last_location_start();
        let mut result = LabelIf {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..LabelIf::default()
        };
        result.test = self.condition("if")?;
        if self.syntax == Syntax::Pascal {
            self.gobble_this("then")?;
            result.unlab_then = self.get_stmt_seq()?;
        } else {
            result.unlab_then = self.get_c_stmt()?;
        }
        let next_tok = self.peek_at_alg_token(1)?;
        if self.syntax == Syntax::Pascal {
            if next_tok == "else" {
                self.must_gobble_this("else")?;
                result.unlab_else = self.get_stmt_seq()?;
            } else if next_tok == "elsif" {
                let inner_if = self.get_if(depth + 1)?;
                result.unlab_else = vec![Stmt::LabelIf(inner_if)];
            } else if next_tok == "end" {
                result.unlab_else = Vec::new();
            } else {
                return self.parsing_error("Expecting \"else\", \"elsif\", or \"end\"");
            }
            if depth == 0 {
                self.gobble_this("end")?;
                self.gobble_this("if")?;
                self.gobble_this(";")?;
            }
        } else if next_tok == "else" {
            self.must_gobble_this("else")?;
            result.unlab_else = self.get_c_stmt()?;
        } else {
            result.unlab_else = Vec::new();
        }
        result.lab_then = Vec::new();
        result.lab_else = Vec::new();
        // an empty `then` with an empty `else` is an index out of bounds in Java
        let last_stmt = if let Some(last) = result.unlab_else.last() {
            last
        } else {
            non_null(result.unlab_then.last())?
        };
        let end = origin_end(last_stmt.meta())?;
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetEither`
    fn get_either(&mut self) -> PResult<LabelEither> {
        self.must_gobble_this("either")?;
        let begin_loc = self.last_location_start();
        let mut result = LabelEither {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            clauses: Vec::new(),
        };
        let mut done = false;
        let mut has_or = false;
        while !done {
            let mut next_clause = Clause {
                lab_or: Vec::new(),
                ..Clause::default()
            };
            if self.syntax == Syntax::Pascal {
                next_clause.unlab_or = self.get_stmt_seq()?;
            } else {
                next_clause.unlab_or = self.get_c_stmt()?;
            }
            let (Some(first), Some(last)) =
                (next_clause.unlab_or.first(), next_clause.unlab_or.last())
            else {
                return Err(positioned(
                    "`either' statement with empty `or' clause",
                    &result.meta,
                ));
            };
            next_clause.meta.origin = Some(Region::new(
                origin_begin(first.meta())?,
                origin_end(last.meta())?,
            ));
            result.clauses.push(next_clause);
            let next_tok = self.peek_at_alg_token(1)?;
            if next_tok == "or" {
                self.must_gobble_this("or")?;
                has_or = true;
            } else {
                done = true;
            }
        }
        if self.syntax == Syntax::Pascal {
            self.must_gobble_this("end")?;
            self.gobble_this("either")?;
            self.gobble_this(";")?;
        }
        if !has_or {
            return Err(positioned("`either' statement has no `or'", &result.meta));
        }
        let last = result.clauses.last().expect("either has a clause");
        let end = origin_end(&last.meta)?;
        result.meta.origin = Some(Region::new(begin_loc, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetWith`
    fn get_with(&mut self, depth: i32) -> PResult<With> {
        self.inner_get_with(depth, None)
    }

    /// `ParseAlgorithm.InnerGetWith`: `with x \in S, y = e` becomes nested `With`s
    fn inner_get_with(&mut self, depth: i32, begin_loc: Option<PCalLocation>) -> PResult<With> {
        let mut beg_loc = begin_loc;
        if depth == 0 {
            self.gobble_this("with")?;
            beg_loc = Some(self.last_location_start());
            if self.syntax == Syntax::C {
                self.gobble_this("(")?;
            }
        }
        let mut result = With {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..With::default()
        };
        result.var = self.get_alg_token()?;
        result.is_eq = self.gobble_equal_or_if()?;
        result.exp = self.get_expr()?;
        if self.syntax == Syntax::Pascal || self.peek_at_alg_token(1)? != ")" {
            self.gobble_comma_or_semicolon()?;
        }
        if result.exp.tokens.is_empty() {
            return self.parsing_error("Empty with expression at ");
        }
        if self.syntax == Syntax::Pascal && self.peek_at_alg_token(1)? == "do" {
            self.gobble_this("do")?;
            result.do_ = self.get_stmt_seq()?;
            self.gobble_this("end")?;
            self.gobble_this("with")?;
            self.gobble_this(";")?;
        } else if self.syntax == Syntax::C && self.peek_at_alg_token(1)? == ")" {
            self.must_gobble_this(")")?;
            result.do_ = self.get_c_stmt()?;
        } else {
            let inner = self.inner_get_with(depth + 1, beg_loc)?;
            result.do_ = vec![Stmt::With(inner)];
        }
        let Some(last) = result.do_.last() else {
            return Err(positioned("Missing body of with statement", &result.meta));
        };
        let end = origin_end(last.meta())?;
        // `beg_loc` is set at depth 0 and passed down
        result.meta.origin = Some(Region::new(beg_loc.unwrap_or_default(), end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetAssign`: one or more single assignments joined by `||`
    fn get_assign(&mut self) -> PResult<Assign> {
        let mut result = Assign {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ass: Vec::new(),
        };
        let first = self.get_single_assign()?;
        result.ass.push(first);
        while self.peek_at_alg_token(1)? == "||" || self.peek_at_alg_token(1)? == "‖" {
            self.get_alg_token()?;
            match self.get_single_assign() {
                Ok(a) => result.ass.push(a),
                // Java catches only `ParseAlgorithmException`
                Err(PErr::Pcal(e)) if e.kind != ErrorKind::Bug => {
                    return self.parsing_error("Bad assignment statement at ");
                }
                Err(e) => return Err(e),
            }
        }
        self.gobble_this(";")?;
        let begin = origin_begin(&result.ass[0].meta)?;
        let end = origin_end(&result.ass[result.ass.len() - 1].meta)?;
        result.meta.origin = Some(Region::new(begin, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetSingleAssign`
    fn get_single_assign(&mut self) -> PResult<SingleAssign> {
        let mut result = SingleAssign {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ..SingleAssign::default()
        };
        result.lhs = self.get_lhs()?;
        self.gobble_this_alt(":=", &["≔"])?;
        result.rhs = self.get_expr()?;
        if result.rhs.tokens.is_empty() {
            return self.parsing_error("Empty right-hand side of assignment at ");
        }
        let begin = origin_begin(&result.lhs.meta)?;
        let end = expr_end(&result.rhs)?;
        result.meta.origin = Some(Region::new(begin, end));
        Ok(result)
    }

    /// `ParseAlgorithm.GetLhs`
    fn get_lhs(&mut self) -> PResult<Lhs> {
        let mut result = Lhs {
            meta: meta_at(self.cur_tok_line[0] + 1, self.cur_tok_col[0] + 1),
            ..Lhs::default()
        };
        result.var = self.get_alg_token()?;
        let begin_loc = self.last_location_start();
        let mut end_loc = self.last_location_end();
        result.sub = self.get_expr()?;
        if let Some(o) = result.sub.origin {
            end_loc = o.end;
        }
        result.meta.origin = Some(Region::new(begin_loc, end_loc));
        Ok(result)
    }

    fn expression_stmt(&mut self, keyword: &str) -> PResult<(Meta, TLAExpr)> {
        self.must_gobble_this(keyword)?;
        let begin = self.last_location_start();
        let mut meta = meta_at(self.last_tok_line, self.last_tok_col);
        let exp = self.get_expr()?;
        if exp.tokens.is_empty() {
            // Java reads the missing origin first for both forms of WHEN.
            if matches!(keyword, "when" | "await") {
                return Err(PErr::Runtime);
            }
            return self.parsing_error(&format!("Empty expression in {keyword} statement at "));
        }
        meta.origin = Some(Region::new(begin, expr_end(&exp)?));
        self.gobble_this(";")?;
        Ok((meta, exp))
    }

    /// `ParseAlgorithm.GetSkip`
    fn get_skip(&mut self) -> PResult<Skip> {
        self.must_gobble_this("skip")?;
        let mut result = Skip {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
        };
        result.meta.origin = Some(Region::on_line(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            4,
        ));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// Procedure and macro calls share the argument grammar after the opening parenthesis.
    pub(super) fn call_args(&mut self) -> PResult<Vec<TLAExpr>> {
        let mut args = Vec::new();
        if !self.peek_past_alg_token(0)?.starts_with(')') {
            loop {
                let arg = self.get_expr()?;
                if arg.tokens.is_empty() {
                    return self.parsing_error("Empty argument in call statement at ");
                }
                args.push(arg);
                if self.peek_at_alg_token(1)? == ")" {
                    break;
                }
                self.gobble_this(",")?;
            }
        }
        self.gobble_this(")")?;
        Ok(args)
    }

    /// `ParseAlgorithm.GetCall`
    fn get_call(&mut self) -> PResult<Call> {
        self.must_gobble_this("call")?;
        let mut meta = meta_at(self.last_tok_line, self.last_tok_col);
        let begin = self.last_location_start();
        let to = self.get_alg_token()?;
        self.gobble_this("(")?;
        let args = self.call_args()?;
        meta.origin = Some(Region::new(begin, self.last_location_end()));
        self.gobble_this(";")?;
        if !self.procedures_called.contains(&to) {
            self.procedures_called.push(to.clone());
        }
        Ok(Call {
            meta,
            to,
            args,
            ..Call::default()
        })
    }

    /// `ParseAlgorithm.GetReturn`
    fn get_return(&mut self) -> PResult<Return> {
        self.must_gobble_this("return")?;
        let mut result = Return {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            from: self.current_procedure.clone(),
        };
        result.meta.origin = Some(Region::on_line(
            self.last_tok_line - 1,
            self.last_tok_col - 1,
            6,
        ));
        self.gobble_this(";")?;
        Ok(result)
    }

    /// `ParseAlgorithm.GetCallOrCallReturnOrCallGoto`
    fn get_call_or_call_return_or_call_goto(&mut self) -> PResult<Stmt> {
        let the_call = self.get_call()?;
        if self.peek_at_alg_token(1)? == "return" {
            self.must_gobble_this("return")?;
            let end = PCalLocation::new(self.last_tok_line - 1, self.last_tok_col + 5);
            self.gobble_this(";")?;
            let origin = Region::new(origin_begin(&the_call.meta)?, end);
            return Ok(Stmt::CallReturn(CallReturn {
                meta: Meta {
                    origin: Some(origin),
                    ..meta_at(the_call.meta.line, the_call.meta.col)
                },
                from: self.current_procedure.clone(),
                to: the_call.to,
                args: the_call.args,
            }));
        }
        if self.peek_at_alg_token(1)? == "goto" {
            self.must_gobble_this("goto")?;
            let after = self.get_alg_token()?;
            // Java measures the procedure name here, not the label
            let end = PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1 + jlen(&the_call.to),
            );
            let origin = Region::new(origin_begin(&the_call.meta)?, end);
            self.goto_used = true;
            if the_call.to == "Done" || the_call.to == "\"Done\"" {
                self.goto_done_used = true;
            }
            self.gobble_this(";")?;
            return Ok(Stmt::CallGoto(CallGoto {
                meta: Meta {
                    origin: Some(origin),
                    ..meta_at(the_call.meta.line, the_call.meta.col)
                },
                after,
                to: the_call.to,
                args: the_call.args,
            }));
        }
        Ok(Stmt::Call(the_call))
    }

    /// `ParseAlgorithm.GetGoto`
    fn get_goto(&mut self) -> PResult<Goto> {
        self.must_gobble_this("goto")?;
        let mut result = Goto {
            meta: meta_at(self.last_tok_line, self.last_tok_col),
            ..Goto::default()
        };
        result.to = self.get_alg_token()?;
        result.meta.origin = Some(Region::new(
            PCalLocation::new(result.meta.line - 1, result.meta.col - 1),
            PCalLocation::new(
                self.last_tok_line - 1,
                self.last_tok_col - 1 + jlen(&result.to),
            ),
        ));
        self.goto_used = true;
        if result.to == "Done" || result.to == "\"Done\"" {
            self.goto_done_used = true;
        }
        self.gobble_this(";")?;
        Ok(result)
    }
}
