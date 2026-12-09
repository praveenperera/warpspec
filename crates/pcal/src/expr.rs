//! A TLA+ expression as pcal.trans holds one: lines of tokens with their columns, so the
//! translation keeps the layout the user wrote (pcal.trans's `TLAExpr`)
//!
//! Each line after the first may have an anchor: the token of an earlier line it lines up
//! under. When a substitution widens an earlier line, `renormalize` moves the later lines right
//! by as much as their anchor moved, which keeps conjunction and disjunction lists aligned.
//! Anchors are shared references to tokens of the expression's own lines, as in pcal.trans

use std::fmt;
use std::rc::Rc;

use crate::error::{PcalError, PcalResult};
use crate::token::{IntPair, Region, TLAToken, TokRef, TokenType, jlen, tok_ref};

/// A TLA+ expression: lines of tokens, each line's anchor, and the source it came from
#[derive(Debug, Default)]
pub struct TLAExpr {
    /// The expression's lines; a token's column is relative to the expression, not the file
    pub tokens: Vec<Vec<TokRef>>,
    /// The token each line lines up under; empty until `normalize` runs (pcal.trans's null)
    pub anchor_tokens: Vec<Option<TokRef>>,
    /// The column each anchor had when its line was last aligned
    pub anchor_tok_col: Vec<i32>,
    pub origin: Option<Region>,
}

impl Clone for TLAExpr {
    /// A deep copy whose anchors point at the copy's own tokens, so mutating the copy never
    /// moves the original. pcal.trans shares expressions by reference in a few places where
    /// it never mutates them afterwards, which a deep copy reproduces
    fn clone(&self) -> Self {
        let tokens: Vec<Vec<TokRef>> = self
            .tokens
            .iter()
            .map(|line| line.iter().map(|t| tok_ref(t.borrow().clone())).collect())
            .collect();
        let anchor_tokens = self
            .anchor_tokens
            .iter()
            .map(|anchor| {
                anchor.as_ref().map(|a| {
                    self.position_of(a)
                        .map(|(i, j)| Rc::clone(&tokens[i][j]))
                        .unwrap_or_else(|| tok_ref(a.borrow().clone()))
                })
            })
            .collect();
        Self {
            tokens,
            anchor_tokens,
            anchor_tok_col: self.anchor_tok_col.clone(),
            origin: self.origin,
        }
    }
}

impl TLAExpr {
    /// An expression with no lines (`new TLAExpr()`)
    pub fn new() -> Self {
        Self::default()
    }

    /// An expression with these lines, not yet normalized (`new TLAExpr(Vector)`)
    pub fn from_lines(lines: Vec<Vec<TLAToken>>) -> Self {
        Self {
            tokens: lines
                .into_iter()
                .map(|line| line.into_iter().map(tok_ref).collect())
                .collect(),
            ..Self::default()
        }
    }

    /// An expression from lines of tokens that may already be shared with another expression
    pub fn from_token_lines(lines: Vec<Vec<TokRef>>) -> Self {
        Self {
            tokens: lines,
            ..Self::default()
        }
    }

    /// The normalized one-line expression of a single token
    pub fn single_token(tok: TLAToken) -> Self {
        let mut expr = Self::from_lines(vec![vec![tok]]);
        expr.normalize();
        expr
    }

    fn position_of(&self, tok: &TokRef) -> Option<(usize, usize)> {
        self.tokens
            .iter()
            .enumerate()
            .find_map(|(i, line)| line.iter().position(|t| Rc::ptr_eq(t, tok)).map(|j| (i, j)))
    }

    /// Adds a token to the end of the last line
    pub fn add_token(&mut self, tok: TLAToken) {
        self.tokens
            .last_mut()
            .expect("TLAExpr.addToken on an expression with no lines")
            .push(tok_ref(tok));
    }

    /// Adds a token `offset` columns after the last token of the last line, or at column
    /// `offset` if that line is empty
    pub fn add_token_offset(&mut self, mut tok: TLAToken, offset: i32) {
        let last_line = self
            .tokens
            .last_mut()
            .expect("TLAExpr.addTokenOffset on an expression with no lines");
        let mut new_col = offset;
        if let Some(last) = last_line.last() {
            let last = last.borrow();
            new_col += last.column + jlen(&last.string);
        }
        tok.column = new_col;
        last_line.push(tok_ref(tok));
    }

    /// Starts a new, empty last line
    pub fn add_line(&mut self) {
        self.tokens.push(Vec::new());
    }

    /// Drops empty leading and trailing lines, moves the expression left so its leftmost line
    /// starts at column 0, and finds each line's anchor
    pub fn normalize(&mut self) {
        while self.tokens.first().is_some_and(Vec::is_empty) {
            self.tokens.remove(0);
        }
        while self.tokens.last().is_some_and(Vec::is_empty) {
            self.tokens.pop();
        }
        let min_col = self
            .tokens
            .iter()
            .filter_map(|line| line.first().map(|t| t.borrow().column))
            .fold(999_999, i32::min);
        for line in &self.tokens {
            for tok in line {
                tok.borrow_mut().column -= min_col;
            }
        }
        let n = self.tokens.len();
        self.anchor_tokens = vec![None; n];
        self.anchor_tok_col = vec![0; n];
        for i in 0..n {
            let Some(first) = self.tokens[i].first() else {
                continue;
            };
            let cur_line_first_col = first.borrow().column;
            for j in (0..i).rev() {
                let anc_line = &self.tokens[j];
                let Some(anc_first) = anc_line.first() else {
                    continue;
                };
                if anc_first.borrow().column > cur_line_first_col {
                    continue;
                }
                let mut k = 0;
                while k + 1 < anc_line.len()
                    && anc_line[k + 1].borrow().column <= cur_line_first_col
                {
                    k += 1;
                }
                let tok = Rc::clone(&anc_line[k]);
                self.anchor_tok_col[i] = tok.borrow().column;
                self.anchor_tokens[i] = Some(tok);
                break;
            }
        }
    }

    /// Moves each anchored line right by as much as its anchor moved since it was aligned
    pub fn renormalize(&mut self) -> PcalResult<()> {
        for i in 0..self.tokens.len() {
            let Some(anchor) = self.anchor_tokens.get(i).cloned().flatten() else {
                continue;
            };
            let anchor_col = anchor.borrow().column;
            let k = anchor_col - self.anchor_tok_col[i];
            self.anchor_tok_col[i] = anchor_col;
            if k < 0 {
                return Err(PcalError::new(
                    crate::error::ErrorKind::Translate,
                    "TLAExpr.renormalize() found anchor has moved to left.",
                ));
            }
            for tok in &self.tokens[i] {
                tok.borrow_mut().column += k;
            }
        }
        Ok(())
    }

    /// The expression's lines as text, each relative to the expression's left edge
    pub fn to_string_vector(&self) -> Vec<String> {
        let mut result = Vec::with_capacity(self.tokens.len());
        for (i, line) in self.tokens.iter().enumerate() {
            let mut cur = String::new();
            if let Some(Some(anchor)) = self.anchor_tokens.get(i) {
                cur.push_str(&spaces(anchor.borrow().column - self.anchor_tok_col[i]));
            }
            let mut last: Option<TLAToken> = None;
            for tok in line {
                let tok = tok.borrow();
                match &last {
                    None => cur.push_str(&spaces(tok.column)),
                    Some(last) => cur.push_str(&spaces(tok.column - last.column - last.width())),
                }
                if tok.ty == TokenType::String {
                    cur.push('"');
                    cur.push_str(&tok.string);
                    cur.push('"');
                } else {
                    cur.push_str(&tok.string);
                }
                last = Some(tok.clone());
            }
            result.push(cur);
        }
        result
    }

    /// A copy with fresh tokens, normalized (`cloneAndNormalize`)
    pub fn clone_and_normalize(&self) -> TLAExpr {
        let mut result = TLAExpr {
            tokens: self
                .tokens
                .iter()
                .map(|line| line.iter().map(|t| tok_ref(t.borrow().clone())).collect())
                .collect(),
            origin: self.origin,
            ..TLAExpr::default()
        };
        result.normalize();
        result
    }

    /// Puts `expr` in front of this expression, `spaces` columns before this expression's first
    /// line. Both must be normalized. Like pcal.trans, this expression then shares `expr`'s
    /// tokens rather than copying them
    pub fn prepend(&mut self, expr: &TLAExpr, spaces: i32) -> PcalResult<()> {
        let n = expr.tokens.len();
        let mut i = 0;
        while i + 1 < n {
            self.tokens.insert(i, expr.tokens[i].clone());
            i += 1;
        }
        let expr_line = &expr.tokens[i];
        let last = expr_line
            .last()
            .expect("TLAExpr.prepend of an expression whose last line is empty");
        let incr = {
            let last = last.borrow();
            last.column + last.width() + spaces
        };
        for tok in &self.tokens[i] {
            tok.borrow_mut().column += incr;
        }
        for (j, tok) in expr_line.iter().enumerate() {
            self.tokens[i].insert(j, Rc::clone(tok));
        }
        let total = self.tokens.len();
        let mut new_atoks = vec![None; total];
        let mut new_atcol = vec![0; total];
        let mut j = 0;
        while j < n {
            new_atoks[j] = expr.anchor_tokens.get(j).cloned().flatten();
            new_atcol[j] = expr.anchor_tok_col.get(j).copied().unwrap_or(0);
            j += 1;
        }
        while j < total {
            new_atoks[j] = self.anchor_tokens.get(j + 1 - n).cloned().flatten();
            new_atcol[j] = self.anchor_tok_col.get(j + 1 - n).copied().unwrap_or(0);
            j += 1;
        }
        self.anchor_tokens = new_atoks;
        self.anchor_tok_col = new_atcol;
        self.renormalize()
    }

    /// Normalized copies of `exp_vec` with each `strs[i]` replaced by `exprs[i]`, parenthesized
    /// (`SeqSubstituteForAll`)
    pub fn seq_substitute_for_all(
        exp_vec: &[TLAExpr],
        exprs: &[TLAExpr],
        strs: &[String],
    ) -> PcalResult<Vec<TLAExpr>> {
        exp_vec
            .iter()
            .map(|e| {
                let mut e = e.clone_and_normalize();
                e.substitute_for_all(exprs, strs)?;
                Ok(e)
            })
            .collect()
    }

    /// Replaces every instance of each `strs[i]` by `exprs[i]`, parenthesized when the
    /// replacement has more than one token
    pub fn substitute_for_all(&mut self, exprs: &[TLAExpr], strs: &[String]) -> PcalResult<()> {
        self.substitute_for_all_with(exprs, strs, true)
    }

    /// Replaces every instance of each `strs[i]` by `exprs[i]`, all in one left-to-right pass
    /// so a replacement is never itself searched (`substituteForAll`)
    pub fn substitute_for_all_with(
        &mut self,
        exprs: &[TLAExpr],
        strs: &[String],
        parenthesize: bool,
    ) -> PcalResult<()> {
        let mut next: Vec<Option<IntPair>> = strs
            .iter()
            .map(|s| self.find_next_instance_in(s, IntPair::new(0, 0)))
            .collect();
        loop {
            let mut next_pos: Option<IntPair> = None;
            let mut next_idx = 0;
            for (i, pos) in next.iter().enumerate() {
                let Some(pos) = pos else { continue };
                let earlier = match next_pos {
                    None => true,
                    Some(np) => pos.one < np.one || (pos.one == np.one && pos.two < np.two),
                };
                if earlier {
                    next_pos = Some(*pos);
                    next_idx = i;
                }
            }
            let Some(next_pos) = next_pos else {
                return Ok(());
            };
            let after_next_pos = self.step_coord(next_pos, 1);
            let new_pos = self.substitute_at(&exprs[next_idx], next_pos, parenthesize)?;
            next[next_idx] = new_pos.and_then(|np| self.find_next_instance_in(&strs[next_idx], np));
            for (i, entry) in next.iter_mut().enumerate() {
                if i == next_idx {
                    continue;
                }
                let Some(pos) = entry else { continue };
                let (Some(new_pos), Some(after)) = (new_pos, after_next_pos) else {
                    return Err(PcalError::bug("Doing substitutions in wrong order."));
                };
                let shift = |v: usize, from: usize, to: usize| -> usize {
                    (v as isize + to as isize - from as isize) as usize
                };
                if after.one == new_pos.one {
                    if pos.one == next_pos.one {
                        pos.two = shift(pos.two, after.two, new_pos.two);
                        if pos.two <= next_pos.two {
                            return Err(PcalError::bug("Wrong substitution order."));
                        }
                    }
                } else if pos.one == next_pos.one {
                    pos.one = shift(pos.one, after.one, new_pos.one);
                    if pos.two <= next_pos.two {
                        return Err(PcalError::bug("Wrong substitution order."));
                    }
                    pos.two = shift(pos.two, after.two, new_pos.two);
                } else {
                    pos.one = shift(pos.one, after.one, new_pos.one);
                }
            }
        }
    }

    /// Replaces every instance of `id` by `expr` (`substituteFor`)
    pub fn substitute_for(
        &mut self,
        expr: &TLAExpr,
        id: &str,
        parenthesize: bool,
    ) -> PcalResult<()> {
        let mut next = Some(IntPair::new(0, 0));
        while let Some(start) = next {
            next = self.find_next_instance_in(id, start);
            if let Some(at) = next {
                next = self.substitute_at(expr, at, parenthesize)?;
            }
        }
        Ok(())
    }

    /// Replaces the token at `coord` by `expr`, in parentheses if `par` and `expr` has more
    /// than one token, and returns the coordinate just past the replacement (`substituteAt`)
    pub fn substitute_at(
        &mut self,
        expr: &TLAExpr,
        coord: IntPair,
        par: bool,
    ) -> PcalResult<Option<IntPair>> {
        let tok = self.token_at(coord);
        let tok_source = tok.borrow().source;
        if self.is_one_token() {
            let cloned = expr.clone_and_normalize();
            if let Some(src) = tok_source {
                let old = tok.borrow();
                let first = cloned.first_token();
                let mut first = first.borrow_mut();
                first.begin_subst.extend(old.begin_subst.iter().copied());
                first.begin_subst.push(src.begin);
                drop(first);
                let last = cloned.last_token();
                let mut last = last.borrow_mut();
                last.end_subst.extend(old.end_subst.iter().copied());
                last.end_subst.push(src.end);
            }
            self.tokens = cloned.tokens;
            self.anchor_tokens = cloned.anchor_tokens;
            self.anchor_tok_col = cloned.anchor_tok_col;
            return Ok(None);
        }

        let mut spaces = 0;
        {
            let tok_line = &self.tokens[coord.one];
            if coord.two + 1 < tok_line.len() {
                let next_tok = tok_line[coord.two + 1].borrow();
                let t = tok.borrow();
                spaces = next_tok.column - (t.column + t.width());
            }
        }
        let rest_of_line: Vec<TokRef> = self.tokens[coord.one].split_off(coord.two + 1);
        let mut cur_line = coord.one;

        let expr_is_one_token = expr.tokens.len() == 1 && expr.tokens[0].len() == 1;
        if expr_is_one_token {
            let etok = expr.tokens[0][0].borrow().clone();
            let mut t = tok.borrow_mut();
            t.string = etok.string;
            t.ty = etok.ty;
            t.source = etok.source;
            if let Some(src) = tok_source {
                t.begin_subst.push(src.begin);
                t.end_subst.push(src.end);
            }
            t.begin_subst.extend(etok.begin_subst);
            t.end_subst.extend(etok.end_subst);
        } else {
            let mut indent = i32::from(par) + tok.borrow().column;
            let mut do_insert = true;
            if par {
                let mut t = tok.borrow_mut();
                t.string = "(".to_string();
                t.ty = TokenType::Builtin;
                do_insert = false;
                t.source = None;
                if let Some(src) = tok_source {
                    t.begin_subst.push(src.begin);
                }
            }
            let new_expr = expr.clone_and_normalize();
            if !par && let Some(src) = tok_source {
                new_expr
                    .first_token()
                    .borrow_mut()
                    .begin_subst
                    .push(src.begin);
                new_expr.last_token().borrow_mut().end_subst.push(src.end);
            }
            let mut i = 0;
            while i < new_expr.tokens.len() {
                for next_tok in &new_expr.tokens[i] {
                    next_tok.borrow_mut().column += indent;
                    if do_insert {
                        let nt = next_tok.borrow().clone();
                        let tok_end_subst = tok.borrow().end_subst.clone();
                        new_expr
                            .last_token()
                            .borrow_mut()
                            .end_subst
                            .extend(tok_end_subst);
                        let mut t = tok.borrow_mut();
                        t.string = nt.string;
                        t.ty = nt.ty;
                        t.begin_subst.extend(nt.begin_subst);
                        t.end_subst = next_tok.borrow().end_subst.clone();
                        do_insert = false;
                    } else {
                        self.tokens[cur_line].push(Rc::clone(next_tok));
                    }
                }
                i += 1;
                if i < new_expr.tokens.len() {
                    indent = 0;
                    cur_line += 1;
                    self.tokens.insert(cur_line, Vec::new());
                    let total = self.tokens.len();
                    let mut a_tok = Vec::with_capacity(total);
                    let mut a_tcol = Vec::with_capacity(total);
                    for k in 0..total {
                        let (t, c) = if k < cur_line {
                            (
                                self.anchor_tokens.get(k).cloned().flatten(),
                                self.anchor_tok_col.get(k).copied().unwrap_or(0),
                            )
                        } else if k == cur_line {
                            (
                                new_expr.anchor_tokens.get(i).cloned().flatten(),
                                new_expr.anchor_tok_col.get(i).copied().unwrap_or(0),
                            )
                        } else {
                            (
                                self.anchor_tokens.get(k - 1).cloned().flatten(),
                                self.anchor_tok_col.get(k - 1).copied().unwrap_or(0),
                            )
                        };
                        a_tok.push(t);
                        a_tcol.push(c);
                    }
                    self.anchor_tokens = a_tok;
                    self.anchor_tok_col = a_tcol;
                }
            }
            if par {
                let line = &self.tokens[cur_line];
                let last_tok = line.last().expect("substituted line is empty");
                let col = {
                    let l = last_tok.borrow();
                    l.column + l.width()
                };
                let mut r_paren = TLAToken::new(")", col, TokenType::Builtin);
                r_paren.end_subst = std::mem::take(&mut tok.borrow_mut().end_subst);
                if let Some(src) = tok_source {
                    r_paren.end_subst.push(src.end);
                }
                self.tokens[cur_line].push(tok_ref(r_paren));
            }
        }

        let line_len = self.tokens[cur_line].len();
        let result = IntPair::new(cur_line, line_len - 1);
        if let Some(first_tok) = rest_of_line.first() {
            let indent = {
                let prev = self.tokens[cur_line][line_len - 1].borrow();
                prev.column + prev.width() + spaces - first_tok.borrow().column
            };
            for old in rest_of_line {
                old.borrow_mut().column += indent;
                self.tokens[cur_line].push(old);
            }
        }
        self.renormalize()?;
        Ok(self.step_coord(result, 1))
    }

    /// The coordinate of the next token at or after `start` that is `id` as an identifier:
    /// strings, record field names after `.`, and record and function-constructor keys are
    /// skipped (`findNextInstanceIn`)
    pub fn find_next_instance_in(&self, id: &str, start: IntPair) -> Option<IntPair> {
        if self.is_empty() {
            return None;
        }
        let mut result = Some(start);
        while let Some(at) = result {
            let tok = self.token_at(at);
            let tok = tok.borrow();
            if tok.ty == TokenType::String {
                result = self.step_coord(at, 1);
            } else if tok.string == "." {
                result = self.step_coord(at, 2);
            } else if (tok.string == "[" || tok.string == ",")
                && self.step_coord(at, 2).is_some_and(|two| {
                    let t = self.token_at(two);
                    let t = t.borrow();
                    t.ty != TokenType::String
                        && (t.string == ":" || t.string == "|->" || t.string == "↦")
                })
            {
                result = self.step_coord(at, 3);
            } else if tok.string == id {
                return Some(at);
            } else {
                result = self.step_coord(at, 1);
            }
        }
        None
    }

    /// The token at `coord`
    pub fn token_at(&self, coord: IntPair) -> TokRef {
        Rc::clone(&self.tokens[coord.one][coord.two])
    }

    /// The coordinate `incr` tokens after `coord`, skipping empty lines, or `None` past the end
    pub fn step_coord(&self, coord: IntPair, incr: usize) -> Option<IntPair> {
        assert!(
            coord.one < self.tokens.len(),
            "TLAExpr.StepCoord called with line too big"
        );
        let mut line = &self.tokens[coord.one];
        assert!(
            coord.two < line.len(),
            "TLAExpr.StepCoord called with col too big"
        );
        let mut result = coord;
        for _ in 0..incr {
            result.two += 1;
            if line.len() == result.two {
                result.two = 0;
                result.one += 1;
                while result.one < self.tokens.len() && self.tokens[result.one].is_empty() {
                    result.one += 1;
                }
                if result.one == self.tokens.len() {
                    return None;
                }
                line = &self.tokens[result.one];
            }
        }
        Some(result)
    }

    /// Whether the expression has no lines
    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// Whether the expression is one line of one token
    pub fn is_one_token(&self) -> bool {
        self.tokens.len() == 1 && self.tokens[0].len() == 1
    }

    /// The first token of the first line
    pub fn first_token(&self) -> TokRef {
        Rc::clone(&self.tokens[0][0])
    }

    /// The last token of the last line
    pub fn last_token(&self) -> TokRef {
        let line = self
            .tokens
            .last()
            .expect("TLAExpr.lastToken of an empty expression");
        Rc::clone(
            line.last()
                .expect("TLAExpr.lastToken of an empty last line"),
        )
    }
}

impl fmt::Display for TLAExpr {
    /// pcal.trans's `TLAExpr.toString`, which the PlusCal checksum covers
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("<< ")?;
        let mut nonempty = false;
        for (i, line) in self.tokens.iter().enumerate() {
            if i > 0 {
                f.write_str("\n")?;
            }
            for tok in line {
                if nonempty {
                    f.write_str(", ")?;
                }
                nonempty = true;
                let tok = tok.borrow();
                if tok.ty == TokenType::String {
                    write!(f, "\"\\\"\", \"{}\", \"\\\"\"", tok.string)?;
                } else if tok.string == "\\/" {
                    write!(f, "\"(col{}) \\\\/\"", tok.column)?;
                } else if tok.string.starts_with('\\') {
                    write!(f, "\"\\{}\"", tok.string)?;
                } else if tok.string == "/\\" {
                    write!(f, "\"(col{}) /\\\\\"", tok.column)?;
                } else {
                    write!(f, "\"{}\"", tok.string)?;
                }
            }
        }
        f.write_str(" >>")
    }
}

/// `n` spaces, or none if `n` is not positive
fn spaces(n: i32) -> String {
    " ".repeat(usize::try_from(n).unwrap_or(0))
}
