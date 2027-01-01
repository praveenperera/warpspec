//! The token cursor: consuming, peeking and requiring the algorithm's tokens, and the locations
//! errors name

use super::{PErr, PResult, Parser, Syntax, plain, rewrap};
use crate::error::{ErrorKind, PcalError};
use crate::token::{PCalLocation, jlen};

impl<'a> Parser<'a> {
    /// `ParseAlgorithm.ParsingError`: an error at the last token taken
    pub(super) fn parsing_error<T>(&self, msg: &str) -> PResult<T> {
        Err(PErr::Pcal(self.error_at_last_token(msg)))
    }

    pub(super) fn error_at_last_token(&self, msg: &str) -> PcalError {
        PcalError::at(
            ErrorKind::Parse,
            format!(
                "{msg}\n    line {}, column {}",
                self.last_tok_line, self.last_tok_col
            ),
            self.last_tok_line,
            self.last_tok_col,
        )
    }

    /// `ParseAlgorithm.GobbleCommaOrSemicolon`
    pub(super) fn gobble_comma_or_semicolon(&mut self) -> PResult<()> {
        if self.peek_at_alg_token(1)? == "," {
            self.gobble_this(",")
        } else {
            self.gobble_this(";")
        }
    }

    /// `ParseAlgorithm.GobbleBeginOrLeftBrace`
    pub(super) fn gobble_begin_or_left_brace(&mut self) -> PResult<()> {
        self.gobble_this(match self.syntax {
            Syntax::Pascal => "begin",
            Syntax::C => "{",
        })
    }

    pub(super) fn gobble_end_or_right_brace(&mut self, keyword: &str) -> PResult<()> {
        match self.syntax {
            Syntax::Pascal => {
                self.gobble_this("end")?;
                self.gobble_this(keyword)
            }
            Syntax::C => self.gobble_this("}"),
        }
    }

    /// `ParseAlgorithm.GobbleThis(str)`
    pub(super) fn gobble_this(&mut self, s: &str) -> PResult<()> {
        self.gobble_this_alt(s, &[])
    }

    /// `ParseAlgorithm.GobbleThis(str, alternate...)`: takes `s` or one of `alternate`. A
    /// missing `;` is allowed before a token that cannot follow one
    pub(super) fn gobble_this_alt(&mut self, s: &str, alternate: &[&str]) -> PResult<()> {
        if s == ";" {
            let nxt = self.peek_at_alg_token(1)?;
            if matches!(
                nxt.as_str(),
                "end"
                    | "begin"
                    | "else"
                    | "elsif"
                    | "or"
                    | "do"
                    | "macro"
                    | "procedure"
                    | "process"
                    | "fair"
                    | "define"
                    | "}"
                    | "{"
            ) {
                return Ok(());
            }
            if matches!(
                nxt.as_str(),
                "if" | "either"
                    | "while"
                    | "with"
                    | "call"
                    | "return"
                    | "goto"
                    | "print"
                    | "assert"
                    | "skip"
            ) {
                let line = self.cur_tok_line[0] + 1;
                let col = self.cur_tok_col[0] + 1;
                return Err(PErr::Pcal(PcalError::at(
                    ErrorKind::Parse,
                    format!("Missing `;' before line {line}, column {col}"),
                    line,
                    col,
                )));
            }
        }
        let tok = self.get_alg_token()?;
        if tok != s && !alternate.contains(&tok.as_str()) {
            return self.parsing_error(&format!("Expected \"{s}\" but found \"{tok}\""));
        }
        Ok(())
    }

    /// `ParseAlgorithm.MustGobbleThis`
    pub(super) fn must_gobble_this(&mut self, s: &str) -> PResult<()> {
        let tok = self.get_alg_token()?;
        if tok != s {
            return self.parsing_error(&format!("Expected \"{s}\" but found \"{tok}\""));
        }
        Ok(())
    }

    /// `ParseAlgorithm.GobbleEqualOrIf`: true for `=`, false for `\in`
    pub(super) fn gobble_equal_or_if(&mut self) -> PResult<bool> {
        let tok = self.get_alg_token()?;
        if tok == "=" {
            return Ok(true);
        }
        if tok == "\\in" || tok == "∈" {
            return Ok(false);
        }
        self.parsing_error(&format!("Expected \"=\" or \"\\in\"  but found \"{tok}\""))
    }

    /// `ParseAlgorithm.GetLastLocationStart`
    pub(super) fn last_location_start(&self) -> PCalLocation {
        PCalLocation::new(self.last_tok_line - 1, self.last_tok_col - 1)
    }

    /// `ParseAlgorithm.GetLastLocationEnd`
    pub(super) fn last_location_end(&self) -> PCalLocation {
        PCalLocation::new(
            self.last_tok_line - 1,
            self.last_tok_col - 1 + jlen(&self.last_tok_string),
        )
    }

    /// `ParseAlgorithm.GetAlgToken`: takes the next token, from the lookahead if there is one
    pub(super) fn get_alg_token(&mut self) -> PResult<String> {
        if self.lat_size == 0 {
            self.reader.peek();
            self.last_tok_col = self.reader.column_number() as i32 + 1;
            self.last_tok_line = self.reader.line_number() as i32 + 1;
            let tok = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.last_tok_string = tok.clone();
            return Ok(tok);
        }
        self.last_tok_col = self.cur_tok_col[0] + 1;
        self.last_tok_line = self.cur_tok_line[0] + 1;
        let result = std::mem::take(&mut self.lat[0]);
        for i in 1..self.lat_size {
            self.lat[i - 1] = self.lat[i].clone();
            self.cur_tok_col[i - 1] = self.cur_tok_col[i];
            self.cur_tok_line[i - 1] = self.cur_tok_line[i];
        }
        self.lat_size -= 1;
        self.last_tok_string = result.clone();
        Ok(result)
    }

    /// `ParseAlgorithm.PeekAtAlgToken`: the `tok_num`th token ahead, without taking it
    pub(super) fn peek_at_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        while self.lat_size < tok_num {
            if self.reader.peek() == "\t" {
                return Err(plain(format!(
                    "Premature end of file, perhaps because of unclosed comment, near\n    line {}, column {}",
                    self.cur_tok_line[self.lat_size] + 1,
                    self.cur_tok_col[self.lat_size] + 1
                )));
            }
            self.cur_tok_col[self.lat_size] = self.reader.column_number() as i32;
            self.cur_tok_line[self.lat_size] = self.reader.line_number() as i32;
            self.lat[self.lat_size] = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.lat_size += 1;
        }
        Ok(self.lat[tok_num - 1].clone())
    }

    /// `ParseAlgorithm.PeekPastAlgToken`: reads tokens up to the `tok_num`th into the
    /// lookahead and returns the rest of the line after them
    pub(super) fn peek_past_alg_token(&mut self, tok_num: usize) -> PResult<String> {
        if tok_num < self.lat_size {
            return Err(PcalError::bug(
                "ParseAlgorithm.PeekPastAlgToken called to peek after a token\n    it has already peeked at",
            )
            .into());
        }
        while tok_num > self.lat_size {
            // Java leaves these tokens' positions stale
            self.lat[self.lat_size] = self
                .tokenizer
                .get_algorithm_token(&mut self.reader)
                .map_err(rewrap)?;
            self.lat_size += 1;
        }
        Ok(self.reader.peek())
    }
}
