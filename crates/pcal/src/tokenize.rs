//! Splits the algorithm's text into PlusCal tokens and TLA+ expressions (pcal.trans's
//! `Tokenize`)
//!
//! pcal.trans's tokenizer is tla2tex's module tokenizer cut down to a mode that reads one
//! expression or one algorithm token at a time. It always runs in that mode (`TLA`), so the
//! states that read a module's prolog and epilog and the module nesting depth they track are
//! unreachable and not ported

use crate::builtin_symbols::{
    SymbolType, builtin_symbol_type, is_builtin_prefix, is_builtin_symbol, is_digit, is_letter,
    is_space, is_string_char,
};
use crate::char_reader::{END, PcalCharReader};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::expr::TLAExpr;
use crate::token::{TLAToken, TokenType};

/// The tokenizer's state, which pcal.trans keeps in `Tokenize`'s statics
#[derive(Debug, Default)]
pub struct Tokenizer {
    /// The token that ended the last expression (`Tokenize.Delimiter`)
    pub delimiter: String,
    /// Its 0-based line (`Tokenize.DelimiterLine`)
    pub delimiter_line: i32,
    /// Its 0-based column (`Tokenize.DelimiterCol`)
    pub delimiter_col: i32,
    /// The finished lines of the expression being read (`vspec`)
    vspec: Vec<Vec<TLAToken>>,
    /// The tokens of the line being read (`linev`)
    linev: Vec<TLAToken>,
    /// The character read but not yet consumed (`nextChar`)
    next_char: char,
    /// -1 when `next_char` is a line end, so the reader is already on the next line
    /// (`getLineCorrection`)
    get_line_correction: i32,
    /// The text of the token being read (`token`)
    token: String,
    /// The nesting depth of `(`, `[`, `{` and `<<` in the expression (`parenDepth`)
    paren_depth: i32,
    /// Whether a `\A` or `\E` has been read without its `:` (`inQuantifier`)
    in_quantifier: bool,
    /// The column of the token being read (`col`)
    col: i32,
    /// The column of `next_char` (`ncol`)
    ncol: i32,
    state: State,
    mode: Mode,
    /// A keyword after a selector can be a field name.
    after_selector: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Mode {
    #[default]
    AlgorithmToken,
    Expression,
    /// A top-level comma belongs to the definitions.
    DefineBlock,
}

/// The states of `Tokenize.InnerTokenize` that `TLA` mode can reach
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum State {
    #[default]
    Start,
    Id,
    Bs,
    Num,
    NumOrBi,
    BsBuiltIn,
    BuiltIn,
    String,
    EscString,
    Done,
}

/// `Tokenize.IsDelimiter`: the PlusCal words and symbols that end an expression
fn is_delimiter(tok: &str) -> bool {
    matches!(
        tok,
        ";" | "do"
            | "then"
            | ":="
            | "≔"
            | "begin"
            | "variable"
            | "variables"
            | "||"
            | "‖"
            | "end"
            | "else"
            | "elsif"
            | "if"
            | "either"
            | "or"
            | "while"
            | "with"
            | "call"
            | "return"
            | "goto"
            | "print"
            | "assert"
            | "skip"
            | "procedure"
            | "define"
            | "process"
            | "fair"
    )
}

fn as_i32(n: usize) -> i32 {
    i32::try_from(n).expect("position fits in an i32")
}

impl Tokenizer {
    pub fn new() -> Self {
        Self::default()
    }

    /// `Tokenize.TokenizeExpr`: the TLA+ expression starting at the reader, up to the token
    /// that ends it, which `delimiter` then holds
    pub fn tokenize_expr(&mut self, reader: &mut PcalCharReader) -> PcalResult<TLAExpr> {
        self.inner_tokenize(reader, Mode::Expression)
    }

    /// `Tokenize.TokenizeDefineBlock`: the definitions of a `define` block
    pub fn tokenize_define_block(&mut self, reader: &mut PcalCharReader) -> PcalResult<TLAExpr> {
        self.inner_tokenize(reader, Mode::DefineBlock)
    }

    /// `Tokenize.GetAlgorithmToken`: the next PlusCal token
    pub fn get_algorithm_token(&mut self, reader: &mut PcalCharReader) -> PcalResult<String> {
        self.inner_tokenize(reader, Mode::AlgorithmToken)?;
        Ok(self.delimiter.clone())
    }

    /// `skipNextChar`
    fn skip_next_char(&mut self, reader: &mut PcalCharReader) {
        self.ncol = as_i32(reader.column_number());
        self.read_next_char(reader);
    }

    fn read_next_char(&mut self, reader: &mut PcalCharReader) {
        self.next_char = reader.next_char();
        self.get_line_correction = if self.next_char == '\n' { -1 } else { 0 };
    }

    /// `addNextChar`
    fn add_next_char(&mut self, reader: &mut PcalCharReader) {
        self.token.push(self.next_char);
        self.skip_next_char(reader);
    }

    /// `gotoStart`
    fn goto_start(&mut self) {
        self.state = State::Start;
        self.col = self.ncol;
    }

    /// `startNewLine`
    fn start_new_line(&mut self) {
        self.vspec.push(std::mem::take(&mut self.linev));
        self.col = 0;
    }

    /// `TokenizingError`: the message names the token and the reader's line, but the column
    /// where the token started
    fn tokenizing_error(&self, reader: &PcalCharReader, msg: &str) -> PcalError {
        let line = as_i32(reader.line_number()) + 1;
        let column = self.col + 1;
        PcalError::at(
            ErrorKind::Tokenize,
            format!(
                "{msg} `{}' found at\n    line {line}, column {column}",
                self.token
            ),
            line,
            column,
        )
    }

    /// Records the token just read as the one that ended this call
    fn set_delimiter(&mut self, reader: &PcalCharReader) {
        self.state = State::Done;
        self.delimiter = std::mem::take(&mut self.token);
        self.delimiter_col = self.col;
        self.delimiter_line = as_i32(reader.line_number());
        if self.next_char == '\n' {
            self.delimiter_line -= 1;
        }
    }

    /// `TokenOut`: adds the token just read to the expression, or ends the expression if it
    /// is a delimiter; when reading an algorithm token, any token ends the call
    fn token_out(&mut self, reader: &PcalCharReader, ty: TokenType) -> PcalResult<()> {
        if self.mode == Mode::AlgorithmToken {
            self.set_delimiter(reader);
            return Ok(());
        }
        let ends_expr = match (ty, self.token.as_str()) {
            (TokenType::String, _) => false,
            (_, ",") => {
                self.paren_depth == 0 && !self.in_quantifier && self.mode == Mode::Expression
            }
            (_, ")" | "}") => self.paren_depth == 0,
            (TokenType::Ident, _) if self.after_selector => false,
            (_, word) => is_delimiter(word),
        };
        if ends_expr {
            if self.paren_depth != 0 {
                return Err(self.tokenizing_error(
                    reader,
                    "Expression with an unmatched (, [, {, or << followed by",
                ));
            }
            if self.in_quantifier {
                return Err(self.tokenizing_error(
                    reader,
                    "Expression with \\A or \\E but no following `:` followed by",
                ));
            }
            self.set_delimiter(reader);
            if !self.linev.is_empty() {
                self.start_new_line();
            }
            return Ok(());
        }
        if ty == TokenType::Builtin {
            match builtin_symbol_type(&self.token) {
                Some(SymbolType::LeftParen) => self.paren_depth += 1,
                Some(SymbolType::RightParen) => {
                    self.paren_depth -= 1;
                    if self.paren_depth < 0 {
                        return Err(self.tokenizing_error(reader, "Extra (unmatching)"));
                    }
                }
                _ => {}
            }
        }
        self.after_selector =
            ty != TokenType::String && matches!(self.token.as_str(), "." | "[" | ",");
        if matches!(self.token.as_str(), "\\A" | "∀" | "\\E" | "∃") && self.paren_depth == 0 {
            self.in_quantifier = true;
        }
        if self.in_quantifier && self.token == ":" && self.paren_depth == 0 {
            self.in_quantifier = false;
        }
        if !self.token.is_empty() || ty == TokenType::String {
            let line = as_i32(reader.line_number()) + self.get_line_correction;
            let token = std::mem::take(&mut self.token);
            self.linev
                .push(TLAToken::on_line(token, self.col, ty, line));
        }
        self.goto_start();
        Ok(())
    }

    /// `Tokenize.InnerTokenize` in `TLA` mode
    fn inner_tokenize(&mut self, reader: &mut PcalCharReader, mode: Mode) -> PcalResult<TLAExpr> {
        self.ncol = as_i32(reader.column_number());
        self.col = self.ncol;
        self.mode = mode;
        self.after_selector = false;
        self.vspec = Vec::new();
        self.linev = Vec::new();
        self.token.clear();
        self.read_next_char(reader);
        self.paren_depth = 0;
        self.in_quantifier = false;
        self.state = State::Start;
        while self.state != State::Done {
            self.step(reader)?;
        }
        if self.next_char != '\n' {
            reader.backspace();
        }
        let mut rval = TLAExpr::from_lines(std::mem::take(&mut self.vspec));
        rval.normalize();
        Ok(rval)
    }

    /// One or two dashes or equals signs may start an operator. Three are
    /// invalid and four or more form a module delimiter.
    fn symbol_run(&mut self, reader: &mut PcalCharReader, symbol: char) -> PcalResult<()> {
        while self.next_char == symbol {
            self.add_next_char(reader);
        }
        match self.token.len() {
            1 | 2 => self.state = State::BuiltIn,
            3 => return Err(self.tokenizing_error(reader, "Illegal lexeme")),
            _ if self.mode == Mode::AlgorithmToken => self.set_delimiter(reader),
            _ => return Err(self.tokenizing_error(reader, "Illegal token in an expression")),
        }
        Ok(())
    }

    /// Consume a nested comment starting at the star of its opening pair.
    /// The expression retains line breaks, including those in inner comments.
    fn block_comment(&mut self, reader: &mut PcalCharReader) -> PcalResult<()> {
        self.skip_next_char(reader);
        let mut depth = 1usize;
        let mut message = "Input ended in the middle of a comment";
        while depth != 0 {
            let c = self.next_char;
            if c == END {
                return Err(PcalError::new(ErrorKind::Tokenize, message));
            }
            self.skip_next_char(reader);
            match (c, self.next_char) {
                ('(', '*') => {
                    depth += 1;
                    self.skip_next_char(reader);
                }
                ('*', ')') => {
                    depth -= 1;
                    self.skip_next_char(reader);
                }
                ('\n', _) => {
                    self.start_new_line();
                    message = "Input ended in the middle of a multi-line comment";
                }
                _ => {}
            }
        }
        self.goto_start();
        Ok(())
    }

    /// One transition of `InnerTokenize`'s state machine
    fn step(&mut self, reader: &mut PcalCharReader) -> PcalResult<()> {
        let c = self.next_char;
        match self.state {
            State::Start => {
                if is_space(c) {
                    self.skip_next_char(reader);
                    self.goto_start();
                } else if is_letter(c) {
                    self.add_next_char(reader);
                    self.state = State::Id;
                } else if matches!(c, 'ℕ' | 'ℤ' | 'ℝ') {
                    self.add_next_char(reader);
                    self.token_out(reader, TokenType::Ident)?;
                } else if is_digit(c) {
                    self.add_next_char(reader);
                    self.state = State::Num;
                } else if c == '\\' {
                    self.add_next_char(reader);
                    self.state = State::Bs;
                } else if matches!(c, '-' | '=') {
                    self.symbol_run(reader, c)?;
                } else if c == '(' {
                    self.skip_next_char(reader);
                    if self.next_char == '*' {
                        self.block_comment(reader)?;
                    } else {
                        self.token.push('(');
                        self.state = State::BuiltIn;
                    }
                } else if c == '"' {
                    self.skip_next_char(reader);
                    self.state = State::String;
                } else if c == '\n' {
                    self.skip_next_char(reader);
                    self.start_new_line();
                    self.goto_start();
                } else if is_builtin_prefix(&c.to_string()) {
                    self.add_next_char(reader);
                    self.state = State::BuiltIn;
                } else if c == END {
                    self.state = State::Done;
                } else {
                    self.add_next_char(reader);
                    return Err(self.tokenizing_error(reader, "Illegal lexeme"));
                }
            }
            State::Id => {
                if self.token == "WF_" || self.token == "SF_" {
                    self.token_out(reader, TokenType::Builtin)?;
                } else if is_letter(c) || is_digit(c) {
                    self.add_next_char(reader);
                } else if is_builtin_symbol(&self.token) {
                    self.token_out(reader, TokenType::Builtin)?;
                } else {
                    self.token_out(reader, TokenType::Ident)?;
                }
            }
            State::Bs => {
                if matches!(c, 'b' | 'B' | 'o' | 'O' | 'h' | 'H') {
                    self.add_next_char(reader);
                    self.state = State::NumOrBi;
                } else if is_letter(c) {
                    self.state = State::BsBuiltIn;
                } else if c == '*' {
                    self.skip_next_char(reader);
                    self.token.clear();
                    // Even nested comment markers end at the line break here.
                    while !matches!(self.next_char, '\n' | END) {
                        self.skip_next_char(reader);
                    }
                    self.goto_start();
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::NumOrBi => {
                self.state = if is_digit(c) {
                    State::Num
                } else {
                    State::BsBuiltIn
                };
            }
            State::Num => {
                if is_digit(c) {
                    self.add_next_char(reader);
                } else if is_letter(c) {
                    self.add_next_char(reader);
                    if self.token.starts_with('\\') {
                        return Err(self.tokenizing_error(reader, "Illegal lexeme"));
                    }
                    self.state = State::Id;
                } else {
                    self.token_out(reader, TokenType::Number)?;
                }
            }
            State::BsBuiltIn => {
                if is_letter(c) && c != '_' {
                    self.add_next_char(reader);
                } else if is_builtin_symbol(&self.token) {
                    self.token_out(reader, TokenType::Builtin)?;
                } else {
                    return Err(self.tokenizing_error(reader, "Illegal lexeme "));
                }
            }
            State::BuiltIn => {
                if is_builtin_prefix(&format!("{}{c}", self.token)) {
                    self.add_next_char(reader);
                } else {
                    // a prefix that is not itself a symbol, like `-+-`: give back characters
                    // until the token is one
                    if !is_builtin_symbol(&self.token) {
                        reader.backspace();
                        while !is_builtin_symbol(&self.token) {
                            reader.backspace();
                            if self.token.is_empty() {
                                return Err(self.tokenizing_error(reader, "Illegal lexeme"));
                            }
                            self.token.pop();
                        }
                        self.skip_next_char(reader);
                    }
                    self.token_out(reader, TokenType::Builtin)?;
                }
            }
            State::String => {
                if c == '\\' {
                    self.add_next_char(reader);
                    self.state = State::EscString;
                } else if c == '"' {
                    self.skip_next_char(reader);
                    self.token_out(reader, TokenType::String)?;
                } else if is_string_char(c) {
                    self.add_next_char(reader);
                } else {
                    self.add_next_char(reader);
                    return Err(self.tokenizing_error(reader, "Illegal character in string"));
                }
            }
            State::EscString => {
                self.add_next_char(reader);
                if matches!(c, '"' | '\\' | 't' | 'n' | 'f' | 'r') {
                    self.state = State::String;
                } else {
                    return Err(
                        self.tokenizing_error(reader, "Illegal character following \\ in string")
                    );
                }
            }
            State::Done => unreachable!("the loop stops at Done"),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs `ops` on one reader over `text` from its start, one tokenizer call per op (`a`
    /// algorithm token, `e` expression, `d` define block), and prints each result the way
    /// `testdata/tokenize/TokOracle.java` prints pcal.trans's
    fn run(text: &str, ops: &str) -> String {
        let lines: Vec<String> = text.lines().map(str::to_string).collect();
        let last = lines.len() - 1;
        let mut reader = PcalCharReader::new(&lines, 0, 0, last, lines[last].chars().count());
        let mut tok = Tokenizer::new();
        let mut out = String::new();
        for op in ops.chars() {
            let result = if op == 'a' {
                tok.get_algorithm_token(&mut reader).map(|t| {
                    out += &format!("alg {t} @{},{}", tok.delimiter_line, tok.delimiter_col);
                    None
                })
            } else if op == 'd' {
                tok.tokenize_define_block(&mut reader).map(Some)
            } else {
                tok.tokenize_expr(&mut reader).map(Some)
            };
            let expr = match result {
                Ok(expr) => expr,
                Err(e) => {
                    assert_eq!(e.kind, ErrorKind::Tokenize);
                    out += &format!("err TokenizerException: {}\n", e.message);
                    return out;
                }
            };
            if expr.is_some() {
                let kind = if op == 'd' { "define" } else { "expr" };
                out += &format!(
                    "{kind} delim {} @{},{}",
                    tok.delimiter, tok.delimiter_line, tok.delimiter_col
                );
            }
            out += &format!(
                " reader {},{}\n",
                reader.line_number(),
                reader.column_number()
            );
            if let Some(expr) = expr {
                for (i, line) in expr.tokens.iter().enumerate() {
                    for t in line {
                        out += &format!("  {i} {}\n", t.borrow());
                    }
                }
                for s in expr.to_string_vector() {
                    out += &format!("  |{s}|\n");
                }
            }
        }
        out
    }

    macro_rules! oracle {
        ($name:ident, $ops:literal) => {
            #[test]
            fn $name() {
                let text =
                    include_str!(concat!("../testdata/tokenize/", stringify!($name), ".txt"));
                let expected = include_str!(concat!(
                    "../testdata/tokenize/",
                    stringify!($name),
                    ".expected"
                ));
                assert_eq!(run(text, $ops), expected);
            }
        };
    }

    // multi-line conjunction list with a string escape and comments, a record constructor,
    // and `do`/`or` read as field names after `.`
    oracle!(conj, "aaeaaeaaea");
    // expressions ended by PlusCal keywords and by `,`; the last call re-reads the `e` the
    // final backspace at the end of the text gives back
    oracle!(keyword, "aeaaaaaaeaaaeaaeaeaaaa");
    // `,` does not end a define block's expression, and a multi-line comment adds a line
    oracle!(define, "adaaa");
    // symbol prefixes that are not symbols (`-+-`), `>>_`, `WF_`, `\b101`, Unicode symbols,
    // a `(*` inside a line comment, and dashes rejected in an expression
    oracle!(ops, "aaeaaeaaeaaaae");
    // an expression cut off by the end of the text drops its last line and leaves the
    // previous call's delimiter in place
    oracle!(eof, "aaea");
    oracle!(tabs, "aaea");
    oracle!(err_paren, "aae");
    oracle!(err_extra, "aae");
    oracle!(err_quant, "aae");
    oracle!(err_string, "aae");
    oracle!(err_comment, "aae");
    oracle!(err_lexeme, "aae");

    #[test]
    fn comments_and_symbol_runs_keep_token_boundaries() {
        let lines = vec![
            "(*a (* b".to_owned(),
            "*) c*) ---- ===== == 42x ;".to_owned(),
        ];
        let mut reader = PcalCharReader::new(&lines, 0, 0, 1, lines[1].len());
        let mut tokenizer = Tokenizer::new();
        for (token, col) in [("----", 7), ("=====", 12), ("==", 18), ("42x", 21)] {
            assert_eq!(tokenizer.get_algorithm_token(&mut reader).unwrap(), token);
            assert_eq!(
                (tokenizer.delimiter_line, tokenizer.delimiter_col),
                (1, col)
            );
        }
        for triple in ["---", "==="] {
            let mut reader = PcalCharReader::new(&[triple.to_owned()], 0, 0, 0, 3);
            let error = tokenizer.get_algorithm_token(&mut reader).unwrap_err();
            assert_eq!(error.kind, ErrorKind::Tokenize);
        }
    }

    #[test]
    fn errors_carry_the_position_they_print() {
        let lines = vec!["x := (a + b ;".to_string()];
        let mut reader = PcalCharReader::new(&lines, 0, 5, 0, 13);
        let err = Tokenizer::new().tokenize_expr(&mut reader).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Tokenize);
        assert_eq!(
            err.span,
            Some(crate::error::Span {
                line: 1,
                column: 13
            })
        );
    }
}
