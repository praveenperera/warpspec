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
///
/// Every call resets the per-call state except `cdepth` (the comment nesting depth) and
/// `in_define_block`, which pcal.trans never resets; a successful call always leaves `cdepth`
/// at 0, so only a failed call could carry it over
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
    /// The nesting depth of `(*` comments (`cdepth`)
    cdepth: i32,
    /// The column of the token being read (`col`)
    col: i32,
    /// The column of `next_char` (`ncol`)
    ncol: i32,
    state: State,
    /// Set when the token that ends the expression has been read (`exprEnd`)
    expr_end: bool,
    /// Whether this call reads an expression rather than one algorithm token
    /// (`parseExpression`)
    parse_expression: bool,
    /// Whether a `define` block is being read, where `,` does not end the expression
    /// (`inDefineBlock`)
    in_define_block: bool,
    /// The last non-string token of the expression, `" "` after a string (`prevToken`)
    prev_token: String,
}

/// The states of `Tokenize.InnerTokenize` that `TLA` mode can reach
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum State {
    #[default]
    Start,
    Id,
    NumOrId,
    Bs,
    Num,
    NumOrBi,
    BsBuiltIn,
    BuiltIn,
    Dash1,
    Dash2,
    Dash3,
    Dashes,
    Eq1,
    Eq2,
    Eq3,
    Eqs,
    LeftParen,
    String,
    EscString,
    LineComment,
    LineComParen,
    LineComStar,
    Comment,
    CommentStar,
    CommentParen,
    OrComment,
    OrCommentStar,
    OrCommentParen,
    Done,
}

/// The token classes `TokenOut` is called with (tla2tex's `Token` types)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutType {
    Builtin,
    Number,
    String,
    Ident,
    Dashes,
    EndModule,
}

impl OutType {
    /// The type an expression token of this class gets; dashes and `====` cannot be in an
    /// expression
    fn expr_type(self) -> Option<TokenType> {
        match self {
            OutType::Builtin => Some(TokenType::Builtin),
            OutType::Number => Some(TokenType::Number),
            OutType::String => Some(TokenType::String),
            OutType::Ident => Some(TokenType::Ident),
            OutType::Dashes | OutType::EndModule => None,
        }
    }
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
        self.inner_tokenize(reader, true)
    }

    /// `Tokenize.TokenizeDefineBlock`: the definitions of a `define` block
    pub fn tokenize_define_block(&mut self, reader: &mut PcalCharReader) -> PcalResult<TLAExpr> {
        let saved_in_define_block = self.in_define_block;
        self.in_define_block = true;
        let result = self.inner_tokenize(reader, true);
        self.in_define_block = saved_in_define_block;
        result
    }

    /// `Tokenize.GetAlgorithmToken`: the next PlusCal token
    pub fn get_algorithm_token(&mut self, reader: &mut PcalCharReader) -> PcalResult<String> {
        self.inner_tokenize(reader, false)?;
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
        self.expr_end = true;
        self.delimiter = self.token.clone();
        self.delimiter_col = self.col;
        self.delimiter_line = as_i32(reader.line_number());
        if self.next_char == '\n' {
            self.delimiter_line -= 1;
        }
    }

    /// `TokenOut`: adds the token just read to the expression, or ends the expression if it
    /// is a delimiter; when reading an algorithm token, any token ends the call
    fn token_out(&mut self, reader: &PcalCharReader, ty: OutType) -> PcalResult<()> {
        if !self.parse_expression {
            self.set_delimiter(reader);
            self.token.clear();
            return Ok(());
        }
        let Some(tok_type) = ty.expr_type() else {
            return Err(self.tokenizing_error(reader, "Illegal token in an expression"));
        };
        let after_selector = matches!(self.prev_token.as_str(), "." | "[" | ",");
        let ends_expr = ty != OutType::String
            && ((is_delimiter(&self.token) && !(ty == OutType::Ident && after_selector))
                || (((self.token == "," && !self.in_quantifier && !self.in_define_block)
                    || self.token == ")"
                    || self.token == "}")
                    && self.paren_depth == 0));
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
        if ty == OutType::Builtin {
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
        self.prev_token = if ty == OutType::String {
            " ".to_string()
        } else {
            self.token.clone()
        };
        if matches!(self.token.as_str(), "\\A" | "∀" | "\\E" | "∃") && self.paren_depth == 0 {
            self.in_quantifier = true;
        }
        if self.in_quantifier && self.token == ":" && self.paren_depth == 0 {
            self.in_quantifier = false;
        }
        if !self.token.is_empty() || ty == OutType::String {
            let line = as_i32(reader.line_number()) + self.get_line_correction;
            let token = std::mem::take(&mut self.token);
            self.linev
                .push(TLAToken::on_line(token, self.col, tok_type, line));
        }
        self.token.clear();
        Ok(())
    }

    /// `Tokenize.InnerTokenize` in `TLA` mode
    fn inner_tokenize(
        &mut self,
        reader: &mut PcalCharReader,
        is_expr: bool,
    ) -> PcalResult<TLAExpr> {
        self.ncol = as_i32(reader.column_number());
        self.col = self.ncol;
        self.parse_expression = is_expr;
        self.prev_token = " ".to_string();
        self.vspec = Vec::new();
        self.linev = Vec::new();
        self.token.clear();
        self.read_next_char(reader);
        self.paren_depth = 0;
        self.in_quantifier = false;
        self.state = State::Start;
        self.expr_end = false;
        while self.state != State::Done && !self.expr_end {
            self.step(reader)?;
        }
        if self.next_char != '\n' {
            reader.backspace();
        }
        let mut rval = TLAExpr::from_lines(std::mem::take(&mut self.vspec));
        rval.normalize();
        Ok(rval)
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
                    self.token_out(reader, OutType::Ident)?;
                    self.goto_start();
                } else if is_digit(c) {
                    self.add_next_char(reader);
                    self.state = State::NumOrId;
                } else if c == '\\' {
                    self.add_next_char(reader);
                    self.state = State::Bs;
                } else if c == '-' {
                    self.add_next_char(reader);
                    self.state = State::Dash1;
                } else if c == '=' {
                    self.add_next_char(reader);
                    self.state = State::Eq1;
                } else if c == '(' {
                    self.skip_next_char(reader);
                    self.state = State::LeftParen;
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
                    self.token_out(reader, OutType::Builtin)?;
                    self.goto_start();
                } else if is_letter(c) || is_digit(c) {
                    self.add_next_char(reader);
                } else if is_builtin_symbol(&self.token) {
                    self.token_out(reader, OutType::Builtin)?;
                    self.goto_start();
                } else {
                    self.token_out(reader, OutType::Ident)?;
                    self.goto_start();
                }
            }
            State::NumOrId => {
                if is_digit(c) {
                    self.add_next_char(reader);
                } else if is_letter(c) {
                    self.add_next_char(reader);
                    self.state = State::Id;
                } else {
                    self.token_out(reader, OutType::Number)?;
                    self.goto_start();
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
                    self.state = State::LineComment;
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
                    self.token_out(reader, OutType::Number)?;
                    self.goto_start();
                }
            }
            State::BsBuiltIn => {
                if is_letter(c) && c != '_' {
                    self.add_next_char(reader);
                } else if is_builtin_symbol(&self.token) {
                    self.token_out(reader, OutType::Builtin)?;
                    self.goto_start();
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
                    self.token_out(reader, OutType::Builtin)?;
                    self.goto_start();
                }
            }
            State::Dash1 | State::Dash2 => {
                if c == '-' {
                    self.add_next_char(reader);
                    self.state = if self.state == State::Dash1 {
                        State::Dash2
                    } else {
                        State::Dash3
                    };
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::Dash3 => {
                if c == '-' {
                    self.add_next_char(reader);
                    self.state = State::Dashes;
                } else {
                    return Err(self.tokenizing_error(reader, "Illegal lexeme"));
                }
            }
            State::Dashes => {
                if c == '-' {
                    self.add_next_char(reader);
                } else {
                    self.token_out(reader, OutType::Dashes)?;
                    self.goto_start();
                }
            }
            State::Eq1 | State::Eq2 => {
                if c == '=' {
                    self.add_next_char(reader);
                    self.state = if self.state == State::Eq1 {
                        State::Eq2
                    } else {
                        State::Eq3
                    };
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::Eq3 => {
                if c == '=' {
                    self.add_next_char(reader);
                    self.state = State::Eqs;
                } else {
                    return Err(self.tokenizing_error(reader, "Illegal lexeme"));
                }
            }
            State::Eqs => {
                if c == '=' {
                    self.add_next_char(reader);
                } else {
                    self.token_out(reader, OutType::EndModule)?;
                    self.goto_start();
                }
            }
            State::LeftParen => {
                if c == '*' {
                    self.skip_next_char(reader);
                    self.cdepth = 1;
                    self.state = State::Comment;
                } else {
                    self.token = "(".to_string();
                    self.state = State::BuiltIn;
                }
            }
            State::String => {
                if c == '\\' {
                    self.add_next_char(reader);
                    self.state = State::EscString;
                } else if c == '"' {
                    self.skip_next_char(reader);
                    self.token_out(reader, OutType::String)?;
                    self.goto_start();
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
            State::LineComment => {
                if c == '(' {
                    self.skip_next_char(reader);
                    self.state = State::LineComParen;
                } else if c == '*' && self.cdepth > 0 {
                    self.skip_next_char(reader);
                    self.state = State::LineComStar;
                } else if c == '\n' || c == END {
                    // `CommentTokenOut`
                    self.token.clear();
                    self.cdepth = 0;
                    self.goto_start();
                } else if self.cdepth == 0 {
                    self.add_next_char(reader);
                } else {
                    self.skip_next_char(reader);
                }
            }
            State::LineComParen => {
                if c == '*' {
                    self.skip_next_char(reader);
                    self.cdepth += 1;
                } else if self.cdepth == 0 {
                    self.token.push('(');
                }
                self.state = State::LineComment;
            }
            State::LineComStar => {
                if c == ')' {
                    self.skip_next_char(reader);
                    self.cdepth -= 1;
                    if self.cdepth < 0 {
                        return Err(PcalError::bug("Failure of assertion: case LINE_COM_STAR"));
                    }
                } else if self.cdepth == 0 {
                    self.token.push('*');
                }
                self.state = State::LineComment;
            }
            State::Comment | State::OrComment => {
                if c == '*' {
                    self.skip_next_char(reader);
                    self.state = if self.state == State::Comment {
                        State::CommentStar
                    } else {
                        State::OrCommentStar
                    };
                } else if c == '(' {
                    self.skip_next_char(reader);
                    self.state = if self.state == State::Comment {
                        State::CommentParen
                    } else {
                        State::OrCommentParen
                    };
                } else if c == '\n' {
                    self.token.clear();
                    self.skip_next_char(reader);
                    self.start_new_line();
                    self.state = State::OrComment;
                } else if c == END {
                    let msg = if self.state == State::Comment {
                        "Input ended in the middle of a comment"
                    } else {
                        "Input ended in the middle of a multi-line comment"
                    };
                    return Err(PcalError::new(ErrorKind::Tokenize, msg));
                } else if self.cdepth == 1 {
                    self.add_next_char(reader);
                } else {
                    self.skip_next_char(reader);
                }
            }
            State::CommentStar | State::OrCommentStar => {
                let inside = if self.state == State::CommentStar {
                    State::Comment
                } else {
                    State::OrComment
                };
                if c == ')' {
                    self.skip_next_char(reader);
                    self.cdepth -= 1;
                    if inside == State::OrComment && self.cdepth < 0 {
                        return Err(PcalError::bug("Assertion failure"));
                    }
                    if self.cdepth == 0 {
                        self.token.clear();
                        self.goto_start();
                    } else {
                        self.state = inside;
                    }
                } else {
                    if self.cdepth == 1 {
                        self.token.push('*');
                    }
                    self.state = inside;
                }
            }
            State::CommentParen | State::OrCommentParen => {
                if c == '*' {
                    self.skip_next_char(reader);
                    self.cdepth += 1;
                } else if self.cdepth == 1 {
                    self.token.push('(');
                }
                self.state = if self.state == State::CommentParen {
                    State::Comment
                } else {
                    State::OrComment
                };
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
