//! The tokenizer, a port of the token rules in SANY's JavaCC grammar (`tla+.jj`)
//!
//! Text before the first `---- MODULE` line is skipped, comments nest, and every token is the
//! longest match among SANY's token patterns, ties going to the pattern declared first (so a
//! keyword beats an identifier of the same spelling). Lexing stops at the `====` line that
//! closes the outermost module; whatever follows it is ignored, as SANY ignores it

use crate::diag::Range;

/// The reserved words, including the field-name keywords SANY lets stand for identifiers
/// after `.`, `!` and in record constructors
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kw {
    Action,
    Assume,
    BoxAssume,
    Assumption,
    Case,
    Choose,
    Constant,
    Else,
    Except,
    Exists,
    Extends,
    Forall,
    If,
    Instance,
    Let,
    In,
    Local,
    Module,
    New,
    Other,
    Proposition,
    Sf,
    TExists,
    TForall,
    Then,
    By,
    Only,
    Define,
    Df,
    Theorem,
    Use,
    Hide,
    Have,
    Obvious,
    Omitted,
    Lambda,
    Take,
    Proof,
    Prove,
    BoxProve,
    Qed,
    Recursive,
    State,
    Temporal,
    Pick,
    Witness,
    Suffices,
    Variable,
    Wf,
    With,
}

impl Kw {
    /// Whether SANY's `isFieldNameToken` accepts this keyword as a field or module name
    pub fn is_field_name(self) -> bool {
        !matches!(self, Kw::Exists | Kw::Forall | Kw::TExists | Kw::TForall)
    }
}

/// Which way an operator token can be used
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpClass {
    /// `~`, `[]`, `<>`, `ENABLED`, `UNCHANGED`, `SUBSET`, `UNION`, `DOMAIN`
    Prefix,
    /// `-.`, prefix only in declarations and as an operator argument
    PrefixMinus,
    /// The infix operators, `-` among them
    Infix,
    /// `'`, `^+`, `^*`, `^#`
    Postfix,
}

/// The kinds of proof-step lexemes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StepKind {
    /// `<1>2`
    Numbered,
    /// `<+>a`, `<*>a`
    Implicit,
    /// `<1>2.`
    Dot,
    /// `<1>`
    Bare,
    /// `<1>*.`, `<1>-.`, `<1>.`
    Unnumbered,
}

/// A token's kind
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tk {
    /// `---- MODULE`
    BeginModule,
    /// `----`
    Separator,
    /// `====`
    EndModule,
    Ident,
    Number,
    Str,
    Kw(Kw),
    /// An operator symbol; `canon` is its canonical name
    Op {
        canon: &'static str,
        class: OpClass,
    },
    Comma,
    Colon,
    ColonColon,
    Dot,
    /// `_`
    Us,
    /// `==`
    Def,
    LParen,
    RParen,
    LSb,
    /// `]_`
    ArSb,
    RSb,
    LBc,
    RBc,
    /// `<<`
    Lab,
    /// `>>_`
    ArAb,
    /// `>>`
    Rab,
    Bang,
    /// `->`
    Arrow,
    /// `<-`
    Substitute,
    /// `|->`
    MapTo,
    Step(StepKind),
    /// SANY's fictitious token marking where the next definition begins
    DefBreak,
    Eof,
}

impl Tk {
    pub fn op_canon(self) -> Option<&'static str> {
        match self {
            Tk::Op { canon, .. } => Some(canon),
            _ => None,
        }
    }

    pub fn is_op(self, name: &str) -> bool {
        self.op_canon() == Some(name)
    }
}

/// One token, with SANY's 1-based line and column numbers
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Tk,
    /// Byte range in the source text
    pub start: u32,
    pub end: u32,
    pub begin_line: u32,
    pub begin_col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl Token {
    pub fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.start as usize..self.end as usize]
    }

    pub fn range(&self) -> Range {
        Range {
            begin_line: self.begin_line,
            begin_col: self.begin_col,
            end_line: self.end_line,
            end_col: self.end_col,
        }
    }

    /// Whether this is a junction-list bullet: `/\` or `\/` spelled as SANY's AND and OR
    /// tokens (`\land` and `\lor` are not bullets)
    pub fn bullet(&self, src: &str) -> Option<Bullet> {
        match self.text(src) {
            "/\\" | "∧" => Some(Bullet::And),
            "\\/" | "∨" => Some(Bullet::Or),
            _ => None,
        }
    }

    /// Whether SANY's `isFieldNameToken` holds: a keyword usable as a field or module name
    pub fn is_field_name_token(&self) -> bool {
        match self.kind {
            Tk::Kw(kw) => kw.is_field_name(),
            Tk::Us => true,
            Tk::Op { canon, .. } => {
                matches!(
                    canon,
                    "ENABLED" | "UNCHANGED" | "SUBSET" | "UNION" | "DOMAIN"
                )
            }
            _ => false,
        }
    }
}

/// A junction-list bullet
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bullet {
    And,
    Or,
}

/// A lexical error, reported as SANY reports a `TokenMgrError`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    pub line: u32,
    pub col: u32,
    pub message: String,
}

/// The tokens of a file's outermost module, up to the first lexical error if there is one
#[derive(Debug)]
pub struct Lexed {
    /// The tokens, always ending with an end-of-file token
    pub tokens: Vec<Token>,
    /// The lexical error that cut the tokens short
    pub error: Option<LexError>,
}

static KEYWORDS: &[(&str, Kw)] = &[
    ("ACTION", Kw::Action),
    ("ACTIONS", Kw::Action),
    ("ASSUME", Kw::Assume),
    ("ASSUMPTION", Kw::Assumption),
    ("AXIOM", Kw::Assumption),
    ("CASE", Kw::Case),
    ("CHOOSE", Kw::Choose),
    ("CONSTANT", Kw::Constant),
    ("CONSTANTS", Kw::Constant),
    ("ELSE", Kw::Else),
    ("EXCEPT", Kw::Except),
    ("EXTENDS", Kw::Extends),
    ("IF", Kw::If),
    ("INSTANCE", Kw::Instance),
    ("LET", Kw::Let),
    ("IN", Kw::In),
    ("LOCAL", Kw::Local),
    ("MODULE", Kw::Module),
    ("NEW", Kw::New),
    ("OTHER", Kw::Other),
    ("PROPOSITION", Kw::Proposition),
    ("LEMMA", Kw::Proposition),
    ("COROLLARY", Kw::Proposition),
    ("THEN", Kw::Then),
    ("BY", Kw::By),
    ("ONLY", Kw::Only),
    ("DEFINE", Kw::Define),
    ("DEF", Kw::Df),
    ("DEFS", Kw::Df),
    ("THEOREM", Kw::Theorem),
    ("USE", Kw::Use),
    ("HIDE", Kw::Hide),
    ("HAVE", Kw::Have),
    ("OBVIOUS", Kw::Obvious),
    ("OMITTED", Kw::Omitted),
    ("LAMBDA", Kw::Lambda),
    ("TAKE", Kw::Take),
    ("PROOF", Kw::Proof),
    ("PROVE", Kw::Prove),
    ("QED", Kw::Qed),
    ("RECURSIVE", Kw::Recursive),
    ("STATE", Kw::State),
    ("TEMPORAL", Kw::Temporal),
    ("TEMPORALS", Kw::Temporal),
    ("PICK", Kw::Pick),
    ("WITNESS", Kw::Witness),
    ("SUFFICES", Kw::Suffices),
    ("VARIABLE", Kw::Variable),
    ("VARIABLES", Kw::Variable),
    ("WITH", Kw::With),
];

/// Word-spelled operators, which the token table lists separately from the keywords
static WORD_OPS: &[(&str, &str)] = &[
    ("ENABLED", "ENABLED"),
    ("UNCHANGED", "UNCHANGED"),
    ("SUBSET", "SUBSET"),
    ("UNION", "UNION"),
    ("DOMAIN", "DOMAIN"),
];

/// Symbol tokens: spelling, kind. Longest match decides, so order only matters for ties,
/// and no two entries share a spelling
fn symbol_tokens() -> &'static [(&'static str, Tk)] {
    use OpClass::{Infix, Postfix, Prefix, PrefixMinus};
    macro_rules! o {
        ($canon:expr, $class:expr) => {
            Tk::Op {
                canon: $canon,
                class: $class,
            }
        };
    }
    static TABLE: std::sync::OnceLock<Vec<(&'static str, Tk)>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table: Vec<(&'static str, Tk)> = vec![
            ("[]ASSUME", Tk::Kw(Kw::BoxAssume)),
            ("[]PROVE", Tk::Kw(Kw::BoxProve)),
            ("\\E", Tk::Kw(Kw::Exists)),
            ("\\exists", Tk::Kw(Kw::Exists)),
            ("∃", Tk::Kw(Kw::Exists)),
            ("\\A", Tk::Kw(Kw::Forall)),
            ("\\forall", Tk::Kw(Kw::Forall)),
            ("∀", Tk::Kw(Kw::Forall)),
            ("\\EE", Tk::Kw(Kw::TExists)),
            ("\\AA", Tk::Kw(Kw::TForall)),
            (",", Tk::Comma),
            (":", Tk::Colon),
            ("::", Tk::ColonColon),
            ("∷", Tk::ColonColon),
            (".", Tk::Dot),
            ("==", Tk::Def),
            ("≜", Tk::Def),
            ("(", Tk::LParen),
            (")", Tk::RParen),
            // SANY's internal DEFBREAK token is also a literal token in TLAplusParserConstants
            ("-|-", Tk::DefBreak),
            ("[", Tk::LSb),
            ("]_", Tk::ArSb),
            ("]", Tk::RSb),
            ("{", Tk::LBc),
            ("}", Tk::RBc),
            ("<<", Tk::Lab),
            ("⟨", Tk::Lab),
            (">>_", Tk::ArAb),
            ("⟩_", Tk::ArAb),
            (">>", Tk::Rab),
            ("⟩", Tk::Rab),
            ("!", Tk::Bang),
            ("->", Tk::Arrow),
            ("→", Tk::Arrow),
            ("<-", Tk::Substitute),
            ("←", Tk::Substitute),
            ("|->", Tk::MapTo),
            ("↦", Tk::MapTo),
            // postfix
            ("'", o!("'", Postfix)),
            ("^+", o!("^+", Postfix)),
            ("⁺", o!("^+", Postfix)),
            ("^*", o!("^*", Postfix)),
            ("^#", o!("^#", Postfix)),
            // prefix
            ("-.", o!("-.", PrefixMinus)),
            ("\\lnot", o!("\\lnot", Prefix)),
            ("¬", o!("\\lnot", Prefix)),
            ("\\neg", o!("\\lnot", Prefix)),
            ("~", o!("\\lnot", Prefix)),
            ("[]", o!("[]", Prefix)),
            ("□", o!("[]", Prefix)),
            ("<>", o!("<>", Prefix)),
            ("◇", o!("<>", Prefix)),
        ];
        let infix: &[(&str, &str)] = &[
            ("//", "//"),
            ("/\\", "\\land"),
            ("∧", "\\land"),
            ("/=", "/="),
            ("/", "/"),
            ("\\/", "\\lor"),
            ("∨", "\\lor"),
            ("\\approx", "\\approx"),
            ("\\asymp", "\\asymp"),
            ("\\bigcirc", "\\bigcirc"),
            ("\\bullet", "\\bullet"),
            ("\\cap", "\\intersect"),
            ("\\cdot", "\\cdot"),
            ("\\circ", "\\o"),
            ("\\cong", "\\cong"),
            ("\\cup", "\\union"),
            ("\\div", "\\div"),
            ("\\doteq", "\\doteq"),
            ("\\equiv", "\\equiv"),
            ("\\geq", "\\geq"),
            ("\\gg", "\\gg"),
            ("\\in", "\\in"),
            ("∈", "\\in"),
            ("\\intersect", "\\intersect"),
            ("\\union", "\\union"),
            ("\\land", "\\land"),
            ("\\leq", "\\leq"),
            ("\\ll", "\\ll"),
            ("\\lor", "\\lor"),
            ("\\o", "\\o"),
            ("\\odot", "\\odot"),
            ("\\ominus", "\\ominus"),
            ("\\oplus", "\\oplus"),
            ("\\oslash", "\\oslash"),
            ("\\otimes", "\\otimes"),
            ("\\prec", "\\prec"),
            ("\\preceq", "\\preceq"),
            ("\\propto", "\\propto"),
            ("\\sim", "\\sim"),
            ("\\simeq", "\\simeq"),
            ("\\sqcap", "\\sqcap"),
            ("\\sqcup", "\\sqcup"),
            ("\\sqsubset", "\\sqsubset"),
            ("\\sqsupset", "\\sqsupset"),
            ("\\sqsubseteq", "\\sqsubseteq"),
            ("\\sqsupseteq", "\\sqsupseteq"),
            ("\\star", "\\star"),
            ("\\subset", "\\subset"),
            ("\\subseteq", "\\subseteq"),
            ("\\succ", "\\succ"),
            ("\\succeq", "\\succeq"),
            ("\\supset", "\\supset"),
            ("\\supseteq", "\\supseteq"),
            ("\\uplus", "\\uplus"),
            ("\\wr", "\\wr"),
            ("\\", "\\"),
            ("~>", "~>"),
            ("=>", "=>"),
            ("=<", "\\leq"),
            ("=|", "=|"),
            ("=", "="),
            ("##", "##"),
            ("#", "/="),
            ("^^", "^^"),
            ("^", "^"),
            ("--", "--"),
            ("-|", "-|"),
            ("-+->", "-+->"),
            ("-", "-"),
            ("**", "**"),
            ("*", "*"),
            ("++", "++"),
            ("+", "+"),
            ("<=>", "\\equiv"),
            ("<:", "<:"),
            ("<=", "\\leq"),
            ("<", "<"),
            (">=", "\\geq"),
            (">", ">"),
            ("...", "..."),
            ("..", ".."),
            ("||", "||"),
            ("|", "|"),
            ("|-", "|-"),
            ("|=", "|="),
            ("&&", "&&"),
            ("&", "&"),
            ("$$", "$$"),
            ("$", "$"),
            ("??", "??"),
            ("%%", "%%"),
            ("%", "%"),
            ("@@", "@@"),
            ("!!", "!!"),
            (":>", ":>"),
            (":=", ":="),
            ("::=", "::="),
            ("(+)", "\\oplus"),
            ("(-)", "\\ominus"),
            ("(.)", "\\odot"),
            ("(/)", "\\oslash"),
            ("(\\X)", "\\otimes"),
            ("\\notin", "\\notin"),
            ("≈", "\\approx"),
            ("≔", ":="),
            ("≍", "\\asymp"),
            ("◯", "\\bigcirc"),
            ("⩴", "::="),
            ("●", "\\bullet"),
            ("∩", "\\intersect"),
            ("⋅", "\\cdot"),
            ("∘", "\\o"),
            ("≅", "\\cong"),
            ("∪", "\\union"),
            ("÷", "\\div"),
            ("≐", "\\doteq"),
            ("‥", ".."),
            ("…", "..."),
            ("≡", "\\equiv"),
            ("‼", "!!"),
            ("≥", "\\geq"),
            ("≫", "\\gg"),
            ("⇔", "\\equiv"),
            ("⇒", "=>"),
            ("⫤", "=|"),
            ("↝", "~>"),
            ("≤", "\\leq"),
            ("≪", "\\ll"),
            ("⊣", "-|"),
            ("≠", "/="),
            ("∉", "\\notin"),
            ("⊙", "\\odot"),
            ("⊖", "\\ominus"),
            ("⊕", "\\oplus"),
            ("⊘", "\\oslash"),
            ("⊗", "\\otimes"),
            ("⇸", "-+->"),
            ("≺", "\\prec"),
            ("⪯", "\\preceq"),
            ("∝", "\\propto"),
            ("⁇", "??"),
            ("⊨", "|="),
            ("⊢", "|-"),
            ("∼", "\\sim"),
            ("≃", "\\simeq"),
            ("⊓", "\\sqcap"),
            ("⊔", "\\sqcup"),
            ("⊏", "\\sqsubset"),
            ("⊑", "\\sqsubseteq"),
            ("⊐", "\\sqsupset"),
            ("⊒", "\\sqsupseteq"),
            ("⋆", "\\star"),
            ("⊂", "\\subset"),
            ("⊆", "\\subseteq"),
            ("≻", "\\succ"),
            ("⪰", "\\succeq"),
            ("⊃", "\\supset"),
            ("⊇", "\\supseteq"),
            ("×", "\\times"),
            ("⊎", "\\uplus"),
            ("‖", "||"),
            ("≀", "\\wr"),
            ("\\times", "\\times"),
            ("\\X", "\\times"),
        ];
        for &(spelling, canon) in infix {
            table.push((spelling, o!(canon, Infix)));
        }
        table
    })
}

/// [`symbol_tokens`] grouped by first byte, so that each token tries only the spellings
/// that can match it
fn symbol_tokens_by_first_byte() -> &'static [Vec<(&'static str, Tk)>] {
    static BUCKETS: std::sync::OnceLock<Vec<Vec<(&'static str, Tk)>>> = std::sync::OnceLock::new();
    BUCKETS.get_or_init(|| {
        let mut buckets = vec![Vec::new(); 256];
        for &(spelling, kind) in symbol_tokens() {
            buckets[usize::from(spelling.as_bytes()[0])].push((spelling, kind));
        }
        buckets
    })
}

/// JavaCC advances the line on the next unit, treating CRLF as one break.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Previous {
    Cr,
    Lf,
    Other,
}

#[derive(Clone)]
struct Cursor<'a> {
    src: &'a str,
    pos: usize,
    /// JavaCC's `SimpleCharStream` state: the position of the last char read
    line: u32,
    column: u32,
    previous: Previous,
}

impl<'a> Cursor<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
            column: 0,
            previous: Previous::Other,
        }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    /// SANY's `UpdateLineColumn` for one UTF-16 unit
    fn update(&mut self, ch: char) {
        match (self.previous, ch) {
            (Previous::Other, _) | (Previous::Cr, '\n') => self.column += 1,
            (Previous::Lf | Previous::Cr, _) => {
                self.line += 1;
                self.column = 1;
            }
        }
        self.previous = match ch {
            '\r' => Previous::Cr,
            '\n' => Previous::Lf,
            '\t' => {
                self.column -= 1;
                self.column += 8 - (self.column % 8);
                Previous::Other
            }
            _ => Previous::Other,
        };
    }

    /// Reads one char and returns it with the (line, column) it occupies
    fn bump(&mut self) -> Option<(char, u32, u32)> {
        let ch = self.rest().chars().next()?;
        self.pos += ch.len_utf8();
        self.update(ch);
        if ch.len_utf16() == 2 {
            self.update(ch);
        }
        Some((ch, self.line, self.column))
    }

    /// Reads `len` bytes and returns the (line, column) of the first and last chars
    fn advance_bytes(&mut self, len: usize) -> ((u32, u32), (u32, u32)) {
        let target = self.pos + len;
        let mut first = None;
        let mut last = (self.line, self.column);
        while self.pos < target {
            if let Some((_, line, col)) = self.bump() {
                first.get_or_insert((line, col));
                last = (line, col);
            }
        }
        (first.unwrap_or(last), last)
    }

    /// Where the next char will be reported, for errors and the end-of-file token
    fn next_pos(&self) -> (u32, u32) {
        if self.previous != Previous::Other {
            (self.line + 1, 1)
        } else {
            (self.line, self.column + 1)
        }
    }
}

fn is_word_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

/// The length of `----` `-`* ` `* `MODULE` at the start of `s`, if it is there
fn begin_module_len(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i] == b'-' {
        i += 1;
    }
    if i < 4 {
        return None;
    }
    while i < bytes.len() && bytes[i] == b' ' {
        i += 1;
    }
    s[i..].starts_with("MODULE").then_some(i + 6)
}

/// The length of a proof-step lexeme at the start of `s` (which begins with `<`)
fn step_len(s: &str) -> Option<(usize, StepKind)> {
    let bytes = s.as_bytes();
    let mut i = 1;
    let digits_start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    let numeric = i > digits_start;
    let implicit = !numeric && i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'*');
    if implicit {
        i += 1;
    } else if !numeric {
        return None;
    }
    if i >= bytes.len() || bytes[i] != b'>' {
        return None;
    }
    i += 1;
    let after_level = i;
    // the step name: letters, digits and (for numbered steps) underscores
    let mut j = i;
    while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || (numeric && bytes[j] == b'_')) {
        j += 1;
    }
    // the dot form allows underscores even for implicit levels
    let mut k = i;
    while k < bytes.len() && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
        k += 1;
    }
    let mut best: (usize, StepKind) = (after_level, StepKind::Bare);
    if j > after_level {
        let kind = if numeric {
            StepKind::Numbered
        } else {
            StepKind::Implicit
        };
        best = (j, kind);
    }
    if k > after_level && k < bytes.len() && bytes[k] == b'.' {
        let mut d = k;
        while d < bytes.len() && bytes[d] == b'.' {
            d += 1;
        }
        if d > best.0 {
            best = (d, StepKind::Dot);
        }
    }
    // unnumbered: `*` `.`*, `-` `.`*, or `.`+
    if after_level < bytes.len() {
        let mut u = after_level;
        match bytes[u] {
            b'*' | b'-' => {
                u += 1;
                while u < bytes.len() && bytes[u] == b'.' {
                    u += 1;
                }
            }
            b'.' => {
                while u < bytes.len() && bytes[u] == b'.' {
                    u += 1;
                }
            }
            _ => {}
        }
        if u > best.0 {
            best = (u, StepKind::Unnumbered);
        }
    }
    Some(best)
}

/// The length of a string literal at the start of `s` (which begins with `"`), or the byte
/// offset of the character that makes it malformed: a line break, the character after a `\`
/// that SANY does not allow, or the end of the text
fn string_len(s: &str) -> Result<usize, usize> {
    let mut chars = s.char_indices().skip(1);
    while let Some((i, ch)) = chars.next() {
        match ch {
            '"' => return Ok(i + 1),
            '\n' | '\r' => return Err(i),
            '\\' => match chars.next() {
                Some((_, 'n' | 't' | 'r' | 'f' | '\\' | '"')) => {}
                Some((j, _)) => return Err(j),
                None => return Err(s.len()),
            },
            _ => {}
        }
    }
    Err(s.len())
}

/// The length of a `\o`, `\b` or `\h` number literal at the start of `s`
fn radix_number_len(s: &str) -> usize {
    let bytes = s.as_bytes();
    if bytes.len() < 3 || bytes[0] != b'\\' {
        return 0;
    }
    let ok: fn(u8) -> bool = match bytes[1] {
        b'o' | b'O' => |b| (b'0'..=b'7').contains(&b),
        b'b' | b'B' => |b| b == b'0' || b == b'1',
        b'h' | b'H' => |b: u8| b.is_ascii_hexdigit(),
        _ => return 0,
    };
    let mut i = 2;
    while i < bytes.len() && ok(bytes[i]) {
        i += 1;
    }
    if i > 2 { i } else { 0 }
}

/// Tokenizes the outermost module of `src`
///
/// On a lexical error the tokens before it are kept, ended by an end-of-file token at the
/// error, since SANY's lexer runs only as far as the parser asks and a syntax error before the
/// bad text is the one SANY reports
pub fn lex(src: &str) -> Lexed {
    let mut tokens = Vec::new();
    match lex_into(src, &mut tokens) {
        Ok(()) => Lexed {
            tokens,
            error: None,
        },
        Err(error) => {
            let at = tokens.last().map_or(0, |tok| tok.end);
            tokens.push(Token {
                kind: Tk::Eof,
                start: at,
                end: at,
                begin_line: error.line,
                begin_col: error.col,
                end_line: error.line,
                end_col: error.col,
            });
            Lexed {
                tokens,
                error: Some(error),
            }
        }
    }
}

fn lex_into(src: &str, tokens: &mut Vec<Token>) -> Result<(), LexError> {
    let mut cur = Cursor::new(src);

    // default mode: skip to the first `---- MODULE`
    loop {
        if cur.pos >= src.len() {
            return Err(LexError {
                line: cur.next_pos().0,
                col: cur.next_pos().1,
                message: "no module found: missing `---- MODULE` line".to_owned(),
            });
        }
        if let Some(len) = begin_module_len(cur.rest()) {
            push(tokens, &mut cur, len, Tk::BeginModule);
            break;
        }
        cur.bump();
    }

    let table = symbol_tokens_by_first_byte();
    let mut depth = 1u32;
    loop {
        skip_trivia(&mut cur)?;
        let rest = cur.rest();
        let Some(first) = rest.chars().next() else {
            tokens.push(eof(&cur));
            return Ok(());
        };

        // candidates: (length, kind); the first longest wins
        let mut best: Option<(usize, Tk)> = None;
        let mut offer = |len: usize, kind: Tk| {
            if len > 0 && best.is_none_or(|(blen, _)| len > blen) {
                best = Some((len, kind));
            }
        };

        if first == '-' || first == '=' {
            if let Some(len) = begin_module_len(rest) {
                offer(len, Tk::BeginModule);
            }
            let run = rest.bytes().take_while(|&b| b == first as u8).count();
            if run >= 4 {
                offer(
                    run,
                    if first == '-' {
                        Tk::Separator
                    } else {
                        Tk::EndModule
                    },
                );
            }
        }
        if first.is_ascii_alphanumeric() || first == '_' {
            let word_len = rest
                .bytes()
                .take_while(|&b| is_word_char(b as char))
                .count();
            let word = &rest[..word_len];
            if word.starts_with("WF_") {
                offer(3, Tk::Kw(Kw::Wf));
            } else if word.starts_with("SF_") {
                offer(3, Tk::Kw(Kw::Sf));
            } else if word.bytes().any(|b| b.is_ascii_alphabetic()) {
                let kind = WORD_OPS
                    .iter()
                    .find(|(w, _)| *w == word)
                    .map(|&(_, canon)| Tk::Op {
                        canon,
                        class: OpClass::Prefix,
                    })
                    .or_else(|| {
                        KEYWORDS
                            .iter()
                            .find(|(w, _)| *w == word)
                            .map(|&(_, kw)| Tk::Kw(kw))
                    })
                    .unwrap_or(Tk::Ident);
                offer(word_len, kind);
            } else if first.is_ascii_digit() {
                let digits = word.bytes().take_while(u8::is_ascii_digit).count();
                offer(digits, Tk::Number);
            } else {
                offer(1, Tk::Us);
            }
        } else if first == '"' {
            match string_len(rest) {
                Ok(len) => offer(len, Tk::Str),
                Err(bad) => {
                    // JavaCC reports the position of the first character no token can take,
                    // tab stops applied, after which it reads once more; when that read hits
                    // the end of the text, it moves one column right, or to column 0 of the
                    // next line after a line break
                    let mut at = cur.clone();
                    while at.pos <= cur.pos + bad && at.bump().is_some() {}
                    let (line, col) = if at.pos < src.len() {
                        (at.line, at.column)
                    } else if at.previous != Previous::Other {
                        (at.line + 1, 0)
                    } else {
                        (at.line, at.column + 1)
                    };
                    return Err(LexError {
                        line,
                        col,
                        message: "malformed or unterminated string".to_owned(),
                    });
                }
            }
        } else if first == '@' {
            offer(1, Tk::Ident);
        } else if matches!(first, 'ℕ' | 'ℤ' | 'ℝ') {
            offer(first.len_utf8(), Tk::Ident);
        }
        if first == '\\' {
            offer(radix_number_len(rest), Tk::Number);
        }
        if first == '<'
            && let Some((len, kind)) = step_len(rest)
        {
            offer(len, Tk::Step(kind));
        }
        for &(spelling, kind) in &table[usize::from(rest.as_bytes()[0])] {
            if rest.starts_with(spelling) {
                offer(spelling.len(), kind);
            }
        }

        let Some((len, kind)) = best else {
            return Err(LexError {
                line: cur.next_pos().0,
                col: cur.next_pos().1,
                message: format!("lexical error: unexpected character {first:?}"),
            });
        };
        push(tokens, &mut cur, len, kind);
        match kind {
            Tk::BeginModule => depth += 1,
            Tk::EndModule => {
                depth -= 1;
                if depth == 0 {
                    tokens.push(eof(&cur));
                    return Ok(());
                }
            }
            _ => {}
        }
    }
}

fn eof(cur: &Cursor<'_>) -> Token {
    let (line, col) = cur.next_pos();
    Token {
        kind: Tk::Eof,
        start: cur.pos as u32,
        end: cur.pos as u32,
        begin_line: line,
        begin_col: col,
        end_line: line,
        end_col: col,
    }
}

fn push(tokens: &mut Vec<Token>, cur: &mut Cursor<'_>, len: usize, kind: Tk) {
    let start = cur.pos;
    let (begin, (end_line, end_col)) = cur.advance_bytes(len);
    tokens.push(Token {
        kind,
        start: start as u32,
        end: cur.pos as u32,
        begin_line: begin.0,
        begin_col: begin.1,
        end_line,
        end_col,
    });
}

/// Skips whitespace and comments; an unterminated block comment is a lexical error
fn skip_trivia(cur: &mut Cursor<'_>) -> Result<(), LexError> {
    loop {
        let rest = cur.rest();
        if rest.starts_with([' ', '\t', '\n', '\r']) {
            cur.bump();
        } else if rest.starts_with("(*") {
            let (line, col) = cur.next_pos();
            cur.advance_bytes(2);
            let mut depth = 1u32;
            while depth > 0 {
                let rest = cur.rest();
                if rest.is_empty() {
                    return Err(LexError {
                        line,
                        col,
                        message: "EOF reached, possibly open comment".to_owned(),
                    });
                }
                if rest.starts_with("(*") {
                    depth += 1;
                    cur.advance_bytes(2);
                } else if rest.starts_with("*)") {
                    depth -= 1;
                    cur.advance_bytes(2);
                } else {
                    cur.bump();
                }
            }
        } else if rest.starts_with("\\*") {
            let (line, col) = cur.next_pos();
            cur.advance_bytes(2);
            loop {
                match cur.bump() {
                    Some(('\n' | '\r', _, _)) => break,
                    Some(_) => {}
                    None => {
                        return Err(LexError {
                            line,
                            col,
                            message: "EOF reached inside an end-of-line comment".to_owned(),
                        });
                    }
                }
            }
        } else {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<(Tk, String)> {
        let lexed = lex(src);
        assert_eq!(lexed.error, None);
        lexed
            .tokens
            .iter()
            .map(|t| (t.kind, t.text(src).to_owned()))
            .collect()
    }

    #[test]
    fn splits_fairness_prefix_and_keeps_identifiers() {
        let src = "---- MODULE M ----\nA == WF_vars(Next) /\\ WFoo /\\ W_x\n====\n";
        let toks = kinds(src);
        let texts: Vec<&str> = toks.iter().map(|(_, s)| s.as_str()).collect();
        assert_eq!(
            texts,
            [
                "---- MODULE",
                "M",
                "----",
                "A",
                "==",
                "WF_",
                "vars",
                "(",
                "Next",
                ")",
                "/\\",
                "WFoo",
                "/\\",
                "W_x",
                "====",
                ""
            ]
        );
        assert_eq!(toks[5].0, Tk::Kw(Kw::Wf));
        assert_eq!(toks[11].0, Tk::Ident);
    }

    #[test]
    fn columns_follow_tab_stops_and_comments_nest() {
        let src = "---- MODULE M ----\n(* a (* b *) c *)\n\tx \\* tail\n====";
        let lexed = lex(src);
        let x = lexed.tokens[3];
        assert_eq!(x.text(src), "x");
        assert_eq!((x.begin_line, x.begin_col), (3, 9));
    }

    #[test]
    fn mixed_line_breaks_advance_once_per_crlf() {
        let src = "---- MODULE M ----\r\nA\rB\nC\r\r\n\tD\n====";
        let lexed = lex(src);
        assert_eq!(lexed.error, None);
        let positions: Vec<_> = lexed.tokens[3..7]
            .iter()
            .map(|t| (t.text(src), t.begin_line, t.begin_col))
            .collect();
        assert_eq!(
            positions,
            [("A", 2, 1), ("B", 3, 1), ("C", 4, 1), ("D", 6, 9)]
        );
    }

    #[test]
    fn steps_numbers_and_ops() {
        let src = "---- MODULE M ----\n<1>2. \\b101 <<a>>_v [][x]_y 1..2 \\in ∈ <=>\n====";
        let toks = kinds(src);
        let got: Vec<(Tk, &str)> = toks[3..12].iter().map(|(k, s)| (*k, s.as_str())).collect();
        assert_eq!(got[0], (Tk::Step(StepKind::Dot), "<1>2."));
        assert_eq!(got[1], (Tk::Number, "\\b101"));
        assert_eq!(got[2], (Tk::Lab, "<<"));
        assert_eq!(got[4], (Tk::ArAb, ">>_"));
        assert_eq!(got[6].1, "[]");
        assert!(got[6].0.is_op("[]"));
    }
}
