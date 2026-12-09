//! Tokens of the TLA+ expressions inside an algorithm, and the source positions they map back to
//! (pcal.trans's `TLAToken`, `Region` and `PCalLocation`)

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

/// A 0-based line and column of the algorithm's text (`PCalLocation`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PCalLocation {
    pub line: i32,
    pub column: i32,
}

impl PCalLocation {
    pub fn new(line: i32, column: i32) -> Self {
        Self { line, column }
    }
}

impl fmt::Display for PCalLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.line, self.column)
    }
}

/// The source text a token or statement came from (`Region`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Region {
    pub begin: PCalLocation,
    pub end: PCalLocation,
}

impl Region {
    pub fn new(begin: PCalLocation, end: PCalLocation) -> Self {
        Self { begin, end }
    }

    /// The region `width` columns wide starting at `line`, `bcol`
    pub fn on_line(line: i32, bcol: i32, width: i32) -> Self {
        Self {
            begin: PCalLocation::new(line, bcol),
            end: PCalLocation::new(line, bcol + width),
        }
    }
}

impl fmt::Display for Region {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}-{}]", self.begin, self.end)
    }
}

/// A token's lexical class (`TLAToken.type`); `None` is the 0 that `DefaultVarInit` and the
/// no-argument constructor leave
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TokenType {
    #[default]
    None,
    Builtin,
    Number,
    String,
    Ident,
    Added,
}

impl TokenType {
    /// The name `TLAToken.toString` prints, empty for the types it has no case for
    pub fn java_name(self) -> &'static str {
        match self {
            TokenType::Builtin => "BUILTIN",
            TokenType::Number => "NUMBER",
            TokenType::String => "STRING",
            TokenType::Ident => "IDENT",
            TokenType::None | TokenType::Added => "",
        }
    }
}

/// One token of a TLA+ expression (`TLAToken`). A string token holds its text without the quotes
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TLAToken {
    pub string: String,
    pub column: i32,
    pub ty: TokenType,
    pub source: Option<Region>,
    /// The locations of the macro parameters this token was substituted for, outermost last
    pub begin_subst: Vec<PCalLocation>,
    pub end_subst: Vec<PCalLocation>,
    pub is_appended: bool,
}

impl TLAToken {
    /// `new TLAToken(str, col, typ)`: a token with no source
    pub fn new(string: impl Into<String>, column: i32, ty: TokenType) -> Self {
        Self {
            string: string.into(),
            column,
            ty,
            ..Self::default()
        }
    }

    /// `new TLAToken(str, col, typ, line)`: a token whose source is its own text on `line`
    pub fn on_line(string: impl Into<String>, column: i32, ty: TokenType, line: i32) -> Self {
        let string = string.into();
        let width = jlen(&string);
        Self {
            source: Some(Region::on_line(line, column, width)),
            string,
            column,
            ty,
            ..Self::default()
        }
    }

    /// `new TLAToken(str, col, typ, src)`
    pub fn with_source(
        string: impl Into<String>,
        column: i32,
        ty: TokenType,
        source: Option<Region>,
    ) -> Self {
        Self {
            string: string.into(),
            column,
            ty,
            source,
            ..Self::default()
        }
    }

    /// `new TLAToken(str, col, typ, true)`: a token the translator appended to another
    pub fn appended(string: impl Into<String>, column: i32, ty: TokenType) -> Self {
        Self {
            string: string.into(),
            column,
            ty,
            is_appended: true,
            ..Self::default()
        }
    }

    /// The columns the token takes when printed: a string token's quotes count
    pub fn width(&self) -> i32 {
        if self.ty == TokenType::String {
            jlen(&self.string) + 2
        } else {
            jlen(&self.string)
        }
    }
}

impl fmt::Display for TLAToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let source = match &self.source {
            Some(r) => r.to_string(),
            None => "null".to_string(),
        };
        write!(
            f,
            "[str |-> \"{}\", type |-> {}, col |-> {}, source |->{}, beginSub |-> {}, endSub |-> {}]",
            self.string,
            self.ty.java_name(),
            self.column,
            source,
            java_vec(&self.begin_subst),
            java_vec(&self.end_subst)
        )
    }
}

/// A shared, mutable token: an expression's anchors point at tokens of its own lines, as
/// pcal.trans's object references do, so a column moved on a line moves the anchor too
pub type TokRef = Rc<RefCell<TLAToken>>;

/// Wraps a token for an expression's lines
pub fn tok_ref(tok: TLAToken) -> TokRef {
    Rc::new(RefCell::new(tok))
}

/// A string's length as Java counts it (UTF-16 code units)
pub fn jlen(s: &str) -> i32 {
    s.encode_utf16().count() as i32
}

/// `java.util.Vector.toString`: `[a, b]`
pub fn java_vec<T: fmt::Display>(items: &[T]) -> String {
    let parts: Vec<String> = items.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

/// A (line, index) pair, as pcal.trans's `IntPair` locates a token or a character
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IntPair {
    pub one: usize,
    pub two: usize,
}

impl IntPair {
    pub fn new(one: usize, two: usize) -> Self {
        Self { one, two }
    }
}
