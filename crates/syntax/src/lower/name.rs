//! The names of the lowered tree: how a qualified name divides, and the occurrence, origin and
//! written spelling each name keeps through a rewrite

use std::borrow::Borrow;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::atomic::{AtomicU64, Ordering};

/// A lowered name as the instance path that qualifies it and the operator it names: `I!J!Op`
/// is the path `I`, `J` and the operator `Op`. An instance name is an identifier, so a path
/// segment is the identifier before a `!` and the operator is what remains, an operator
/// symbol holding `!` included: `I!!!` is `!!` through `I`, and `!!` is unqualified
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QualifiedName<'a> {
    name: &'a str,
    terminal: usize,
}

impl<'a> QualifiedName<'a> {
    /// The path and operator of `name`
    pub fn parse(name: &'a str) -> Self {
        let mut terminal = 0;
        loop {
            let rest = &name[terminal..];
            let ident = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            match rest[ident..].strip_prefix('!') {
                Some(after) if ident > 0 && !after.is_empty() => terminal += ident + 1,
                _ => break,
            }
        }
        QualifiedName { name, terminal }
    }

    /// The operator it names
    pub fn terminal(&self) -> &'a str {
        &self.name[self.terminal..]
    }

    /// The instance names that qualify it, outermost first
    pub fn path(&self) -> impl Iterator<Item = &'a str> + use<'a> {
        let prefix = &self.name[..self.terminal];
        prefix.split_terminator('!')
    }

    /// Whether an instance path qualifies it
    pub fn is_qualified(&self) -> bool {
        self.terminal > 0
    }

    /// The same path naming the operator `terminal`
    pub fn with_terminal(&self, terminal: &str) -> String {
        format!("{}{terminal}", &self.name[..self.terminal])
    }
}

/// A call introduced by semantic lowering, outside the user name space
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// Invoke a string override with a source fallback
    StringCallback,
    /// Evaluate the Java bag contract before the source body
    BagMethod,
    /// Evaluate a bundled Java override
    JavaOverride,
    /// Convert a bag multiplicity
    BagCount,
    /// Check operands before running a bag operation
    CheckBags,
    /// Check sequence arguments before a fold
    CheckFold,
    /// Reject a modified module with Java overrides
    ModifiedJava,
    /// Reject an inaccessible native operator
    QualifiedNative,
    /// Reject a configuration override inside a local instance
    LetCfgOverride,
}

/// Which occurrence of a name, or which ENABLED, WF or SF, a node of the lowered trees is.
/// It is given once, when the node is made, and every clone keeps it, so what a pass
/// records for the occurrence holds for a copy of the tree too; a node made anew, such as
/// a name an expansion renames, gets its own
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SiteId(u64);

impl SiteId {
    /// A site no other node made so far has
    pub fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        SiteId(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// The site an [`Ast::Temporal`] node carries, which structural equality of trees ignores
/// as it ignores a [`Name`]'s
#[derive(Clone, Copy, Debug)]
pub struct Site(SiteId);

impl Site {
    /// A site no other node made so far has
    pub fn fresh() -> Self {
        Site(SiteId::fresh())
    }

    /// Which node this is
    pub fn id(self) -> SiteId {
        self.0
    }
}

impl PartialEq for Site {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

/// How a [`Name`]'s current text relates to what TLA+ source wrote
#[derive(Clone)]
pub(super) enum Spelling {
    /// Original source text matches `Name::text`
    Own,
    /// Rewritten from this original source spelling
    Written(Box<str>),
    /// Compiler-synthesized identifier with no source spelling
    Synthetic,
}

/// Whether a [`Name`] occurrence was written outside an `INSTANCE` expansion or copied inside
/// one to name a definition of the instantiated module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// Written outside an `INSTANCE` expansion, or targeting an already-wrapped definition
    Written,
    /// Copied inside an `INSTANCE` expansion naming an unwrapped definition of that module
    Internal,
}

/// A name as one occurrence of the lowered trees writes it: its text, which equality,
/// ordering and hashing read, and the [`SiteId`] of the occurrence, which they ignore
#[derive(Clone)]
pub struct Name {
    text: String,
    site: SiteId,
    spelling: Spelling,
    origin: Origin,
    synthetic_args: u32,
}

impl Name {
    /// A new occurrence of the name `text`, written outside any `INSTANCE` expansion
    pub fn new(text: impl Into<String>) -> Self {
        Name {
            text: text.into(),
            site: SiteId::fresh(),
            spelling: Spelling::Own,
            origin: Origin::Written,
            synthetic_args: 0,
        }
    }

    /// A compiler-synthesized identifier with no original TLA+ source spelling
    pub fn synthetic(text: impl Into<String>, origin: Origin) -> Self {
        Name {
            text: text.into(),
            site: SiteId::fresh(),
            spelling: Spelling::Synthetic,
            origin,
            synthetic_args: 0,
        }
    }

    /// This occurrence marked as compiler-synthesized while keeping its text, [`SiteId`],
    /// [`Origin`], and synthetic argument count
    pub fn as_synthetic(&self) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: Spelling::Synthetic,
            origin: self.origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// Which occurrence this is
    pub fn site(&self) -> SiteId {
        self.site
    }

    /// Whether this occurrence was written outside or copied inside an `INSTANCE` expansion
    pub fn origin(&self) -> Origin {
        self.origin
    }

    /// This occurrence with its [`Origin`] set to `origin`
    pub fn with_origin(&self, origin: Origin) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: self.spelling.clone(),
            origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// Number of leading compiler-added arguments (such as `$use` or instance parameters)
    pub fn synthetic_args(&self) -> u32 {
        self.synthetic_args
    }

    /// This occurrence with `count` additional leading synthetic arguments
    pub fn add_synthetic_args(&self, count: u32) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: self.spelling.clone(),
            origin: self.origin,
            synthetic_args: self
                .synthetic_args
                .checked_add(count)
                .expect("synthetic argument count overflow"),
        }
    }

    /// The name's text
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// The name's original written spelling before rewrites, or `None` if compiler-synthesized
    pub fn written(&self) -> Option<&str> {
        match &self.spelling {
            Spelling::Own => Some(&self.text),
            Spelling::Written(w) => Some(w),
            Spelling::Synthetic => None,
        }
    }

    fn rewritten_spelling(&self, new_text: &str) -> Spelling {
        match &self.spelling {
            Spelling::Own if new_text == self.text => Spelling::Own,
            Spelling::Own => Spelling::Written(Box::from(self.text.as_str())),
            Spelling::Written(w) => Spelling::Written(w.clone()),
            Spelling::Synthetic => Spelling::Synthetic,
        }
    }

    /// This occurrence rewritten to `text`, keeping its [`SiteId`], original written spelling,
    /// [`Origin`], and synthetic argument count
    pub fn renamed(&self, text: impl Into<String>) -> Self {
        let text = text.into();
        let spelling = self.rewritten_spelling(&text);
        Name {
            text,
            site: self.site,
            spelling,
            origin: self.origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// A fresh occurrence copying this one with text `text`, preserving its original written
    /// spelling, [`Origin`], and synthetic argument count
    pub fn copied_as(&self, text: impl Into<String>) -> Self {
        self.copied_as_origin(text, self.origin)
    }

    /// A fresh occurrence copying this one with text `text` and [`Origin`] `origin`
    pub(crate) fn copied_as_origin(&self, text: impl Into<String>, origin: Origin) -> Self {
        let text = text.into();
        let spelling = self.rewritten_spelling(&text);
        Name {
            text,
            site: SiteId::fresh(),
            spelling,
            origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// A fresh occurrence of `text` whose original written spelling was `written`
    pub fn with_written(text: impl Into<String>, written: impl Into<Box<str>>) -> Self {
        let text = text.into();
        let written = written.into();
        let spelling = if *written == *text {
            Spelling::Own
        } else {
            Spelling::Written(written)
        };
        Name {
            text,
            site: SiteId::fresh(),
            spelling,
            origin: Origin::Written,
            synthetic_args: 0,
        }
    }

    /// The name's text, owned
    pub fn into_string(self) -> String {
        self.text
    }
}

impl Deref for Name {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

impl Borrow<str> for Name {
    fn borrow(&self) -> &str {
        &self.text
    }
}

impl AsRef<str> for Name {
    fn as_ref(&self) -> &str {
        &self.text
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for Name {}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.text.cmp(&other.text)
    }
}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.text == other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        self.text == *other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        self.text == *other
    }
}

impl PartialEq<Name> for str {
    fn eq(&self, other: &Name) -> bool {
        self == other.text
    }
}

impl PartialEq<Name> for &str {
    fn eq(&self, other: &Name) -> bool {
        *self == other.text
    }
}

impl PartialEq<Name> for String {
    fn eq(&self, other: &Name) -> bool {
        *self == other.text
    }
}

impl From<String> for Name {
    fn from(text: String) -> Self {
        Name::new(text)
    }
}

impl From<&str> for Name {
    fn from(text: &str) -> Self {
        Name::new(text)
    }
}

impl From<&String> for Name {
    fn from(text: &String) -> Self {
        Name::new(text.as_str())
    }
}

impl From<Name> for String {
    fn from(name: Name) -> Self {
        name.text
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.text, f)
    }
}
