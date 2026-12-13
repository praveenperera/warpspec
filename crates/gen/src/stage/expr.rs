//! Staged expressions
//!
//! A staged expression is the right-hand side of a statement the stager binds to a temp. It
//! is staged once and emitted into several functions (`enabled`, `build`, `fault`, a pruned
//! successor's checks, the trace module), so it names no function and no Rust local: only
//! temps, by their [`Temp`] tokens. Each node is shared behind an `Rc`, so cloning a context
//! on every fork copies no code, and it carries the temps it reads, computed once when it is
//! built, so the dataflow queries over statements (which statements a root needs, which
//! values a guard reads) never scan code text.
//!
//! Most staging still composes code as text. Such code enters as [`ExprKind::Raw`], whose
//! temps are its tokens (`temp::refs`), the one place they are read from text. A node of
//! another kind is built from typed parts and renders the same bytes the text it replaces
//! would, so a conversion changes no generated model.

use super::temp::{self, Temp};
use std::fmt;
use std::rc::Rc;

/// A staged expression, cheap to clone and compared by its code
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct StageExpr(Rc<Node>);

#[derive(PartialEq, Eq, Hash)]
struct Node {
    kind: ExprKind,
    /// The temps the expression reads, each once, in the order the code first reads them
    deps: Box<[Temp]>,
}

/// What a staged expression is
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprKind {
    /// A temp's value
    Temp(Temp),
    /// A packed leaf of the current state
    Read {
        source: StateSource,
        word: usize,
        off: u32,
        width: u32,
    },
    /// A runtime operation and its spelling for the Rust backend
    Runtime(Box<RuntimeOp>, Box<str>),
    /// Code staged as text, whose temps are its tokens
    Raw(Box<str>),
}

/// Runtime operations recorded before their operands are rendered
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeOp {
    BitMember {
        index: String,
        words: Vec<(String, u64)>,
    },
    SparseBuild {
        cap: usize,
        keys: Vec<String>,
        guards: Vec<String>,
    },
    SparseKeep {
        keys: Vec<String>,
        guards: Vec<String>,
    },
    Call {
        op: warpspec_lir::ir::ArenaFn,
        args: Vec<String>,
        guard: Option<String>,
    },
    Quantify {
        all: bool,
        domain: String,
        elem: Temp,
        body: Vec<super::Stmt>,
        checks: Vec<(super::Cond, usize)>,
        flags: usize,
        predicate: String,
    },
}

/// State read by a staged leaf
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StateSource {
    Current,
    Next,
}

impl StageExpr {
    pub(super) fn runtime(op: RuntimeOp, code: String) -> Self {
        let raw = Self::raw(code);
        let ExprKind::Raw(code) = raw.kind() else {
            unreachable!()
        };
        Self(Rc::new(Node {
            kind: ExprKind::Runtime(Box::new(op), code.clone()),
            deps: raw.0.deps.clone(),
        }))
    }
    pub(super) fn read(source: StateSource, p: &crate::ty::Pos) -> Self {
        Self(Rc::new(Node {
            kind: ExprKind::Read {
                source,
                word: p.w,
                off: p.off,
                width: p.width,
            },
            deps: Box::new([]),
        }))
    }
    /// Code staged as text; a lone temp token becomes that temp
    pub fn raw(code: impl Into<String>) -> Self {
        let code: String = code.into();
        if let Some(t) = Temp::of(&code) {
            return Self::temp(t);
        }
        let mut deps: Vec<Temp> = Vec::new();
        for (_, t) in temp::refs(&code) {
            if !deps.contains(&t) {
                deps.push(t);
            }
        }
        Self(Rc::new(Node {
            kind: ExprKind::Raw(code.into_boxed_str()),
            deps: deps.into_boxed_slice(),
        }))
    }

    /// A temp's value
    pub fn temp(t: Temp) -> Self {
        Self(Rc::new(Node {
            kind: ExprKind::Temp(t),
            deps: Box::new([t]),
        }))
    }

    /// What the expression is
    pub fn kind(&self) -> &ExprKind {
        &self.0.kind
    }

    /// The temps the expression reads, each once
    pub fn deps(&self) -> &[Temp] {
        &self.0.deps
    }

    /// The expression with each temp `rename` maps replaced by the temp it maps to
    pub fn renamed(&self, rename: impl Fn(Temp) -> Option<Temp>) -> Self {
        if !self.deps().iter().any(|&t| rename(t).is_some()) {
            return self.clone();
        }
        match self.kind() {
            ExprKind::Read { .. } => self.clone(),
            ExprKind::Temp(t) => Self::temp(rename(*t).unwrap_or(*t)),
            ExprKind::Runtime(_, code) | ExprKind::Raw(code) => {
                Self::raw(temp::rename(code, rename))
            }
        }
    }

    /// The rendered code's length in bytes, without rendering it
    pub fn len(&self) -> usize {
        match self.kind() {
            ExprKind::Read { .. } => self.to_string().len(),
            ExprKind::Temp(t) => temp_len(*t),
            ExprKind::Runtime(_, code) | ExprKind::Raw(code) => code.len(),
        }
    }

    /// Whether the rendered code is empty
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The byte length of a temp's token
fn temp_len(t: Temp) -> usize {
    let digits = t.0.checked_ilog10().map_or(1, |d| d as usize + 1);
    '\u{1}'.len_utf8() + digits
}

/// The staged code, with temps as their tokens, as the text it replaces spelled it
impl fmt::Display for StageExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind() {
            ExprKind::Read {
                source,
                word,
                off,
                width,
            } => {
                let src = match source {
                    StateSource::Current => "s",
                    StateSource::Next => "t",
                };
                write!(f, "({src}[{word}] >> {off}) & {:#x}", super::mask(*width))
            }
            ExprKind::Temp(t) => write!(f, "{t}"),
            ExprKind::Runtime(_, code) | ExprKind::Raw(code) => f.write_str(code),
        }
    }
}

impl fmt::Debug for StageExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text;

    #[test]
    fn raw_code_renders_its_text_and_reads_its_tokens() {
        let (a, b) = (Temp(3), Temp(12));
        let code = format!("f({a}, {}, {b}[0], {a})", text::str_lit("v3 \u{1}12"));
        let e = StageExpr::raw(code.clone());
        assert_eq!(e.to_string(), code);
        assert_eq!(e.len(), code.len());
        assert_eq!(e.deps(), [a, b]);
        let r = e.renamed(|t| (t == a).then_some(Temp(1)));
        assert_eq!(r.deps(), [Temp(1), b]);
        assert_eq!(
            temp::spell(&r.to_string()),
            r#"f(v1, "v3 \u{1}12", v12[0], v1)"#
        );
    }

    #[test]
    fn a_lone_token_is_a_temp() {
        let t = Temp(120);
        let e = StageExpr::raw(t.to_string());
        assert_eq!(e.kind(), &ExprKind::Temp(t));
        assert_eq!(e.to_string(), t.to_string());
        assert_eq!(e.len(), t.to_string().len());
        assert_eq!(e, StageExpr::temp(t));
        assert_eq!(StageExpr::temp(Temp(0)).len(), Temp(0).to_string().len());
    }
}
