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

use super::Stmt;
use super::temp::{self, Temp};
use std::collections::HashSet;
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
    /// Code staged as text, whose temps are its tokens
    Raw(Box<str>),
    /// A short-circuit search with the first bound varying fastest
    Loop {
        search: Box<QuantLoop>,
        bytes: usize,
    },
}

/// One bounded cursor, active only at members of its set
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Cursor {
    pub index: String,
    pub end: StageExpr,
    pub present: StageExpr,
}

/// A value search stops on a decision, an action counts every successful branch
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum QuantUse {
    Predicate(bool),
    Branches(bool),
}

/// A search whose first failed check returns its own result code
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QuantLoop {
    pub(super) mode: QuantUse,
    pub(super) open: StageExpr,
    pub(super) cursors: Vec<Cursor>,
    pub(super) statements: Vec<Stmt>,
    pub(super) checks: Vec<StageExpr>,
    pub(super) answer: StageExpr,
}

impl fmt::Display for QuantLoop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (QuantUse::Predicate(all) | QuantUse::Branches(all)) = self.mode;
        let init = u64::from(all);
        write!(f, "{{ let mut qr: u64 = {init}u64; if {} {{ ", self.open)?;
        for Cursor {
            index,
            end,
            present,
        } in self.cursors.iter().rev()
        {
            write!(
                f,
                "let mut {index}: u64 = 0u64; while {index} < {end} {{ if {present} {{ "
            )?;
        }
        for stmt in &self.statements {
            write!(f, "{stmt} ")?;
        }
        // the first failed check leaves the inner loop and stops all outer cursors
        for (i, ok) in self.checks.iter().enumerate() {
            write!(f, "if !({ok}) {{ qr = {}u64; break; }} ", i + 2)?;
        }
        if self.mode == QuantUse::Branches(false) {
            write!(f, "if {} {{ qr = qr.wrapping_add(1u64); }}", self.answer)?;
        } else {
            write!(
                f,
                "if ({}) != {all} {{ qr = {}u64; }}",
                self.answer,
                u64::from(!all)
            )?;
        }
        for Cursor { index, .. } in &self.cursors {
            f.write_str(" } ")?;
            if self.mode != QuantUse::Branches(false) {
                write!(f, "if qr != {init}u64 {{ break; }} ")?;
            }
            write!(f, "{index} = {index}.wrapping_add(1u64); }}")?;
        }
        f.write_str(" } qr }")
    }
}

impl StageExpr {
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

    pub(super) fn quant(search: QuantLoop) -> Self {
        let mut deps = Vec::new();
        // local definitions never escape the search or alias a surrounding temp
        let mut seen: HashSet<_> = search.statements.iter().map(Stmt::name).collect();
        let parts = search
            .cursors
            .iter()
            .rev()
            .flat_map(|c| [&c.end, &c.present]);
        for part in std::iter::once(&search.open)
            .chain(parts)
            .chain(search.statements.iter().map(Stmt::expr))
            .chain(&search.checks)
            .chain([&search.answer])
        {
            for &t in part.deps() {
                if seen.insert(t) {
                    deps.push(t);
                }
            }
        }
        Self(Rc::new(Node {
            kind: ExprKind::Loop {
                bytes: search.to_string().len(),
                search: Box::new(search),
            },
            deps: deps.into_boxed_slice(),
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
        self.rename_with(&rename)
    }

    fn rename_with(&self, rename: &dyn Fn(Temp) -> Option<Temp>) -> Self {
        if !self.deps().iter().any(|&t| rename(t).is_some()) {
            return self.clone();
        }
        match self.kind() {
            ExprKind::Temp(t) => Self::temp(rename(*t).unwrap_or(*t)),
            ExprKind::Loop { search: q, .. } => Self::quant(QuantLoop {
                mode: q.mode,
                open: q.open.rename_with(rename),
                cursors: q
                    .cursors
                    .iter()
                    .map(|c| Cursor {
                        index: c.index.clone(),
                        end: c.end.rename_with(rename),
                        present: c.present.rename_with(rename),
                    })
                    .collect(),
                statements: q
                    .statements
                    .iter()
                    .map(|s| Stmt {
                        expr: s.expr.rename_with(rename),
                        ..s.clone()
                    })
                    .collect(),
                checks: q.checks.iter().map(|ok| ok.rename_with(rename)).collect(),
                answer: q.answer.rename_with(rename),
            }),
            ExprKind::Raw(code) => Self::raw(temp::rename(code, rename)),
        }
    }

    /// The rendered code's length in bytes
    pub fn len(&self) -> usize {
        match self.kind() {
            ExprKind::Temp(t) => temp_len(*t),
            ExprKind::Raw(code) => code.len(),
            ExprKind::Loop { bytes, .. } => *bytes,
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
            ExprKind::Temp(t) => write!(f, "{t}"),
            ExprKind::Raw(code) => f.write_str(code),
            ExprKind::Loop { search, .. } => write!(f, "{search}"),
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
