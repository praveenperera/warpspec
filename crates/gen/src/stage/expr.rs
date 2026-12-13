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
//! Scalar fragments enter through [`StageExpr::raw`], which records their operations or
//! keeps opaque blocks for Rust only. Runtime operations own their operands and derive
//! both their dependencies and their Rust spelling from those operands.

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
    /// Scalar instructions with their original staging spelling for byte-stable emission
    Scalar(Box<str>, Box<[super::scalar::Op]>),
}

/// Runtime operations recorded before their operands are rendered
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeOp {
    /// Membership in disjoint inclusive ranges of enum codes
    Match {
        index: StageExpr,
        ranges: Vec<(usize, usize)>,
    },
    BitMember {
        index: StageExpr,
        words: Vec<(StageExpr, u64)>,
    },
    SparseBuild {
        cap: usize,
        keys: Vec<StageExpr>,
        guards: Vec<StageExpr>,
    },
    SparseKeep {
        keys: Vec<StageExpr>,
        guards: Vec<StageExpr>,
    },
    Call {
        op: warpspec_lir::ir::ArenaFn,
        args: Vec<StageExpr>,
        guard: Option<StageExpr>,
    },
    Quantify {
        all: bool,
        domain: StageExpr,
        elem: Temp,
        body: Vec<super::Stmt>,
        checks: Vec<(StageExpr, usize)>,
        flags: usize,
        predicate: StageExpr,
    },
}

impl RuntimeOp {
    fn dependencies(&self) -> Box<[Temp]> {
        let mut deps = Vec::new();
        let mut add = |xs: &[Temp]| {
            for &t in xs {
                if !deps.contains(&t) {
                    deps.push(t);
                }
            }
        };
        match self {
            Self::Match { index, .. } => add(index.deps()),
            Self::BitMember { index, words } => {
                if words.len() != 1 {
                    add(index.deps());
                }
                for (word, _) in words {
                    add(word.deps());
                }
                add(index.deps());
            }
            Self::SparseBuild { keys, guards, .. } | Self::SparseKeep { keys, guards } => {
                for x in keys.iter().chain(guards) {
                    add(x.deps());
                }
            }
            Self::Call { args, guard, .. } => {
                for x in guard.iter().chain(args) {
                    add(x.deps());
                }
            }
            Self::Quantify {
                domain,
                elem,
                body,
                checks,
                predicate,
                ..
            } => {
                add(domain.deps());
                add(&[*elem]);
                for st in body {
                    add(&[st.name()]);
                    add(st.deps());
                }
                for (check, _) in checks {
                    add(check.deps());
                }
                add(predicate.deps());
            }
        }
        deps.into()
    }

    fn render(&self) -> String {
        let list = |xs: &[StageExpr]| {
            xs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        };
        match self {
            Self::Match { index, ranges } => {
                let pats = ranges
                    .iter()
                    .map(|(lo, hi)| {
                        if lo == hi {
                            lo.to_string()
                        } else {
                            format!("{lo}..={hi}")
                        }
                    })
                    .collect::<Vec<_>>();
                format!("matches!({index}, {})", pats.join(" | "))
            }
            Self::BitMember {
                index: c,
                words: ws,
            } => {
                let word = if let [(x, m)] = ws.as_slice() {
                    format!("({x} & {m:#x}u64)")
                } else {
                    let arms = ws
                        .iter()
                        .enumerate()
                        .map(|(k, (code, m))| format!("{k} => {code} & {m:#x}u64,"))
                        .collect::<Vec<_>>();
                    format!("(match {c} >> 6 {{ {} _ => 0u64 }})", arms.join(" "))
                };
                format!("({word} >> ({c} & 63)) & 1 != 0")
            }
            Self::SparseBuild { cap, keys, guards } => format!(
                "sp_build_{cap}_{}([{}], [{}])",
                keys.len(),
                list(keys),
                list(guards)
            ),
            Self::SparseKeep { keys, guards } => format!(
                "sp_keep_{}([{}], [{}])",
                keys.len(),
                list(keys),
                list(guards)
            ),
            Self::Call { op, args, guard } => {
                use warpspec_lir::ir::{Int, Ty};
                let ty = op.sig().1;
                let unread = match ty.tuple().and_then(|xs| xs.first()) {
                    Some(Ty::Bool) => "false",
                    Some(Ty::Int(Int::U32)) => "gm::boolean(arena(), false)",
                    _ => "Default::default()",
                };
                arena_call(op.name(), &list(args), guard.as_ref(), unread)
            }
            Self::Quantify {
                all,
                domain,
                elem,
                body,
                checks,
                flags,
                predicate,
            } => {
                let mut stmts = super::Stmt::join_rendered(body);
                let mut checks = checks.as_slice();
                while let Some((_, k)) = checks.first() {
                    let n = checks.iter().take_while(|(_, i)| i == k).count();
                    let cs = checks[..n]
                        .iter()
                        .map(|(c, _)| format!("({c})"))
                        .collect::<Vec<_>>()
                        .join(" && ");
                    stmts.push_str(&format!(" if !({cs}) {{ ok{k} = false; break; }}"));
                    checks = &checks[n..];
                }
                let step = if *all {
                    format!("if !({predicate}) {{ acc = false; break; }}")
                } else {
                    format!("if {predicate} {{ acc = true; break; }}")
                };
                let flags = (0..*flags).map(|k| format!("ok{k}")).collect::<Vec<_>>();
                let init = flags
                    .iter()
                    .map(|f| format!("let mut {f} = true;"))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!(
                    "{{ let (ms, okm) = gm::members(arena(), {domain}); let mut acc = {all}; {init} for (it{}, &{elem}) in ms.iter().enumerate() {{ {stmts} {step} }} let (r, okr) = (acc, true); (r, okm, okr, {}) }}",
                    elem.0,
                    flags.join(", ")
                )
            }
        }
    }

    fn renamed(&self, f: &dyn Fn(Temp) -> Option<Temp>) -> Self {
        let mut op = self.clone();
        let rename = |x: &mut StageExpr| *x = x.rename(f);
        match &mut op {
            Self::Match { index, .. } => rename(index),
            Self::BitMember { index, words } => {
                rename(index);
                for (x, _) in words {
                    rename(x)
                }
            }
            Self::SparseBuild { keys, guards, .. } | Self::SparseKeep { keys, guards } => {
                keys.iter_mut().chain(guards).for_each(rename)
            }
            Self::Call { args, guard, .. } => args.iter_mut().chain(guard).for_each(rename),
            Self::Quantify {
                domain,
                elem,
                body,
                checks,
                predicate,
                ..
            } => {
                rename(domain);
                rename(predicate);
                *elem = f(*elem).unwrap_or(*elem);
                for st in body {
                    st.name = f(st.name).unwrap_or(st.name);
                    rename(&mut st.expr)
                }
                for (c, _) in checks {
                    rename(c)
                }
            }
        }
        op
    }
}

pub(super) fn arena_call(
    name: &str,
    args: &str,
    guard: Option<&StageExpr>,
    unread: &str,
) -> String {
    let call = format!("gm::{name}(arena(), {args})");
    match guard {
        None => call,
        Some(g) => format!("if {g} {{ {call} }} else {{ ({unread}, true) }}"),
    }
}

/// State read by a staged leaf
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StateSource {
    Current,
    Next,
}

impl StageExpr {
    pub(super) fn runtime(op: RuntimeOp) -> Self {
        let code = op.render();
        let deps = op.dependencies();
        Self(Rc::new(Node {
            kind: ExprKind::Runtime(Box::new(op), code.into()),
            deps,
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
        let deps = dependencies(&code);
        let kind = match super::scalar::parse(&code) {
            Some(ops) => ExprKind::Scalar(code.into(), ops),
            None => ExprKind::Raw(code.into()),
        };
        Self(Rc::new(Node { kind, deps }))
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
        self.rename(&rename)
    }
    fn rename(&self, rename: &dyn Fn(Temp) -> Option<Temp>) -> Self {
        if !self.deps().iter().any(|&t| rename(t).is_some()) {
            return self.clone();
        }
        match self.kind() {
            ExprKind::Read { .. } => self.clone(),
            ExprKind::Temp(t) => Self::temp(rename(*t).unwrap_or(*t)),
            ExprKind::Runtime(op, _) => Self::runtime(op.renamed(rename)),
            ExprKind::Scalar(code, _) | ExprKind::Raw(code) => {
                Self::raw(temp::rename(code, rename))
            }
        }
    }

    /// The rendered code's length in bytes, without rendering it
    pub fn len(&self) -> usize {
        match self.kind() {
            ExprKind::Read { .. } => self.to_string().len(),
            ExprKind::Temp(t) => temp_len(*t),
            ExprKind::Scalar(code, _) | ExprKind::Runtime(_, code) | ExprKind::Raw(code) => {
                code.len()
            }
        }
    }

    /// Whether the rendered code is empty
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

fn dependencies(code: &str) -> Box<[Temp]> {
    let mut deps = vec![];
    for (_, t) in temp::refs(code) {
        if !deps.contains(&t) {
            deps.push(t)
        }
    }
    deps.into()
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
            ExprKind::Scalar(code, _) | ExprKind::Runtime(_, code) | ExprKind::Raw(code) => {
                f.write_str(code)
            }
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
    fn renamed_arena_operands_keep_their_types() {
        use warpspec_lir::ir::ArenaFn;
        let a = Temp(4);
        let b = Temp(7);
        let e = StageExpr::runtime(RuntimeOp::Call {
            op: ArenaFn::Eq,
            args: vec![StageExpr::raw(format!("{a}.0")), StageExpr::temp(b)],
            guard: Some(StageExpr::raw(format!("{a}.1"))),
        });
        let renamed = e.renamed(|t| (t == a).then_some(Temp(1)));
        assert_eq!(renamed.deps(), [Temp(1), b]);
        assert_eq!(
            temp::spell(&renamed.to_string()),
            "if v1.1 { gm::eq(arena(), v1.0, v7) } else { (false, true) }"
        );
        let ExprKind::Runtime(op, _) = renamed.kind() else {
            panic!()
        };
        assert!(
            matches!(&**op, RuntimeOp::Call {args,..} if matches!(args[0].kind(), ExprKind::Scalar(..)))
        );
    }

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
