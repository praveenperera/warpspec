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
//! Scalars and runtime operations own their operands and derive both their dependencies and Rust spelling from them.

use super::Stmt;
use super::temp::Temp;
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

/// A staged expression, cheap to clone and compared by its kind and dependencies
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
    /// A typed scalar tree
    Scalar(super::Root),
    /// A short-circuit search with the first bound varying fastest
    Loop {
        search: Box<QuantLoop>,
        bytes: usize,
    },
}

/// One bounded cursor, active only at members of its set
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Cursor {
    pub index: Temp,
    pub end: StageExpr,
    pub present: StageExpr,
}

/// A value search stops on a decision, an action counts every successful branch
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum QuantUse {
    Predicate(bool),
    Branches(bool),
}

/// A failed predicate check, distinct from both Boolean results
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuantFaultCode(u64);

impl QuantFaultCode {
    pub(super) fn encode(index: usize) -> crate::univ::R<Self> {
        u64::try_from(index)
            .ok()
            .and_then(|i| i.checked_add(2))
            .map(Self)
            .ok_or_else(|| crate::univ::Fault::unsupported("too many quantifier checks"))
    }

    pub(crate) fn get(self) -> u64 {
        self.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum QuantMode {
    PredicateSearch {
        all: bool,
        checks: Vec<(QuantFaultCode, StageExpr)>,
    },
    BranchCount {
        all: bool,
    },
}

impl QuantMode {
    pub(crate) fn all(&self) -> bool {
        match self {
            Self::PredicateSearch { all, .. } | Self::BranchCount { all } => *all,
        }
    }

    pub(crate) fn checks(&self) -> &[(QuantFaultCode, StageExpr)] {
        match self {
            Self::PredicateSearch { checks, .. } => checks,
            Self::BranchCount { .. } => &[],
        }
    }
}

/// A search whose first failed check returns its own result code
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QuantLoop {
    pub(crate) mode: QuantMode,
    pub(crate) open: StageExpr,
    pub(crate) cursors: Vec<Cursor>,
    pub(crate) statements: Vec<Stmt>,
    pub(crate) answer: StageExpr,
}

impl fmt::Display for QuantLoop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let all = self.mode.all();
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
        for (code, ok) in self.mode.checks() {
            write!(f, "if !({ok}) {{ qr = {}u64; break; }} ", code.get())?;
        }
        if matches!(self.mode, QuantMode::BranchCount { all: false }) {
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
            if !matches!(self.mode, QuantMode::BranchCount { all: false }) {
                write!(f, "if qr != {init}u64 {{ break; }} ")?;
            }
            write!(f, "{index} = {index}.wrapping_add(1u64); }}")?;
        }
        f.write_str(" } qr }")
    }
}

/// A collection of interned handles, in evaluation order
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Collection {
    Set(Vec<StageExpr>),
    PackedSet {
        table: usize,
        words: Vec<(usize, StageExpr, u64)>,
    },
    Seq(Vec<StageExpr>, Option<StageExpr>),
    Record(Vec<(StageExpr, StageExpr)>),
    Function(Vec<(StageExpr, StageExpr)>),
    GuardedFunction(Vec<(StageExpr, StageExpr, StageExpr)>),
    Variant(StageExpr, Vec<Vec<(StageExpr, StageExpr)>>),
}
impl Collection {
    fn entries(&self) -> Vec<&StageExpr> {
        match self {
            Self::Set(xs) => xs.iter().collect(),
            Self::PackedSet { words, .. } => words.iter().map(|(_, x, _)| x).collect(),
            Self::Seq(xs, n) => xs.iter().chain(n).collect(),
            Self::GuardedFunction(xs) => xs.iter().flat_map(|(g, k, x)| [g, k, x]).collect(),
            Self::Variant(code, arms) => std::iter::once(code)
                .chain(arms.iter().flatten().flat_map(|(k, x)| [k, x]))
                .collect(),
            Self::Record(xs) | Self::Function(xs) => xs.iter().flat_map(|(a, b)| [a, b]).collect(),
        }
    }
}

/// Runtime operations recorded before their operands are rendered
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeOp {
    Construct(Collection, Option<StageExpr>),
    IsTuple(StageExpr, usize),
    ZeroQuotient(StageExpr, String),
    /// Division by -1 on a path whose overflow check can be deferred
    NegQuotient(StageExpr),
    ZeroRemainder(StageExpr, String),
    Iteration(usize, Option<StageExpr>),
    Effect(u64, StageExpr),
    /// Results 0 and 1 are Boolean, subsequent codes identify the first failed check
    QuantRange {
        forall: bool,
        lo: StageExpr,
        hi: StageExpr,
        guard: Option<StageExpr>,
        elem: Temp,
        body: Vec<super::Stmt>,
        checks: Vec<(QuantFaultCode, StageExpr)>,
        /// A staging error leaves only a failing check
        predicate: Option<StageExpr>,
    },
    Recur {
        source: usize,
        id: usize,
        first: Vec<StageExpr>,
        body: Vec<super::Stmt>,
        failures: Vec<(StageExpr, usize)>,
        stop: StageExpr,
        next: Vec<StageExpr>,
        guard: Option<StageExpr>,
    },
    Witness {
        cursor: usize,
        levels: Vec<Vec<super::Level>>,
        body: Vec<super::Stmt>,
        tests: Vec<Vec<(StageExpr, u64)>>,
    },
    NextSubset(StageExpr, StageExpr),
    Gcd(StageExpr, StageExpr),
    Members(StageExpr),
    Elements(StageExpr),
    /// Element `k` of an `Elements` slice, the failed handle past its end
    ElementAt(StageExpr, usize),
    EnumIndex {
        table: usize,
        handle: StageExpr,
    },
    SetWord {
        table: usize,
        members: StageExpr,
        word: usize,
    },
    MemberCount(StageExpr),
    /// Member `at` of a `Members` slice, the failed handle past its end
    MemberAt(StageExpr, StageExpr),
    Wide {
        source: StateSource,
        parts: Vec<(usize, u32, u32)>,
    },
    JavaNot(StageExpr),
    Host(warpspec_lir::ir::HostFn, Vec<StageExpr>),
    Lazy(u32),
    Lookup {
        table: usize,
        code: StageExpr,
        last: Option<usize>,
    },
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
    Fold {
        fold: super::dynv::Fold,
        decode: bool,
        domain: StageExpr,
        elem: Temp,
        body: Vec<super::Stmt>,
        checks: Vec<(StageExpr, usize)>,
        flags: usize,
        value: StageExpr,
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
            Self::Wide { .. } | Self::Lazy(_) | Self::Iteration(..) | Self::Effect(..) => {}
            Self::NextSubset(x, y) | Self::Gcd(x, y) | Self::MemberAt(x, y) => {
                add(x.deps());
                add(y.deps());
            }
            Self::Elements(x)
            | Self::ElementAt(x, _)
            | Self::Members(x)
            | Self::EnumIndex { handle: x, .. }
            | Self::SetWord { members: x, .. }
            | Self::MemberCount(x)
            | Self::JavaNot(x)
            | Self::Lookup { code: x, .. } => add(x.deps()),
            Self::Host(_, xs) => {
                for x in xs {
                    add(x.deps());
                }
            }
            Self::QuantRange {
                lo,
                hi,
                guard,
                elem,
                body,
                checks,
                predicate,
                ..
            } => {
                for x in guard.iter().chain([lo, hi]) {
                    add(x.deps());
                }
                let locals: HashSet<_> =
                    body.iter().map(super::Stmt::name).chain([*elem]).collect();
                for t in body
                    .iter()
                    .flat_map(super::Stmt::deps)
                    .chain(
                        checks
                            .iter()
                            .map(|(_, ok)| ok)
                            .chain(predicate)
                            .flat_map(StageExpr::deps),
                    )
                    .filter(|t| !locals.contains(t))
                {
                    add(&[*t]);
                }
            }
            Self::Recur {
                first,
                body,
                failures,
                stop,
                next,
                guard,
                ..
            } => {
                for x in guard.iter().chain(first) {
                    add(x.deps());
                }
                for st in body {
                    add(&[st.name()]);
                    add(st.deps());
                }
                for (x, _) in failures {
                    add(x.deps());
                }
                add(stop.deps());
                for x in next {
                    add(x.deps());
                }
            }
            Self::Witness {
                levels,
                body,
                tests,
                ..
            } => {
                for st in body {
                    add(&[st.name()]);
                    add(st.deps());
                }
                for l in levels.iter().flatten() {
                    add(l.has.deps());
                    add(l.next.deps());
                }
                for (x, _) in tests.iter().flatten() {
                    add(x.deps());
                }
            }
            Self::Construct(c, g) => {
                for x in g.iter().chain(c.entries()) {
                    add(x.deps());
                }
            }
            Self::NegQuotient(x)
            | Self::ZeroQuotient(x, _)
            | Self::ZeroRemainder(x, _)
            | Self::IsTuple(x, _) => add(x.deps()),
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
            Self::Fold {
                domain,
                elem,
                body,
                checks,
                value,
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
                add(value.deps());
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
            Self::Iteration(n, outer) => match outer {
                Some(x) => format!("rt::fx_at({x}, it{n} as u64)"),
                None => format!("it{n} as u64"),
            },
            Self::Effect(id, salt) => format!("rt::fx_at({id}u64, {salt})"),
            Self::Witness {
                cursor,
                levels,
                body,
                tests,
            } => super::witness::render(
                &super::operand::Binding::Witness(*cursor).name(),
                levels,
                body,
                tests,
            ),
            Self::QuantRange {
                forall,
                lo,
                hi,
                guard,
                elem,
                body,
                checks,
                predicate,
            } => {
                let init = u64::from(*forall);
                let hit = 1 - init;
                let mut step = super::Stmt::join_rendered(body);
                for (code, ok) in checks {
                    let code = code.get();
                    step.push_str(&format!(" if !({ok}) {{ qr = {code}u64; break; }}"));
                }
                if let Some(value) = predicate {
                    step.push_str(&format!(
                        " if ({value}) != {forall} {{ qr = {hit}u64; break; }}"
                    ));
                }
                let run = format!(
                    "let mut {elem}: i64 = {lo}; let end: i64 = {hi}; loop {{ if {elem} > end {{ break; }} {step} if {elem} == end {{ break; }} {elem} = {elem}.wrapping_add(1); }}"
                );
                let run = match guard {
                    Some(g) => format!("if {g} {{ {run} }}"),
                    None => run,
                };
                format!("{{ let mut qr: u64 = {init}u64; {run} qr }}")
            }
            Self::Recur {
                source: src,
                id,
                first,
                body,
                failures,
                stop,
                next,
                guard,
            } => {
                use super::rec::{DEEP_BIT, MAX_ITERS};
                let src = super::operand::Binding::Scratch(*src).name();
                let w = first.len();
                let (fl, it) = (format!("rf{id}"), format!("ri{id}"));
                let mut flags = String::new();
                for (f, bit) in failures {
                    flags.push_str(&format!("if {f} {{ {fl} |= 1 << {bit}; }} else "));
                }
                if !flags.is_empty() {
                    flags.push_str("{} ");
                }
                let outs = (0..w)
                    .map(|i| format!("{src}[{i}]"))
                    .chain([fl.clone()])
                    .collect::<Vec<_>>()
                    .join(", ");
                let looped = format!(
                    "{{ let mut {src}: [u64; {w}] = [{first}]; let mut {fl}: u64 = 0; let mut {it}: u64 = 0; loop {{ {body} {flags}if {fl} != 0 || {stop} {{ break; }} {it} += 1; if {it} >= {MAX_ITERS} {{ {fl} |= 1 << {DEEP_BIT}; break; }} {src} = [{next}]; }} [{outs}] }}",
                    first = list(first),
                    body = super::Stmt::join_rendered(body),
                    next = list(next)
                );
                match guard {
                    Some(reach) => format!("if {reach} {looped} else {{ [0u64; {}] }}", w + 1),
                    None => looped,
                }
            }
            Self::Wide { source, parts } => {
                let src = match source {
                    StateSource::Current => "s",
                    StateSource::Next => "t",
                };
                let words = parts
                    .iter()
                    .map(|&(w, off, width)| match width {
                        64 => format!("{src}[{w}]"),
                        _ => format!("(({src}[{w}] >> {off}) & {:#x})", super::mask(width)),
                    })
                    .collect::<Vec<_>>();
                match words.as_slice() {
                    [lo, hi] => format!("({lo} as u128) | ({hi} as u128) << 64"),
                    _ => format!("[{}]", words.join(", ")),
                }
            }
            Self::NextSubset(sub, walked) => format!(
                "if {sub} == {walked} {{ 0 }} else {{ subset_next({sub}, {walked}) | (1u64 << 63) }}"
            ),
            Self::Gcd(ni, di) => format!(
                "{{ let (mut a, mut b) = (({ni}).abs(), ({di}).abs()); while b != 0 {{ let t = a % b; a = b; b = t; }} a }}"
            ),
            Self::Elements(h) => format!("gm::elems(arena(), {h})"),
            Self::ElementAt(es, k) => format!("{es}.0.get({k}).copied().unwrap_or(gm::FAILED)"),
            Self::Members(h) => format!("gm::members(arena(), {h})"),
            Self::EnumIndex { table, handle } => format!(
                "UH{table}.iter().position(|&x| x == {handle}).map_or(u64::MAX, |i| i as u64)"
            ),
            Self::SetWord {
                table,
                members,
                word,
            } => format!(
                "{{ let mut w = 0u64; let mut all = true; for &x in {members}.0 {{ match UH{table}.iter().position(|&y| y == x) {{ None => all = false, Some(i) if i / 64 == {word} => w |= 1u64 << (i % 64), _ => () }} }} (w, all) }}"
            ),
            Self::MemberCount(ms) => format!("{ms}.0.len() as u64"),
            Self::MemberAt(ms, at) => {
                format!("{ms}.0.get({at} as usize).copied().unwrap_or(gm::FAILED)")
            }
            Self::JavaNot(ns) => format!(
                "{{ let x = ({ns}) as i32; (!x & (i32::MAX >> ((x.leading_zeros() as i32 - 1) & 31))) as i64 }}"
            ),
            Self::Host(op, xs) => format!("rt::{}({})", op.name(), list(xs)),
            Self::Lazy(k) => format!("lazy{k}()"),
            Self::Lookup { table, code, last } => match last {
                None => format!("UH{table}[({code}) as usize]"),
                Some(last) => format!("UH{table}[(({code}) as usize).min({last})]"),
            },
            Self::NegQuotient(x) => {
                format!("if {x} == i64::MIN {{ 0 }} else {{ {x}.wrapping_neg() }}")
            }
            Self::ZeroQuotient(x, y) => format!(
                "if {y} == 0 {{ 0 }} else {{ {x}.div_euclid({y}) - (({y} < 0 && {x}.rem_euclid({y}) != 0) as i64) }}"
            ),
            Self::ZeroRemainder(x, y) => {
                format!("if {y} == 0 {{ 0 }} else {{ {x}.rem_euclid({y}) }}")
            }
            Self::IsTuple(h, n) => format!("gm::is_tuple(arena(), {h}, {n})"),
            Self::Construct(c, g) => {
                let pairs = |xs: &[(StageExpr, StageExpr)]| {
                    xs.iter()
                        .map(|(a, b)| format!("({a}, {b})"))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let (name, args) = match c {
                    Collection::Set(xs) => ("set_of", format!("&[{}]", list(xs))),
                    Collection::PackedSet { table, words } => {
                        let pushes: String = words.iter().map(|(base, code, mask)| format!(
                            "let mut b = ({code}) & {mask:#x}u64; while b != 0 {{ let i = b.trailing_zeros() as usize; b &= b - 1; m.push(UH{table}[{base} + i]); }} "
                        )).collect();
                        (
                            "set_of",
                            format!("&{{ let mut m: Vec<u32> = Vec::new(); {pushes}m }}"),
                        )
                    }
                    Collection::Seq(xs, None) => ("seq_of", format!("&[{}]", list(xs))),
                    Collection::Seq(xs, Some(n)) => {
                        ("seq_of", format!("&[{}][..{n} as usize]", list(xs)))
                    }
                    Collection::Record(xs) => ("rec_of", format!("&[{}]", pairs(xs))),
                    Collection::GuardedFunction(xs) => {
                        let pushes: String = xs
                            .iter()
                            .map(|(g, k, x)| format!("if {g} {{ m.push(({k}, {x})); }} "))
                            .collect();
                        (
                            "fun_of",
                            format!("&{{ let mut m: Vec<(u32, u32)> = Vec::new(); {pushes}m }}"),
                        )
                    }
                    Collection::Variant(code, arms) => {
                        let cases: String = arms
                            .iter()
                            .enumerate()
                            .map(|(i, xs)| {
                                format!("{i} => gm::rec_of(arena(), &[{}]), ", pairs(xs))
                            })
                            .collect();
                        // a failed operation leaves FALSE, as `gm` does, which every value of
                        // another kind clashes with, so a comparison on it is TLC's error
                        let call = format!(
                            "match {code} {{ {cases}_ => (gm::boolean(arena(), false), false) }}"
                        );
                        return match g {
                            None => call,
                            Some(g) => format!(
                                "if {g} {{ {call} }} else {{ (gm::boolean(arena(), false), true) }}"
                            ),
                        };
                    }
                    Collection::Function(xs) => ("fun_of", format!("&[{}]", pairs(xs))),
                };
                arena_call(name, &args, g.as_ref(), "gm::boolean(arena(), false)")
            }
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
            Self::Fold {
                fold,
                decode,
                domain,
                elem,
                body,
                checks,
                flags,
                value,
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
                use super::dynv::{Fold, Walk};
                let src = if *fold == Fold::Select {
                    "elems"
                } else {
                    "members"
                };
                let walk = if *fold == Fold::Prod(Walk::FirstThenReverse) {
                    "gm::forall_walk(ms)"
                } else {
                    "ms.iter()"
                };
                let value = if *decode {
                    let (x, op) = if matches!(fold, Fold::Prod(_) | Fold::Sum) {
                        ("i", "get_int")
                    } else {
                        ("b", "get_bool")
                    };
                    format!(
                        "{{ let ({x}, ok) = gm::{op}(arena(), {value}); if !ok {{ ok0 = false; break; }} {x} }}"
                    )
                } else {
                    value.to_string()
                };
                let (init, step, ret) = match fold {
                    Fold::All => (
                        "true",
                        format!("if !({value}) {{ acc = false; break; }}"),
                        "(acc, true)",
                    ),
                    Fold::Any => (
                        "false",
                        format!("if {value} {{ acc = true; break; }}"),
                        "(acc, true)",
                    ),
                    Fold::Choose => (
                        "u32::MAX",
                        format!("if {value} {{ acc = {elem}; break; }}"),
                        "if acc == u32::MAX { (gm::boolean(arena(), false), false) } else { (acc, true) }",
                    ),
                    Fold::Filter => (
                        "Vec::new()",
                        format!("if {value} {{ acc.push({elem}); }}"),
                        "gm::set_of(arena(), &acc)",
                    ),
                    Fold::Select => (
                        "Vec::new()",
                        format!("if {value} {{ acc.push({elem}); }}"),
                        "gm::seq_of(arena(), &acc)",
                    ),
                    Fold::Map => (
                        "Vec::new()",
                        format!("acc.push({value});"),
                        "gm::set_of(arena(), &acc)",
                    ),
                    Fold::Fun => (
                        "Vec::new()",
                        format!("acc.push(({elem}, {value}));"),
                        "gm::fun_of(arena(), &acc)",
                    ),
                    Fold::Sum => (
                        "0i64",
                        format!("acc = acc.saturating_add({value});"),
                        "(acc, true)",
                    ),
                    Fold::Prod(_) => (
                        "1i64",
                        format!("acc = acc.saturating_mul({value}); if acc == 0 {{ break; }}"),
                        "(acc, true)",
                    ),
                };
                let flags = (0..*flags).map(|k| format!("ok{k}")).collect::<Vec<_>>();
                let flag_init = flags
                    .iter()
                    .map(|f| format!("let mut {f} = true;"))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!(
                    "{{ let (ms, okm) = gm::{src}(arena(), {domain}); let mut acc = {init}; {flag_init} for (it{}, &{elem}) in {walk}.enumerate() {{ {stmts} {step} }} let (r, okr) = {ret}; (r, okm, okr, {}) }}",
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
            Self::Wide { .. } | Self::Lazy(_) | Self::Iteration(..) | Self::Effect(..) => {}
            Self::NextSubset(x, y) | Self::Gcd(x, y) | Self::MemberAt(x, y) => {
                rename(x);
                rename(y);
            }
            Self::Elements(x)
            | Self::ElementAt(x, _)
            | Self::Members(x)
            | Self::EnumIndex { handle: x, .. }
            | Self::SetWord { members: x, .. }
            | Self::MemberCount(x)
            | Self::JavaNot(x)
            | Self::Lookup { code: x, .. } => rename(x),
            Self::Host(_, xs) => xs.iter_mut().for_each(rename),
            Self::QuantRange {
                lo,
                hi,
                guard,
                elem,
                body,
                checks,
                predicate,
                ..
            } => {
                rename(lo);
                rename(hi);
                guard
                    .iter_mut()
                    .chain(checks.iter_mut().map(|(_, ok)| ok))
                    .chain(predicate)
                    .for_each(rename);
                // only captured temps trigger a rename, but any mapped local must
                // keep the same name at its definition and at each use
                *elem = f(*elem).unwrap_or(*elem);
                for st in body {
                    st.name = f(st.name).unwrap_or(st.name);
                    rename(&mut st.expr);
                }
            }
            Self::Recur {
                first,
                body,
                failures,
                stop,
                next,
                guard,
                ..
            } => {
                guard.iter_mut().chain(first).chain(next).for_each(rename);
                rename(stop);
                for (x, _) in failures {
                    rename(x);
                }
                for st in body {
                    st.name = f(st.name).unwrap_or(st.name);
                    rename(&mut st.expr);
                }
            }
            Self::Witness {
                levels,
                body,
                tests,
                ..
            } => {
                for st in body {
                    st.name = f(st.name).unwrap_or(st.name);
                    rename(&mut st.expr);
                }
                for l in levels.iter_mut().flatten() {
                    rename(&mut l.has);
                    rename(&mut l.next);
                }
                for (x, _) in tests.iter_mut().flatten() {
                    rename(x);
                }
            }
            Self::Construct(c, g) => {
                if let Some(g) = g {
                    rename(g);
                }
                match c {
                    Collection::Set(xs) => xs.iter_mut().for_each(rename),
                    Collection::PackedSet { words, .. } => {
                        words.iter_mut().for_each(|(_, x, _)| rename(x))
                    }
                    Collection::Seq(xs, n) => xs.iter_mut().chain(n).for_each(rename),
                    Collection::GuardedFunction(xs) => {
                        for (g, k, x) in xs {
                            rename(g);
                            rename(k);
                            rename(x);
                        }
                    }
                    Collection::Variant(code, arms) => {
                        rename(code);
                        for (k, x) in arms.iter_mut().flatten() {
                            rename(k);
                            rename(x);
                        }
                    }
                    Collection::Record(xs) | Collection::Function(xs) => {
                        for (x, y) in xs {
                            rename(x);
                            rename(y);
                        }
                    }
                }
            }
            Self::NegQuotient(x)
            | Self::ZeroQuotient(x, _)
            | Self::ZeroRemainder(x, _)
            | Self::IsTuple(x, _) => rename(x),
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
            Self::Fold {
                domain,
                elem,
                body,
                checks,
                value,
                ..
            } => {
                rename(domain);
                rename(value);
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

impl From<super::Root> for StageExpr {
    fn from(root: super::Root) -> Self {
        use super::operand::Op;
        if let Op::Temp(t) = root.op() {
            return Self::temp(t);
        }
        let mut deps = Vec::new();
        root.walk(&mut |op| {
            if let Op::Temp(t) = op
                && !deps.contains(&t)
            {
                deps.push(t)
            }
        });
        Self(Rc::new(Node {
            kind: ExprKind::Scalar(root),
            deps: deps.into(),
        }))
    }
}
impl From<&super::Root> for StageExpr {
    fn from(r: &super::Root) -> Self {
        r.clone().into()
    }
}
impl From<bool> for StageExpr {
    fn from(b: bool) -> Self {
        super::Root::from(b).into()
    }
}
impl StageExpr {
    pub(crate) fn runtime(op: RuntimeOp) -> Self {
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
    /// A reference to a staged temporary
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
        seen.extend(search.cursors.iter().map(|c| c.index));
        let parts = search
            .cursors
            .iter()
            .rev()
            .flat_map(|c| [&c.end, &c.present]);
        for part in std::iter::once(&search.open)
            .chain(parts)
            .chain(search.statements.iter().map(Stmt::expr))
            .chain(search.mode.checks().iter().map(|(_, ok)| ok))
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
            ExprKind::Scalar(root) => root.renamed(rename).into(),
            ExprKind::Loop { search: q, .. } => Self::quant(QuantLoop {
                mode: match &q.mode {
                    QuantMode::PredicateSearch { all, checks } => QuantMode::PredicateSearch {
                        all: *all,
                        checks: checks
                            .iter()
                            .map(|(code, ok)| (*code, ok.rename(rename)))
                            .collect(),
                    },
                    QuantMode::BranchCount { all } => QuantMode::BranchCount { all: *all },
                },
                open: q.open.rename(rename),
                cursors: q
                    .cursors
                    .iter()
                    .map(|c| Cursor {
                        index: c.index,
                        end: c.end.rename(rename),
                        present: c.present.rename(rename),
                    })
                    .collect(),
                statements: q
                    .statements
                    .iter()
                    .map(|s| Stmt {
                        expr: s.expr.rename(rename),
                        ..s.clone()
                    })
                    .collect(),
                answer: q.answer.rename(rename),
            }),
        }
    }

    /// The rendered code's length in bytes
    pub fn len(&self) -> usize {
        match self.kind() {
            ExprKind::Read { .. } => self.to_string().len(),
            ExprKind::Temp(t) => temp_len(*t),
            ExprKind::Scalar(root) => root.len(),
            ExprKind::Runtime(_, code) => code.len(),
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
            ExprKind::Scalar(root) => f.write_str(root),
            ExprKind::Runtime(_, code) => f.write_str(code),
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

    #[test]
    fn predicate_faults_follow_boolean_results() {
        assert_eq!(QuantFaultCode::encode(0).unwrap().get(), 2);
        assert_eq!(QuantFaultCode::encode(1).unwrap().get(), 3);
        if usize::BITS == 64 {
            assert!(QuantFaultCode::encode(usize::MAX).is_err());
        }
    }
    use crate::stage::Root;

    #[test]
    fn renamed_arena_operands_keep_their_types() {
        use warpspec_lir::ir::ArenaFn;
        let a = Temp(4);
        let b = Temp(7);
        let eq = |x: Temp| {
            StageExpr::runtime(RuntimeOp::Call {
                op: ArenaFn::Eq,
                args: vec![Root::from(x).field(0).into(), StageExpr::temp(b)],
                guard: Some(Root::from(x).field(1).into()),
            })
        };
        let renamed = eq(a).renamed(|t| (t == a).then_some(Temp(1)));
        assert_eq!(renamed.deps(), [Temp(1), b]);
        assert_eq!(renamed, eq(Temp(1)));
        let ExprKind::Runtime(op, _) = renamed.kind() else {
            panic!()
        };
        assert!(
            matches!(&**op, RuntimeOp::Call {args,..} if matches!(args[0].kind(), ExprKind::Scalar(..)))
        );
    }

    #[test]
    fn scalar_dependencies_follow_renaming() {
        let (a, b) = (Temp(3), Temp(12));
        let e = StageExpr::from(Root::array(vec![
            a.into(),
            Root::from(b).index(0),
            a.into(),
        ]));
        assert_eq!(e.deps(), [a, b]);
        let r = e.renamed(|t| (t == a).then_some(Temp(1)));
        assert_eq!(r.deps(), [Temp(1), b]);
        let one = Temp(1);
        let want = Root::array(vec![one.into(), Root::from(b).index(0), one.into()]);
        assert_eq!(r, StageExpr::from(want));
    }

    #[test]
    fn a_lone_token_is_a_temp() {
        let t = Temp(120);
        let e = StageExpr::from(Root::from(t));
        assert_eq!(e.kind(), &ExprKind::Temp(t));
        assert_eq!(e.to_string(), t.to_string());
        assert_eq!(e.len(), t.to_string().len());
        assert_eq!(e, StageExpr::temp(t));
        assert_eq!(StageExpr::temp(Temp(0)).len(), Temp(0).to_string().len());
    }
}
