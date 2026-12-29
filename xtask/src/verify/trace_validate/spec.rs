//! What the validator needs from the spec itself, read with `warpspec-syntax` rather than by
//! pattern-matching its text: the variables every state must give, the operators an action
//! name can call, the clauses TLC checks at each state or step for every PROPERTY, and a copy
//! of the root module that the wrapper modules build on
//!
//! The wrapper copies the root module under its own name rather than extending it, so the
//! root's `LOCAL` definitions stay in scope and a clause that uses one means in the wrapper
//! what it means in the spec. It reaches TLC's operators through the spec when the spec has
//! them in scope, and otherwise through a named instance, so it never adds a definition that
//! could clash with one of the spec's
//!
//! TLC splits a PROPERTY into clauses as `SpecProcessor.processConfigProps` does: through
//! conjunctions, `LET`, definitions without parameters and calls of ones with parameters,
//! into `[]P` with `P` a state predicate (checked at each state, as an invariant),
//! `[][A]_v` (checked on each step), state predicates (checked at the initial states) and
//! temporal formulas (checked only on whole behaviors). Where TLC would split further than
//! the validator can follow, the split fails rather than leaving a clause unchecked

use std::collections::BTreeSet;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use warpspec_syntax::ast::{
    DefKind, Expr, ExprKind, GeneralId, LetItem, Module, OpOrExpr, PathKind, Unit,
};
use warpspec_syntax::cfg::Value;
use warpspec_syntax::resolved::{DefRef, Level, ModuleRef, Spec};
use warpspec_syntax::{Checked, Library, Range, check_file};

use super::cfg::{Behavior, Binding, CallBindings, TlcCfg};

/// The module a level probe writes beside the TLC runs
const PROBE: &str = "_TV_Probe";
/// How many definitions deep a PROPERTY is followed
const MAX_DEPTH: usize = 32;
/// The named instance of TLC a wrapper uses when the spec does not have TLC in scope
const TLC_INSTANCE: &str = "_TV_TLC";

/// How TLC checks a clause of a PROPERTY
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    /// `[]P` with `P` a state predicate: `P` at each state, after every INVARIANT
    Invariant,
    /// `[][A]_v`: `[A]_v` on each step; the clause's text is `A`
    Action {
        /// The subscript `v`
        sub: String,
    },
    /// A state predicate: at each initial state
    Init,
}

/// A clause TLC checks at each state, step or initial state for a PROPERTY
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    /// The config PROPERTY it comes from
    pub property: String,
    /// The name TLC reports it by: the last operator TLC entered to reach it
    pub name: String,
    pub kind: ClauseKind,
    /// The formula as wrapper text: the source copied with its columns, inside `LET`s that
    /// bind the parameters and `LET` definitions around it
    pub text: String,
}

/// The root module's text around its name, to copy it under another one
#[derive(Clone, Debug, Default)]
struct RootCopy {
    /// From the opening dashes up to the module's name
    head: String,
    /// From after the name up to the closing `====`
    tail: String,
    /// What the copy adds to reach TLC's operators, when the spec does not have them
    tlc: String,
}

/// The spec's variables, operators, PROPERTY clauses and root module
#[derive(Clone, Debug)]
pub struct SpecInfo {
    /// Original module name used by scoped configuration bindings
    pub(super) root_name: String,
    /// Every variable in scope of the root module
    pub variables: BTreeSet<String>,
    /// Each operator in scope with its arity
    pub arities: std::collections::BTreeMap<String, usize>,
    /// The clauses of every PROPERTY in config order, temporal ones left out, or why a
    /// PROPERTY cannot be split as TLC splits it
    pub clauses: Result<Vec<Clause>, String>,
    /// The model's next-state action as wrapper text, or why it cannot be had
    pub next: Result<String, String>,
    /// How the wrapper calls TLC's `TLCGet`
    pub tlc_get: &'static str,
    root: RootCopy,
}

fn check(path: &Path, library: &Library) -> Result<Checked, String> {
    let checked = catch_unwind(AssertUnwindSafe(|| check_file(path, library)))
        .map_err(|_| format!("warpspec-syntax panicked on {}", path.display()))?;
    if !checked.accepted() {
        let first = checked
            .errors()
            .first()
            .map_or_else(|| "no message".to_string(), ToString::to_string);
        return Err(format!(
            "warpspec-syntax rejects {}: {first}",
            path.display()
        ));
    }
    Ok(checked)
}

/// The module named `name` in `module` or nested in it
fn find_module<'a>(module: &'a Module, name: &str) -> Option<&'a Module> {
    if &*module.name.name == name {
        return Some(module);
    }
    module.units.iter().find_map(|unit| match unit {
        Unit::Module(inner) => find_module(inner, name),
        _ => None,
    })
}

fn unparen(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Paren(inner) => unparen(inner),
        _ => expr,
    }
}

// only the last part of a qualified call can take arguments in the wrapper
fn call_path(id: &GeneralId) -> Option<Vec<&str>> {
    id.path
        .iter()
        .enumerate()
        .map(|(k, elem)| {
            let PathKind::Name(ident) = &elem.kind else {
                return None;
            };
            (elem.args.is_none() || k + 1 == id.path.len()).then_some(&*ident.name)
        })
        .collect()
}

/// The byte offset of the char at SANY's 1-based `col` on `line`, and the offset just past it
fn char_at(line: &str, col: u32) -> Option<(usize, usize)> {
    let mut column = 0u32;
    for (at, ch) in line.char_indices() {
        // SANY counts UTF-16 units and moves a tab to the next multiple of 8
        for _ in 0..ch.len_utf16() {
            column += 1;
            if ch == '\t' {
                column -= 1;
                column += 8 - (column % 8);
            }
        }
        if column == col {
            return Some((at, at + ch.len_utf8()));
        }
    }
    None
}

/// The byte offsets in `text` that `range` covers
fn offsets(text: &str, range: Range) -> Option<(usize, usize)> {
    let lines: Vec<&str> = text.split('\n').collect();
    let line_start = |n: u32| -> Option<usize> {
        let k = usize::try_from(n).ok()?.checked_sub(1)?;
        lines.get(k)?;
        Some(lines[..k].iter().map(|l| l.len() + 1).sum())
    };
    let first = lines.get(usize::try_from(range.begin_line).ok()?.checked_sub(1)?)?;
    let last = lines.get(usize::try_from(range.end_line).ok()?.checked_sub(1)?)?;
    let (begin, _) = char_at(first, range.begin_col)?;
    let (_, end) = char_at(last, range.end_col)?;
    Some((
        line_start(range.begin_line)? + begin,
        line_start(range.end_line)? + end,
    ))
}

/// The source text `range` covers, on a line of its own at its own columns, so a bulleted
/// `/\` list in it keeps its alignment wherever the copy goes
fn placed(text: &str, range: Range) -> Option<String> {
    let (from, to) = offsets(text, range)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from]
        .chars()
        .map(|c| {
            if c == '\t' {
                "\t".to_string()
            } else {
                " ".repeat(c.len_utf16())
            }
        })
        .collect();
    Some(format!("\n{pad}{}", text.get(from..to)?))
}

/// Splits the root module's text at its name, dropping the closing `====`
fn root_copy(text: &str, module: &Module) -> Option<RootCopy> {
    let (start, end) = offsets(text, module.range)?;
    let (name_from, name_to) = offsets(text, module.name.range)?;
    let body_end = start + text.get(start..end)?.trim_end_matches('=').len();
    Some(RootCopy {
        head: text.get(start..name_from)?.to_string(),
        tail: text.get(name_to..body_end)?.to_string(),
        tlc: String::new(),
    })
}

/// Where an expression's text comes from and what `LET`s it sits in
#[derive(Clone)]
struct Scope<'t> {
    /// The source file's text
    text: &'t str,
    /// `LET` definition lists around it, outermost first, as wrapper text
    frames: Vec<String>,
    /// Names those `LET`s bind
    bound: BTreeSet<String>,
}

impl<'t> Scope<'t> {
    fn top(text: &'t str) -> Self {
        Self {
            text,
            frames: Vec::new(),
            bound: BTreeSet::new(),
        }
    }

    /// The text at `range` inside this scope's `LET`s
    fn wrap(&self, range: Range) -> Result<String, String> {
        let body = placed(self.text, range).ok_or("cannot locate a formula's text")?;
        Ok(self
            .frames
            .iter()
            .rev()
            .fold(body, |acc, frame| format!("LET{frame}\nIN ({acc})")))
    }
}

/// A clause found before its level is known
enum Pending {
    /// `[]e`: an invariant when `e` is a state predicate, else temporal
    Boxed(String),
    /// `[][A]_v`
    Action(String, String),
    /// A formula TLC does not split: initial when a state predicate, else temporal;
    /// `strict` when TLC would split it further than the validator follows
    Leaf { text: String, strict: bool },
}

/// Walks PROPERTY formulas as TLC splits them
struct Splitter<'a> {
    checked: &'a Checked,
    spec: Spec<'a>,
    cfg: &'a TlcCfg,
    calls: CallBindings<'a>,
    property: String,
    found: Vec<(String, String, Pending)>,
    /// Whether to find the `[][A]_v` clauses of definitions TLC reaches through an
    /// instance, as the next-state action of the behavior needs, rather than only look
    through: bool,
}

impl<'a> Splitter<'a> {
    /// Walks the operator the config names `name`
    fn walk_config_name(&mut self, name: &str, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("{name} nests definitions too deep to follow"));
        }
        let op = self.cfg.configured(name);
        let definition = match op.target {
            Binding::Definition(definition) => definition,
            Binding::Value(Value::Bool(true)) => return Ok(()),
            Binding::Value(_) => return Err(format!("{name} is not a true formula")),
        };
        let def = self
            .spec
            .root()
            .definition(definition)
            .ok_or_else(|| format!("cannot find the definition of {name}"))?;
        if def.arity() != 0 {
            return Err(format!("{name} takes arguments"));
        }
        if self.state_leaf(def) {
            self.push(
                name,
                Pending::Leaf {
                    text: format!("\n{op}"),
                    strict: false,
                },
            );
            return Ok(());
        }
        if let Some(source) = def.source() {
            return if self.through {
                self.actions_through(source, "", name, depth + 1)
            } else {
                self.look(source, &BTreeSet::new(), depth + 1)
            };
        }
        let (text, _, body) = self
            .body_of(def)
            .ok_or_else(|| format!("cannot locate the body of {name}"))?;
        self.walk(body, &Scope::top(text), definition, depth + 1)
    }

    // SANY computes levels before TLC installs replacements. Follow aliases
    // and conjunctions to see whether the state shortcut is still valid
    fn state_leaf(&self, def: DefRef<'a>) -> bool {
        let mut pending = vec![def];
        let mut seen = BTreeSet::new();
        while let Some(def) = pending.pop() {
            if !matches!(def.level(), Some(Level::Constant | Level::State)) {
                return false;
            }
            if !self.calls.has_replacements() || !seen.insert(def.key()) {
                continue;
            }
            let written = def.written();
            let (Some(module), Some((_, _, body))) = (written.defined_in(), self.body_of(written))
            else {
                continue;
            };
            let mut clauses = vec![body];
            while let Some(expr) = clauses.pop() {
                match &unparen(expr).kind {
                    ExprKind::Conj(items) => clauses.extend(items),
                    ExprKind::Infix(op, a, b) if matches!(&*op.name, "/\\" | "\\land") => {
                        clauses.extend([a.as_ref(), b.as_ref()]);
                    }
                    ExprKind::Let(_, body) => clauses.push(body),
                    ExprKind::Name(id) => {
                        let Some(path) = call_path(id) else { continue };
                        let name = path.join("!");
                        let callee = match self.calls.get(module, &name) {
                            Some(Binding::Definition(by)) => self.spec.root().definition(by),
                            Some(Binding::Value(_)) => None,
                            None => module.definition(&name),
                        };
                        pending.extend(callee);
                    }
                    _ => {}
                }
            }
        }
        true
    }

    fn push(&mut self, name: &str, pending: Pending) {
        self.found
            .push((self.property.clone(), name.to_string(), pending));
    }

    /// The source text and body of the definition `name` in scope of the root
    fn definition(
        &self,
        name: &str,
    ) -> Option<(&'a str, &'a [warpspec_syntax::ast::Decl], &'a Expr)> {
        self.body_of(self.spec.root().definition(name)?)
    }

    /// The source text and body of a definition that is its own source
    fn body_of(
        &self,
        def: DefRef<'a>,
    ) -> Option<(&'a str, &'a [warpspec_syntax::ast::Decl], &'a Expr)> {
        let home = def.defined_in()?;
        let name = def.name();
        self.checked.sources().iter().find_map(|file| {
            let module = find_module(&file.module, home.name())?;
            module.units.iter().find_map(|unit| match unit {
                Unit::Def(def) if &*def.name.name == name => match &def.kind {
                    DefKind::Op { params, body } => Some((&*file.text, params.as_slice(), body)),
                    _ => None,
                },
                _ => None,
            })
        })
    }

    fn walk<'t>(
        &mut self,
        expr: &Expr,
        scope: &Scope<'t>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("{name} nests definitions too deep to follow"));
        }
        match &expr.kind {
            ExprKind::Paren(inner) => self.walk(inner, scope, name, depth),
            ExprKind::Conj(items) => items
                .iter()
                .try_for_each(|item| self.walk(item, scope, name, depth)),
            ExprKind::Infix(op, a, b) if matches!(&*op.name, "/\\" | "\\land") => {
                self.walk(a, scope, name, depth)?;
                self.walk(b, scope, name, depth)
            }
            ExprKind::Prefix(op, inner) if &*op.name == "[]" => {
                let pending = match &unparen(inner).kind {
                    ExprKind::Action {
                        square: true,
                        action,
                        sub,
                    } => Pending::Action(scope.wrap(action.range)?, scope.wrap(sub.range)?),
                    _ => Pending::Boxed(scope.wrap(inner.range)?),
                };
                self.push(name, pending);
                Ok(())
            }
            ExprKind::Let(items, body) => {
                let mut inner = scope.clone();
                let mut frame = String::new();
                for item in items {
                    match item {
                        LetItem::Def(def) => {
                            inner.bound.insert(def.name.name.to_string());
                            frame.push_str(
                                &placed(scope.text, def.range).ok_or("cannot locate a LET")?,
                            );
                        }
                        LetItem::Recursive(decls) => {
                            let texts: Result<Vec<String>, String> = decls
                                .iter()
                                .map(|d| {
                                    placed(scope.text, d.range).ok_or("cannot locate a LET".into())
                                })
                                .collect();
                            frame.push_str(&format!("\nRECURSIVE {}", texts?.join(", ")));
                        }
                    }
                }
                inner.frames.push(frame);
                self.walk(body, &inner, name, depth)
            }
            ExprKind::Name(id) => self.name(expr, id, scope, name, depth),
            _ => {
                let text = scope.wrap(expr.range)?;
                self.push(
                    name,
                    Pending::Leaf {
                        text,
                        strict: false,
                    },
                );
                Ok(())
            }
        }
    }

    /// A name, possibly called: TLC enters the definition unless its body is a state
    /// predicate
    fn name<'t>(
        &mut self,
        expr: &Expr,
        id: &GeneralId,
        scope: &Scope<'t>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        let leaf = |this: &mut Self, strict: bool| -> Result<(), String> {
            let text = scope.wrap(expr.range)?;
            this.push(name, Pending::Leaf { text, strict });
            Ok(())
        };
        let Some(parts) = call_path(id) else {
            return leaf(self, true);
        };
        let written = parts.join("!");
        if scope.bound.contains(&written) {
            return leaf(self, true);
        }
        let op = match self.calls.get(self.spec.root(), &written) {
            None => written.as_str(),
            Some(Binding::Definition(by)) => by,
            Some(Binding::Value(Value::Bool(true))) => return Ok(()),
            Some(Binding::Value(_)) => return Err(format!("{written} is not a true formula")),
        };
        let Some(def) = self.spec.root().definition(op) else {
            // a constant or variable
            return leaf(self, op != written);
        };
        let last = id.last();
        let args: Vec<&OpOrExpr> = last.args.iter().flat_map(|a| a.items.iter()).collect();
        if def.arity() != args.len() {
            return leaf(self, true);
        }
        if args.is_empty() && self.state_leaf(def) {
            let text = if op == written {
                scope.wrap(expr.range)?
            } else {
                format!("\n{}", self.cfg.configured(op))
            };
            self.push(
                name,
                Pending::Leaf {
                    text,
                    strict: false,
                },
            );
            return Ok(());
        }
        if let Some(source) = def.source() {
            if self.through && args.is_empty() {
                let prefix: String = parts[..parts.len() - 1]
                    .iter()
                    .map(|p| format!("{p}!"))
                    .collect();
                return self.actions_through(source, &prefix, name, depth + 1);
            }
            // the wrapper cannot write the instance's substitutions, so this only looks
            return self.look(source, &BTreeSet::new(), depth + 1);
        }
        let Some((text, params, body)) = self.definition(op) else {
            return leaf(self, true);
        };
        let mut inner = Scope::top(text);
        if !args.is_empty() {
            let mut frame = String::new();
            for (param, arg) in params.iter().zip(&args) {
                let OpOrExpr::Expr(arg) = arg else {
                    return leaf(self, true);
                };
                if param.arity != 0 {
                    return leaf(self, true);
                }
                inner.bound.insert(param.name.name.to_string());
                frame.push_str(&format!(
                    "\n{} == ({})",
                    param.name.name,
                    scope.wrap(arg.range)?
                ));
            }
            inner.frames.push(frame);
        }
        self.walk(body, &inner, op, depth + 1)
    }
}

impl<'a> Splitter<'a> {
    /// Finds the `[][A]_v` clauses of the body of `def`, which TLC reaches through the
    /// instance `prefix` names from the root (`I!`, or nothing for an unnamed one). An `A`
    /// that names an operator of the instance's module is written as `prefix` and that
    /// name, which reaches it with the instance's substitutions; any other `A` cannot be
    fn actions_through(
        &mut self,
        def: DefRef<'a>,
        prefix: &str,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("{name} nests definitions too deep to follow"));
        }
        let def = def.written();
        let (_, _, body) = self
            .body_of(def)
            .ok_or_else(|| Self::unwritable_next(name))?;
        let module = def
            .defined_in()
            .ok_or_else(|| Self::unwritable_next(name))?;
        self.actions_at(body, module, prefix, name, depth)
    }

    fn actions_at(
        &mut self,
        expr: &Expr,
        module: ModuleRef<'a>,
        prefix: &str,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        // a zero-arity operator of the instance's module that `e` names alone
        let operator = |e: &Expr| {
            let ExprKind::Name(id) = &unparen(e).kind else {
                return None;
            };
            let [elem] = id.path.as_slice() else {
                return None;
            };
            let PathKind::Name(ident) = &elem.kind else {
                return None;
            };
            if elem.args.is_some() {
                return None;
            }
            let def = module.definition(&ident.name)?;
            (def.arity() == 0).then(|| (ident.name.to_string(), def))
        };
        match &expr.kind {
            ExprKind::Paren(inner) => self.actions_at(inner, module, prefix, name, depth),
            ExprKind::Conj(items) => items
                .iter()
                .try_for_each(|item| self.actions_at(item, module, prefix, name, depth)),
            ExprKind::Infix(op, a, b) if matches!(&*op.name, "/\\" | "\\land") => {
                self.actions_at(a, module, prefix, name, depth)?;
                self.actions_at(b, module, prefix, name, depth)
            }
            ExprKind::Prefix(op, inner) if &*op.name == "[]" => {
                let ExprKind::Action {
                    square: true,
                    action,
                    ..
                } = &unparen(inner).kind
                else {
                    return Ok(());
                };
                let (op, _) = operator(action).ok_or_else(|| Self::unwritable_next(name))?;
                self.push(
                    name,
                    Pending::Action(format!("\n{prefix}{op}"), String::new()),
                );
                Ok(())
            }
            ExprKind::Name(_) => match operator(expr) {
                Some((op, def)) => match self.calls.get(module, &op) {
                    Some(Binding::Definition(by)) => self.walk_config_name(by, depth + 1),
                    Some(Binding::Value(_)) => Ok(()),
                    None => self.actions_through(def, prefix, name, depth + 1),
                },
                None => Ok(()),
            },
            // initial predicates and fairness hold no next-state action
            _ => Ok(()),
        }
    }

    /// Looks through the body of `def`, which TLC reaches through an instance: passes when
    /// TLC would find only temporal clauses there, which only a lasso is checked against
    fn look(
        &mut self,
        def: DefRef<'a>,
        bound: &BTreeSet<String>,
        depth: usize,
    ) -> Result<(), String> {
        let def = def.written();
        if self.state_leaf(def) {
            return Err(Self::hidden(def.name()));
        }
        let (_, params, body) = self.body_of(def).ok_or_else(|| Self::hidden(def.name()))?;
        let module = def.defined_in().ok_or_else(|| Self::hidden(def.name()))?;
        let mut bound = bound.clone();
        bound.extend(params.iter().map(|p| p.name.name.to_string()));
        self.look_at(body, module, &bound, def.name(), depth)
    }

    fn unwritable_next(name: &str) -> String {
        format!(
            "the next-state action of {name} comes through an instance as an action the validator cannot write"
        )
    }

    fn hidden(name: &str) -> String {
        format!(
            "TLC checks a clause of {name} at a state or step through an instance, which the validator cannot write"
        )
    }

    fn look_at(
        &mut self,
        expr: &Expr,
        module: ModuleRef<'a>,
        bound: &BTreeSet<String>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("{name} nests definitions too deep to follow"));
        }
        let temporal = |e: &Expr| match &unparen(e).kind {
            ExprKind::Prefix(op, _) => &*op.name == "<>",
            ExprKind::Infix(op, _, _) => matches!(&*op.name, "~>" | "-+->"),
            ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. } => true,
            _ => false,
        };
        match &expr.kind {
            _ if temporal(expr) => Ok(()),
            ExprKind::Paren(inner) => self.look_at(inner, module, bound, name, depth),
            ExprKind::Conj(items) => items
                .iter()
                .try_for_each(|item| self.look_at(item, module, bound, name, depth)),
            ExprKind::Infix(op, a, b) if matches!(&*op.name, "/\\" | "\\land") => {
                self.look_at(a, module, bound, name, depth)?;
                self.look_at(b, module, bound, name, depth)
            }
            // `[]<>P` and the like; any other `[]` may be a clause TLC checks at each state
            ExprKind::Prefix(op, inner) if &*op.name == "[]" && temporal(inner) => Ok(()),
            ExprKind::Let(items, body) => {
                let mut bound = bound.clone();
                bound.extend(items.iter().filter_map(|item| match item {
                    LetItem::Def(def) => Some(def.name.name.to_string()),
                    LetItem::Recursive(_) => None,
                }));
                self.look_at(body, module, &bound, name, depth)
            }
            ExprKind::Name(id) => {
                let [elem] = id.path.as_slice() else {
                    return Err(Self::hidden(name));
                };
                let PathKind::Name(ident) = &elem.kind else {
                    return Err(Self::hidden(name));
                };
                if bound.contains(&*ident.name) {
                    return Err(Self::hidden(name));
                }
                // replacements refer to root definitions. Their bodies can be
                // written directly unless arguments need the instance context
                match self.calls.get(module, &ident.name) {
                    Some(Binding::Definition(by)) if elem.args.is_none() => {
                        return self.walk_config_name(by, depth + 1);
                    }
                    Some(Binding::Value(Value::Bool(true))) => return Ok(()),
                    Some(_) => return Err(Self::hidden(name)),
                    None => {}
                }
                let def = module
                    .definition(&ident.name)
                    .ok_or_else(|| Self::hidden(name))?;
                self.look(def, &BTreeSet::new(), depth + 1)
            }
            _ => Err(Self::hidden(name)),
        }
    }
}

impl SpecInfo {
    /// The root module's text renamed `name`, with what it needs to reach TLC's operators
    /// and without its closing `====`, for a module that adds definitions to the spec
    pub fn module_head(&self, name: &str) -> String {
        format!(
            "{}{name}{}\n{}",
            self.root.head, self.root.tail, self.root.tlc
        )
    }

    /// Reads `spec` with `library` after its own directory and splits the PROPERTYs of
    /// `cfg`; `work` holds the probe module that tells each clause's level
    pub fn load(
        spec: &Path,
        library: &[PathBuf],
        cfg: &TlcCfg,
        work: &Path,
    ) -> Result<Self, String> {
        let spec = std::path::absolute(spec).map_err(|e| format!("{}: {e}", spec.display()))?;
        let dir = spec.parent().unwrap_or(Path::new("/")).to_path_buf();
        let lib = Library::new(
            std::iter::once(dir)
                .chain(library.iter().cloned())
                .collect(),
        );
        let checked = check(&spec, &lib)?;
        let resolved = checked.spec().ok_or("warpspec-syntax resolved no spec")?;
        let root = resolved.root();
        let (root_file, root_module) = checked
            .sources()
            .iter()
            .find_map(|file| Some((file, find_module(&file.module, root.name())?)))
            .ok_or("the root module's source is missing")?;
        let mut copy = root_copy(&root_file.text, root_module)
            .ok_or("cannot locate the root module's text")?;
        let from_tlc = |op: &str| {
            root.definition(op)
                .and_then(|d| d.defined_in())
                .is_some_and(|m| m.name() == "TLC")
        };
        let tlc_get = if from_tlc("TLCGet") {
            "TLCGet"
        } else {
            // the values a trace prints use `:>` and `@@`
            copy.tlc = format!("{TLC_INSTANCE} == INSTANCE TLC\n");
            if root.definition(":>").is_none() {
                copy.tlc
                    .push_str("_tv_a :> _tv_b == [_tv_x \\in {_tv_a} |-> _tv_b]\n");
            }
            if root.definition("@@").is_none() {
                copy.tlc.push_str(
                    "_tv_f @@ _tv_g == [_tv_x \\in (DOMAIN _tv_f) \\cup (DOMAIN _tv_g) |-> \
                     IF _tv_x \\in DOMAIN _tv_f THEN _tv_f[_tv_x] ELSE _tv_g[_tv_x]]\n",
                );
            }
            "_TV_TLC!TLCGet"
        };

        let mut splitter = Splitter {
            checked: &checked,
            spec: resolved,
            cfg,
            calls: cfg.calls(resolved),
            property: String::new(),
            found: Vec::new(),
            through: false,
        };
        let mut split = Ok(());
        for property in &cfg.properties {
            splitter.property = property.clone();
            if let Err(why) = splitter.walk_config_name(property, 0) {
                split = Err(format!("PROPERTY {property}: {why}"));
                break;
            }
        }
        let found = std::mem::take(&mut splitter.found);
        // the next-state action TLC takes from the behavior: NEXT, or the `[][A]_v` clause
        // of the SPECIFICATION, which TLC splits as it splits a PROPERTY
        let next = match &cfg.behavior {
            Behavior::InitNext { next, .. } => Ok(format!("\n{}", cfg.configured(next))),
            Behavior::Specification(spec) => {
                splitter.property = spec.clone();
                splitter.through = true;
                splitter.walk_config_name(spec, 0).and_then(|()| {
                    let actions: Vec<&String> = splitter
                        .found
                        .iter()
                        .filter_map(|(_, _, p)| match p {
                            Pending::Action(a, _) => Some(a),
                            _ => None,
                        })
                        .collect();
                    match actions.as_slice() {
                        [a] => Ok((*a).clone()),
                        _ => Err(format!(
                            "SPECIFICATION {spec} has {} [][A]_v clauses, not one",
                            actions.len()
                        )),
                    }
                })
            }
        };

        let mut info = Self {
            root_name: root.name().to_string(),
            variables: root.variables().into_iter().map(|v| v.name).collect(),
            arities: root
                .definitions()
                .map(|d| (d.name().to_string(), d.arity()))
                .collect(),
            clauses: Ok(Vec::new()),
            next,
            tlc_get,
            root: copy,
        };
        fs::create_dir_all(work).map_err(|e| format!("creating {}: {e}", work.display()))?;
        let levels = info.levels(&found, work, &lib)?;
        info.clauses = split.and_then(|()| classify(found, &levels));
        Ok(info)
    }

    /// The level of each pending clause's formula, read from one probe module that defines
    /// them all; an `Err` when the copy of the root module itself does not check
    fn levels(
        &self,
        found: &[(String, String, Pending)],
        work: &Path,
        lib: &Library,
    ) -> Result<Vec<Result<Level, String>>, String> {
        let path = work.join(format!("{PROBE}.tla"));
        let text_of = |p: &Pending| match p {
            Pending::Boxed(t) | Pending::Leaf { text: t, .. } => t.clone(),
            Pending::Action(a, v) => format!("({a}) \\/ UNCHANGED ({v})"),
        };
        let probe = |defs: &[(usize, String)]| -> Result<Checked, String> {
            let mut module = self.module_head(PROBE);
            for (k, text) in defs {
                module.push_str(&format!("{PROBE}_{k} == ({text})\n"));
            }
            module.push_str("====\n");
            fs::write(&path, module).map_err(|e| format!("writing {}: {e}", path.display()))?;
            check(&path, lib)
        };
        let level = |checked: &Checked, k: usize| {
            checked
                .spec()
                .and_then(|s| s.root().definition(&format!("{PROBE}_{k}")))
                .and_then(|d| d.level())
                .ok_or_else(|| "warpspec-syntax gives no level".to_string())
        };
        probe(&[]).map_err(|why| format!("the copy of the root module does not check: {why}"))?;
        let all: Vec<(usize, String)> = found
            .iter()
            .enumerate()
            .map(|(k, (_, _, p))| (k, text_of(p)))
            .collect();
        if let Ok(checked) = probe(&all) {
            return Ok((0..all.len()).map(|k| level(&checked, k)).collect());
        }
        // one of them does not check: probe each alone to say which
        Ok(all
            .iter()
            .map(|def| probe(std::slice::from_ref(def)).and_then(|c| level(&c, def.0)))
            .collect())
    }
}

/// Each pending clause by its level, as TLC classifies it; temporal clauses are left out
fn classify(
    found: Vec<(String, String, Pending)>,
    levels: &[Result<Level, String>],
) -> Result<Vec<Clause>, String> {
    let mut out = Vec::new();
    for ((property, name, pending), level) in found.into_iter().zip(levels) {
        let level = level.clone().map_err(|why| {
            format!(
                "PROPERTY {property}: a clause of {name} cannot be written in the wrapper: {why}"
            )
        })?;
        let state = matches!(level, Level::Constant | Level::State);
        let kind = match &pending {
            Pending::Boxed(_) if state => ClauseKind::Invariant,
            Pending::Boxed(_) => continue,
            Pending::Action(_, sub) => ClauseKind::Action { sub: sub.clone() },
            Pending::Leaf { .. } if state => ClauseKind::Init,
            Pending::Leaf { strict: true, .. } => {
                return Err(format!(
                    "PROPERTY {property}: TLC splits {name} further than the validator follows (through an instance, a LET or parameter, or a replaced constant)"
                ));
            }
            Pending::Leaf { .. } if level == Level::Action => {
                return Err(format!(
                    "PROPERTY {property}: {name} has an action-level clause, which TLC rejects"
                ));
            }
            Pending::Leaf { .. } => continue,
        };
        let text = match pending {
            Pending::Boxed(t) | Pending::Leaf { text: t, .. } | Pending::Action(t, _) => t,
        };
        out.push(Clause {
            property,
            name,
            kind,
            text,
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::trace_validate::cfg::parse_cfg;

    fn load(dir: &Path, name: &str, tla: &str, cfg: &str) -> SpecInfo {
        let spec = dir.join(format!("{name}.tla"));
        fs::write(&spec, tla).expect("write");
        let cfg = parse_cfg(cfg).expect("cfg");
        SpecInfo::load(&spec, &[], &cfg, &dir.join(format!("work-{name}"))).expect("loads")
    }

    fn kinds(info: &SpecInfo) -> Vec<(String, String, ClauseKind, String)> {
        info.clauses
            .clone()
            .expect("splits")
            .into_iter()
            .map(|c| {
                let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
                let kind = match c.kind {
                    ClauseKind::Action { sub } => ClauseKind::Action { sub: flat(&sub) },
                    kind => kind,
                };
                (c.property, c.name, kind, flat(&c.text))
            })
            .collect()
    }

    #[test]
    fn splits_properties_as_tlc_does() {
        let dir = tempfile::tempdir().expect("tempdir");
        let info = load(
            dir.path(),
            "Box",
            "---- MODULE Box ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == x' = x + 1 /\\ y' = y\nStep(p,\n  q) == x' = p /\\ y' = q\n\
             LOCAL Small == x < 2\nEarly == [](Small)\nAlias == (Early)\n\
             Bounded(n) == [](x < n) /\\ [][x' >= x]_x\nByCall == Bounded(4)\n\
             ByLet == LET k == 2 IN [](x < k)\nLive == []<>(x = 0)\nStart == x = 0\n\
             Both == Live /\\ Start\nReal == [](y = 0)\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT Swapped <- Real\n\
             PROPERTY Alias ByCall ByLet Both Swapped\n",
        );
        assert_eq!(info.variables.iter().collect::<Vec<_>>(), ["x", "y"]);
        assert_eq!(info.arities.get("Step"), Some(&2));
        assert_eq!(info.tlc_get, "_TV_TLC!TLCGet");
        let sub = ClauseKind::Action {
            sub: "LET n == ( 4) IN ( x)".into(),
        };
        let s = |a: &str, b: &str, k: ClauseKind, t: &str| {
            (a.to_string(), b.to_string(), k, t.to_string())
        };
        assert_eq!(
            kinds(&info),
            [
                s("Alias", "Early", ClauseKind::Invariant, "(Small)"),
                s(
                    "ByCall",
                    "Bounded",
                    ClauseKind::Invariant,
                    "LET n == ( 4) IN ( (x < n))"
                ),
                s("ByCall", "Bounded", sub, "LET n == ( 4) IN ( x' >= x)"),
                s(
                    "ByLet",
                    "ByLet",
                    ClauseKind::Invariant,
                    "LET k == 2 IN ( (x < k))"
                ),
                // TLC names a clause by the operator it entered, not one it found to be a predicate
                s("Both", "Both", ClauseKind::Init, "Start"),
                s("Swapped", "Real", ClauseKind::Invariant, "(y = 0)"),
            ]
        );
        let head = info.module_head("_TV");
        assert!(
            head.starts_with("---- MODULE _TV ----\nEXTENDS Naturals\n"),
            "{head}"
        );
        assert!(head.contains("LOCAL Small == x < 2"));
        assert!(head.contains("_TV_TLC == INSTANCE TLC"));
        assert!(!head.contains("===="));
    }

    #[test]
    fn config_names_select_bodies_but_calls_use_scoped_bindings() {
        let dir = tempfile::tempdir().unwrap();
        let info = load(
            dir.path(),
            "Box",
            r"---- MODULE Box ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Start == x = 0
Bound == [](x < 3)
Other == [](x < 1)
Nested == Bound
Masked == [](x < 0)
ViaValue == Masked
====",
            "INIT Init NEXT Next PROPERTY Start Bound Nested ViaValue
             CONSTANT Next = [Box] FALSE Start = [Box] FALSE Bound <- [Box] Other Masked = [Box] TRUE",
        );
        assert_eq!(info.next.as_deref().unwrap().trim(), "Next!:");
        assert_eq!(
            kinds(&info),
            [
                (
                    "Start".into(),
                    "Start".into(),
                    ClauseKind::Init,
                    "Start!:".into()
                ),
                (
                    "Bound".into(),
                    "Bound".into(),
                    ClauseKind::Invariant,
                    "(x < 3)".into()
                ),
                (
                    "Nested".into(),
                    "Other".into(),
                    ClauseKind::Invariant,
                    "(x < 1)".into()
                ),
            ]
        );
    }

    #[test]
    fn inherited_calls_see_the_winning_binding_on_their_body() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Inner.tla"),
            "---- MODULE Inner ----\nEXTENDS Naturals\nVARIABLE x\nP == [](x < 5)\n====",
        )
        .unwrap();
        let info = load(
            dir.path(),
            "Outer",
            r"---- MODULE Outer ----
EXTENDS Inner
Init == x = 0
Next == x' = x + 1
Early == [](x < 1)
Late == [](x < 4)
Prop == P
====",
            "INIT Init NEXT Next PROPERTY Prop
             CONSTANT P <- [Outer] Late P <- [Outer] Early P = [Outer] TRUE",
        );
        assert_eq!(
            kinds(&info),
            [(
                "Prop".into(),
                "Early".into(),
                ClauseKind::Invariant,
                "(x < 1)".into()
            )]
        );
    }

    #[test]
    fn instance_calls_resolve_the_source_body_and_the_effective_level() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Inner.tla"),
            r"---- MODULE Inner ----
EXTENDS Integers
VARIABLE x
Body == []<>(x >= 0)
P == Body
Start == x = 0
Alias == Start
====",
        )
        .unwrap();
        let info = load(
            dir.path(),
            "Outer",
            r"---- MODULE Outer ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Inner
Init == x = 0
Next == x' = x + 1
Early == [](x < 1)
Loose == [](x < 9)
ViaInstance == I!P
Initial == I!Alias
Foo == TRUE
Indirect == Foo
ViaAlias == Indirect
====",
            "INIT Init NEXT Next PROPERTY ViaInstance Initial ViaAlias
             CONSTANT Body <- [Inner] Early Foo <- Loose",
        );
        assert_eq!(
            kinds(&info),
            [
                (
                    "ViaInstance".into(),
                    "Early".into(),
                    ClauseKind::Invariant,
                    "(x < 1)".into()
                ),
                (
                    "Initial".into(),
                    "Initial".into(),
                    ClauseKind::Init,
                    "Initial".into()
                ),
                (
                    "ViaAlias".into(),
                    "Loose".into(),
                    ClauseKind::Invariant,
                    "(x < 9)".into()
                ),
            ]
        );
    }

    #[test]
    fn uses_the_specs_own_tlc_and_fails_where_tlc_splits_further() {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::write(
            dir.path().join("Inner.tla"),
            "---- MODULE Inner ----\nEXTENDS Naturals\nVARIABLE x\nSafe == [](x < 3)\n\
             Fair == WF_x(x' = x + 1) /\\ []<>(x = 0)\nTyped == x \\in Nat\n====\n",
        )
        .expect("write");
        let info = load(
            dir.path(),
            "Outer",
            "---- MODULE Outer ----\nEXTENDS Naturals, TLC\nVARIABLE x\nI == INSTANCE Inner\n\
             Init == x = 0\nNext == x' = x + 1\nViaInstance == I!Safe\nLive == I!Fair\n\
             Type == I!Typed\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY ViaInstance\n",
        );
        assert_eq!(info.tlc_get, "TLCGet");
        assert!(!info.module_head("_TV").contains("INSTANCE TLC"));
        let why = info.clauses.expect_err("does not split");
        assert!(why.contains("through an instance"), "{why}");
        // only temporal clauses through the instance, and a state predicate it can write
        let cfg = parse_cfg("INIT Init\nNEXT Next\nPROPERTY Live Type\n").expect("cfg");
        let info = SpecInfo::load(
            &dir.path().join("Outer.tla"),
            &[],
            &cfg,
            &dir.path().join("w2"),
        )
        .expect("loads");
        assert_eq!(
            kinds(&info),
            [(
                "Type".to_string(),
                "Type".to_string(),
                ClauseKind::Init,
                "Type".to_string()
            )]
        );
    }
}
