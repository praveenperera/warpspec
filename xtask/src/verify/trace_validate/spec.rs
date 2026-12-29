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

mod methods;
mod resolve;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use warpspec_syntax::ast::{
    Decl, Def, DefKind, Expr, ExprKind, GeneralId, LetItem, Module, OpOrExpr, PathKind, Quant, Unit,
};
use warpspec_syntax::cfg::Value;
use warpspec_syntax::lower::canonical_name;
use warpspec_syntax::resolved::{DefRef, Level};
use warpspec_syntax::{Checked, Library, Range, check_file};

use super::cfg::{Behavior, Binding, CallBindings, TlcCfg};

use resolve::{Access, Call, Context, Levels, Resolver};

/// A syntax check of the clauses the wrapper will use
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
    /// The name TLC reports: a nullary box operand or the enclosing operator
    pub name: String,
    pub target_name: Option<String>,
    pub kind: ClauseKind,
    pub formula: Formula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Frame {
    Let(String),
    Call {
        parameters: String,
        arguments: String,
        local: bool,
    },
}

/// A formula and the scopes TLC enters before classifying it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Formula {
    pub body: String,
    frames: Vec<Frame>,
}

impl Formula {
    fn plain(body: String) -> Self {
        Self {
            body,
            frames: Vec::new(),
        }
    }

    /// A module operator lives outside the caller's LETs, a local operator inside them.
    pub(super) fn define(&self, module: &mut String, name: &str, mut expression: String) {
        for (i, frame) in self.frames.iter().enumerate().rev() {
            expression = match frame {
                Frame::Let(defs) => format!("LET{defs}\nIN ({expression})"),
                Frame::Call {
                    parameters,
                    arguments,
                    local,
                } => {
                    let helper = format!("{name}_Call{i}");
                    let definition = format!("{helper}({parameters}) == {expression}");
                    let call = format!("{helper}({arguments})");
                    if *local {
                        format!("LET\n{definition}\nIN {call}")
                    } else {
                        let _ = writeln!(module, "{definition}");
                        call
                    }
                }
            };
        }
        let _ = writeln!(module, "{name} == {expression}");
    }

    /// SpecProcessor peels enclosing LETs and calls before it tests the
    /// level of the box operand. LETs inside the operand still count
    pub(super) fn boxed(&self, module: &mut String, operand: &str, predicate: String) -> String {
        let name = format!("{operand}_Box");
        let expression = format!("LET\n{operand} == {predicate}\nIN []{operand}");
        self.define(module, &name, expression);
        name
    }

    pub(super) fn boxed_action(&self, module: &mut String, name: &str, action: String) -> String {
        let wrapper = format!("{name}_Box");
        self.define(
            module,
            &wrapper,
            format!("LET\n{name} == {action}\nIN {name}"),
        );
        wrapper
    }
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
    pub next: Result<Formula, String>,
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

fn call_name(id: &GeneralId) -> Option<String> {
    let parts = id
        .path
        .iter()
        .map(|elem| match &elem.kind {
            PathKind::Name(ident) => Some(&*ident.name),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(parts.join("!"))
}

// Only the last part of a qualified call can take arguments in the wrapper.
fn direct_call(id: &GeneralId) -> Option<String> {
    if id.path.iter().rev().skip(1).any(|part| part.args.is_some()) {
        return None;
    }
    call_name(id)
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

#[derive(Clone)]
enum Local<'a> {
    Let { def: &'a Def, recursive: bool },
    Argument(&'a Expr, Rc<Scope<'a>>),
}

/// Wrapper text and lexical bindings around a clause
#[derive(Clone)]
struct Scope<'a> {
    text: &'a str,
    context: Context<'a>,
    frames: Vec<Frame>,
    definitions: BTreeMap<String, Local<'a>>,
    in_subst: bool,
    target_name: Option<String>,
    predicate: Option<(Range, Formula)>,
}

impl<'a> Scope<'a> {
    fn top(text: &'a str, context: Context<'a>) -> Self {
        Self {
            text,
            in_subst: context.access.has_substitutions(),
            context,
            target_name: None,
            predicate: None,
            frames: Vec::new(),
            definitions: BTreeMap::new(),
        }
    }

    fn whole_predicate(&self, expr: &Expr) -> Option<&Formula> {
        self.predicate
            .as_ref()
            .filter(|(range, _)| *range == expr.range)
            .map(|(_, f)| f)
    }

    fn formula(&self, expr: &Expr) -> Result<Formula, String> {
        if self.context.access.has_substitutions() {
            return Err("cannot write a state or action clause through an instance".into());
        }
        self.context.check_copy(expr)?;
        let body = placed(self.text, expr.range).ok_or("cannot locate a formula's text")?;
        Ok(Formula {
            body,
            frames: self.frames.clone(),
        })
    }
}

#[derive(Clone, Copy)]
enum Argument<'a> {
    Expr(&'a Expr),
    Operator(&'a OpOrExpr),
}

impl<'a> Argument<'a> {
    fn range(self) -> Range {
        match self {
            Self::Expr(e) => e.range,
            Self::Operator(op) => op.range(),
        }
    }
}

struct CallSite<'s, 'a> {
    caller: &'s Scope<'a>,
    expr: &'a Expr,
    written: &'s str,
    args: &'s [Argument<'a>],
}

impl CallSite<'_, '_> {
    fn unfold(&self, recursive: bool) -> bool {
        self.args.is_empty() || (!self.caller.in_subst && !recursive)
    }
}

enum Checks<'s> {
    Property {
        name: &'s str,
        lasso_target: bool,
        clauses: &'s mut Vec<Clause>,
    },
    Next(&'s mut Vec<Formula>),
}

/// Both kinds of check enter the same definitions with the same substitutions
struct Splitter<'s, 'a> {
    levels: &'s mut Levels<'a>,
    checks: Checks<'s>,
}

impl<'a> Splitter<'_, 'a> {
    fn configured(&mut self, cfg: &TlcCfg, name: &str) -> Result<(), String> {
        let op = cfg.configured(name);
        let definition = match op.target {
            Binding::Definition(definition) => definition,
            Binding::Value(Value::Bool(true)) => return Ok(()),
            Binding::Value(_) => return Err(format!("{name} is not a true formula")),
        };
        let root = self.levels.resolver.spec.root();
        let def = root
            .definition(definition)
            .ok_or_else(|| format!("cannot find the definition of {name}"))?;
        let Call::Definition(def, access) = self.levels.resolver.definition(def, Access::Root)
        else {
            return Err(format!("{name} names a Java method, not a formula"));
        };
        self.enter(def, access, None, name, 0)
    }

    fn push(&mut self, scope: &Scope<'a>, name: &str, kind: ClauseKind, formula: Formula) {
        if let Checks::Property {
            name: property,
            clauses,
            ..
        } = &mut self.checks
        {
            clauses.push(Clause {
                property: (*property).into(),
                name: name.into(),
                target_name: scope.target_name.clone(),
                kind,
                formula,
            });
        }
    }

    fn nullary(
        &mut self,
        body: &'a Expr,
        mut scope: Scope<'a>,
        site: Option<&CallSite<'_, 'a>>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        let level = self.levels.expr(&scope.context, body)?;
        let kind = &unparen(body).kind;
        let alias = matches!(kind, ExprKind::Name(id) if id.last().args.is_none());
        match self.checks {
            Checks::Next(_) if level == Level::State => return Ok(()),
            Checks::Property { .. } if level == Level::Constant && !alias => {
                return Err(format!("cannot establish a true constant property {name}"));
            }
            Checks::Property { .. }
                if level == Level::State && scope.context.access.has_substitutions() =>
            {
                // A qualified reference can stand for one predicate, not for
                // multiple checks TLC schedules separately inside the instance.
                let relation = matches!(kind, ExprKind::Infix(op, ..)
                    if !matches!(&*op.name, "/\\" | "\\land") && !scope.context.user_operator(&op.name));
                let Some(site) = site.filter(|_| alias || relation) else {
                    return Err(format!("cannot split {name} through an instance"));
                };
                let reference = match site.caller.whole_predicate(site.expr) {
                    Some(reference) => reference.clone(),
                    None => site.caller.formula(site.expr)?,
                };
                scope.predicate = Some((body.range, reference));
            }
            Checks::Next(_) | Checks::Property { .. } => {}
        }
        self.walk(body, &scope, name, depth + 1)
    }

    fn enter(
        &mut self,
        def: DefRef<'a>,
        access: Access,
        site: Option<&CallSite<'_, 'a>>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        let arity = site.map_or(0, |site| site.args.len());
        if def.arity() != arity {
            return Err(format!("cannot resolve the arguments of {name}"));
        }
        let (source, written) = self
            .levels
            .resolver
            .written(def.written())
            .ok_or_else(|| format!("cannot locate the body of {name}"))?;
        let DefKind::Op { params, body } = &written.kind else {
            return Err(format!("cannot split {name} as an operator"));
        };
        let mut inner = Scope::top(source, self.levels.enter(def, access)?);
        if site.is_none()
            && !inner.in_subst
            && matches!(
                self.checks,
                Checks::Property {
                    lasso_target: true,
                    ..
                }
            )
            && self.levels.whole_temporal_family(&inner.context, body)?
        {
            return Ok(());
        }
        inner.target_name = (name != def.name()).then(|| def.name().to_string());
        if let Some(site) = site {
            inner.in_subst |= site.caller.in_subst;
            if !site.args.is_empty() {
                self.bind_arguments(&mut inner, params, site, false)?;
            }
        }
        if arity == 0 {
            // Preserve the defining module's lexical scope for a whole
            // inherited predicate. A split clause is not the whole body.
            let root = self.levels.resolver.spec.root();
            if !inner.context.in_root() && !inner.context.access.has_substitutions() {
                let reference = if let Some(whole) =
                    site.and_then(|s| s.caller.whole_predicate(s.expr))
                {
                    Some(whole.clone())
                } else if root
                    .definition(def.name())
                    .is_some_and(|d| d.key() == def.key())
                {
                    let selector = if self.levels.resolver.calls.get(root, def.name()).is_some() {
                        "!:"
                    } else {
                        ""
                    };
                    Some(Formula::plain(format!("\n{}{selector}", def.name())))
                } else {
                    None
                };
                inner.predicate = reference.map(|f| (body.range, f));
            }
            return self.nullary(body, inner, site, name, depth);
        }
        self.walk(body, &inner, name, depth + 1)
    }

    fn bind_arguments(
        &mut self,
        inner: &mut Scope<'a>,
        params: &[Decl],
        site: &CallSite<'_, 'a>,
        local: bool,
    ) -> Result<(), String> {
        let caller = site.caller;
        if site.args.len() != params.len() || caller.in_subst {
            return Err(format!("cannot bind {} through an instance", site.written));
        }
        let saved = Rc::new(caller.clone());
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        for (param, &arg) in params.iter().zip(site.args) {
            let name = &*param.name.name;
            inner.definitions.remove(name);
            if let Argument::Expr(e) = arg {
                caller.context.check_copy(e)?;
            }
            let call = match (param.arity, arg) {
                (0, Argument::Expr(expr)) => {
                    inner
                        .definitions
                        .insert(name.into(), Local::Argument(expr, saved.clone()));
                    Call::Atom(self.levels.expr(&caller.context, expr)?)
                }
                (0, _) => return Err(format!("expected an expression for {name}")),
                (arity, Argument::Operator(op)) => {
                    if let OpOrExpr::Op(ident) = op {
                        caller.context.check_name(&ident.name)?;
                    }
                    self.levels.resolver.operator(&caller.context, op, arity)?
                }
                (arity, Argument::Expr(expr)) => {
                    self.levels
                        .resolver
                        .operator_expr(&caller.context, expr, arity)?
                }
            };
            inner.context.bind_local(name, param.arity, call);
            parameters.push(placed(inner.text, param.range).ok_or("cannot locate a parameter")?);
            arguments.push(placed(caller.text, arg.range()).ok_or("cannot locate an argument")?);
        }
        inner.frames.clone_from(&caller.frames);
        inner.frames.push(Frame::Call {
            parameters: parameters.join(", "),
            arguments: arguments.join(", "),
            local,
        });
        Ok(())
    }

    fn call_site(
        &mut self,
        site: CallSite<'_, 'a>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        let CallSite {
            caller,
            expr,
            written,
            args,
        } = site;
        let ctx = &caller.context;
        if args.is_empty() {
            match written {
                "TRUE" => return Ok(()),
                "FALSE" | "BOOLEAN" | "STRING" => {
                    return Err(format!("{written} is not a true formula"));
                }
                _ => {}
            }
        }
        if ctx.arity(written).is_some_and(|arity| arity != args.len()) {
            return Err(format!("wrong arity for {written}"));
        }
        if let Some(local) = caller.definitions.get(written) {
            return match local {
                Local::Argument(arg, lexical) => {
                    let mut outer = (**lexical).clone();
                    outer.in_subst |= caller.in_subst;
                    self.walk(arg, &outer, name, depth + 1)
                }
                Local::Let { def, recursive } => {
                    let DefKind::Op { params, body } = &def.kind else {
                        return Err(format!("{written} is not a formula"));
                    };
                    if params.is_empty() {
                        return self.nullary(body, caller.clone(), Some(&site), written, depth);
                    }
                    if !site.unfold(*recursive) {
                        return self.leaf(expr, caller, name, false);
                    }
                    let mut inner = caller.clone();
                    self.bind_arguments(&mut inner, params, &site, true)?;
                    self.walk(body, &inner, written, depth + 1)
                }
            };
        }
        match self.levels.resolver.call(ctx, written)? {
            Call::Value(Value::Bool(true)) if args.is_empty() => Ok(()),
            Call::Value(_) => Err(format!("{written} is not a true formula")),
            Call::Definition(def, access) if site.unfold(def.is_recursive()) => {
                self.enter(def, access, Some(&site), written, depth)
            }
            Call::Method(_) if args.is_empty() => {
                Err(format!("{written} names a Java method, not a formula"))
            }
            Call::Method(_) | Call::Definition(..) => self.leaf(expr, caller, name, false),
            Call::Atom(Level::Constant) if args.is_empty() => Err(format!(
                "cannot establish a true constant property {written}"
            )),
            Call::Atom(_) => self.leaf(expr, caller, name, true),
        }
    }

    fn symbolic_call(
        &mut self,
        expr: &'a Expr,
        scope: &Scope<'a>,
        name: &str,
        depth: usize,
        op: &str,
        args: &[Argument<'a>],
    ) -> Result<(), String> {
        let written = canonical_name(op).unwrap_or(op);
        if scope.context.user_operator(written) {
            self.call_site(
                CallSite {
                    caller: scope,
                    expr,
                    written,
                    args,
                },
                name,
                depth,
            )
        } else {
            self.leaf(expr, scope, name, false)
        }
    }

    fn walk(
        &mut self,
        expr: &'a Expr,
        scope: &Scope<'a>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err(format!("{name} nests definitions too deep to follow"));
        }
        let ctx = &scope.context;
        let kind = &unparen(expr).kind;
        match kind {
            ExprKind::Conj(items) => items
                .iter()
                .try_for_each(|item| self.walk(item, scope, name, depth)),
            ExprKind::Infix(op, a, b) if matches!(&*op.name, "/\\" | "\\land") => {
                self.walk(a, scope, name, depth)?;
                self.walk(b, scope, name, depth)
            }
            ExprKind::Prefix(op, inner) if &*op.name == "[]" => {
                if let ExprKind::Action {
                    square: true,
                    action,
                    sub,
                } = &unparen(inner).kind
                {
                    return self.action(action, sub, scope, name);
                }
                if self.levels.expr(ctx, inner)? <= Level::State {
                    if matches!(self.checks, Checks::Next(_)) {
                        return Err(format!("TLC rejects a boxed state predicate in {name}"));
                    }
                    let operand = match &unparen(inner).kind {
                        ExprKind::Name(id) if id.path.iter().all(|part| part.args.is_none()) => {
                            Some(
                                direct_call(id)
                                    .ok_or_else(|| format!("cannot name a selector of {name}"))?,
                            )
                        }
                        _ => None,
                    };
                    self.push(
                        scope,
                        operand.as_deref().unwrap_or(name),
                        ClauseKind::Invariant,
                        scope.formula(inner)?,
                    );
                }
                Ok(())
            }
            ExprKind::Let(items, body) => {
                scope.context.check_copy(expr)?;
                let mut inner = scope.clone();
                self.levels.bind_let(&mut inner.context, items)?;
                let mut frame = String::new();
                let mut recursive = BTreeSet::new();
                for item in items {
                    match item {
                        LetItem::Def(def) => {
                            let key = canonical_name(&def.name.name).unwrap_or(&def.name.name);
                            inner.definitions.insert(
                                key.to_string(),
                                Local::Let {
                                    def,
                                    recursive: recursive.contains(key),
                                },
                            );
                            frame.push_str(
                                &placed(scope.text, def.range).ok_or("cannot locate a LET")?,
                            );
                        }
                        LetItem::Recursive(decls) => {
                            recursive.extend(decls.iter().map(|d| &*d.name.name));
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
                inner.frames.push(Frame::Let(frame));
                self.walk(body, &inner, name, depth)
            }
            ExprKind::Name(id) => {
                let written =
                    direct_call(id).ok_or_else(|| format!("cannot split a selector of {name}"))?;
                let args: Vec<_> = id
                    .last()
                    .args
                    .iter()
                    .flat_map(|a| &a.items)
                    .map(|arg| match arg {
                        OpOrExpr::Expr(expr) => Argument::Expr(expr),
                        OpOrExpr::Op(_) | OpOrExpr::Lambda(_) => Argument::Operator(arg),
                    })
                    .collect();
                self.call_site(
                    CallSite {
                        caller: scope,
                        expr,
                        written: &written,
                        args: &args,
                    },
                    name,
                    depth,
                )
            }
            ExprKind::Prefix(op, a) | ExprKind::Postfix(op, a) => {
                self.symbolic_call(expr, scope, name, depth, &op.name, &[Argument::Expr(a)])
            }
            ExprKind::Infix(op, a, b) => self.symbolic_call(
                expr,
                scope,
                name,
                depth,
                &op.name,
                &[Argument::Expr(a), Argument::Expr(b)],
            ),
            ExprKind::Quant {
                quant: Quant::Forall,
                bounds,
                ..
            } if matches!(self.checks, Checks::Property { .. }) => {
                for bound in bounds {
                    if self.levels.expr(ctx, &bound.set)? != Level::Constant {
                        if self.levels.expr(ctx, expr)? > Level::State {
                            return Err(format!(
                                "cannot split a non-state universal property in {name}"
                            ));
                        }
                        return self.leaf(expr, scope, name, false);
                    }
                }
                Err(format!(
                    "cannot enumerate the constant bounds of \\A in {name}"
                ))
            }
            ExprKind::TemporalQuant { .. } if matches!(self.checks, Checks::Next(_)) => {
                Err(format!("TLC rejects a temporal quantifier in {name}"))
            }
            ExprKind::Number(_)
            | ExprKind::Decimal(..)
            | ExprKind::Str(_)
            | ExprKind::Paren(_)
            | ExprKind::Select(..)
            | ExprKind::Label { .. }
            | ExprKind::Disj(_)
            | ExprKind::Times(_)
            | ExprKind::SetEnum(_)
            | ExprKind::Tuple(_)
            | ExprKind::BareBracket { .. }
            | ExprKind::FcnAppl(..)
            | ExprKind::SetOfFcns(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::If(..)
            | ExprKind::Case { .. }
            | ExprKind::SetOfAll(..)
            | ExprKind::FcnConst(..)
            | ExprKind::Quant { .. }
            | ExprKind::SubsetOf(..)
            | ExprKind::Choose { .. }
            | ExprKind::UnboundQuant { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. }
            | ExprKind::Action { .. } => self.leaf(expr, scope, name, false),
        }
    }

    fn leaf(
        &mut self,
        expr: &Expr,
        scope: &Scope<'a>,
        name: &str,
        strict: bool,
    ) -> Result<(), String> {
        if matches!(self.checks, Checks::Next(_)) {
            return Ok(());
        }
        match self.levels.expr(&scope.context, expr)? {
            Level::Constant | Level::State => {
                let formula = match scope.whole_predicate(expr) {
                    Some(reference) => reference.clone(),
                    None => scope.formula(expr)?,
                };
                self.push(scope, name, ClauseKind::Init, formula)
            }
            Level::Action => {
                return Err(format!(
                    "{name} has an action-level clause, which TLC rejects"
                ));
            }
            Level::Temporal if strict => {
                return Err(format!(
                    "TLC splits {name} further than the validator follows"
                ));
            }
            Level::Temporal => {}
        }
        Ok(())
    }

    fn action(
        &mut self,
        action: &Expr,
        sub: &Expr,
        scope: &Scope<'a>,
        name: &str,
    ) -> Result<(), String> {
        match &mut self.checks {
            Checks::Property { .. } => self.push(
                scope,
                name,
                ClauseKind::Action {
                    sub: scope.formula(sub)?.body,
                },
                scope.formula(action)?,
            ),
            Checks::Next(actions) => {
                let ctx = &scope.context;
                let text = if let Some(prefix) = ctx
                    .access
                    .prefix()
                    .filter(|_| ctx.access.has_substitutions())
                {
                    // a qualified call retains the original substitutions
                    let hidden = || {
                        format!("cannot write the next-state action of {name} through an instance")
                    };
                    let ExprKind::Name(id) = &unparen(action).kind else {
                        return Err(hidden());
                    };
                    let op = &id.simple().ok_or_else(hidden)?.name;
                    let Call::Definition(def, access) = self.levels.resolver.call(ctx, op)? else {
                        return Err(hidden());
                    };
                    if def.arity() != 0 {
                        return Err(hidden());
                    }
                    let body = if access.prefix().is_some() {
                        let qualified = format!("{prefix}{op}");
                        let visible = self
                            .levels
                            .resolver
                            .spec
                            .root()
                            .definition(&qualified)
                            .ok_or_else(hidden)?;
                        if visible.written().key() != def.written().key() {
                            return Err(hidden());
                        }
                        format!("\n{qualified}")
                    } else {
                        format!("\n{}!:", def.name())
                    };
                    Formula {
                        body,
                        frames: scope.frames.clone(),
                    }
                } else {
                    scope.formula(action)?
                };
                actions.push(text);
            }
        }
        Ok(())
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
    /// `cfg`; `work` holds a syntax check of the wrapper
    pub(super) fn load(
        spec: &Path,
        classpath: &[PathBuf],
        library: &[PathBuf],
        cfg: &TlcCfg,
        work: &Path,
        lasso_target: Option<&str>,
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

        let mut levels = Levels::new(Resolver {
            methods: methods::Methods::installed(classpath),
            checked: &checked,
            spec: resolved,
            calls: cfg.calls(resolved),
        });
        let mut clauses = Vec::new();
        let split = cfg.properties.iter().try_for_each(|name| {
            Splitter {
                levels: &mut levels,
                checks: Checks::Property {
                    name,
                    lasso_target: lasso_target == Some(name.as_str()),
                    clauses: &mut clauses,
                },
            }
            .configured(cfg, name)
            .map_err(|why| format!("PROPERTY {name}: {why}"))
        });
        let next = match &cfg.behavior {
            Behavior::InitNext { next, .. } => {
                Ok(Formula::plain(format!("\n{}", cfg.configured(next))))
            }
            Behavior::Specification(spec) => {
                let mut actions = Vec::new();
                Splitter {
                    levels: &mut levels,
                    checks: Checks::Next(&mut actions),
                }
                .configured(cfg, spec)
                .and_then(|()| match actions.as_slice() {
                    [a] => Ok(a.clone()),
                    _ => Err(format!(
                        "SPECIFICATION {spec} has {} [][A]_v clauses, not one",
                        actions.len()
                    )),
                })
            }
        };

        let info = Self {
            root_name: root.name().to_string(),
            variables: root.variables().into_iter().map(|v| v.name).collect(),
            arities: root
                .definitions()
                .map(|d| (d.name().to_string(), d.arity()))
                .collect(),
            clauses: split.map(|()| clauses),
            next,
            tlc_get,
            root: copy,
        };
        // the original module can see LOCAL names that the wrapper cannot
        // name directly. Check writability, never use the copy's static levels
        fs::create_dir_all(work).map_err(|e| format!("creating {}: {e}", work.display()))?;
        let path = work.join(format!("{PROBE}.tla"));
        let mut module = info.module_head(PROBE);
        if let Ok(clauses) = &info.clauses {
            for (k, clause) in clauses.iter().enumerate() {
                let text = &clause.formula.body;
                let formula = match &clause.kind {
                    ClauseKind::Action { sub } => format!("({text}) \\/ UNCHANGED ({sub})"),
                    _ => text.clone(),
                };
                clause
                    .formula
                    .define(&mut module, &format!("{PROBE}_{k}"), formula);
            }
        }
        if let Ok(next) = &info.next {
            next.define(&mut module, &format!("{PROBE}_Next"), next.body.clone());
        }
        module.push_str("====\n");
        fs::write(&path, module).map_err(|e| format!("writing {}: {e}", path.display()))?;
        check(&path, &lib).map_err(|why| format!("cannot write clauses in the wrapper: {why}"))?;
        Ok(info)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::trace_validate::cfg::parse_cfg;

    fn load(dir: &Path, name: &str, tla: &str, cfg: &str) -> SpecInfo {
        let spec = dir.join(format!("{name}.tla"));
        fs::write(&spec, tla).expect("write");
        let cfg = parse_cfg(cfg).expect("cfg");
        SpecInfo::load(
            &spec,
            &[],
            &[],
            &cfg,
            &dir.join(format!("work-{name}")),
            None,
        )
        .expect("loads")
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
                (c.property, c.name, kind, flat(&c.formula.body))
            })
            .collect()
    }

    #[test]
    fn replay_does_not_turn_constant_formulas_or_split_instances_into_single_checks() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Inner.tla"),
            r"---- MODULE Inner ----
VARIABLE x
Both == x = 0 /\ TRUE
Local == LET A == x = 0 IN A
All == \A n \in {0} : x = n
====",
        )
        .unwrap();
        for prop in [
            "FALSE", "BOOLEAN", "STRING", "1 = 1", "I!Both", "I!Local", "I!All",
        ] {
            let info = load(
                dir.path(),
                "Outer",
                &format!(
                    "---- MODULE Outer ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE Inner\nProp == {prop}\n===="
                ),
                "INIT Init NEXT Next PROPERTY Prop",
            );
            let why = info.clauses.expect_err(prop);
            assert!(why.contains("PROPERTY Prop:"), "{prop}: {why}");
        }
    }

    #[test]
    fn a_specification_cannot_hide_a_state_box_or_temporal_quantifier_beside_next() {
        let dir = tempfile::tempdir().unwrap();
        for (extra, reason) in [
            (r"[](x = 0)", "boxed state predicate"),
            (r"(\EE y : []<>(y = 0))", "temporal quantifier"),
        ] {
            let info = load(
                dir.path(),
                "BadSpec",
                &format!(
                    "---- MODULE BadSpec ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x /\\ {extra}\n===="
                ),
                "SPECIFICATION Spec",
            );
            let why = info.next.expect_err(extra);
            assert!(why.contains(reason), "{extra}: {why}");
        }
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
        let sub = ClauseKind::Action { sub: "x".into() };
        let s = |a: &str, b: &str, k: ClauseKind, t: &str| {
            (a.to_string(), b.to_string(), k, t.to_string())
        };
        assert_eq!(
            kinds(&info),
            [
                s("Alias", "Small", ClauseKind::Invariant, "(Small)"),
                s("ByCall", "Bounded", ClauseKind::Invariant, "(x < n)"),
                s("ByCall", "Bounded", sub, "x' >= x"),
                s("ByLet", "ByLet", ClauseKind::Invariant, "(x < k)"),
                s("Both", "Start", ClauseKind::Init, "x = 0"),
                s("Swapped", "Swapped", ClauseKind::Invariant, "(y = 0)"),
            ]
        );
        let clauses = info.clauses.as_ref().unwrap();
        assert_eq!(clauses.last().unwrap().target_name.as_deref(), Some("Real"));
        assert_eq!(clauses[1].formula.frames, clauses[2].formula.frames);
        assert!(matches!(clauses[1].formula.frames.as_slice(),
            [Frame::Call { parameters, arguments, .. }] if parameters.trim() == "n" && arguments.trim() == "4"));
        assert!(
            matches!(clauses[3].formula.frames.as_slice(), [Frame::Let(defs)] if defs.trim() == "k == 2")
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
        assert_eq!(info.next.as_ref().unwrap().body.trim(), "Next!:");
        assert_eq!(
            kinds(&info),
            [
                (
                    "Start".into(),
                    "Start".into(),
                    ClauseKind::Init,
                    "x = 0".into()
                ),
                (
                    "Bound".into(),
                    "Bound".into(),
                    ClauseKind::Invariant,
                    "(x < 3)".into()
                ),
                (
                    "Nested".into(),
                    "Bound".into(),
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
                "P".into(),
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
                    "Body".into(),
                    ClauseKind::Invariant,
                    "(x < 1)".into()
                ),
                (
                    "Initial".into(),
                    "Start".into(),
                    ClauseKind::Init,
                    "I!Alias".into()
                ),
                (
                    "ViaAlias".into(),
                    "Foo".into(),
                    ClauseKind::Invariant,
                    "(x < 9)".into()
                ),
            ]
        );
    }

    #[test]
    fn the_bound_includes_every_operand_except_under_fixed_level_operators() {
        let dir = tempfile::tempdir().unwrap();
        let info = load(
            dir.path(),
            "Bounds",
            r"---- MODULE Bounds ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
High == <>(x = 0)
Low == x < 1
Flag == TRUE
Ignore(a) == TRUE
Live == []<>(x >= 0)
Early == []High
StillState == [](ENABLED Next)
All == /\ [](LET Unused == Flag IN TRUE)
       /\ []Ignore(Flag)
       /\ [](CASE TRUE -> TRUE [] OTHER -> Flag)
       /\ [](\A n \in {Flag} : n)
       /\ []((CHOOSE n \in {TRUE} : Flag) = TRUE)
       /\ []([a |-> <<Flag>>].a = <<TRUE>>)
       /\ []([n \in {0} |-> Flag][0])
       /\ []([<<TRUE>> EXCEPT ![1] = Flag][1])
====",
            "INIT Init NEXT Next PROPERTY Early All StillState CONSTANT High <- Low Flag <- Live",
        );
        assert_eq!(
            kinds(&info),
            [
                (
                    "Early".into(),
                    "High".into(),
                    ClauseKind::Invariant,
                    "High".into()
                ),
                (
                    "StillState".into(),
                    "StillState".into(),
                    ClauseKind::Invariant,
                    "(ENABLED Next)".into()
                ),
            ]
        );
    }

    #[test]
    fn operator_arguments_and_enclosing_scopes_do_not_raise_a_box_operand() {
        let dir = tempfile::tempdir().unwrap();
        let info = load(
            dir.path(),
            "Operator",
            r"---- MODULE Operator ----
EXTENDS Integers
VARIABLE x
CONSTANT Op(_)
Init == x = 0
Next == x' = x + 1
Temp(n) == []<>(x = n)
Ignore(F(_)) == x < 1
Apply(F(_)) == []F(0)
Wrap(a) == [](x < 1)
ByName == []Ignore(Temp)
ByConfig == []Ignore(Op)
Applied == Apply(Op)
Outside == LET Unused == Temp(0) IN Wrap(Temp(0))
Inside == [](LET Unused == Temp(0) IN x < 1)
====",
            "INIT Init NEXT Next CONSTANT Op <- Temp PROPERTY ByName ByConfig Applied Outside Inside",
        );
        let clauses = info.clauses.unwrap();
        assert_eq!(
            clauses
                .iter()
                .map(|c| (c.property.as_str(), &c.kind))
                .collect::<Vec<_>>(),
            [
                ("ByName", &ClauseKind::Invariant),
                ("ByConfig", &ClauseKind::Invariant),
                ("Outside", &ClauseKind::Invariant)
            ]
        );
        assert!(matches!(
            clauses[2].formula.frames.as_slice(),
            [Frame::Let(_), Frame::Call { .. }]
        ));
    }

    #[test]
    fn substitution_context_survives_nested_instances_and_shared_bodies() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Base.tla"),
            "---- MODULE Base ----\nVARIABLE x\nBody == []<>(x = 0)\nP == Body\n====",
        )
        .unwrap();
        fs::write(
            dir.path().join("Middle.tla"),
            "---- MODULE Middle ----\nVARIABLE x\nI == INSTANCE Base\nAlias == I!P\n====",
        )
        .unwrap();
        let source = r"---- MODULE Outer ----
VARIABLES x, y
A == INSTANCE Middle WITH x <- x
B == INSTANCE Middle WITH x <- y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
Bound == [](x = 0)
Identity == A!Alias
Changed == B!Alias
====";
        let cfg = |properties| {
            format!("INIT Init NEXT Next PROPERTY {properties} CONSTANT Body <- [Base] Bound")
        };
        let identity = load(dir.path(), "Outer", source, &cfg("Identity"));
        assert_eq!(
            kinds(&identity),
            [(
                "Identity".into(),
                "Body".into(),
                ClauseKind::Invariant,
                "(x = 0)".into()
            )]
        );
        let changed = load(dir.path(), "Outer", source, &cfg("Identity Changed"));
        let why = changed.clauses.unwrap_err();
        assert!(
            why.contains("PROPERTY Changed")
                && why.contains("through an instance with substitutions"),
            "{why}"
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
            &[],
            &cfg,
            &dir.path().join("w2"),
            None,
        )
        .expect("loads");
        assert_eq!(
            kinds(&info),
            [(
                "Type".to_string(),
                "I!Typed".to_string(),
                ClauseKind::Init,
                "I!Typed".to_string()
            )]
        );
    }
}
