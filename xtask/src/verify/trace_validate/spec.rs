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

mod resolve;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use warpspec_syntax::ast::{
    DefKind, Expr, ExprKind, GeneralId, LetItem, Module, OpOrExpr, PathKind, Unit,
};
use warpspec_syntax::cfg::Value;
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
    pub kind: ClauseKind,
    pub formula: Formula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Frame {
    Let(String),
    Call {
        parameters: String,
        arguments: String,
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

    /// Keep each callee in its own lexical scope, outside its caller's LETs
    pub(super) fn define(&self, module: &mut String, name: &str, mut expression: String) {
        for (i, frame) in self.frames.iter().enumerate().rev() {
            expression = match frame {
                Frame::Let(defs) => format!("LET{defs}\nIN ({expression})"),
                Frame::Call {
                    parameters,
                    arguments,
                } => {
                    let helper = format!("{name}_Call{i}");
                    let _ = writeln!(module, "{helper}({parameters}) == {expression}");
                    format!("{helper}({arguments})")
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
    Let(&'a Expr),
    Argument(&'a Expr, Rc<Scope<'a>>),
}

/// Wrapper text and lexical bindings around a clause
#[derive(Clone)]
struct Scope<'a> {
    text: &'a str,
    context: Context<'a>,
    frames: Vec<Frame>,
    definitions: BTreeMap<String, Local<'a>>,
}

impl<'a> Scope<'a> {
    fn top(text: &'a str, context: Context<'a>) -> Self {
        Self {
            text,
            context,
            frames: Vec::new(),
            definitions: BTreeMap::new(),
        }
    }

    fn formula(&self, range: Range) -> Result<Formula, String> {
        if self.context.access.prefix().is_some() {
            return Err("cannot write a state or action clause through an instance".into());
        }
        let body = placed(self.text, range).ok_or("cannot locate a formula's text")?;
        Ok(Formula {
            body,
            frames: self.frames.clone(),
        })
    }
}

enum Site<'s, 'a> {
    Configured(String),
    Call {
        caller: &'s Scope<'a>,
        expr: &'a Expr,
        written: &'s str,
        args: &'a [OpOrExpr],
    },
}

enum Checks<'s> {
    Property {
        name: &'s str,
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
        self.enter(
            def,
            Access::Root,
            Site::Configured(format!("\n{op}")),
            name,
            0,
        )
    }

    fn push(&mut self, name: &str, kind: ClauseKind, formula: Formula) {
        if let Checks::Property {
            name: property,
            clauses,
        } = &mut self.checks
        {
            clauses.push(Clause {
                property: (*property).into(),
                name: name.into(),
                kind,
                formula,
            });
        }
    }

    fn enter(
        &mut self,
        def: DefRef<'a>,
        access: Access,
        site: Site<'_, 'a>,
        name: &str,
        depth: usize,
    ) -> Result<(), String> {
        let arity = match &site {
            Site::Configured(_) => 0,
            Site::Call { args, .. } => args.len(),
        };
        if def.arity() != arity {
            return Err(format!("cannot resolve the arguments of {}", def.name()));
        }
        // keep constant aliases open: TLC consumes TRUE and rejects a false
        // value binding rather than scheduling an initial-state check
        if arity == 0 && self.levels.state_predicate(def, access.clone())? {
            if matches!(self.checks, Checks::Next(_)) {
                return Ok(());
            }
            if access.prefix().is_some() {
                return Err(format!("cannot write {name} through an instance"));
            }
            let text = match site {
                Site::Configured(text) => Formula::plain(text),
                Site::Call { written, .. } if def.name() != written => {
                    Formula::plain(format!("\n{}!:", def.name()))
                }
                Site::Call { caller, expr, .. } => caller.formula(expr.range)?,
            };
            self.push(name, ClauseKind::Init, text);
            return Ok(());
        }
        let context = self.levels.enter(def, access)?;
        let (source, written) = self
            .levels
            .resolver
            .written(def.written())
            .ok_or_else(|| format!("cannot locate the body of {name}"))?;
        let DefKind::Op { params, body } = &written.kind else {
            return Err(format!("cannot split {name} as an operator"));
        };
        let mut inner = Scope::top(source, context);
        if let Site::Call { caller, args, .. } = site
            && !args.is_empty()
        {
            let saved = Rc::new(caller.clone());
            if args.len() != params.len() {
                return Err(format!(
                    "cannot bind {name} through a parameterized instance"
                ));
            }
            let mut parameters = Vec::new();
            let mut arguments = Vec::new();
            for (param, arg) in params.iter().zip(args) {
                let name = &*param.name.name;
                let call = if param.arity == 0 {
                    let OpOrExpr::Expr(expr) = arg else {
                        return Err(format!("expected an expression for {name}"));
                    };
                    inner
                        .definitions
                        .insert(name.into(), Local::Argument(expr, saved.clone()));
                    Call::Atom(self.levels.expr(&caller.context, expr)?)
                } else {
                    self.levels
                        .resolver
                        .operator(&caller.context, arg, param.arity)?
                };
                inner.context.bind_local(name, param.arity, call);
                parameters.push(placed(source, param.range).ok_or("cannot locate a parameter")?);
                arguments
                    .push(placed(caller.text, arg.range()).ok_or("cannot locate an argument")?);
            }
            if caller.context.access.prefix().is_some() {
                return Err(format!(
                    "cannot write arguments of {name} through an instance"
                ));
            }
            inner.frames.clone_from(&caller.frames);
            inner.frames.push(Frame::Call {
                parameters: parameters.join(", "),
                arguments: arguments.join(", "),
            });
        }
        self.walk(body, &inner, def.name(), depth + 1)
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
        match &unparen(expr).kind {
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
                if matches!(self.checks, Checks::Property { .. })
                    && self.levels.expr(ctx, inner)? <= Level::State
                {
                    let operand = match &unparen(inner).kind {
                        ExprKind::Name(id) if id.last().args.is_none() => direct_call(id),
                        _ => None,
                    };
                    self.push(
                        operand.as_deref().unwrap_or(name),
                        ClauseKind::Invariant,
                        scope.formula(inner.range)?,
                    );
                }
                Ok(())
            }
            ExprKind::Let(items, body) => {
                let mut inner = scope.clone();
                self.levels.bind_let(&mut inner.context, items)?;
                let mut frame = String::new();
                for item in items {
                    match item {
                        LetItem::Def(def) => {
                            if let DefKind::Op { params, body } = &def.kind
                                && params.is_empty()
                            {
                                inner
                                    .definitions
                                    .insert(def.name.name.to_string(), Local::Let(body));
                            }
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
                inner.frames.push(Frame::Let(frame));
                self.walk(body, &inner, name, depth)
            }
            ExprKind::Name(id) => {
                let Some(written) = direct_call(id) else {
                    if self.levels.expr(ctx, expr)? <= Level::State {
                        return self.leaf(expr, scope, name, true);
                    }
                    return Err(format!("cannot split a selector of {name}"));
                };
                let args = id.last().args.as_ref().map_or(&[][..], |a| &a.items);
                if let Some(local) = scope.definitions.get(&written) {
                    return match local {
                        Local::Let(body) => self.walk(body, scope, &written, depth + 1),
                        Local::Argument(arg, caller) => self.walk(arg, caller, name, depth + 1),
                    };
                }
                match self.levels.resolver.call(ctx, &written)? {
                    Call::Value(Value::Bool(true)) => Ok(()),
                    Call::Value(_) => Err(format!("{written} is not a true formula")),
                    Call::Definition(def, access) => self.enter(
                        def,
                        access,
                        Site::Call {
                            caller: scope,
                            expr,
                            written: &written,
                            args,
                        },
                        name,
                        depth,
                    ),
                    Call::Atom(_) => self.leaf(expr, scope, name, true),
                }
            }
            _ => self.leaf(expr, scope, name, false),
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
                self.push(name, ClauseKind::Init, scope.formula(expr.range)?)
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
                name,
                ClauseKind::Action {
                    sub: scope.formula(sub.range)?.body,
                },
                scope.formula(action.range)?,
            ),
            Checks::Next(actions) => {
                let ctx = &scope.context;
                let text = if let Some(prefix) = ctx.access.prefix() {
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
                    if access.prefix().is_some() {
                        Formula::plain(format!("\n{prefix}{op}"))
                    } else {
                        Formula::plain(format!("\n{}!:", def.name()))
                    }
                } else {
                    scope.formula(action.range)?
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

        let mut levels = Levels::new(Resolver {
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
                (c.property, c.name, kind, flat(&c.formula.body))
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
                // TLC names a clause by the operator it entered, not one it found to be a predicate
                s("Both", "Both", ClauseKind::Init, "Start"),
                s("Swapped", "Real", ClauseKind::Invariant, "(y = 0)"),
            ]
        );
        let clauses = info.clauses.as_ref().unwrap();
        assert_eq!(clauses[1].formula.frames, clauses[2].formula.frames);
        assert!(matches!(clauses[1].formula.frames.as_slice(),
            [Frame::Call { parameters, arguments }] if parameters.trim() == "n" && arguments.trim() == "4"));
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
                "Bound".into(),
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
