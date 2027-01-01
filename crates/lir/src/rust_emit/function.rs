//! A function as Rust: its signature, statements and control flow

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use super::borrow::writes;
use super::inline::Inline;
use super::literal::{fmt_int_pat, fmt_ty};
use super::scope::{BindingKind, Scope};
use super::{EmittedFeatures, R, RustOptions, SINK_PARAM, VISIT_PARAM};
use crate::build::{is_rust_keyword, reachable_stmts};
use crate::ir::{Arm, Block, Expr, ExprKind, Func, HostFn, Label, Local, Pass, Place, Stmt, Ty};
use crate::walk::{Node, Walk};

pub(super) struct FnEmitter<'a> {
    pub(super) f: &'a Func,
    emitted_name: &'a str,
    pub(super) scope: Scope<'a>,
    pub(super) fn_passes: &'a HashMap<&'a str, Vec<Pass>>,
    pub(super) const_names: &'a HashSet<&'a str>,
    pub(super) w_is_usize: bool,
    pub(super) opts: &'a RustOptions,
    pub(super) features: &'a mut EmittedFeatures,
    /// Hygienic sink parameter identifier (disambiguated against all constants/globals).
    pub(super) sink_param: String,
    /// Hygienic trace visitor parameter identifier (disambiguated against all constants/globals).
    pub(super) visit_param: String,
    /// Valid, unique Rust identifier per local slot.
    names: Vec<String>,
    /// All identifiers already in use in this function (locals, globals, temporaries).
    used_names: HashSet<String>,
    /// Whether each local is owned, `&T`, or `&mut T`.
    kinds: Vec<BindingKind>,
    /// Target place of each `Stmt::LetRef` local for alias-aware borrow conflict detection.
    pub(super) ref_aliases: HashMap<u32, Place>,
    pub(super) out: String,
    pub(super) ind: usize,
    temp_counter: u32,
    /// Whether the function takes a trace walk's sink ([`SinkProtocol::Trace`](crate::ir::SinkProtocol::Trace))
    pub(super) trace_sink: bool,
    /// The inlining attribute written before it
    pub(super) inline: Inline,
}

impl<'a> FnEmitter<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        f: &'a Func,
        emitted_name: &'a str,
        scope: Scope<'a>,
        fn_passes: &'a HashMap<&'a str, Vec<Pass>>,
        const_names: &'a HashSet<&'a str>,
        w_is_usize: bool,
        reserved_globals: &HashSet<String>,
        opts: &'a RustOptions,
        features: &'a mut EmittedFeatures,
    ) -> R<Self> {
        let n = f.locals.len();
        let mut names = Vec::with_capacity(n);
        let mut used: HashSet<String> = HashSet::new();
        for g in reserved_globals {
            used.insert(g.clone());
        }
        let alloc_unique = |base: &str, used: &mut HashSet<String>| -> String {
            if used.insert(base.to_string()) {
                base.to_string()
            } else {
                let sep = if base.ends_with('_') { "" } else { "_" };
                let mut k: u64 = 1;
                loop {
                    let cand = format!("{base}{sep}{k}");
                    if used.insert(cand.clone()) {
                        return cand;
                    }
                    k += 1;
                }
            }
        };
        let sink_param = alloc_unique(SINK_PARAM, &mut used);
        let visit_param = alloc_unique(VISIT_PARAM, &mut used);
        for decl in &f.locals {
            let base = sanitize_ident(&decl.name);
            names.push(alloc_unique(&base, &mut used));
        }

        let mut kinds = vec![BindingKind::Owned; n];
        for p in &f.params {
            let idx = p.local.0 as usize;
            if idx >= n {
                return Err(format!("parameter local {} out of range", p.local.0));
            }
            kinds[idx] = match p.pass {
                Pass::Value => BindingKind::Owned,
                Pass::Ref => BindingKind::Ref,
                Pass::RefMut => BindingKind::RefMut,
            };
        }
        let mut ref_aliases = HashMap::new();
        Node::Block(&f.body).try_visit(Walk::Reachable, &mut |node| -> R<()> {
            if let Node::Stmt(Stmt::LetRef {
                local,
                mutable,
                place,
            }) = node
            {
                let kind = kinds
                    .get_mut(local.0 as usize)
                    .ok_or_else(|| format!("unknown local {}", local.0))?;
                *kind = if *mutable {
                    BindingKind::RefMut
                } else {
                    BindingKind::Ref
                };
                ref_aliases.insert(local.0, place.clone());
            }
            if let Node::Place(place, access) = node
                && writes(access, fn_passes)
                && let Some(kind @ BindingKind::Owned) = kinds.get_mut(place.root().0 as usize)
            {
                *kind = BindingKind::Mutable;
            }
            Ok(())
        })?;

        Ok(Self {
            f,
            emitted_name,
            scope,
            fn_passes,
            const_names,
            w_is_usize,
            opts,
            features,
            sink_param,
            visit_param,
            names,
            used_names: used,
            kinds,
            ref_aliases,
            out: String::new(),
            ind: 1,
            temp_counter: 0,
            trace_sink: false,
            inline: Inline::Free,
        })
    }

    pub(super) fn fresh_temp(&mut self, prefix: &str) -> R<String> {
        loop {
            let id = self.temp_counter;
            self.temp_counter = self
                .temp_counter
                .checked_add(1)
                .ok_or("temporary counter overflow")?;
            let cand = format!("{prefix}{id}");
            if self.used_names.insert(cand.clone()) {
                return Ok(cand);
            }
        }
    }

    pub(super) fn emit(&mut self, dst: &mut String) -> R<()> {
        let mut params = Vec::new();
        for p in &self.f.params {
            let idx = p.local.0 as usize;
            let name = &self.names[idx];
            let ty = fmt_ty(&self.f.locals[idx].ty);
            let decl = match p.pass {
                Pass::Value => {
                    let m = if self.kinds[idx] == BindingKind::Mutable {
                        "mut "
                    } else {
                        ""
                    };
                    format!("{m}{name}: {ty}")
                }
                Pass::Ref => format!("{name}: &{ty}"),
                Pass::RefMut => format!("{name}: &mut {ty}"),
            };
            params.push(decl);
        }
        let mut generic_params = Vec::new();
        if self.f.sink {
            params.push(format!("{}: &mut S", self.sink_param));
            let bound = if self.trace_sink {
                "TraceSink"
            } else {
                self.scope.sink_trait()
            };
            generic_params.push(format!("S: {bound}"));
        }
        if self.scope.is_trace() {
            params.push(format!("{}: &mut V", self.visit_param));
            generic_params.push("V: Visit".into());
        }
        let generics = if generic_params.is_empty() {
            String::new()
        } else {
            format!("<{}>", generic_params.join(", "))
        };
        let ret = if self.f.ret.is_unit() {
            String::new()
        } else {
            format!(" -> {}", fmt_ty(&self.f.ret))
        };
        self.block(&self.f.body)?;
        if self.emitted_name.bytes().any(|b| b.is_ascii_uppercase())
            || self.emitted_name.contains("__")
        {
            writeln!(dst, "#[allow(non_snake_case)]").unwrap();
        }
        dst.push_str(self.inline.attr());
        writeln!(
            dst,
            "pub fn {}{generics}({}){ret} {{\n{}}}",
            self.emitted_name,
            params.join(", "),
            self.out
        )
        .unwrap();
        Ok(())
    }

    pub(super) fn local_name(&self, l: Local) -> R<&str> {
        self.names
            .get(l.0 as usize)
            .map(String::as_str)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    pub(super) fn local_kind(&self, l: Local) -> R<BindingKind> {
        self.kinds
            .get(l.0 as usize)
            .copied()
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn local_ty(&self, l: Local) -> R<&'a Ty> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn nested(&mut self, open: &str, b: &Block, close: &str) -> R<()> {
        self.line(open);
        self.ind += 1;
        self.block(b)?;
        self.ind -= 1;
        self.line(close);
        Ok(())
    }

    pub(super) fn block(&mut self, b: &Block) -> R<()> {
        for s in reachable_stmts(b) {
            self.stmt(s)?;
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let idx = local.0 as usize;
                let name = self.local_name(*local)?.to_string();
                let ty = fmt_ty(self.local_ty(*local)?);
                let m = if self.kinds[idx] == BindingKind::Mutable {
                    "mut "
                } else {
                    ""
                };
                let val = self.expr(init)?;
                self.line(&format!("let {m}{name}: {ty} = {val};"));
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let name = self.local_name(*local)?.to_string();
                let ty = fmt_ty(self.local_ty(*local)?);
                let rhs = self.place_ref(place, *mutable)?;
                let q = if *mutable { "&mut " } else { "&" };
                self.line(&format!("let {name}: {q}{ty} = {rhs};"));
            }
            Stmt::Assign { place, value } => {
                let lhs = self.place_lhs(place)?;
                let rhs = self.expr(value)?;
                self.line(&format!("{lhs} = {rhs};"));
            }
            Stmt::Expr(e) => {
                let code = self.expr(e)?;
                let is_path_or_lit = matches!(
                    e.kind,
                    ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Int(_) | ExprKind::Bool(_)
                );
                if e.ty.is_unit() && !is_path_or_lit {
                    self.line(&format!("{code};"));
                } else {
                    // `let _ = ...;` avoids `unused_must_use` and `path_statements` warnings
                    // while still evaluating side effects and panics.
                    self.line(&format!("let _ = {code};"));
                }
            }
            Stmt::If { cond, then, els } => {
                let c = self.expr(cond)?;
                match els {
                    None => self.nested(&format!("if {c} {{"), then, "}")?,
                    Some(els) => {
                        self.nested(&format!("if {c} {{"), then, "} else {")?;
                        self.ind += 1;
                        self.block(els)?;
                        self.ind -= 1;
                        self.line("}");
                    }
                }
            }
            Stmt::While { cond, body } => {
                let c = self.expr(cond)?;
                self.nested(&format!("while {c} {{"), body, "}")?;
            }
            Stmt::Loop { body } => self.nested("loop {", body, "}")?,
            Stmt::Break => self.line("break;"),
            Stmt::Continue => self.line("continue;"),
            Stmt::Return(v) => match v {
                Some(e) if !self.f.ret.is_unit() => {
                    let val = self.expr(e)?;
                    self.line(&format!("return {val};"));
                }
                Some(e) => {
                    let val = self.expr(e)?;
                    self.line(&format!("let _ = {val};"));
                    self.line("return;");
                }
                None => self.line("return;"),
            },
            Stmt::Labeled { label, body } => {
                // When a labeled block wraps a single `Switch` whose only exits to `label`
                // are trailing unit exits at the end of each arm (the shape `unit_switch`
                // produces), emit a plain Rust `match` directly so it stays idiomatic and
                // round-trips cleanly without nested synthetic labels.
                if let [Stmt::Switch { scrutinee, arms }] = reachable_stmts(body)
                    && arms.iter().all(|a| {
                        !arm_without_exit(a, *label)
                            .iter()
                            .any(|s| label_used(*label, Node::Stmt(s)))
                    })
                {
                    let stripped: Vec<Arm> = arms
                        .iter()
                        .map(|a| Arm {
                            cases: a.cases.clone(),
                            default: a.default,
                            body: Block {
                                stmts: arm_without_exit(a, *label).to_vec(),
                            },
                        })
                        .collect();
                    return self.switch(scrutinee, &stripped);
                }
                let open = if label_used(*label, Node::Block(body)) {
                    format!("'l{}: {{", label.0)
                } else {
                    "{".into()
                };
                self.nested(&open, body, "}")?;
            }
            Stmt::Exit { label, value } => match value {
                Some(e) => {
                    let val = self.expr(e)?;
                    // Wrap block-starting expressions in parens to avoid rustc's
                    // `break_with_label_and_loop` lint (`break 'l { ... }`).
                    if val.starts_with('{') || val.starts_with('\'') {
                        self.line(&format!("break 'l{} ({val});", label.0));
                    } else {
                        self.line(&format!("break 'l{} {val};", label.0));
                    }
                }
                None => self.line(&format!("break 'l{};", label.0)),
            },
            Stmt::Block(b) => self.nested("{", b, "}")?,
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    fn switch(&mut self, scrutinee: &Expr, arms: &[Arm]) -> R<()> {
        let it = scrutinee.ty.int().ok_or("switch on a non-integer")?;
        if arms.iter().filter(|a| a.default).count() > 1 {
            return Err("switch has more than one default arm".into());
        }
        let mut seen = HashSet::new();
        for c in arms.iter().flat_map(|a| &a.cases) {
            if !seen.insert(*c) {
                return Err(format!("duplicate switch case {c}"));
            }
        }
        let sc = self.expr(scrutinee)?;
        self.line(&format!("match {sc} {{"));
        self.ind += 1;
        // Specific case arms always precede the default arm, matching `interp` and `c`.
        for arm in arms.iter().filter(|a| !a.default) {
            if arm.cases.is_empty() {
                continue;
            }
            let pats = arm
                .cases
                .iter()
                .map(|&v| fmt_int_pat(it, v))
                .collect::<R<Vec<_>>>()?;
            self.nested(&format!("{} => {{", pats.join(" | ")), &arm.body, "}")?;
        }
        if let Some(def) = arms.iter().find(|a| a.default) {
            self.nested("_ => {", &def.body, "}")?;
        } else {
            self.line("_ => unreachable!(),");
        }
        self.ind -= 1;
        self.line("}");
        Ok(())
    }
}

fn sanitize_ident(name: &str) -> String {
    let mut cleaned = String::with_capacity(name.len());
    let mut prev_underscore = false;
    for c in name.chars() {
        let ch = if c.is_ascii_alphanumeric() {
            prev_underscore = false;
            c.to_ascii_lowercase()
        } else {
            // Collapse consecutive underscores so rustc's `non_snake_case` lint stays clean.
            if prev_underscore {
                continue;
            }
            prev_underscore = true;
            '_'
        };
        cleaned.push(ch);
    }
    if cleaned.is_empty()
        || !cleaned
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || is_rust_keyword(&cleaned)
    {
        format!("ws_{cleaned}")
    } else {
        cleaned
    }
}

/// A trailing unit exit from a switch arm is implicit in a Rust match
fn arm_without_exit(arm: &Arm, label: Label) -> &[Stmt] {
    match reachable_stmts(&arm.body) {
        [
            head @ ..,
            Stmt::Exit {
                label: l,
                value: None,
            },
        ] if *l == label => head,
        stmts => stmts,
    }
}

pub(super) fn label_used(label: Label, node: Node<'_>) -> bool {
    node.any(
        Walk::Reachable,
        |n| matches!(n, Node::Stmt(Stmt::Exit {label:l,..}) if *l == label),
    )
}

pub(super) fn func_uses_visit_handle(f: &Func) -> bool {
    Node::Block(&f.body).any(
        Walk::Reachable,
        |n| matches!(n, Node::Expr(e) if matches!(e.kind, ExprKind::Host(HostFn::VisitHandle, _))),
    )
}
