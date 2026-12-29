//! The meaning of a call and TLC's level bound after configuration
//!
//! Resolve a call before entering its INSTANCE. A binding on the called body
//! replaces the entire call. A binding inside it inherits the substitutions
//! already in force, even when the replacement was written in the root

use std::collections::BTreeMap;

use warpspec_syntax::Checked;
use warpspec_syntax::ast::{
    Def, DefKind, ExceptComponent, Expr, ExprKind, LetItem, OpOrExpr, QuantBound, Unit,
};
use warpspec_syntax::cfg::Value;
use warpspec_syntax::lower::canonical_name;
use warpspec_syntax::resolved::{DeclKey, DefRef, Level, ModuleRef, Spec, SymbolKind};

use super::{Binding, CallBindings, MAX_DEPTH, call_path, find_module, unparen};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Substitutions {
    Identity,
    With,
}

/// How a definition can be reached from the wrapper
#[derive(Clone)]
pub(super) enum Access {
    Root,
    Instance {
        prefix: String,
        substitutions: Substitutions,
    },
}

impl Access {
    fn substitutions(&self) -> Substitutions {
        match self {
            Self::Root => Substitutions::Identity,
            Self::Instance { substitutions, .. } => *substitutions,
        }
    }

    pub(super) fn prefix(&self) -> Option<&str> {
        match self {
            Self::Root => None,
            Self::Instance { prefix, .. } => Some(prefix),
        }
    }
}

#[derive(Clone)]
pub(super) struct Context<'a> {
    module: ModuleRef<'a>,
    pub access: Access,
    pub locals: BTreeMap<String, Level>,
}

impl Context<'_> {
    fn bind(&mut self, name: &str) {
        self.locals.insert(name.into(), Level::Constant);
    }
}

pub(super) enum Call<'a> {
    Definition(DefRef<'a>, Access),
    Value(&'a Value),
    Atom(Level),
}

pub(super) struct Resolver<'a> {
    pub checked: &'a Checked,
    pub spec: Spec<'a>,
    pub calls: CallBindings<'a>,
}

impl<'a> Resolver<'a> {
    pub(super) fn call(&self, ctx: &Context<'a>, name: &str) -> Result<Call<'a>, String> {
        if let Some(&level) = ctx.locals.get(name) {
            return Ok(Call::Atom(level));
        }
        let missing = || format!("cannot resolve {name} in {}", ctx.module.name());
        match self.calls.get(ctx.module, name) {
            Some(Binding::Value(value)) => return Ok(Call::Value(value)),
            Some(Binding::Definition(by)) => {
                if ctx.access.substitutions() == Substitutions::With {
                    return Err(format!(
                        "cannot express {name} <- {by} through an instance with substitutions"
                    ));
                }
                let def = self.spec.root().definition(by).ok_or_else(missing)?;
                return Ok(Call::Definition(def, Access::Root));
            }
            None => {}
        }
        if matches!(name, "TRUE" | "FALSE" | "BOOLEAN" | "STRING" | "@") {
            return Ok(Call::Atom(Level::Constant));
        }
        let symbol = ctx.module.symbol(name).ok_or_else(missing)?;
        match symbol.kind() {
            SymbolKind::Variable => Ok(Call::Atom(Level::State)),
            SymbolKind::Constant if ctx.access.substitutions() == Substitutions::With => Err(
                format!("cannot resolve {name} through an instance with substitutions"),
            ),
            SymbolKind::Constant => Ok(Call::Atom(Level::Constant)),
            SymbolKind::Definition => Ok(Call::Definition(
                symbol.definition().ok_or_else(missing)?,
                ctx.access.clone(),
            )),
            SymbolKind::Other => Err(missing()),
        }
    }

    pub(super) fn written(&self, def: DefRef<'a>) -> Option<(&'a str, &'a Def)> {
        let home = def.defined_in()?;
        self.checked.sources().iter().find_map(|file| {
            let module = find_module(&file.module, home.name())?;
            module.units.iter().find_map(|unit| match unit {
                Unit::Def(d)
                    if canonical_name(&d.name.name).unwrap_or(&d.name.name) == def.name() =>
                {
                    Some((&*file.text, d))
                }
                _ => None,
            })
        })
    }

    /// Carry every enclosing substitution across both calls and nested instances
    pub(super) fn enter(
        &self,
        mut def: DefRef<'a>,
        mut access: Access,
    ) -> Result<Context<'a>, String> {
        while let Some(source) = def.source() {
            let missing = || format!("cannot resolve {} through an instance", def.name());
            let home = def.defined_in().ok_or_else(missing)?;
            let path = def.name().strip_suffix(source.name()).ok_or_else(missing)?;
            let instance = home
                .instances()
                .find(|i| {
                    i.name() == path.strip_suffix('!')
                        && i.module()
                            .definition(source.name())
                            .is_some_and(|d| d.key() == source.key())
                })
                .ok_or_else(missing)?;
            let mut substitutions = access.substitutions();
            if instance.substitutions().any(|s| !s.is_implicit()) {
                // an explicit identity WITH x <- x needs no rebinding either
                let written = self
                    .checked
                    .sources()
                    .iter()
                    .find_map(|file| {
                        let module = find_module(&file.module, home.name())?;
                        module.units.iter().find_map(|unit| match unit {
                            Unit::Instance { instance: i, .. }
                                if instance.name().is_none()
                                    && &*i.module.name == instance.module().name() =>
                            {
                                Some(i)
                            }
                            Unit::Def(d) if Some(&*d.name.name) == instance.name() => match &d.kind
                            {
                                DefKind::Instance { instance, .. } => Some(instance),
                                _ => None,
                            },
                            _ => None,
                        })
                    })
                    .ok_or_else(missing)?;
                if written.substs.iter().any(|s| {
                    !matches!(&s.value,
                    OpOrExpr::Expr(e) if matches!(&unparen(e).kind,
                        ExprKind::Name(id) if id.simple().is_some_and(|i| i.name == s.target.name)))
                }) {
                    substitutions = Substitutions::With;
                }
            }
            access = Access::Instance {
                prefix: format!("{}{path}", access.prefix().unwrap_or_default()),
                substitutions,
            };
            def = source;
        }
        let module = def
            .defined_in()
            .ok_or_else(|| format!("no module for {}", def.name()))?;
        Ok(Context {
            module,
            access,
            locals: BTreeMap::new(),
        })
    }
}

/// TLC's getLevelBound: all arguments, bounds and LET definitions contribute,
/// except under a fixed-level operator. Never reuse a result across a WITH
pub(super) struct Levels<'a> {
    pub resolver: Resolver<'a>,
    definitions: BTreeMap<(DeclKey, Substitutions), Level>,
    active: Vec<DeclKey>,
}

impl<'a> Levels<'a> {
    pub(super) fn new(resolver: Resolver<'a>) -> Self {
        Self {
            resolver,
            definitions: BTreeMap::new(),
            active: Vec::new(),
        }
    }

    pub(super) fn definition(&mut self, def: DefRef<'a>, access: Access) -> Result<Level, String> {
        let key = (def.key(), access.substitutions());
        if let Some(level) = self.definitions.get(&key) {
            return Ok(*level);
        }
        if self.active.len() >= MAX_DEPTH || self.active.contains(&def.key()) {
            return Err(format!("cannot unfold {} for its level", def.name()));
        }
        let ctx = self.resolver.enter(def, access)?;
        let written = def.written();
        let (_, body) = self
            .resolver
            .written(written)
            .ok_or_else(|| format!("no body for {}", def.name()))?;
        self.active.push(def.key());
        let level = self.body(&ctx, body);
        self.active.pop();
        let level = level?;
        self.definitions.insert(key, level);
        Ok(level)
    }

    fn called(&mut self, ctx: &Context<'a>, name: &str) -> Result<Level, String> {
        match self.resolver.call(ctx, name)? {
            Call::Value(_) => Ok(Level::Constant),
            Call::Atom(level) => Ok(level),
            Call::Definition(def, access) => self.definition(def, access),
        }
    }

    fn body(&mut self, ctx: &Context<'a>, def: &Def) -> Result<Level, String> {
        match &def.kind {
            DefKind::Op { params, body } => {
                let mut ctx = ctx.clone();
                for param in params {
                    ctx.bind(&param.name.name);
                }
                self.expr(&ctx, body)
            }
            DefKind::Fcn { bounds, body } => {
                let mut ctx = ctx.clone();
                ctx.bind(&def.name.name);
                self.bounded(&ctx, bounds, body)
            }
            DefKind::Instance { .. } => Err("cannot resolve a LET instance".into()),
        }
    }

    pub(super) fn bind_let(
        &mut self,
        ctx: &mut Context<'a>,
        items: &[LetItem],
    ) -> Result<Level, String> {
        let mut level = Level::Constant;
        for item in items {
            if let LetItem::Def(def) = item {
                let bound = self.body(ctx, def)?;
                ctx.locals.insert(def.name.name.to_string(), bound);
                level = level.max(bound);
            }
        }
        Ok(level)
    }

    fn bounded(
        &mut self,
        ctx: &Context<'a>,
        bounds: &[QuantBound],
        body: &Expr,
    ) -> Result<Level, String> {
        let mut inner = ctx.clone();
        let mut level = Level::Constant;
        for bound in bounds {
            level = level.max(self.expr(ctx, &bound.set)?);
            for name in &bound.names {
                inner.bind(&name.name);
            }
        }
        Ok(level.max(self.expr(&inner, body)?))
    }

    pub(super) fn expr(&mut self, ctx: &Context<'a>, expr: &Expr) -> Result<Level, String> {
        use ExprKind::*;
        let mut level = Level::Constant;
        let mut visit = |child: &Expr| -> Result<(), String> {
            level = level.max(self.expr(ctx, child)?);
            Ok(())
        };
        match &expr.kind {
            Number(_) | Decimal(..) | Str(_) => {}
            Fairness { .. } | TemporalQuant { .. } => return Ok(Level::Temporal),
            Action { .. } => return Ok(Level::Action),
            Prefix(op, a) | Postfix(op, a) | Infix(op, a, _) => {
                let op = canonical_name(&op.name).unwrap_or(&op.name);
                match op {
                    "[]" | "<>" | "~>" | "-+->" => return Ok(Level::Temporal),
                    "'" | "UNCHANGED" | "\\cdot" => return Ok(Level::Action),
                    "ENABLED" => return Ok(Level::State),
                    _ => {}
                }
                visit(a)?;
                if let Infix(_, _, b) = &expr.kind {
                    visit(b)?;
                }
                if ctx.module.symbol(op).is_some() || ctx.locals.contains_key(op) {
                    level = level.max(self.called(ctx, op)?);
                }
            }
            Name(id) => {
                let path = call_path(id).ok_or("cannot resolve a subexpression selector")?;
                for arg in id.last().args.iter().flat_map(|a| &a.items) {
                    // an OpArgNode is not an application of the operator
                    if let OpOrExpr::Expr(arg) = arg {
                        visit(arg)?;
                    }
                }
                level = level.max(self.called(ctx, &path.join("!"))?);
            }
            Paren(e) | Select(e, _) | Label { body: e, .. } => visit(e)?,
            Conj(items)
            | Disj(items)
            | Times(items)
            | SetEnum(items)
            | Tuple(items)
            | BareBracket { args: items, .. } => items.iter().try_for_each(visit)?,
            FcnAppl(f, args) => {
                visit(f)?;
                args.iter().try_for_each(visit)?;
            }
            SetOfFcns(a, b) => {
                visit(a)?;
                visit(b)?;
            }
            Record(fields) | RecordSet(fields) => {
                for (_, value) in fields {
                    visit(value)?;
                }
            }
            Except(f, updates) => {
                visit(f)?;
                for update in updates {
                    for component in &update.path {
                        if let ExceptComponent::Index(items) = component {
                            items.iter().try_for_each(&mut visit)?;
                        }
                    }
                    visit(&update.value)?;
                }
            }
            If(c, a, b) => {
                visit(c)?;
                visit(a)?;
                visit(b)?;
            }
            Case { arms, other } => {
                for (guard, value) in arms {
                    visit(guard)?;
                    visit(value)?;
                }
                if let Some(other) = other {
                    visit(other)?;
                }
            }
            SetOfAll(body, bounds) | FcnConst(bounds, body) | Quant { bounds, body, .. } => {
                return self.bounded(ctx, bounds, body);
            }
            SubsetOf(bound, body) => {
                return self.bounded(ctx, std::slice::from_ref(bound), body);
            }
            Choose { names, body, .. } | UnboundQuant { names, body, .. } => {
                if let Choose { set: Some(set), .. } = &expr.kind {
                    visit(set)?;
                }
                let mut inner = ctx.clone();
                for name in names {
                    inner.bind(&name.name);
                }
                level = level.max(self.expr(&inner, body)?);
            }
            Let(items, body) => {
                let mut inner = ctx.clone();
                level = self
                    .bind_let(&mut inner, items)?
                    .max(self.expr(&inner, body)?);
            }
        }
        Ok(level)
    }
}
