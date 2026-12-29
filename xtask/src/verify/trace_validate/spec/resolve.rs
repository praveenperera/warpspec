//! The meaning of a call and TLC's level bound after configuration
//!
//! Resolve a call before entering its INSTANCE. A binding on the called body
//! replaces the entire call. A binding inside it inherits the substitutions
//! already in force, even when the replacement was written in the root

use std::collections::BTreeMap;

use warpspec_syntax::Checked;
use warpspec_syntax::ast::{
    Def, DefKind, ExceptComponent, Expr, ExprKind, Instance, LetItem, OpOrExpr, QuantBound, Unit,
};
use warpspec_syntax::cfg::Value;
use warpspec_syntax::lower::canonical_name;
use warpspec_syntax::resolved::{DeclKey, DefRef, InstanceRef, Level, ModuleRef, Spec, SymbolKind};

use super::{Binding, CallBindings, MAX_DEPTH, call_path, find_module, unparen};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Substitutions {
    Identity(BTreeMap<DeclKey, DeclKey>),
    Rebound,
}

impl Substitutions {
    fn extend(
        &mut self,
        root: ModuleRef<'_>,
        home: ModuleRef<'_>,
        instance: InstanceRef<'_>,
        written: &Instance,
    ) {
        let Self::Identity(chain) = self else { return };
        for subst in instance.substitutions() {
            let name = subst.target();
            let actual = if subst.is_implicit() {
                Some(name)
            } else {
                written
                    .substs
                    .iter()
                    .find(|s| &*s.target.name == name)
                    .and_then(|s| {
                        let OpOrExpr::Expr(expr) = &s.value else {
                            return None;
                        };
                        let ExprKind::Name(id) = &unparen(expr).kind else {
                            return None;
                        };
                        Some(&*id.simple()?.name)
                    })
            };
            let identity = actual.and_then(|actual| {
                if instance.params().iter().any(|p| p.name == actual) {
                    return None;
                }
                let target = instance.module().symbol(name)?;
                let binding = home.symbol(actual)?;
                if target.kind() != binding.kind() || target.arity() != binding.arity() {
                    return None;
                }
                let key = binding.key();
                let effective = chain.get(&key).copied().unwrap_or(key);
                let expected = root.symbol(name)?.key();
                (effective == expected).then_some((target.key(), expected))
            });
            let Some((target, key)) = identity else {
                *self = Self::Rebound;
                return;
            };
            chain.insert(target, key);
        }
    }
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
            Self::Root => Substitutions::Identity(BTreeMap::new()),
            Self::Instance { substitutions, .. } => substitutions.clone(),
        }
    }

    fn rebound(&self) -> bool {
        matches!(
            self,
            Self::Instance {
                substitutions: Substitutions::Rebound,
                ..
            }
        )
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
    locals: BTreeMap<String, Local<'a>>,
}

#[derive(Clone)]
struct Local<'a> {
    arity: usize,
    call: Call<'a>,
}

impl<'a> Context<'a> {
    fn bind(&mut self, name: &str) {
        self.bind_local(name, 0, Call::Atom(Level::Constant));
    }

    pub(super) fn bind_local(&mut self, name: &str, arity: usize, call: Call<'a>) {
        self.locals.insert(name.into(), Local { arity, call });
    }

    fn arity(&self, name: &str) -> Option<usize> {
        self.locals
            .get(name)
            .map(|local| local.arity)
            .or_else(|| self.module.symbol(name).map(|symbol| symbol.arity()))
    }
}

#[derive(Clone)]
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
        if let Some(local) = ctx.locals.get(name) {
            return Ok(local.call.clone());
        }
        let missing = || format!("cannot resolve {name} in {}", ctx.module.name());
        match self.calls.get(ctx.module, name) {
            Some(Binding::Value(value)) => return Ok(Call::Value(value)),
            Some(Binding::Definition(by)) => {
                if ctx.access.rebound() {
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
            SymbolKind::Constant if ctx.access.rebound() => Err(format!(
                "cannot resolve {name} through an instance with substitutions"
            )),
            SymbolKind::Constant => Ok(Call::Atom(Level::Constant)),
            SymbolKind::Definition => Ok(Call::Definition(
                symbol.definition().ok_or_else(missing)?,
                ctx.access.clone(),
            )),
            SymbolKind::Other => Err(missing()),
        }
    }

    pub(super) fn operator(
        &self,
        ctx: &Context<'a>,
        arg: &OpOrExpr,
        arity: usize,
    ) -> Result<Call<'a>, String> {
        let name = match arg {
            OpOrExpr::Expr(expr) => match &unparen(expr).kind {
                ExprKind::Name(id) if id.last().args.is_none() => {
                    call_path(id).map(|p| p.join("!"))
                }
                _ => None,
            },
            OpOrExpr::Op(op) => Some(canonical_name(&op.name).unwrap_or(&op.name).to_string()),
            OpOrExpr::Lambda(_) => None,
        }
        .ok_or("cannot resolve an operator argument")?;
        if ctx.arity(&name) != Some(arity) {
            return Err(format!("cannot resolve arity {arity} for {name}"));
        }
        self.call(ctx, &name)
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

    /// SANY records top-level instances in source order, including LOCAL
    /// instances. A copied definition's source can skip intermediate copies
    fn instance(
        &self,
        def: DefRef<'a>,
        home: ModuleRef<'a>,
    ) -> Result<(InstanceRef<'a>, &'a Instance, DefRef<'a>), String> {
        let missing = || format!("cannot identify the instance of {}", def.name());
        let module = self
            .checked
            .sources()
            .iter()
            .find_map(|file| find_module(&file.module, home.name()))
            .ok_or_else(missing)?;
        let written = module.units.iter().filter_map(|unit| match unit {
            Unit::Instance { local, instance } => Some((None, *local, instance)),
            Unit::Def(d) => match &d.kind {
                DefKind::Instance { instance, .. } => {
                    Some((Some(&*d.name.name), d.local, instance))
                }
                _ => None,
            },
            _ => None,
        });
        let mut matches =
            home.instances()
                .zip(written)
                .filter_map(|(instance, (name, local, syntax))| {
                    if instance.name() != name
                        || instance.is_local() != local
                        || local != def.is_local()
                        || instance.module().name() != &*syntax.module.name
                    {
                        return None;
                    }
                    let inner = match name {
                        Some(prefix) => def.name().strip_prefix(prefix)?.strip_prefix('!')?,
                        None => def.name(),
                    };
                    let source = instance.module().definition(inner)?;
                    (source.written().key() == def.written().key()
                        && def.body_layers().ends_with(&source.body_layers()))
                    .then_some((instance, syntax, source))
                });
        let selected = matches.next().ok_or_else(missing)?;
        if matches.next().is_some() {
            return Err(missing());
        }
        Ok(selected)
    }

    pub(super) fn enter(
        &self,
        mut def: DefRef<'a>,
        mut access: Access,
    ) -> Result<Context<'a>, String> {
        while def.source().is_some() {
            let home = def
                .defined_in()
                .ok_or_else(|| format!("no module for {}", def.name()))?;
            let (instance, written, source) = self.instance(def, home)?;
            let mut substitutions = access.substitutions();
            substitutions.extend(self.spec.root(), home, instance, written);
            let mut prefix = access.prefix().unwrap_or_default().to_string();
            if let Some(name) = instance.name() {
                prefix.push_str(name);
                prefix.push('!');
            }
            access = Access::Instance {
                prefix,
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

#[derive(Clone, Copy)]
pub(super) struct Bound {
    level: Level,
    needs_context: bool,
}

impl Bound {
    fn fixed(level: Level) -> Self {
        Self {
            level,
            needs_context: false,
        }
    }

    fn operator_argument() -> Self {
        Self {
            level: Level::Constant,
            needs_context: true,
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            level: self.level.max(other.level),
            needs_context: self.needs_context || other.needs_context,
        }
    }
}

/// TLC's getLevelBound: all arguments, bounds and LET definitions contribute,
/// except under a fixed-level operator. Never reuse a result across a WITH
pub(super) struct Levels<'a> {
    pub resolver: Resolver<'a>,
    definitions: BTreeMap<(DeclKey, Substitutions), Bound>,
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

    pub(super) fn state_predicate(
        &mut self,
        def: DefRef<'a>,
        access: Access,
    ) -> Result<bool, String> {
        let bound = self.definition(def, access)?;
        Ok(bound.level == Level::State && !bound.needs_context)
    }

    fn definition(&mut self, def: DefRef<'a>, access: Access) -> Result<Bound, String> {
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
        let result = self.body(&ctx, body);
        self.active.pop();
        let bound = result?;
        self.definitions.insert(key, bound);
        Ok(bound)
    }

    fn called(&mut self, ctx: &Context<'a>, name: &str) -> Result<Bound, String> {
        match self.resolver.call(ctx, name)? {
            Call::Value(_) => Ok(Bound::fixed(Level::Constant)),
            Call::Atom(level) => Ok(Bound::fixed(level)),
            Call::Definition(def, access) => self.definition(def, access),
        }
    }

    fn body(&mut self, ctx: &Context<'a>, def: &Def) -> Result<Bound, String> {
        match &def.kind {
            DefKind::Op { params, body } => {
                let mut ctx = ctx.clone();
                for param in params {
                    ctx.bind_local(&param.name.name, param.arity, Call::Atom(Level::Constant));
                }
                self.bound(&ctx, body)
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
    ) -> Result<Bound, String> {
        let mut level = Bound::fixed(Level::Constant);
        for item in items {
            if let LetItem::Def(def) = item {
                let bound = self.body(ctx, def)?;
                let arity = match &def.kind {
                    DefKind::Op { params, .. } => params.len(),
                    _ => 0,
                };
                ctx.bind_local(&def.name.name, arity, Call::Atom(bound.level));
                level = level.join(bound);
            }
        }
        Ok(level)
    }

    fn bounded(
        &mut self,
        ctx: &Context<'a>,
        bounds: &[QuantBound],
        body: &Expr,
    ) -> Result<Bound, String> {
        let mut inner = ctx.clone();
        let mut level = Bound::fixed(Level::Constant);
        for bound in bounds {
            level = level.join(self.bound(ctx, &bound.set)?);
            for name in &bound.names {
                inner.bind(&name.name);
            }
        }
        Ok(level.join(self.bound(&inner, body)?))
    }

    pub(super) fn expr(&mut self, ctx: &Context<'a>, expr: &Expr) -> Result<Level, String> {
        Ok(self.bound(ctx, expr)?.level)
    }

    fn bound(&mut self, ctx: &Context<'a>, expr: &Expr) -> Result<Bound, String> {
        use ExprKind::*;
        let mut level = Bound::fixed(Level::Constant);
        let mut visit = |child: &Expr| -> Result<(), String> {
            level = level.join(self.bound(ctx, child)?);
            Ok(())
        };
        match &expr.kind {
            Number(_) | Decimal(..) | Str(_) => {}
            Fairness { .. } | TemporalQuant { .. } => return Ok(Bound::fixed(Level::Temporal)),
            Action { .. } => return Ok(Bound::fixed(Level::Action)),
            Prefix(op, a) | Postfix(op, a) | Infix(op, a, _) => {
                let op = canonical_name(&op.name).unwrap_or(&op.name);
                match op {
                    "[]" | "<>" | "~>" | "-+->" => return Ok(Bound::fixed(Level::Temporal)),
                    "'" | "UNCHANGED" | "\\cdot" => return Ok(Bound::fixed(Level::Action)),
                    "ENABLED" => return Ok(Bound::fixed(Level::State)),
                    _ => {}
                }
                visit(a)?;
                if let Infix(_, _, b) = &expr.kind {
                    visit(b)?;
                }
                if ctx.module.symbol(op).is_some() || ctx.locals.contains_key(op) {
                    level = level.join(self.called(ctx, op)?);
                }
            }
            Name(id) => {
                let name = call_path(id)
                    .ok_or("cannot resolve a subexpression selector")?
                    .join("!");
                // getLevelBound treats an OpArgNode as constant. Only
                // SpecProcessor's getOpContext binds it to an applied formal
                if id.last().args.is_none() && ctx.arity(&name).is_some_and(|n| n > 0) {
                    return Ok(Bound::operator_argument());
                }
                for arg in id.last().args.iter().flat_map(|a| &a.items) {
                    level = level.join(match arg {
                        OpOrExpr::Expr(arg) => self.bound(ctx, arg)?,
                        OpOrExpr::Op(_) | OpOrExpr::Lambda(_) => Bound::operator_argument(),
                    });
                }
                level = level.join(self.called(ctx, &name)?);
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
                level = level.join(self.bound(&inner, body)?);
            }
            Let(items, body) => {
                let mut inner = ctx.clone();
                level = self
                    .bind_let(&mut inner, items)?
                    .join(self.bound(&inner, body)?);
            }
        }
        Ok(level)
    }
}
