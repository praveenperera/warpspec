//! The meaning of a call and TLC's level bound after configuration
//!
//! Resolve a call before entering its INSTANCE. A binding on the called body
//! replaces the entire call. A binding inside it inherits the substitutions
//! already in force, even when the replacement was written in the root

use std::collections::BTreeMap;
use std::rc::Rc;

use warpspec_syntax::Checked;
use warpspec_syntax::ast::{
    Decl, Def, DefKind, ExceptComponent, Expr, ExprKind, Instance, LetItem, OpOrExpr, QuantBound,
    Unit,
};
use warpspec_syntax::cfg::Value;
use warpspec_syntax::lower::canonical_name;
use warpspec_syntax::resolved::{
    DeclKey, Declared, DefRef, InstanceRef, Level, ModuleRef, Spec, SymbolKind,
};

use super::{Binding, CallBindings, MAX_DEPTH, call_name, direct_call, find_module, unparen};

/// A substituted expression has a level even when it is not an alias
/// for the corresponding declaration in the wrapper.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Actual {
    level: Level,
    root: Option<DeclKey>,
}

/// How a definition can be reached from the wrapper
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Access {
    Root,
    Instance {
        prefix: String,
        actuals: Rc<BTreeMap<DeclKey, Actual>>,
    },
}

impl Access {
    fn actual(&self, key: DeclKey) -> Option<&Actual> {
        match self {
            Self::Root => None,
            Self::Instance { actuals, .. } => actuals.get(&key),
        }
    }

    fn rebound(&self) -> bool {
        matches!(self, Self::Instance { actuals, .. } if actuals.values().any(|a| a.root.is_none()))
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
        if let Some(symbol) = ctx.module.symbol(name)
            && let Some(actual) = ctx.access.actual(symbol.key())
        {
            return Ok(Call::Atom(actual.level));
        }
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
                ExprKind::Name(id) if id.last().args.is_none() => direct_call(id),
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
    definitions: BTreeMap<(DeclKey, Access), Bound>,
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

    fn root_alias(
        &self,
        caller: &Context<'a>,
        module: ModuleRef<'a>,
        target: &Declared,
        alias: &str,
    ) -> Option<DeclKey> {
        if caller.locals.contains_key(alias) {
            return None;
        }
        let binding = caller.module.symbol(alias)?;
        if module.symbol(&target.name)?.kind() != binding.kind() || target.arity != binding.arity()
        {
            return None;
        }
        let key = binding.key();
        let effective = match caller.access.actual(key) {
            Some(actual) => actual.root?,
            None => key,
        };
        let expected = self.resolver.spec.root().symbol(&target.name)?.key();
        (effective == expected).then_some(expected)
    }

    /// A WITH expression is evaluated in the enclosing context, never in
    /// the context of another substitution from the same INSTANCE.
    fn instantiate(
        &mut self,
        caller: &Context<'a>,
        module: ModuleRef<'a>,
        written: &Instance,
        name: Option<&str>,
    ) -> Result<Access, String> {
        let mut actuals = match &caller.access {
            Access::Root => BTreeMap::new(),
            Access::Instance { actuals, .. } => (**actuals).clone(),
        };
        for target in module.constants().into_iter().chain(module.variables()) {
            let actual = written
                .substs
                .iter()
                .find(|s| canonical_name(&s.target.name).unwrap_or(&s.target.name) == target.name);
            let (level, alias) = match actual.map(|s| &s.value) {
                None => (
                    self.called(caller, &target.name)?.level,
                    Some(target.name.as_str()),
                ),
                Some(OpOrExpr::Expr(expr)) if target.arity == 0 => {
                    let alias = match &unparen(expr).kind {
                        ExprKind::Name(id) => id.simple().map(|id| &*id.name),
                        _ => None,
                    };
                    (self.expr(caller, expr)?, alias)
                }
                Some(arg) => {
                    let op = self.resolver.operator(caller, arg, target.arity)?;
                    (self.call_bound(op)?.level, None)
                }
            };
            let root = alias.and_then(|alias| self.root_alias(caller, module, &target, alias));
            actuals.insert(target.key, Actual { level, root });
        }
        let mut prefix = caller.access.prefix().unwrap_or_default().to_string();
        if let Some(name) = name {
            prefix.push_str(name);
            prefix.push('!');
        }
        Ok(Access::Instance {
            prefix,
            actuals: Rc::new(actuals),
        })
    }

    pub(super) fn enter(
        &mut self,
        mut def: DefRef<'a>,
        mut access: Access,
    ) -> Result<Context<'a>, String> {
        while def.source().is_some() {
            let home = def
                .defined_in()
                .ok_or_else(|| format!("no module for {}", def.name()))?;
            let original = def.written();
            if def.is_local()
                && def.name() == original.name()
                && def.defined_in() == original.defined_in()
                && def.body_layers() == original.body_layers()
            {
                def = original;
                break;
            }
            let (instance, written, source) = self.resolver.instance(def, home)?;
            let mut caller = Context {
                module: home,
                access,
                locals: BTreeMap::new(),
            };
            for param in instance.params() {
                caller.bind_local(&param.name, param.arity, Call::Atom(Level::Constant));
            }
            access = self.instantiate(&caller, instance.module(), written, instance.name())?;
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

    pub(super) fn state_predicate(
        &mut self,
        def: DefRef<'a>,
        access: Access,
    ) -> Result<bool, String> {
        let bound = self.definition(def, access)?;
        Ok(bound.level == Level::State && !bound.needs_context)
    }

    fn definition(&mut self, def: DefRef<'a>, access: Access) -> Result<Bound, String> {
        let key = (def.key(), access.clone());
        if let Some(level) = self.definitions.get(&key) {
            return Ok(*level);
        }
        if def.is_recursive() && self.active.contains(&def.key()) {
            return Ok(Bound::fixed(Level::Constant));
        }
        if self.active.len() >= MAX_DEPTH || self.active.contains(&def.key()) {
            return Err(format!("cannot unfold {} for its level", def.name()));
        }
        let written = def.written();
        let (_, body) = self
            .resolver
            .written(written)
            .ok_or_else(|| format!("no body for {}", def.name()))?;
        self.active.push(def.key());
        let result = self
            .enter(def, access)
            .and_then(|ctx| self.body(&ctx, body));
        self.active.pop();
        let bound = result?;
        if !def.is_recursive() || self.active.is_empty() {
            self.definitions.insert(key, bound);
        }
        Ok(bound)
    }

    fn called(&mut self, ctx: &Context<'a>, name: &str) -> Result<Bound, String> {
        self.call_bound(self.resolver.call(ctx, name)?)
    }

    fn call_bound(&mut self, call: Call<'a>) -> Result<Bound, String> {
        match call {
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

    fn bind_instance(
        &mut self,
        ctx: &mut Context<'a>,
        name: &str,
        params: &[Decl],
        instance: &Instance,
    ) -> Result<Bound, String> {
        let target = &*instance.module.name;
        let module = ctx
            .module
            .inner_modules()
            .find(|m| m.name() == target)
            .or_else(|| self.resolver.spec.module(target))
            .ok_or_else(|| format!("cannot resolve instance of {target}"))?;
        let mut caller = ctx.clone();
        for param in params {
            caller.bind_local(&param.name.name, param.arity, Call::Atom(Level::Constant));
        }
        let access = self.instantiate(&caller, module, instance, Some(name))?;
        let mut level = Bound::fixed(Level::Constant);
        for op in module.definitions().filter(|op| !op.is_local()) {
            level = level.join(self.definition(op, access.clone())?);
            ctx.bind_local(
                &format!("{name}!{}", op.name()),
                params.len() + op.arity(),
                Call::Definition(op, access.clone()),
            );
        }
        Ok(level)
    }

    pub(super) fn bind_let(
        &mut self,
        ctx: &mut Context<'a>,
        items: &[LetItem],
    ) -> Result<Bound, String> {
        let mut level = Bound::fixed(Level::Constant);
        for item in items {
            match item {
                LetItem::Recursive(decls) => {
                    for decl in decls {
                        ctx.bind_local(&decl.name.name, decl.arity, Call::Atom(Level::Constant));
                    }
                }
                LetItem::Def(def) => {
                    if let DefKind::Instance { params, instance } = &def.kind {
                        level = level.join(self.bind_instance(
                            ctx,
                            &def.name.name,
                            params,
                            instance,
                        )?);
                    } else {
                        let bound = self.body(ctx, def)?;
                        let arity = match &def.kind {
                            DefKind::Op { params, .. } => params.len(),
                            _ => 0,
                        };
                        ctx.bind_local(&def.name.name, arity, Call::Atom(bound.level));
                        level = level.join(bound);
                    }
                }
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
                let name = call_name(id).ok_or("cannot resolve a subexpression selector")?;
                // getLevelBound treats an OpArgNode as constant. Only
                // SpecProcessor's getOpContext binds it to an applied formal
                if id.path.iter().all(|part| part.args.is_none())
                    && ctx.arity(&name).is_some_and(|n| n > 0)
                {
                    return Ok(Bound::operator_argument());
                }
                for arg in id
                    .path
                    .iter()
                    .filter_map(|part| part.args.as_ref())
                    .flat_map(|a| &a.items)
                {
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
