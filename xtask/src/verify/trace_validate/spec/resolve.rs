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

use super::methods::Methods;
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
    pub(super) fn has_substitutions(&self) -> bool {
        matches!(self, Self::Instance { actuals, .. } if !actuals.is_empty())
    }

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
    root: ModuleRef<'a>,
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
    pub(super) fn in_root(&self) -> bool {
        self.module == self.root
    }

    pub(super) fn check_name(&self, name: &str) -> Result<(), String> {
        let name = canonical_name(name).unwrap_or(name);
        if !self.in_root()
            && !self.locals.contains_key(name)
            && let Some(original) = self.module.symbol(name)
            && self
                .root
                .symbol(name)
                .is_none_or(|visible| visible.key() != original.key())
        {
            return Err(format!(
                "cannot preserve the binding of {}!{name} in the wrapper",
                self.module.name()
            ));
        }
        Ok(())
    }

    /// A successful syntax probe alone cannot distinguish two declarations
    /// of the same name. Check every reference, including unevaluated operands.
    pub(super) fn check_copy(&self, expr: &Expr) -> Result<(), String> {
        if self.in_root() {
            return Ok(());
        }
        let mut result = Ok(());
        expr.each(&mut |node| {
            if result.is_ok() {
                result = self.check_node(node);
            }
        });
        result
    }

    fn check_node(&self, expr: &Expr) -> Result<(), String> {
        match &expr.kind {
            ExprKind::Name(id) => {
                self.check_name(&call_name(id).ok_or("cannot copy a selector between modules")?)?;
                for args in id.path.iter().filter_map(|part| part.args.as_ref()) {
                    for arg in &args.items {
                        if let OpOrExpr::Op(op) = arg {
                            self.check_name(&op.name)?;
                        }
                    }
                }
            }
            ExprKind::Prefix(op, _) | ExprKind::Postfix(op, _) | ExprKind::Infix(op, ..) => {
                self.check_name(&op.name)?;
            }
            ExprKind::Let(items, _)
                if items.iter().any(|item| {
                    matches!(
                        item,
                        LetItem::Def(Def {
                            kind: DefKind::Instance { .. },
                            ..
                        })
                    )
                }) =>
            {
                return Err("cannot rebind a LET instance in a different module".into());
            }
            _ => {}
        }
        Ok(())
    }

    fn bind(&mut self, name: &str) {
        self.bind_local(name, 0, Call::Atom(Level::Constant));
    }

    pub(super) fn bind_local(&mut self, name: &str, arity: usize, call: Call<'a>) {
        self.locals.insert(name.into(), Local { arity, call });
    }

    pub(super) fn user_operator(&self, name: &str) -> bool {
        self.locals.contains_key(name)
            || self
                .module
                .definition(name)
                .is_some_and(|def| def.written().defined_in().is_some_and(|m| !m.is_standard()))
    }

    pub(super) fn arity(&self, name: &str) -> Option<usize> {
        self.locals
            .get(name)
            .map(|local| local.arity)
            .or_else(|| self.module.symbol(name).map(|symbol| symbol.arity()))
    }
}

#[derive(Clone)]
pub(super) enum Call<'a> {
    Method(Level),
    Definition(DefRef<'a>, Access),
    Value(&'a Value),
    Atom(Level),
}

pub(super) struct Resolver<'a> {
    pub methods: Methods,
    pub checked: &'a Checked,
    pub spec: Spec<'a>,
    pub calls: CallBindings<'a>,
}

impl<'a> Resolver<'a> {
    pub(super) fn definition(&self, def: DefRef<'a>, access: Access) -> Call<'a> {
        match self.methods.level(def) {
            Some(level) => Call::Method(level),
            None => Call::Definition(def, access),
        }
    }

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
                return Ok(self.definition(def, Access::Root));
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
            SymbolKind::Definition => {
                Ok(self.definition(symbol.definition().ok_or_else(missing)?, ctx.access.clone()))
            }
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
            OpOrExpr::Expr(expr) => return self.operator_expr(ctx, expr, arity),
            OpOrExpr::Op(op) => Some(canonical_name(&op.name).unwrap_or(&op.name).to_string()),
            OpOrExpr::Lambda(_) => None,
        }
        .ok_or("cannot resolve an operator argument")?;
        self.operator_name(ctx, &name, arity)
    }

    pub(super) fn operator_expr(
        &self,
        ctx: &Context<'a>,
        expr: &Expr,
        arity: usize,
    ) -> Result<Call<'a>, String> {
        let name = match &unparen(expr).kind {
            ExprKind::Name(id) if id.last().args.is_none() => direct_call(id),
            _ => None,
        }
        .ok_or("cannot resolve an operator argument")?;
        self.operator_name(ctx, &name, arity)
    }

    fn operator_name(
        &self,
        ctx: &Context<'a>,
        name: &str,
        arity: usize,
    ) -> Result<Call<'a>, String> {
        if ctx.arity(name) != Some(arity) {
            return Err(format!("cannot resolve arity {arity} for {name}"));
        }
        self.call(ctx, name)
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

/// TLC's getLevelBound: all arguments, bounds and LET definitions contribute,
/// except under a fixed-level operator. Cache only complete calls with the same substitutions.
pub(super) struct Levels<'a> {
    pub resolver: Resolver<'a>,
    definitions: BTreeMap<(DeclKey, Access), Level>,
    active: Vec<DeclKey>,
}

impl<'a> Levels<'a> {
    /// A lasso checks its target intact under negation. There is nothing
    /// to split out of a nonempty family of purely temporal obligations.
    pub(super) fn whole_temporal_family(
        &mut self,
        ctx: &Context<'a>,
        expr: &Expr,
    ) -> Result<bool, String> {
        let ExprKind::Quant {
            quant: warpspec_syntax::ast::Quant::Forall,
            bounds,
            body,
        } = &unparen(expr).kind
        else {
            return Ok(false);
        };
        let temporal = matches!(&unparen(body).kind, ExprKind::Prefix(op, _) if &*op.name == "<>")
            || matches!(&unparen(body).kind, ExprKind::Infix(op, ..) if &*op.name == "~>");
        if !temporal {
            return Ok(false);
        }
        let [bound] = bounds.as_slice() else {
            return Ok(false);
        };
        if bound.tuple || self.expr(ctx, &bound.set)? != Level::Constant {
            return Ok(false);
        }
        let mut domain = unparen(&bound.set);
        if let ExprKind::Name(id) = &domain.kind {
            let Some(name) = id.simple() else {
                return Ok(false);
            };
            match self.resolver.call(ctx, &name.name)? {
                Call::Value(Value::Set(items)) => return Ok(!items.is_empty()),
                Call::Definition(def, Access::Root) if def.source().is_none() => {
                    let Some((
                        _,
                        Def {
                            kind: DefKind::Op { body, .. },
                            ..
                        },
                    )) = self.resolver.written(def)
                    else {
                        return Ok(false);
                    };
                    domain = unparen(body);
                }
                _ => return Ok(false),
            }
        }
        Ok(matches!(&domain.kind, ExprKind::SetEnum(items) if !items.is_empty()))
    }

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
                    self.called(caller, &target.name)?,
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
                    (self.call_bound(op)?, None)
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
                root: self.resolver.spec.root(),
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
            root: self.resolver.spec.root(),
            module,
            access,
            locals: BTreeMap::new(),
        })
    }

    fn definition(&mut self, def: DefRef<'a>, access: Access) -> Result<Level, String> {
        if self.active.contains(&def.key()) {
            return Ok(Level::Constant);
        }
        let key = (def.key(), access.clone());
        if let Some(level) = self.definitions.get(&key) {
            return Ok(*level);
        }
        if self.active.len() >= MAX_DEPTH {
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
        if self.active.is_empty() {
            self.definitions.insert(key, bound);
        }
        Ok(bound)
    }

    fn called(&mut self, ctx: &Context<'a>, name: &str) -> Result<Level, String> {
        self.call_bound(self.resolver.call(ctx, name)?)
    }

    fn call_bound(&mut self, call: Call<'a>) -> Result<Level, String> {
        match call {
            Call::Value(_) => Ok(Level::Constant),
            Call::Atom(level) | Call::Method(level) => Ok(level),
            Call::Definition(def, access) => self.definition(def, access),
        }
    }

    fn body(&mut self, ctx: &Context<'a>, def: &Def) -> Result<Level, String> {
        match &def.kind {
            DefKind::Op { params, body } => {
                let mut ctx = ctx.clone();
                for param in params {
                    ctx.bind_local(&param.name.name, param.arity, Call::Atom(Level::Constant));
                }
                self.expr(&ctx, body)
            }
            DefKind::Fcn { bounds, body } => self.bounded(ctx, bounds, body, Some(&def.name.name)),
            DefKind::Instance { .. } => Err("cannot resolve a LET instance".into()),
        }
    }

    fn bind_instance(
        &mut self,
        ctx: &mut Context<'a>,
        name: &str,
        params: &[Decl],
        instance: &Instance,
    ) -> Result<Level, String> {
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
        let mut level = Level::Constant;
        for op in module.definitions().filter(|op| !op.is_local()) {
            let call = self.resolver.definition(op, access.clone());
            level = level.max(self.call_bound(call.clone())?);
            ctx.bind_local(
                &format!("{name}!{}", op.name()),
                params.len() + op.arity(),
                call,
            );
        }
        Ok(level)
    }

    pub(super) fn bind_let(
        &mut self,
        ctx: &mut Context<'a>,
        items: &[LetItem],
    ) -> Result<Level, String> {
        let mut recursive = BTreeMap::new();
        for item in items {
            if let LetItem::Recursive(decls) = item {
                for decl in decls {
                    recursive.insert(&*decl.name.name, Level::Constant);
                }
            }
        }
        for _ in 0..4 {
            let mut inner = ctx.clone();
            let level = self.let_pass(&mut inner, items, &recursive)?;
            let mut stable = true;
            for (name, prior) in &mut recursive {
                let next = self.called(&inner, name)?;
                stable &= *prior == next;
                *prior = next;
            }
            if stable {
                *ctx = inner;
                return Ok(level);
            }
        }
        Err("recursive LET levels did not settle".into())
    }

    fn let_pass(
        &mut self,
        ctx: &mut Context<'a>,
        items: &[LetItem],
        recursive: &BTreeMap<&str, Level>,
    ) -> Result<Level, String> {
        let mut level = Level::Constant;
        for item in items {
            match item {
                LetItem::Recursive(decls) => {
                    for decl in decls {
                        let name = &*decl.name.name;
                        ctx.bind_local(name, decl.arity, Call::Atom(recursive[name]));
                    }
                }
                LetItem::Def(def) => {
                    if let DefKind::Instance { params, instance } = &def.kind {
                        level =
                            level.max(self.bind_instance(ctx, &def.name.name, params, instance)?);
                    } else {
                        let bound = self.body(ctx, def)?;
                        let arity = match &def.kind {
                            DefKind::Op { params, .. } => params.len(),
                            _ => 0,
                        };
                        ctx.bind_local(&def.name.name, arity, Call::Atom(bound));
                        level = level.max(bound);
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
        function: Option<&str>,
    ) -> Result<Level, String> {
        let mut level = Level::Constant;
        for bound in bounds {
            level = level.max(self.expr(ctx, &bound.set)?);
        }
        let mut inner = ctx.clone();
        if let Some(name) = function {
            inner.bind(name);
        }
        for bound in bounds {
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
                let name = call_name(id).ok_or("cannot resolve a subexpression selector")?;
                // getLevelBound treats an OpArgNode as constant. Only
                // SpecProcessor's getOpContext binds it to an applied formal
                if id.path.iter().all(|part| part.args.is_none())
                    && ctx.arity(&name).is_some_and(|n| n > 0)
                {
                    return Ok(Level::Constant);
                }
                for arg in id
                    .path
                    .iter()
                    .filter_map(|part| part.args.as_ref())
                    .flat_map(|a| &a.items)
                {
                    level = level.max(match arg {
                        OpOrExpr::Expr(arg) => self.expr(ctx, arg)?,
                        OpOrExpr::Op(_) | OpOrExpr::Lambda(_) => Level::Constant,
                    });
                }
                level = level.max(self.called(ctx, &name)?);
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
                return self.bounded(ctx, bounds, body, None);
            }
            SubsetOf(bound, body) => {
                return self.bounded(ctx, std::slice::from_ref(bound), body, None);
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
