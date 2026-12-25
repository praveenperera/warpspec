//! Rewriting operator arguments introduced by `INSTANCE` expansion back to the operators TLC
//! sees directly

use std::sync::Arc;

use warpspec_sema::hir::OpId;
use warpspec_syntax::lower::{self, Ast, Def};

use super::{L, Loader};
use crate::check::Stop;

/// What an instance substitutes for an operator constant, read as TLC reads it where the
/// constant is passed on as an operator
///
/// An expansion turns `WITH F <- G` into the helper `I!__sub_F(a, b) == G(a, b)`, and a
/// parameterized instance passes an operator on as `LAMBDA a, b : I!G(p, a, b)`. TLC has
/// neither: `Tool.lookup` follows the substitution to what `G` itself names, which for a
/// definition whose body is a numeral or a string is the literal attached to that body, and no
/// Java method takes a literal for an operator. Each such argument is therefore the operator
/// at the end of its helpers. A LAMBDA the source writes keeps its own body, as TLC keeps it
///
/// That operator can be a parameter of a definition around the instance, `T(Op(_, _)) == LET I
/// == INSTANCE M WITH F <- Op IN ...`, where M may bind an `Op` of its own around the argument.
/// TLC tells the two apart by their nodes. Here the names must, so the outer one is renamed
///
/// A library module's definitions take no instance parameters either, so a parameterized
/// instance in a LET calls each with the arguments its module writes, and so reaches the Java
/// method TLC computes it with
pub(super) struct PassedOperators<'l, 'a> {
    loader: &'l Loader<'a>,
    /// The names bound around the expression being read, outermost first
    scope: Vec<(String, ScopedName)>,
    /// The call that gives fewer arguments than its instance has parameters, which no checked
    /// spec holds
    malformed: Option<String>,
}

#[derive(Clone)]
enum ScopedName {
    /// A LET definition, with the length of the scope its body reads
    Def(Arc<Def>, usize),
    /// An operator parameter, with the name its definition now gives it
    Operator(String),
    /// A bound variable or a value parameter
    Value,
}

/// What the helpers around an operator argument end in
#[derive(Clone)]
enum PassedOperator {
    /// A definition of these parameters whose body is this literal
    Literal(Vec<String>, Ast),
    /// The operator parameter bound at this position of the scope
    Parameter(usize),
    /// Any other operator, which its helpers apply as TLC does
    Applied,
}

impl PassedOperators<'_, '_> {
    /// Rewrites the operator arguments of every loaded definition
    pub(super) fn rewrite(loader: &mut Loader<'_>) -> L<()> {
        let mut rewritten = Vec::new();
        for (id, d) in loader.defs.iter().enumerate() {
            let mut params = Vec::new();
            let bind = |reader: &mut PassedOperators<'_, '_>| params = reader.bind_params(d);
            if let Some(body) = Self::expression(loader, &d.name, &d.body, bind)? {
                rewritten.push((id, params, body));
            }
        }
        for (id, params, body) in rewritten {
            let d = &loader.defs[id];
            let read = Arc::new(Def {
                name: d.name.clone(),
                params,
                op_arity: d.op_arity.clone(),
                body,
                in_recursive: d.in_recursive,
                origin: d.origin.clone(),
                instance: d.instance,
            });
            let loaded = std::mem::replace(&mut loader.defs[id], read);
            loader.rewritten.insert(OpId::from_index(id), loaded);
        }
        Ok(())
    }

    /// `a`, which `at` holds, with its operator arguments rewritten inside the names `bind`
    /// binds, or None where it passes none on
    pub(super) fn expression(
        loader: &Loader<'_>,
        at: &str,
        a: &Ast,
        bind: impl FnOnce(&mut PassedOperators<'_, '_>),
    ) -> L<Option<Ast>> {
        if !Self::passes_helper(a) {
            return Ok(None);
        }
        let mut reader = PassedOperators {
            loader,
            scope: Vec::new(),
            malformed: None,
        };
        bind(&mut reader);
        let read = reader.read(a);
        match reader.malformed {
            Some(why) => Err(Stop::Fault(format!("{at}: {why}"))),
            None => Ok((read != *a).then_some(read)),
        }
    }

    /// Whether `a` holds a name or a LAMBDA only an expansion makes for an operator argument,
    /// or a LET definition that takes an instance's parameters
    fn passes_helper(a: &Ast) -> bool {
        match a {
            Ast::Ident(n) => n.contains("!__sub_"),
            Ast::Lambda(ps, body) if Self::threaded(ps, body).is_some() => true,
            Ast::Let(defs, _)
                if defs
                    .iter()
                    .any(|d| lower::pinst::written_arity(d) < d.params.len()) =>
            {
                true
            }
            _ => lower::children(a).into_iter().any(Self::passes_helper),
        }
    }

    /// The definition and the instance's own arguments in the LAMBDA a parameterized instance
    /// makes to pass a definition of its module on
    fn threaded<'a>(ps: &[String], body: &'a Ast) -> Option<(&'a lower::Name, &'a [Ast])> {
        let Ast::Apply(n, args) = body else {
            return None;
        };
        let own = |p: &String| {
            p.strip_prefix(n.as_str())
                .is_some_and(|p| p.starts_with("!/"))
        };
        let instance = args.len().checked_sub(ps.len())?;
        ps.iter().all(own).then(|| (n, &args[..instance]))
    }

    /// Whether `a` binds `name` anywhere within it
    fn binds(a: &Ast, name: &str) -> bool {
        let named = |n: &String| n == name;
        let bound = match a {
            Ast::Let(defs, _) => defs
                .iter()
                .any(|d| named(&d.name) || d.params.iter().any(named)),
            Ast::Lambda(ps, _) => ps.iter().any(named),
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                bs.iter().flat_map(|b| &b.names).any(named)
            }
            Ast::Choose(b, _) | Ast::SetFilter(b, _) => b.names.iter().any(named),
            _ => false,
        };
        bound || lower::children(a).into_iter().any(|c| Self::binds(c, name))
    }

    /// Binds the parameters of `d` around its body, and gives the names it now has for them:
    /// an operator parameter that the body binds again takes one nothing around or in it binds.
    /// The source cannot write such a body, so an expansion brought the second binding in
    fn bind_params(&mut self, d: &Def) -> Vec<String> {
        let mut params = Vec::with_capacity(d.params.len());
        for (p, &arity) in d.params.iter().zip(&d.op_arity) {
            let name = if arity > 0 && Self::binds(&d.body, p) {
                let original = lower::strip_hygiene_suffix(p);
                let taken = |n: &String| {
                    d.params.contains(n)
                        || self.scope.iter().any(|(bound, s)| {
                            bound == n || matches!(s, ScopedName::Operator(now) if now == n)
                        })
                        || Self::binds(&d.body, n)
                };
                (0..)
                    .map(|i| format!("{original}${i}"))
                    .find(|n| !taken(n))
                    .expect("a body binds finitely many names")
            } else {
                p.clone()
            };
            let bound = match arity {
                0 => ScopedName::Value,
                _ => ScopedName::Operator(name.clone()),
            };
            self.scope.push((p.clone(), bound));
            params.push(name);
        }
        params
    }

    /// The name an operator parameter now has where `a` reads it as `name`
    fn renamed(&self, name: &lower::Name) -> lower::Name {
        match self.lexical(name, self.scope.len()) {
            Some((_, ScopedName::Operator(now))) if *now != **name => {
                lower::Name::new(now.as_str())
            }
            _ => name.clone(),
        }
    }

    fn bind_values<'n>(&mut self, names: impl IntoIterator<Item = &'n String>) {
        let names = names.into_iter().map(|n| (n.clone(), ScopedName::Value));
        self.scope.extend(names);
    }

    /// The position and binding of `name` in the first `visible` names of the scope
    fn lexical(&self, name: &str, visible: usize) -> Option<(usize, &ScopedName)> {
        let at = self.scope[..visible].iter().rposition(|(n, _)| n == name)?;
        Some((at, &self.scope[at].1))
    }

    /// The definition `name` reads where `visible` names are bound around it, with how many
    /// are bound around its body, unless the cfg or a Java method stands in its place
    fn definition(&self, name: &str, visible: usize) -> Option<(&Arc<Def>, usize)> {
        match self.lexical(name, visible) {
            Some((_, ScopedName::Def(d, around))) => return Some((d, *around)),
            Some((_, ScopedName::Operator(_) | ScopedName::Value)) => return None,
            None => {}
        }
        let loader = self.loader;
        let &id = loader.index.get(name)?;
        let (module, original) = &loader.origins[id.index()];
        let d = &loader.defs[id.index()];
        let replaced = loader.ambiguous.contains_key(name)
            || loader.cfg_rebinds(id)
            || warpspec_sema::overrides::installed(module, original, d.params.len());
        (!replaced).then_some((d, 0))
    }

    /// The operator `name` passes on where `visible` names are bound around it, when a
    /// parameterized instance passes it `args` first
    fn passed(
        &self,
        name: &lower::Name,
        args: &[PassedOperator],
        visible: usize,
    ) -> PassedOperator {
        self.follow(name, args, visible, &mut Vec::new())
    }

    /// [`Self::passed`] for a name the helpers in `path` lead to. Helpers that lead back to one
    /// of themselves name no operator
    fn follow<'s>(
        &'s self,
        name: &lower::Name,
        args: &[PassedOperator],
        visible: usize,
        path: &mut Vec<&'s Arc<Def>>,
    ) -> PassedOperator {
        if let Some((at, ScopedName::Operator(_))) = self.lexical(name, visible) {
            return PassedOperator::Parameter(at);
        }
        let Some((d, around)) = self.definition(name, visible) else {
            return PassedOperator::Applied;
        };
        if !d.params.is_empty() && warpspec_sema::overrides::StartupLiteral::of(&d.body).is_some() {
            return PassedOperator::Literal(d.params.clone(), d.body.clone());
        }
        let Some((next, all)) = Self::substituted(d) else {
            return PassedOperator::Applied;
        };
        if path.iter().any(|led| Arc::ptr_eq(led, d)) {
            return PassedOperator::Applied;
        }
        let own = |n: &str| d.params.iter().position(|p| p == n);
        let argument = |i: usize| args.get(i).cloned().unwrap_or(PassedOperator::Applied);
        if let Some(i) = own(next) {
            return argument(i);
        }
        path.push(d);
        let args: Vec<_> = all
            .iter()
            .map(|a| match a {
                Ast::Ident(n) => match own(n) {
                    Some(i) => argument(i),
                    None => self.follow(n, &[], around, path),
                },
                _ => PassedOperator::Applied,
            })
            .collect();
        let operator = self.follow(next, &args, around, path);
        path.pop();
        operator
    }

    /// The operator the helper `d` of a substitution passes on, with the arguments it gives
    /// it; `F <- F` makes a helper of no parameters that names the instantiating module's F
    fn substituted(d: &Def) -> Option<(&lower::Name, &[Ast])> {
        match &d.body {
            Ast::Ident(n) if d.instance == lower::InstanceRole::Substitution => Some((n, &[])),
            Ast::Apply(_, args) => lower::passed_operator(d).map(|n| (n, args.as_slice())),
            _ => None,
        }
    }

    /// How many instance parameters the LET definition `d` takes without reading them: a
    /// library module declares no constant, so its definitions only hand them to each other,
    /// and the Java methods TLC puts in the place of some take none
    fn unread_params(&self, d: &Def) -> usize {
        match &d.origin {
            Some((module, _)) if self.loader.standard.library.contains(module) => {
                d.params.len() - lower::pinst::written_arity(d)
            }
            _ => 0,
        }
    }

    /// The argument that passes `operator` on, in the place of `helper`
    fn argument(&self, helper: &Ast, operator: PassedOperator) -> Ast {
        match operator {
            PassedOperator::Applied => helper.clone(),
            PassedOperator::Literal(params, body) => Ast::Lambda(params, Box::new(body)),
            PassedOperator::Parameter(at) => match &self.scope[at].1 {
                ScopedName::Operator(name) => Ast::Ident(lower::Name::new(name.as_str())),
                ScopedName::Def(..) | ScopedName::Value => helper.clone(),
            },
        }
    }

    fn read(&mut self, a: &Ast) -> Ast {
        let around = self.scope.len();
        match a {
            Ast::Ident(n) => {
                let helper = self.definition(n, around);
                if helper.is_none_or(|(d, _)| Self::substituted(d).is_none()) {
                    return Ast::Ident(self.renamed(n));
                }
                let operator = self.passed(n, &[], around);
                return self.argument(a, operator);
            }
            Ast::Lambda(ps, body) => {
                if let Some((n, args)) = Self::threaded(ps, body) {
                    let args: Vec<_> = args
                        .iter()
                        .map(|arg| match arg {
                            Ast::Ident(q) => self.passed(q, &[], around),
                            _ => PassedOperator::Applied,
                        })
                        .collect();
                    let operator = self.passed(n, &args, around);
                    if !matches!(operator, PassedOperator::Applied) {
                        return self.argument(a, operator);
                    }
                }
                self.bind_values(ps);
            }
            Ast::Apply(n, args) => {
                if let Some((_, ScopedName::Def(d, _))) = self.lexical(n, around) {
                    let Some(args) = args.get(self.unread_params(d)..) else {
                        self.malformed = Some(format!(
                            "{n} takes {} arguments but is given {}",
                            d.params.len(),
                            args.len()
                        ));
                        return a.clone();
                    };
                    if args.is_empty() {
                        return Ast::Ident(n.clone());
                    }
                    let args = args.iter().map(|x| self.read(x)).collect();
                    return Ast::Apply(n.clone(), args);
                }
                let args = args.iter().map(|x| self.read(x)).collect();
                return Ast::Apply(self.renamed(n), args);
            }
            Ast::Let(defs, body) => {
                let within = around + defs.len();
                for d in defs {
                    let bound = ScopedName::Def(d.clone(), within);
                    self.scope.push((d.name.clone(), bound));
                }
                let defs = defs
                    .iter()
                    .map(|d| {
                        let params = self.bind_params(d);
                        let body = self.read(&d.body);
                        self.scope.truncate(within);
                        let unread = self.unread_params(d);
                        Arc::new(Def {
                            name: d.name.clone(),
                            params: params[unread..].to_vec(),
                            op_arity: d.op_arity[unread..].to_vec(),
                            body,
                            in_recursive: d.in_recursive,
                            origin: d.origin.clone(),
                            instance: d.instance,
                        })
                    })
                    .collect();
                let body = self.read(body);
                self.scope.truncate(around);
                return Ast::Let(defs, Box::new(body));
            }
            // the sets are outside the names' scope, but no name bound beside them can also be
            // an operator read in them
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                self.bind_values(bs.iter().flat_map(|b| &b.names));
            }
            Ast::Choose(b, _) | Ast::SetFilter(b, _) => self.bind_values(&b.names),
            _ => {}
        }
        let read = lower::map_children(a, &mut |c| self.read(c));
        self.scope.truncate(around);
        read
    }
}
