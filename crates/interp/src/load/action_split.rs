//! Rewriting a next-state action under an applied `SPECIFICATION` operator so the shared
//! action split finds TLC's actions

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::level::Level;
use warpspec_syntax::lower::{self, Ast, Def};

use super::spec_close::{AppliedNames, FreshNames};
use super::spec_scope::{SpecBinding, SpecBound, SpecScope, spec_let, spec_lookup, spec_values};
use super::{L, Loader, collect_ast_names, cyclic, refused_reference, unsupported};

/// Rewrites a next-state action under an applied operator so the split every engine shares
/// ([`warpspec_sema::actions`]) finds TLC's actions. A parameter TLC reaches there is no
/// definition, so its cast to one throws, where the closed expression reads a LET definition.
/// `Tool.getActionsAppl` catches the throw at the nearest definition or `\E` around it, which
/// it adds whole after the actions the definition's body had already added
pub(super) struct ActionSplit<'l, 'a> {
    pub(super) loader: &'l Loader<'a>,
    pub(super) applied: &'l AppliedNames,
    pub(super) fresh: RefCell<FreshNames>,
    pub(super) steps: Cell<usize>,
}

/// What TLC's split of an expression comes to
pub(super) enum Splits {
    /// The shared split finds the same actions
    AsWritten,
    /// The shared split of `ast` finds TLC's actions. Where one of them is a part of another,
    /// so `ast` generates more successors than the expression as written, `repeats` is the
    /// condition on which TLC finds them ([`ActionSplit::reached`])
    Rewritten { ast: Ast, repeats: Option<Ast> },
    /// The split throws, after adding the actions of `kept`, on the condition `repeats`
    Throws {
        kept: Vec<Ast>,
        repeats: Option<Ast>,
        by: Throw,
    },
}

/// What TLC throws while it splits
#[derive(Clone, Copy)]
pub(super) enum Throw {
    /// The cast of a parameter or a bound name to a definition
    Cast,
    /// A number or a string as an action
    NotBoolean,
}

impl Splits {
    /// The split of an expression that holds this one, where `around` puts a part back in it
    fn map(self, around: impl Fn(Ast) -> Ast) -> Self {
        match self {
            Splits::AsWritten => Splits::AsWritten,
            Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                ast: around(ast),
                repeats: repeats.map(around),
            },
            Splits::Throws { kept, repeats, by } => Splits::Throws {
                kept: kept.into_iter().map(&around).collect(),
                repeats: repeats.map(around),
                by,
            },
        }
    }
}

/// The conditions `a` and `b` as one
fn both(a: Option<Ast>, b: Option<Ast>) -> Option<Ast> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Ast::And(vec![a, b])),
        (a, b) => a.or(b),
    }
}

/// How a call names its operator
#[derive(Clone, Copy)]
enum Called {
    /// By its own name, or by one [`AppliedNames`] holds
    Name,
    /// By an operator parameter bound to the symbol that names the operator
    Parameter,
}

/// Whether `params` are those the parser gives the LAMBDA of an operator symbol passed as an
/// argument, which no name in a spec is spelled as
fn is_symbol_lambda(params: &[String]) -> bool {
    !params.is_empty() && params.iter().all(|p| p == "$l" || p == "$r")
}

/// Whether `a` applies an operator symbol TLC finds in its table of the language's operators
/// (`BuiltInOPs`), not in a module
fn is_language_symbol(a: &Ast) -> bool {
    match a {
        Ast::Bin(op, ..) => matches!(
            *op,
            "=" | "#"
                | "=>"
                | "<=>"
                | "\\in"
                | "\\notin"
                | "\\subseteq"
                | "\\cup"
                | "\\cap"
                | "\\"
                | "\\cdot"
                | "-+->"
        ),
        Ast::And(_)
        | Ast::Not(_)
        | Ast::Prefix(..)
        | Ast::Prime(_)
        | Ast::Unchanged(_)
        | Ast::Temporal(..)
        | Ast::Product(_) => true,
        _ => false,
    }
}

/// A definition a call in an action names, as [`ActionSplit::call`] splits it
struct SplitCall<'b> {
    def: &'b Def,
    /// The scope of the definition
    up: SpecScope<'b>,
}

impl ActionSplit<'_, '_> {
    const MAX_STEPS: usize = 1_000_000;

    /// `Tool.getActions` of `a`, read in `scope`
    pub(super) fn actions<'b>(
        &'b self,
        a: &'b Ast,
        scope: &SpecScope<'b>,
        depth: u32,
    ) -> L<Splits> {
        self.steps.set(self.steps.get() + 1);
        if depth > MAX_SPLIT_DEPTH || self.steps.get() > Self::MAX_STEPS {
            return Err(cyclic("SPECIFICATION"));
        }
        Ok(match a {
            Ast::Label(x) => self
                .actions(x, scope, depth)?
                .map(|x| Ast::Label(Box::new(x))),
            Ast::Let(defs, x) => self
                .actions(x, &spec_let(scope, defs), depth)?
                .map(|x| Ast::Let(defs.clone(), Box::new(x))),
            Ast::Or(xs) => self.disjuncts(xs, scope, depth)?,
            Ast::Quant(false, bounds, x)
                if !bounds.iter().any(|b| {
                    // TLC keeps an unbounded `\E` whole, and one whose domain reads the state
                    matches!(&b.set, Ast::Ident(n) if n.as_str() == lower::UNBOUNDED)
                        || self.loader.spec_level(&b.set, scope) > Level::Constant
                }) =>
            {
                let names = bounds.iter().flat_map(|b| &b.names);
                match self.actions(x, &spec_values(scope, names), depth)? {
                    Splits::AsWritten => Splits::AsWritten,
                    Splits::Throws { .. } => Splits::Rewritten {
                        ast: Ast::And(vec![a.clone()]),
                        repeats: None,
                    },
                    Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                        ast: Ast::Quant(false, bounds.clone(), Box::new(ast)),
                        repeats: repeats.map(|r| Ast::Quant(true, bounds.clone(), Box::new(r))),
                    },
                }
            }
            Ast::Num(_) | Ast::Str(_) | Ast::At | Ast::Lambda(..) => Splits::Throws {
                kept: Vec::new(),
                repeats: None,
                by: Throw::NotBoolean,
            },
            Ast::Ident(n) => self.call(a, n, &[], scope, depth, Called::Name)?,
            Ast::Apply(n, args) => self.call(a, n, args, scope, depth, Called::Name)?,
            _ => Splits::AsWritten,
        })
    }

    /// The split of the disjunction of `xs`
    fn disjuncts<'b>(&'b self, xs: &'b [Ast], scope: &SpecScope<'b>, depth: u32) -> L<Splits> {
        let mut kept = Vec::new();
        let (mut rewritten, mut repeated) = (false, None);
        for x in xs {
            match self.actions(x, scope, depth)? {
                Splits::AsWritten => kept.push(x.clone()),
                Splits::Rewritten { ast, repeats } => {
                    kept.push(ast);
                    (rewritten, repeated) = (true, both(repeated, repeats));
                }
                Splits::Throws {
                    kept: more,
                    repeats,
                    by,
                } => {
                    kept.extend(more);
                    return Ok(Splits::Throws {
                        kept,
                        repeats: both(repeated, repeats),
                        by,
                    });
                }
            }
        }
        Ok(if rewritten {
            Splits::Rewritten {
                ast: Ast::Or(kept),
                repeats: repeated,
            }
        } else {
            Splits::AsWritten
        })
    }

    /// The split of the call `a` of the operator symbol an operator parameter is bound to,
    /// which the parser reads as the LAMBDA of `body`. TLC looks the symbol up: it reads one
    /// of the language as its operator, and casts the name of one a module defines
    fn symbol<'b>(
        &'b self,
        a: &'b Ast,
        body: &'b Ast,
        args: &'b [Ast],
        scope: &SpecScope<'b>,
        depth: u32,
    ) -> L<Splits> {
        Ok(match body {
            Ast::Or(_) => match self.disjuncts(args, scope, depth)? {
                Splits::AsWritten => Splits::Rewritten {
                    ast: Ast::Or(args.to_vec()),
                    repeats: None,
                },
                splits => splits,
            },
            Ast::Apply(n, _) => self.call(a, n, args, scope, depth, Called::Parameter)?,
            _ if is_language_symbol(body) => Splits::Rewritten {
                ast: Ast::And(vec![a.clone()]),
                repeats: None,
            },
            _ => Splits::Throws {
                kept: Vec::new(),
                repeats: None,
                by: Throw::Cast,
            },
        })
    }

    /// `Tool.getActionsAppl` of the call `a` of `n`
    fn call<'b>(
        &'b self,
        a: &'b Ast,
        n: &'b lower::Name,
        args: &'b [Ast],
        scope: &SpecScope<'b>,
        depth: u32,
        called: Called,
    ) -> L<Splits> {
        let throws = || Splits::Throws {
            kept: Vec::new(),
            repeats: None,
            by: Throw::Cast,
        };
        let cast = matches!(called, Called::Parameter)
            || self.applied.operators.contains(&n.site())
            || self.applied.lambdas.contains(n.as_str());
        if self.applied.values.contains(n.as_str()) {
            return Ok(throws());
        }
        let call = match spec_lookup(scope, n) {
            // a parameter of a definition in the split, or a bound name
            Some(SpecBound::Param(..) | SpecBound::Operator(..)) => return Ok(throws()),
            Some(SpecBound::Let(d, _))
                if self.applied.lambdas.contains(n.as_str()) && is_symbol_lambda(&d.params) =>
            {
                return self.symbol(a, &d.body, args, scope, depth);
            }
            Some(SpecBound::Let(d, s)) => SplitCall {
                def: d,
                up: s.clone(),
            },
            // the shared split reads a definition of the module as TLC does
            None if !cast => return Ok(Splits::AsWritten),
            None => match self.loader.site_def(n).map_err(refused_reference)? {
                Some((id, d)) if !self.loader.java_def(id) => SplitCall { def: d, up: None },
                _ => return Ok(throws()),
            },
        };
        let d = call.def;
        // an argument that reads the state fails to evaluate where SANY's level lets TLC try
        if d.params.len() != args.len()
            || args
                .iter()
                .any(|x| self.loader.spec_level(x, scope) > Level::Constant)
        {
            return Ok(if cast { throws() } else { Splits::AsWritten });
        }
        if self.loader.substitutes(d) {
            return Ok(Splits::AsWritten);
        }
        let inner = spec_values(&call.up, &d.params);
        Ok(match self.actions(&d.body, &inner, depth + 1)? {
            Splits::AsWritten => Splits::AsWritten,
            Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                ast: self.copy(&call, ast, args, scope)?,
                repeats: repeats
                    .map(|r| self.reached(&call, r, args, scope))
                    .transpose()?,
            },
            Splits::Throws {
                mut kept, repeats, ..
            } => {
                let mut reached = None;
                if !kept.is_empty() {
                    let body = match kept.len() {
                        1 => kept.remove(0),
                        _ => Ast::Or(kept),
                    };
                    kept = vec![self.copy(&call, body, args, scope)?];
                    let inside = repeats.unwrap_or(Ast::Bool(true));
                    reached = Some(self.reached(&call, inside, args, scope)?);
                }
                if cast {
                    return Ok(Splits::Throws {
                        kept,
                        repeats: reached,
                        by: Throw::Cast,
                    });
                }
                kept.push(self.binding(d, &[], Ast::And(vec![a.clone()]), &[]));
                Splits::Rewritten {
                    ast: match kept.len() {
                        1 => kept.remove(0),
                        _ => Ast::Or(kept),
                    },
                    repeats: reached,
                }
            }
        })
    }

    /// The condition on which TLC finds the actions of `call` applied to `args`, and not the
    /// whole of it alone: a constant formula that is TRUE where it computes each argument, and
    /// each argument and domain inside the definition (`inside`), with no error
    fn reached<'b>(
        &'b self,
        call: &SplitCall<'b>,
        inside: Ast,
        args: &[Ast],
        scope: &SpecScope<'b>,
    ) -> L<Ast> {
        let arities = call.def.op_arity.iter().chain(std::iter::repeat(&0));
        let values: Vec<_> = args
            .iter()
            .zip(arities)
            .filter(|(_, arity)| **arity == 0)
            .map(|(x, _)| x.clone())
            .collect();
        // listing a set computes its one member and compares it with nothing
        let computed = (!values.is_empty()).then(|| {
            let bound = lower::Bound {
                names: vec![self.fresh.borrow_mut().apart("v")],
                tuple: false,
                set: Ast::SetEnum(vec![Ast::Tuple(values)]),
                shares_set: false,
            };
            Ast::Quant(false, vec![bound], Box::new(Ast::Bool(true)))
        });
        let inside = match inside {
            Ast::Bool(true) => None,
            inside => Some(self.copy(call, inside, args, scope)?),
        };
        Ok(both(computed, inside).unwrap_or(Ast::Bool(true)))
    }

    /// `call` of a definition named and applied as its own but with the body `body`
    fn copy<'b>(
        &'b self,
        call: &SplitCall<'b>,
        body: Ast,
        args: &[Ast],
        scope: &SpecScope<'b>,
    ) -> L<Ast> {
        // the body moves to the call, where a name bound since its definition may capture it
        let mut read = HashSet::new();
        collect_ast_names(&body, &mut read);
        for p in &call.def.params {
            read.remove(p.as_str());
        }
        let mut at = scope;
        while let Some(f) = at
            && !call.up.as_ref().is_some_and(|up| Rc::ptr_eq(f, up))
        {
            let captures = match &f.binding {
                SpecBinding::Param(p, ..) | SpecBinding::Operator(p, ..) => read.contains(p),
                SpecBinding::Let(defs) => defs.iter().any(|d| read.contains(d.name.as_str())),
            };
            if captures {
                return Err(unsupported(format!(
                    "the action {} TLC splits in part, which reads a name its caller binds",
                    call.def.name
                )));
            }
            at = &f.up;
        }
        Ok(self.binding(call.def, &call.def.params, body, args))
    }

    /// `LET D(params) == body IN D(args)`, `D` shown under the name of `d`
    fn binding(&self, d: &Def, params: &[String], body: Ast, args: &[Ast]) -> Ast {
        let name = self.fresh.borrow_mut().apart(&d.name);
        let call = lower::Name::synthetic(name.as_str(), lower::Origin::Written);
        let def = Def {
            name,
            params: params.to_vec(),
            op_arity: match params {
                [] => Vec::new(),
                _ => d.op_arity.clone(),
            },
            body,
            in_recursive: false,
            origin: None,
            instance: lower::InstanceRole::Plain,
        };
        let call = match args {
            [] => Ast::Ident(call),
            _ => Ast::Apply(call, args.to_vec()),
        };
        Ast::Let(vec![Arc::new(def)], Box::new(call))
    }
}
