//! Closing extracted `SPECIFICATION` parts over the `LET` definitions and operator parameters
//! they read

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_syntax::lower::{self, Ast, Def};

use super::action_split::{ActionSplit, Splits, Throw};
use super::spec_scope::{
    SpecBinding, SpecBound, SpecFrame, SpecPart, SpecScope, spec_frames, spec_let, spec_lookup,
};
use super::{L, Loader, collect_ast_names, unsupported};

/// The definitions of `defs` whose names are in `names`, in order, through the bodies of the
/// ones kept, whose names join `names`
fn defs_read<'b>(defs: &'b [Arc<Def>], names: &mut HashSet<&'b str>) -> Vec<&'b Arc<Def>> {
    let mut kept = vec![false; defs.len()];
    loop {
        let mut more = false;
        for (d, kept) in defs.iter().zip(&mut kept) {
            if !*kept && names.contains(d.name.as_str()) {
                collect_ast_names(&d.body, names);
                (*kept, more) = (true, true);
            }
        }
        if !more {
            break;
        }
    }
    defs.iter()
        .zip(kept)
        .filter_map(|(d, kept)| kept.then_some(d))
        .collect()
}

/// The names a [`ClosedPart`] gives what its expression reads. An operator's body may read a
/// name another way than its caller does, so under a parameter each LET definition and
/// parameter gets a suffix, which the name of an action is shown without
/// ([`lower::strip_hygiene_suffix`])
enum ClosedNames<'b> {
    /// The names as written, which one lexical scope reads one way
    Written,
    /// A name for each frame of a parameter and each LET definition
    Apart {
        params: HashMap<*const SpecFrame<'b>, String>,
        defs: HashMap<(*const SpecFrame<'b>, *const Def), String>,
    },
}

impl<'b> ClosedNames<'b> {
    fn param(&self, f: &SpecFrame<'b>) -> Option<&String> {
        match self {
            ClosedNames::Written => None,
            ClosedNames::Apart { params, .. } => params.get(&std::ptr::from_ref(f)),
        }
    }

    /// The name of the definition `d` of the LET that heads `scope`; a LET in an operator
    /// applied twice is around the expression twice, once for each application
    fn def(&self, d: &Arc<Def>, scope: &SpecScope<'b>) -> Option<&String> {
        match self {
            ClosedNames::Written => None,
            ClosedNames::Apart { defs, .. } => {
                defs.get(&(Rc::as_ptr(scope.as_ref()?), Arc::as_ptr(d)))
            }
        }
    }

    /// The name `n` read in `scope`, none where it keeps its own
    fn read(&self, n: &lower::Name, scope: &SpecScope<'b>) -> Option<lower::Name> {
        let own = match spec_lookup(scope, n)? {
            SpecBound::Operator(_, Ast::Ident(m), s) => {
                return Some(self.read(m, s).unwrap_or_else(|| m.clone()));
            }
            SpecBound::Param(f, ..) | SpecBound::Operator(f, ..) => self.param(f)?,
            SpecBound::Let(d, s) => self.def(d, s)?,
        };
        Some(n.renamed(own.clone()))
    }

    /// The LET definition `d`, its body read in `scope`, under these names
    fn define(&self, d: &Arc<Def>, scope: &SpecScope<'b>) -> Arc<Def> {
        if matches!(self, ClosedNames::Written) {
            return d.clone();
        }
        Arc::new(Def {
            name: self.def(d, scope).unwrap_or(&d.name).clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: self.rename(&d.body, scope),
            in_recursive: d.in_recursive,
            origin: d.origin.clone(),
            instance: d.instance,
        })
    }

    /// The LET definition of the parameter `f` binds to `arg`, read in `scope`; none for a
    /// parameter whose uses read the operator it names
    fn argument(&self, f: &SpecFrame<'b>, arg: &Ast, scope: &SpecScope<'b>) -> Option<Arc<Def>> {
        let (params, body) = match arg {
            Ast::Lambda(params, body) => (params.clone(), &**body),
            _ => (Vec::new(), arg),
        };
        Some(Arc::new(Def {
            name: self.param(f)?.clone(),
            op_arity: vec![0; params.len()],
            params,
            body: self.rename(body, scope),
            in_recursive: false,
            origin: None,
            instance: lower::InstanceRole::Plain,
        }))
    }

    /// `a`, read in `scope`, under these names; TLA+ forbids shadowing, so no binder in `a`
    /// takes a name `scope` binds
    fn rename(&self, a: &Ast, scope: &SpecScope<'b>) -> Ast {
        if matches!(self, ClosedNames::Written) {
            return a.clone();
        }
        let mut read = lower::map_children(a, &mut |c| self.rename(c, scope));
        if let Ast::Ident(n) | Ast::Apply(n, _) = &mut read
            && let Some(own) = self.read(n, scope)
        {
            *n = own;
        }
        read
    }
}

/// A name for each LET definition and parameter of `frames` apart from every name the closed
/// expression reads
fn names_apart<'b>(
    frames: &[(&Rc<SpecFrame<'b>>, ClosedBinding<'b>)],
    fresh: &mut FreshNames,
) -> ClosedNames<'b> {
    let mut params = HashMap::new();
    let mut defs = HashMap::new();
    for (f, binding) in frames {
        match (&f.binding, binding) {
            (SpecBinding::Param(p, ..), _) => {
                params.insert(Rc::as_ptr(f), fresh.apart(p));
            }
            // SANY names the definition of a LAMBDA so
            (SpecBinding::Operator(_, Ast::Lambda(..), _), _) => {
                params.insert(Rc::as_ptr(f), fresh.apart("LAMBDA"));
            }
            (SpecBinding::Let(_), ClosedBinding::Let(read)) => {
                for d in read {
                    defs.insert((Rc::as_ptr(f), Arc::as_ptr(d)), fresh.apart(&d.name));
                }
            }
            (SpecBinding::Operator(..) | SpecBinding::Let(_), _) => {}
        }
    }
    ClosedNames::Apart { params, defs }
}

/// A [`SpecPart`] as one expression that binds each LET definition and parameter it reads
pub(super) struct ClosedPart<'b> {
    pub(super) ast: Ast,
    /// What each LET around the expression came from, outermost first
    pub(super) around: Vec<ClosedBinding<'b>>,
    /// Substituting `INSTANCE` stack of each outer LET layer, parallel to `around`
    pub(super) layer_stacks: Vec<Vec<u32>>,
    /// Substituting `INSTANCE` stack of the closed body expression
    pub(super) subst_stack: Vec<u32>,
    /// The expression as written, none where [`ActionSplit`] rewrote it
    pub(super) source: Option<&'b Ast>,
}

impl ClosedPart<'_> {
    /// This part with each definition around it that holds no temporal formula made an operator
    /// its uses apply. TLC binds the LETs and parameters of a SPECIFICATION to values it
    /// evaluates again at each use (`Tool.getOpContext` with no caching), where an evaluation
    /// keeps the value of a LET definition for its later uses
    pub(super) fn each_use(self) -> Self {
        // no name in a spec is spelled so
        const USE: &str = "$use";
        fn holds_temporal(a: &Ast) -> bool {
            matches!(a, Ast::Temporal(op, ..) if *op != "ENABLED")
                || lower::children(a).into_iter().any(holds_temporal)
        }
        fn apply(a: &Ast, names: &HashSet<String>) -> Ast {
            match a {
                Ast::Ident(n) if names.contains(n.as_str()) => {
                    Ast::Apply(n.clone(), vec![Ast::Bool(true)])
                }
                a => lower::map_children(a, &mut |c| apply(c, names)),
            }
        }
        fn around(a: &Ast, lets: usize, names: &mut HashSet<String>) -> Ast {
            let Ast::Let(defs, body) = a else {
                return apply(a, names);
            };
            if lets == 0 {
                return apply(a, names);
            }
            let used = |d: &Def| d.params.is_empty() && !holds_temporal(&d.body);
            names.extend(defs.iter().filter(|d| used(d)).map(|d| d.name.clone()));
            let defs = defs
                .iter()
                .map(|d| {
                    let mut own = Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: apply(&d.body, names),
                        in_recursive: d.in_recursive,
                        origin: d.origin.clone(),
                        instance: d.instance,
                    };
                    if used(d) {
                        own.params.push(USE.to_owned());
                        own.op_arity.push(0);
                    }
                    Arc::new(own)
                })
                .collect();
            Ast::Let(defs, Box::new(around(body, lets - 1, names)))
        }
        ClosedPart {
            ast: around(&self.ast, self.around.len(), &mut HashSet::new()),
            ..self
        }
    }
}

/// A [`ClosedPart`] before its LETs are put around its expression
struct Closing<'b> {
    /// The definitions of each LET, outermost first
    lets: Vec<Vec<Arc<Def>>>,
    body: Ast,
    around: Vec<ClosedBinding<'b>>,
    layer_stacks: Vec<Vec<u32>>,
    subst_stack: Vec<u32>,
    source: &'b Ast,
    applied: AppliedNames,
    fresh: FreshNames,
}

impl<'b> Closing<'b> {
    /// The LETs around `a`
    fn within(lets: &[Vec<Arc<Def>>], a: Ast) -> Ast {
        lets.iter()
            .rev()
            .fold(a, |a, defs| Ast::Let(defs.clone(), Box::new(a)))
    }

    /// The LETs around `body`, the expression as written or as [`ActionSplit`] rewrote it
    fn close(self, rewritten: Option<Ast>) -> ClosedPart<'b> {
        let source = rewritten.is_none().then_some(self.source);
        let body = rewritten.unwrap_or(self.body);
        ClosedPart {
            ast: Self::within(&self.lets, body),
            around: self.around,
            layer_stacks: self.layer_stacks,
            subst_stack: self.subst_stack,
            source,
        }
    }
}

/// Which names of a [`Closing`] TLC reads as parameters, where the closed expression reads a
/// definition
#[derive(Default)]
pub(super) struct AppliedNames {
    /// The parameters that take a value, under the names of their LET definitions
    pub(super) values: HashSet<String>,
    /// The LAMBDAs operator parameters are bound to, under the names of their LET definitions
    pub(super) lambdas: HashSet<String>,
    /// The occurrences of the operators that operator parameters are bound to
    pub(super) operators: HashSet<lower::SiteId>,
}

/// Names no expression reads yet
pub(super) struct FreshNames {
    pub(super) taken: HashSet<String>,
    pub(super) next: usize,
}

impl FreshNames {
    /// A name shown as `n` is ([`lower::strip_hygiene_suffix`]), apart from every other
    pub(super) fn apart(&mut self, n: &str) -> String {
        loop {
            let own = format!("{}${}", lower::strip_hygiene_suffix(n), self.next);
            self.next += 1;
            if !self.taken.contains(&own) {
                return own;
            }
        }
    }
}

/// The source of one LET a [`ClosedPart`] puts around its expression
pub(super) enum ClosedBinding<'b> {
    /// The definitions of a LET in the spec the expression reads
    Let(Vec<&'b Arc<Def>>),
    /// An argument, which the LET defines its parameter as
    Argument(&'b Ast),
}

impl Loader<'_> {
    /// `part` as one expression, in the LETs it reads a definition of and a LET for each
    /// parameter it reads
    pub(super) fn close_part<'b>(&'b self, part: &SpecPart<'b>) -> L<ClosedPart<'b>> {
        Ok(self.closing(part)?.close(None))
    }

    /// The next-state action `part` as one expression, which splits into the actions TLC splits
    /// `part` into ([`ActionSplit`]). TLC keeps an action an INSTANCE's substitutions wrap
    /// whole and unnamed, as it does a conjunction. Beside it stands the condition on which TLC
    /// finds those actions, where an evaluation decides it ([`ActionSplit::reached`])
    pub(super) fn close_action<'b>(
        &'b self,
        part: &SpecPart<'b>,
    ) -> L<(ClosedPart<'b>, Option<Ast>)> {
        let applied = spec_frames(&part.scope)
            .iter()
            .any(|f| !matches!(f.binding, SpecBinding::Let(_)));
        if !applied {
            return Ok((self.close_part(part)?, None));
        }
        let mut closing = self.closing(part)?;
        if part.substituted {
            let whole = Ast::And(vec![closing.body.clone()]);
            return Ok((closing.close(Some(whole)), None));
        }
        let fresh = std::mem::replace(
            &mut closing.fresh,
            FreshNames {
                taken: HashSet::new(),
                next: 0,
            },
        );
        let split = ActionSplit {
            loader: self,
            applied: &closing.applied,
            fresh: RefCell::new(fresh),
            steps: Cell::new(0),
        };
        let scope = closing
            .lets
            .iter()
            .zip(&closing.layer_stacks)
            .fold(None, |scope, (defs, stack)| {
                spec_let(&scope, defs, stack.clone())
            });
        let (rewritten, repeats) = match split.actions(&closing.body, &scope, 0)? {
            Splits::AsWritten
            // the split throws the same error for a number or a string
            | Splits::Throws {
                by: Throw::NotBoolean,
                ..
            } => (None, None),
            Splits::Rewritten { ast, repeats } => (Some(ast), repeats),
            Splits::Throws { by: Throw::Cast, .. } => {
                return Err(unsupported(
                    "a parameter of an operator in the SPECIFICATION as its next-state action, \
                     which TLC casts to a definition",
                ));
            }
        };
        let reached = repeats
            .filter(|r| *r != Ast::Bool(true))
            .map(|r| Closing::within(&closing.lets, r));
        Ok((closing.close(rewritten), reached))
    }

    /// The definitions `part` reads, and its expression under their names
    fn closing<'b>(&'b self, part: &SpecPart<'b>) -> L<Closing<'b>> {
        // the frames the expression reads, through what the ones it reads hold
        let mut names = HashSet::new();
        collect_ast_names(part.ast, &mut names);
        let mut frames = Vec::new();
        for f in spec_frames(&part.scope).into_iter().rev() {
            let binding = match &f.binding {
                SpecBinding::Param(p, arg, _) | SpecBinding::Operator(p, arg, _) => {
                    if !names.contains(p) {
                        continue;
                    }
                    collect_ast_names(arg, &mut names);
                    ClosedBinding::Argument(arg)
                }
                SpecBinding::Let(defs) => {
                    let read = defs_read(defs, &mut names);
                    if read.is_empty() {
                        continue;
                    }
                    ClosedBinding::Let(read)
                }
            };
            frames.push((f, binding));
        }
        frames.reverse();

        // the LETs of one lexical scope already nest as they are written. an operator's body
        // may give a name of the caller's another meaning, so there each name is kept apart
        let applied = frames
            .iter()
            .any(|(_, b)| matches!(b, ClosedBinding::Argument(_)));
        let mut fresh = FreshNames {
            taken: names.iter().map(ToString::to_string).collect(),
            next: 0,
        };
        let own = if applied {
            names_apart(&frames, &mut fresh)
        } else {
            ClosedNames::Written
        };

        let mut lets = Vec::new();
        let mut around = Vec::new();
        let mut layer_stacks = Vec::new();
        let mut applied = AppliedNames::default();
        for (f, binding) in frames {
            let defs = match (&f.binding, &binding) {
                (SpecBinding::Param(_, arg, s), _) | (SpecBinding::Operator(_, arg, s), _) => {
                    if let (SpecBinding::Operator(..), Ast::Ident(m)) = (&f.binding, arg) {
                        applied.operators.insert(m.site());
                    }
                    let Some(d) = own.argument(f, arg, s) else {
                        continue;
                    };
                    match &f.binding {
                        SpecBinding::Operator(..) => applied.lambdas.insert(d.name.clone()),
                        _ => applied.values.insert(d.name.clone()),
                    };
                    vec![d]
                }
                (SpecBinding::Let(_), ClosedBinding::Let(defs)) => {
                    let inner = Some(Rc::clone(f));
                    defs.iter().map(|d| own.define(d, &inner)).collect()
                }
                (SpecBinding::Let(_), ClosedBinding::Argument(_)) => {
                    unreachable!("a LET frame closes as its definitions")
                }
            };
            lets.push(defs);
            around.push(binding);
            layer_stacks.push(f.subst_stack.clone());
        }
        Ok(Closing {
            lets,
            body: own.rename(part.ast, &part.scope),
            around,
            layer_stacks,
            subst_stack: part.subst_stack.clone(),
            source: part.ast,
            applied,
            fresh,
        })
    }
}
