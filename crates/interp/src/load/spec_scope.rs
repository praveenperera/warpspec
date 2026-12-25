//! Lexical scope frames and parts extracted while walking a `SPECIFICATION`

use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

use warpspec_syntax::lower::{Ast, Def};

use super::program::{InitSource, SpecConstant};

/// How TLC reads a conjunct of the SPECIFICATION that is not temporal, through the LETs and
/// operator applications `SpecProcessor.processConfigSpec` sees through: the constants it
/// evaluates at startup, in its order, and whether a part is a state predicate, which puts
/// the conjunct in the initial predicate; a conjunct of constant TRUEs alone is dropped
#[derive(Default)]
pub(super) struct SpecConjunct {
    pub(super) source: Option<InitSource>,
    pub(super) checks: Vec<SpecConstant>,
    pub(super) state: bool,
}

/// The parameters and LET definitions around a part of a SPECIFICATION, innermost first;
/// TLA+ forbids shadowing, so a name is bound once
pub(super) type SpecScope<'b> = Option<Rc<SpecFrame<'b>>>;

pub(super) struct SpecFrame<'b> {
    pub(super) binding: SpecBinding<'b>,
    pub(super) subst_stack: Vec<u32>,
    pub(super) up: SpecScope<'b>,
}

/// What one frame of a [`SpecScope`] binds
pub(super) enum SpecBinding<'b> {
    /// A parameter of an applied operator, to the argument in the caller's scope
    Param(&'b str, &'b Ast, SpecScope<'b>),
    /// An operator parameter, to the name of an operator or a LAMBDA in the caller's scope
    Operator(&'b str, &'b Ast, SpecScope<'b>),
    /// The definitions of a LET, each read in the scope this frame heads
    Let(&'b [Arc<Def>]),
}

/// What a name in a [`SpecScope`] stands for, with the scope to read that in
pub(super) enum SpecBound<'s, 'b> {
    /// The argument of a parameter, which the frame binds
    Param(&'s SpecFrame<'b>, &'b Ast, &'s SpecScope<'b>),
    /// The name of an operator or the LAMBDA the frame binds an operator parameter to
    Operator(&'s SpecFrame<'b>, &'b Ast, &'s SpecScope<'b>),
    /// A LET definition
    Let(&'b Arc<Def>, &'s SpecScope<'b>),
}

pub(super) fn spec_lookup<'s, 'b>(
    mut scope: &'s SpecScope<'b>,
    n: &str,
) -> Option<SpecBound<'s, 'b>> {
    while let Some(f) = scope {
        match &f.binding {
            SpecBinding::Param(p, arg, s) if *p == n => return Some(SpecBound::Param(f, arg, s)),
            SpecBinding::Operator(p, arg, s) if *p == n => {
                return Some(SpecBound::Operator(f, arg, s));
            }
            SpecBinding::Let(defs) => {
                if let Some(d) = defs.iter().rev().find(|d| d.name == n) {
                    return Some(SpecBound::Let(d, scope));
                }
            }
            SpecBinding::Param(..) | SpecBinding::Operator(..) => {}
        }
        scope = &f.up;
    }
    None
}

/// `scope` with the definitions of a LET
pub(super) fn spec_let<'b>(
    scope: &SpecScope<'b>,
    defs: &'b [Arc<Def>],
    subst_stack: Vec<u32>,
) -> SpecScope<'b> {
    spec_bind(scope.clone(), SpecBinding::Let(defs), subst_stack)
}

pub(super) fn spec_bind<'b>(
    up: SpecScope<'b>,
    binding: SpecBinding<'b>,
    subst_stack: Vec<u32>,
) -> SpecScope<'b> {
    Some(Rc::new(SpecFrame {
        binding,
        subst_stack,
        up,
    }))
}

/// What an operator applied to arguments in a SPECIFICATION stands for, where TLC sees through
/// the application
pub(super) struct SpecOperator<'b> {
    pub(super) body: &'b Ast,
    /// The definition, which a LAMBDA has none of
    pub(super) def: Option<&'b Def>,
    pub(super) params: &'b [String],
    /// The scope the operator is defined in
    pub(super) up: SpecScope<'b>,
}

impl<'b> SpecOperator<'b> {
    /// The scope of the body applied to `args` in `caller`; none where an operator parameter
    /// takes something other than a name or a LAMBDA
    pub(super) fn call(
        self,
        args: &'b [Ast],
        caller: &SpecScope<'b>,
        caller_stack: &[u32],
    ) -> Option<SpecScope<'b>> {
        let arities = self.def.map_or(&[][..], |d| &d.op_arity);
        let arities = arities.iter().copied().chain(std::iter::repeat(0));
        let formals = self.params.iter().zip(args).zip(arities);
        let up = self.up;
        formals.into_iter().try_fold(up, |up, ((p, arg), arity)| {
            let bound = match (arity, arg) {
                (0, _) => SpecBinding::Param(p, arg, caller.clone()),
                (_, Ast::Ident(_) | Ast::Lambda(..)) => {
                    SpecBinding::Operator(p, arg, caller.clone())
                }
                _ => return None,
            };
            Some(spec_bind(up, bound, caller_stack.to_vec()))
        })
    }
}

/// `scope` as SANY levels an expression read in it: a parameter is constant whatever its
/// argument is
pub(super) fn spec_formal<'b>(scope: &SpecScope<'b>) -> SpecScope<'b> {
    const VALUE: &Ast = &Ast::Bool(true);
    let f = scope.as_ref()?;
    let binding = match &f.binding {
        SpecBinding::Param(p, ..) => SpecBinding::Param(p, VALUE, None),
        SpecBinding::Operator(p, ..) => SpecBinding::Operator(p, VALUE, None),
        SpecBinding::Let(defs) => SpecBinding::Let(defs),
    };
    spec_bind(spec_formal(&f.up), binding, f.subst_stack.clone())
}

/// Every frame a name read in `scope` can reach, each after the frames it reads itself
pub(super) fn spec_frames<'s, 'b>(scope: &'s SpecScope<'b>) -> Vec<&'s Rc<SpecFrame<'b>>> {
    fn visit<'s, 'b>(
        scope: &'s SpecScope<'b>,
        seen: &mut HashSet<*const SpecFrame<'b>>,
        out: &mut Vec<&'s Rc<SpecFrame<'b>>>,
    ) {
        let Some(f) = scope else { return };
        if !seen.insert(Rc::as_ptr(f)) {
            return;
        }
        visit(&f.up, seen, out);
        if let SpecBinding::Param(_, _, s) | SpecBinding::Operator(_, _, s) = &f.binding {
            visit(s, seen, out);
        }
        out.push(f);
    }
    let mut out = Vec::new();
    visit(scope, &mut HashSet::new(), &mut out);
    out
}

/// `scope` with `names` bound to values: the parameters of a definition or the names of a `\E`
pub(super) fn spec_values<'b>(
    scope: &SpecScope<'b>,
    names: impl IntoIterator<Item = &'b String>,
) -> SpecScope<'b> {
    const VALUE: &Ast = &Ast::Bool(true);
    names.into_iter().fold(scope.clone(), |up, n| {
        spec_bind(up, SpecBinding::Param(n, VALUE, None), Vec::new())
    })
}

/// One ordered item extracted from a SPECIFICATION conjunction
pub(super) enum SpecItem<'b> {
    Conjunct(SpecPart<'b>),
    BoxSub(SpecPart<'b>),
}

/// A SPECIFICATION as `SpecProcessor.processConfigSpec` splits it
#[derive(Default)]
pub(super) struct SpecParts<'b> {
    /// The initial predicates and the subscript of `[][Next]_v`, in order
    pub(super) items: Vec<SpecItem<'b>>,
    /// The next-state action
    pub(super) next: Option<SpecPart<'b>>,
    /// The temporal conjuncts a liveness check assumes
    pub(super) fair: Vec<SpecPart<'b>>,
    /// Where the `[]P` that ends the split is, which TLC rejects once the constant conjuncts
    /// before it have run
    pub(super) invalid: Option<String>,
}

/// An expression of a SPECIFICATION with the LET definitions and parameters around it, which
/// TLC keeps as the context of the `Action` it makes of the expression
#[derive(Clone)]
pub(super) struct SpecPart<'b> {
    pub(super) ast: &'b Ast,
    pub(super) scope: SpecScope<'b>,
    /// Whether an INSTANCE's substitutions wrap the expression (`SubstInNode`), where TLC
    /// sees through no operator applied to arguments and splits no action
    pub(super) substituted: bool,
    /// The substituting `INSTANCE` nesting stack at the definition holding `ast`
    pub(super) subst_stack: Vec<u32>,
}

impl SpecPart<'_> {
    /// The definition of the module the part names, if it is a name no LET or parameter binds
    pub(super) fn global_name(&self) -> Option<String> {
        match self.ast {
            Ast::Ident(n) if spec_lookup(&self.scope, n).is_none() => Some(n.to_string()),
            _ => None,
        }
    }
}
