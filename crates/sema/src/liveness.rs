//! TLC's split of scoped configuration conjuncts and order of liveness setup
//!
//! Engines supply lexical bindings and expand conjunctions, calls, LETs and enumerable
//! universals before classification. Never simplify the formula first: even a constant
//! temporal atom can change when TLC evaluates a neighboring predicate

use crate::Level;
use crate::hir::{Expr, ExprKind, Temporal};
use warpspec_syntax::lower::Ast;
use warpspec_value::{Fault, TlcException};

/// SpecProcessor catches only TLCRuntimeException while obtaining bounded contexts
pub fn domain_raises(fault: &Fault) -> bool {
    matches!(
        fault.class().tlc_exception(),
        Some(TlcException::Eval | TlcException::Fingerprint)
    )
}

/// Substitution context carried by SpecProcessor.processConfigProps
#[derive(Clone, Copy, Default)]
pub struct PropertyScope<'a> {
    // a bare INSTANCE also pushes substitutions, with an empty prefix
    prefix: Option<&'a str>,
}

impl<'a> PropertyScope<'a> {
    /// Enter the SubstInNode around a copied definition
    pub fn enter(self, name: &'a str, substituted: bool) -> Self {
        if substituted {
            Self {
                prefix: Some(name.rsplit_once('!').map_or("", |(prefix, _)| prefix)),
            }
        } else {
            self
        }
    }

    /// TLC only binds arguments when no substitutions are pending
    pub fn unfolds(self, arity: usize) -> bool {
        arity == 0 || self.prefix.is_none()
    }

    /// Recover the source symbol as written inside the copied definition
    pub fn symbol(self, name: &str) -> &str {
        self.prefix
            .and_then(|prefix| name.strip_prefix(prefix))
            .and_then(|rest| rest.strip_prefix('!'))
            .unwrap_or(name)
    }
}

/// The check selected by SpecProcessor.processConfigProps, carrying its evaluation target
#[derive(Debug, PartialEq)]
pub enum Property<N, S> {
    /// Evaluate the predicate on initial states only
    Initial(N),
    /// Evaluate the operand of a single box on every new state
    Invariant(N),
    /// Check the square action on each generated transition
    Step(S),
    /// Translate the whole conjunct, including any outer box, into the tableau
    Temporal(N),
    /// Reject a bare action before building any tableau
    BareAction,
}

/// The outer syntax visible to SpecProcessor after resolving the conjunct's scope
pub enum Form<N, S> {
    /// A direct box with the literal square action as its operand
    Square(S),
    /// A direct box with any other operand
    Always(N),
    /// All other forms, including labels around boxes
    Other,
}

/// Classify one conjunct using TLC's level bound, not SANY's lexical level
pub fn classify<N: Copy, S>(
    node: N,
    form: Form<N, S>,
    bound: impl FnOnce(N) -> Level,
) -> Property<N, S> {
    match form {
        Form::Square(step) => Property::Step(step),
        Form::Always(p) => match bound(p) {
            Level::Constant | Level::State => Property::Invariant(p),
            Level::Action | Level::Temporal => Property::Temporal(node),
        },
        Form::Other => match bound(node) {
            Level::Constant | Level::State => Property::Initial(node),
            Level::Action => Property::BareAction,
            Level::Temporal => Property::Temporal(node),
        },
    }
}

/// A square action as written, with its two operands for engines that lower them separately
#[derive(Debug, PartialEq)]
pub struct Square<'a> {
    /// The complete square action
    pub expr: &'a Ast,
    /// The action before stuttering is added
    pub action: &'a Ast,
    /// The expression that must not change on a stuttering step
    pub subscript: &'a Ast,
}

fn outer(a: &Ast) -> Form<&Ast, Square<'_>> {
    if let Ast::Temporal("[]", xs, _) = a
        && let [p] = xs.as_slice()
    {
        return match p {
            Ast::BoxAction(action, subscript) => Form::Square(Square {
                expr: p,
                action,
                subscript,
            }),
            _ => Form::Always(p),
        };
    }
    Form::Other
}

/// Classify a lowered PROPERTY leaf without unfolding the operand of a box
pub fn property<'a>(
    a: &'a Ast,
    bound: impl FnOnce(&'a Ast) -> Level,
) -> Property<&'a Ast, Square<'a>> {
    classify(a, outer(a), bound)
}

/// Classify a leaf that needs its lexical bindings before TLC can determine its level
///
/// A label hides the outer operator from SpecProcessor. Remove it only after choosing the
/// form, so the liveness translator still gets the complete labeled formula
pub fn scoped_property<'a>(
    e: &'a Expr,
    bound: impl FnOnce(&'a Expr) -> Level,
) -> Property<&'a Expr, &'a Expr> {
    let (node, form) = match &e.kind {
        ExprKind::Label(inner) => (&**inner, Form::Other),
        ExprKind::Temporal(Temporal::Always, xs) if let [p] = xs.as_slice() => match &p.kind {
            ExprKind::SquareAct(..) => (e, Form::Square(p)),
            _ => (e, Form::Always(p)),
        },
        _ => (e, Form::Other),
    };
    classify(node, form, bound)
}

/// The bare operand names an invariant even when it names a variable or Boolean
pub fn always_name<'a>(by: &'a str, p: &'a Ast) -> &'a str {
    match p {
        Ast::Ident(n) => n,
        Ast::Bool(true) => "TRUE",
        Ast::Bool(false) => "FALSE",
        _ => by,
    }
}

/// A fairness constraint that applies to infinite suffixes of a behavior
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fairness {
    /// An action continuously enabled must occur
    Weak,
    /// An action enabled infinitely often must occur infinitely often
    Strong,
    /// Every step must satisfy the square action from some point on
    EventuallyAlways,
}

/// Recognize direct fairness leaves after resolving the specification's scope
pub fn fairness(a: &Ast) -> Option<Fairness> {
    match a {
        Ast::Temporal("WF", xs, _) if xs.len() == 2 => Some(Fairness::Weak),
        Ast::Temporal("SF", xs, _) if xs.len() == 2 => Some(Fairness::Strong),
        Ast::Temporal("<>", xs, _) if matches!(xs.as_slice(), [p] if matches!(outer(p), Form::Square(_))) => {
            Some(Fairness::EventuallyAlways)
        }
        _ => None,
    }
}

/// How SpecProcessor.processConfigSpec treats a boxed specification conjunct
#[derive(Debug, PartialEq)]
pub enum SpecBox<'a> {
    /// The next-state relation and its stuttering subscript
    Next(Square<'a>),
    /// Reject this operand at its position among the specification conjuncts
    Invalid(&'a Ast),
    /// An assumption, evaluated only if a temporal property remains
    Assumption,
}

/// Classify a specification box using SANY's level only for an OpApplNode
pub fn spec_box<'a>(p: &'a Ast, sany: impl FnOnce(&'a Ast) -> Level) -> SpecBox<'a> {
    match p {
        Ast::BoxAction(action, subscript) => SpecBox::Next(Square {
            expr: p,
            action,
            subscript,
        }),
        Ast::Num(_) | Ast::Str(_) | Ast::At | Ast::Label(_) | Ast::Let(..) => SpecBox::Assumption,
        _ if sany(p) <= Level::State => SpecBox::Invalid(p),
        _ => SpecBox::Assumption,
    }
}

/// One translation in Liveness.parseLiveness, before any initial state is computed
#[derive(Debug, PartialEq)]
pub enum Setup<F, P> {
    /// A specification assumption, including weak and strong fairness
    Assumption(F),
    /// A temporal property whose negation enters the tableau
    Property(P),
}

/// Follow Spec.livenessIsTrue and parseLiveness: no properties means no fairness work;
/// otherwise visit assumptions first, preserving source order and stopping at the first error
pub fn setup<'a, 'p, F, P>(
    fair: &'a [F],
    properties: &'p [P],
) -> impl Iterator<Item = Setup<&'a F, &'p P>> {
    let assumptions = if properties.is_empty() { &[] } else { fair };
    assumptions
        .iter()
        .map(Setup::Assumption)
        .chain(properties.iter().map(Setup::Property))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_action_bound_does_not_make_a_named_operand_a_literal_step() {
        let alias = Ast::Ident("Step".into());
        let boxed = Ast::Temporal(
            "[]",
            vec![alias.clone()],
            warpspec_syntax::lower::Site::fresh(),
        );
        assert_eq!(
            property(&boxed, |_| Level::Action),
            Property::Temporal(&boxed)
        );
        assert_eq!(property(&alias, |_| Level::Action), Property::BareAction);
    }

    #[test]
    fn first_setup_error_stops_before_any_property() {
        let mut visited = Vec::new();
        let result = setup(&[1, 2, 3], &[4]).try_for_each(|item| {
            let stops = item == Setup::Assumption(&2);
            visited.push(item);
            if stops { Err(2) } else { Ok(()) }
        });
        assert_eq!(result, Err(2));
        assert_eq!(visited, [Setup::Assumption(&1), Setup::Assumption(&2)]);
    }
}
