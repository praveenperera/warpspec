//! Temporal formulas in negation normal form over numbered atoms, simplified as TLC simplifies
//! its `LiveExprNode`s
//!
//! A conjunction or disjunction keeps its operands in the order they are written, as TLC's
//! `LNConj` and `LNDisj` do: the order decides which atom TLC evaluates first, so it is never
//! sorted. Booleans fold through `/\` and `\/` (`LNConj.simplify`, `LNDisj.simplify`) but never
//! through `[]` or `<>` (`LNAll.simplify`, `LNEven.simplify`), which only collapse `[][]P` and
//! `<><>P`. An atom is an occurrence, numbered where the translation meets it, never a
//! structure: two equal predicates written twice are two atoms (`LNState.equals` compares tags)

use std::collections::BTreeSet;

/// A temporal formula in negation normal form over the model's atoms
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tf {
    Bool(bool),
    /// A state atom, or its negation
    State(usize, bool),
    /// A step atom, or its negation
    Step(usize, bool),
    And(Vec<Tf>),
    Or(Vec<Tf>),
    Always(Box<Tf>),
    Eventually(Box<Tf>),
}

/// Appends `v` to `out` unless it is there already
pub(crate) fn push_uniq<T: PartialEq>(out: &mut Vec<T>, v: T) {
    if !out.contains(&v) {
        out.push(v);
    }
}

enum Atom {
    State(usize),
    Step(usize),
}

impl Tf {
    /// TLC's fairness expansion before adjacent boxes collapse and action forms are checked
    pub fn fairness(strong: bool, enabled: usize, step: usize) -> Tf {
        let disabled = Tf::State(enabled, false);
        let taken = Tf::Step(step, true);
        if strong {
            Tf::Or(vec![
                Self::eventually(Self::always(disabled)),
                Self::always(Self::eventually(taken)),
            ])
        } else {
            Self::always(Self::eventually(Tf::Or(vec![disabled, taken])))
        }
    }

    /// The conjunction of `xs`, flattened in operand order and with constants folded
    pub fn and(xs: Vec<Tf>) -> Tf {
        Self::junction(xs, true)
    }

    /// The disjunction of `xs`, flattened in operand order and with constants folded
    pub fn or(xs: Vec<Tf>) -> Tf {
        Self::junction(xs, false)
    }

    fn junction(xs: Vec<Tf>, and: bool) -> Tf {
        let mut out: Vec<Tf> = Vec::new();
        for x in xs {
            match x {
                // the unit drops out, and the zero decides the junction
                Tf::Bool(b) if b == and => {}
                Tf::Bool(b) => return Tf::Bool(b),
                Tf::And(ys) if and => ys.into_iter().for_each(|y| push_uniq(&mut out, y)),
                Tf::Or(ys) if !and => ys.into_iter().for_each(|y| push_uniq(&mut out, y)),
                x => push_uniq(&mut out, x),
            }
        }
        match out.len() {
            0 => Tf::Bool(and),
            1 => out.pop().expect("one operand"),
            _ if and => Tf::And(out),
            _ => Tf::Or(out),
        }
    }

    /// `[]x`: `[][]P` is `[]P`, and TLC (`LNAll.simplify`) never folds `[]TRUE` or `[]FALSE`
    pub fn always(x: Tf) -> Tf {
        match x {
            x @ Tf::Always(_) => x,
            x => Tf::Always(Box::new(x)),
        }
    }

    /// `<>x`: `<><>P` is `<>P`, and TLC (`LNEven.simplify`) never folds `<>TRUE` or `<>FALSE`
    pub fn eventually(x: Tf) -> Tf {
        match x {
            x @ Tf::Eventually(_) => x,
            x => Tf::Eventually(Box::new(x)),
        }
    }

    /// The negation, in negation normal form
    pub fn neg(&self) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(!b),
            Tf::State(a, p) => Tf::State(*a, !p),
            Tf::Step(a, p) => Tf::Step(*a, !p),
            Tf::And(xs) => Tf::or(xs.iter().map(Tf::neg).collect()),
            Tf::Or(xs) => Tf::and(xs.iter().map(Tf::neg).collect()),
            Tf::Always(x) => Tf::eventually(x.neg()),
            Tf::Eventually(x) => Tf::always(x.neg()),
        }
    }

    /// Keep all operands in evaluation order until the tableau consumes the formula
    #[cfg(feature = "frontend")]
    pub(crate) fn ordered_neg(self) -> Tf {
        match self {
            Self::And(xs) => Self::Or(xs.into_iter().map(Self::ordered_neg).collect()),
            Self::Or(xs) => Self::And(xs.into_iter().map(Self::ordered_neg).collect()),
            Self::Always(x) => Self::Eventually(Box::new(x.ordered_neg())),
            Self::Eventually(x) => Self::Always(Box::new(x.ordered_neg())),
            leaf => leaf.neg(),
        }
    }

    /// Apply the tableau reductions after retaining any observable lasso evaluation order
    pub fn simplified(self) -> Tf {
        match self {
            Self::And(xs) => Self::and(xs.into_iter().map(Self::simplified).collect()),
            Self::Or(xs) => Self::or(xs.into_iter().map(Self::simplified).collect()),
            Self::Always(x) => Self::always(x.simplified()),
            Self::Eventually(x) => Self::eventually(x.simplified()),
            leaf => leaf,
        }
    }

    /// The formula with its atoms renumbered through `st` and `sp`, an atom mapped to `Err(b)`
    /// replaced by the Boolean b
    pub fn fold(&self, st: &[Result<usize, bool>], sp: &[Result<usize, bool>]) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(*b),
            Tf::State(a, p) => match st[*a] {
                Ok(i) => Tf::State(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::Step(a, p) => match sp[*a] {
                Ok(i) => Tf::Step(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::And(xs) => Tf::and(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Or(xs) => Tf::or(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Always(x) => Tf::always(x.fold(st, sp)),
            Tf::Eventually(x) => Tf::eventually(x.fold(st, sp)),
        }
    }

    /// The formula with its atoms renumbered through `st` and `sp`, its shape kept
    #[cfg(feature = "frontend")]
    pub(crate) fn renumbered(
        &self,
        st: &impl Fn(usize) -> usize,
        sp: &impl Fn(usize) -> usize,
    ) -> Tf {
        let all = |xs: &[Tf]| xs.iter().map(|x| x.renumbered(st, sp)).collect();
        match self {
            Tf::Bool(b) => Tf::Bool(*b),
            Tf::State(a, p) => Tf::State(st(*a), *p),
            Tf::Step(a, p) => Tf::Step(sp(*a), *p),
            Tf::And(xs) => Tf::And(all(xs)),
            Tf::Or(xs) => Tf::Or(all(xs)),
            Tf::Always(x) => Tf::Always(Box::new(x.renumbered(st, sp))),
            Tf::Eventually(x) => Tf::Eventually(Box::new(x.renumbered(st, sp))),
        }
    }

    fn visit_atoms(&self, visit: &mut impl FnMut(Atom)) {
        match self {
            Tf::Bool(_) => {}
            Tf::State(a, _) => visit(Atom::State(*a)),
            Tf::Step(a, _) => visit(Atom::Step(*a)),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.visit_atoms(visit)),
            Tf::Always(x) | Tf::Eventually(x) => x.visit_atoms(visit),
        }
    }

    /// Adds the state atoms to `st` and the step atoms to `sp`
    pub fn atoms(&self, st: &mut BTreeSet<usize>, sp: &mut BTreeSet<usize>) {
        self.visit_atoms(&mut |atom| {
            match atom {
                Atom::State(a) => st.insert(a),
                Atom::Step(a) => sp.insert(a),
            };
        });
    }

    /// Atoms in `self` in left-to-right order, encoded as `atom << 1 | step`
    pub fn ordered_atoms(&self, out: &mut Vec<u32>) {
        self.visit_atoms(&mut |atom| {
            push_uniq(
                out,
                match atom {
                    Atom::State(a) => (a as u32) << 1,
                    Atom::Step(a) => ((a as u32) << 1) | 1,
                },
            )
        });
    }

    /// State atoms in `self` in left-to-right order
    pub fn ordered_state_atoms(&self, out: &mut Vec<u32>) {
        self.visit_atoms(&mut |atom| {
            if let Atom::State(a) = atom {
                push_uniq(out, a as u32);
            }
        });
    }

    /// Whether `self` is `<>[]x` or `[]<>x` with x free of temporal operators, a conjunct TLC
    /// checks on the state graph's cycles rather than through its tableau
    /// (`Liveness.classifyExpr`)
    pub fn is_promise_free_pem(&self) -> bool {
        match self {
            Tf::Eventually(x) => matches!(&**x, Tf::Always(y) if y.non_temporal()),
            Tf::Always(x) => matches!(&**x, Tf::Eventually(y) if y.non_temporal()),
            _ => false,
        }
    }

    /// The state atoms TLC's tableau reads: those outside the `<>[]x` and `[]<>x` disjuncts'
    /// conjuncts, with x free of temporal operators, which TLC checks without a tableau on the
    /// states it explores (`Liveness.classifyExpr`). TLC tests a tableau node against each
    /// successor as Next generates it, which under VIEW need not be the state its view stands
    /// for
    pub fn tableau_atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.tableau_atoms(out)),
            x if x.is_promise_free_pem() => {}
            x => x.visit_atoms(&mut |atom| {
                if let Atom::State(a) = atom {
                    out.insert(a);
                }
            }),
        }
    }

    /// Whether TLC checks this formula without a tableau: each term of its disjunctive normal
    /// form is a conjunction of `[]<>A` and `<>[]A` for non-temporal A, which TLC turns into
    /// conditions on the cycles of the state graph itself
    pub fn tableau_free(&self) -> bool {
        match self {
            Tf::Bool(_) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::tableau_free),
            x => x.is_promise_free_pem(),
        }
    }

    /// Whether `self` has no `[]` or `<>`
    pub fn non_temporal(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::non_temporal),
            Tf::Always(_) | Tf::Eventually(_) => false,
        }
    }

    /// Whether `self` reads a step atom
    pub fn has_step(&self) -> bool {
        match self {
            Tf::Step(..) => true,
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_step),
            Tf::Always(x) | Tf::Eventually(x) => x.has_step(),
        }
    }

    /// Whether `self` (a negated formula in NNF) contains an action (`Tf::Step`) inside a
    /// tableau conjunct, i.e. outside a top-level DNF conjunct `<>[]A` or `[]<>A` with
    /// non-temporal `A`. TLC rejects such formulas during setup
    /// (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`, exit 255)
    pub fn has_illegal_step(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_illegal_step),
            x if x.is_promise_free_pem() => false,
            other => other.has_step(),
        }
    }

    /// The top-level disjuncts, none for FALSE
    pub fn disjuncts(self) -> Vec<Tf> {
        match self {
            Tf::Or(xs) => xs,
            Tf::Bool(false) => Vec::new(),
            x => vec![x],
        }
    }

    /// Adds every `<>x` subformula to `out`
    pub fn eventualities(&self, out: &mut BTreeSet<Tf>) {
        match self {
            Tf::Eventually(x) => {
                out.insert(self.clone());
                x.eventualities(out);
            }
            Tf::Always(x) => x.eventualities(out),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.eventualities(out)),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn junctions_keep_operand_order_and_fold_only_through_boolean_connectives() {
        let (p, q) = (Tf::State(1, true), Tf::State(0, true));
        // written order survives, unlike a sorted junction that would put atom 0 first
        assert_eq!(
            Tf::and(vec![p.clone(), q.clone()]),
            Tf::And(vec![p.clone(), q.clone()])
        );
        assert_eq!(
            Tf::or(vec![p.clone(), q.clone(), p.clone()]),
            Tf::Or(vec![p.clone(), q.clone()])
        );
        assert_eq!(Tf::or(vec![p.clone(), Tf::Bool(true)]), Tf::Bool(true));
        assert_eq!(Tf::and(vec![Tf::Bool(true), q.clone()]), q.clone());
        // []TRUE, <>FALSE stay, and [][]P, <><>P collapse
        assert_eq!(
            Tf::always(Tf::Bool(true)),
            Tf::Always(Box::new(Tf::Bool(true)))
        );
        assert_eq!(
            Tf::eventually(Tf::Bool(false)),
            Tf::Eventually(Box::new(Tf::Bool(false)))
        );
        assert_eq!(Tf::always(Tf::always(p.clone())), Tf::always(p.clone()));
        assert_eq!(
            Tf::eventually(Tf::eventually(p.clone())),
            Tf::eventually(p.clone())
        );
        // P \/ <>TRUE negates to ~P /\ []FALSE, the conjunct TLC keeps beside ~P
        let neg = Tf::or(vec![p.clone(), Tf::eventually(Tf::Bool(true))]).neg();
        assert_eq!(
            neg,
            Tf::And(vec![p.neg(), Tf::Always(Box::new(Tf::Bool(false)))])
        );
    }

    #[test]
    fn negation_is_dual() {
        let f = Tf::always(Tf::or(vec![
            Tf::State(0, false),
            Tf::eventually(Tf::State(1, true)),
        ]));
        assert_eq!(
            f.neg(),
            Tf::eventually(Tf::and(vec![
                Tf::State(0, true),
                Tf::always(Tf::State(1, false)),
            ]))
        );
        assert_eq!(f.neg().neg(), f);
    }

    #[test]
    fn modal_bool_does_not_fold_atoms_away() {
        // ((c /\ <>FALSE) ~> FALSE): negated is <>(c /\ <>FALSE /\ []TRUE), keeping c
        let c = Tf::State(0, true);
        let lhs = Tf::and(vec![c.clone(), Tf::eventually(Tf::Bool(false))]);
        let prop = Tf::always(Tf::or(vec![lhs.neg(), Tf::eventually(Tf::Bool(false))]));
        let neg = prop.neg();
        let mut st = BTreeSet::new();
        let mut sp = BTreeSet::new();
        neg.atoms(&mut st, &mut sp);
        assert!(
            st.contains(&0),
            "atom 0 must survive <>FALSE folding: {neg:?}"
        );

        // (IF c THEN <>TRUE ELSE TRUE) ~> FALSE: negated keeps atom 0
        let ite = Tf::or(vec![
            Tf::and(vec![c.clone(), Tf::eventually(Tf::Bool(true))]),
            Tf::and(vec![c.neg(), Tf::Bool(true)]),
        ]);
        let prop2 = Tf::always(Tf::or(vec![ite.neg(), Tf::eventually(Tf::Bool(false))]));
        let mut st2 = BTreeSet::new();
        prop2.neg().atoms(&mut st2, &mut sp);
        assert!(st2.contains(&0), "atom 0 must survive <>TRUE folding");
    }
}
