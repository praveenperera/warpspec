//! Deciding the CONSTRAINT while a successor is still being assigned
//!
//! TLC computes every successor of a state, counts it, and only then asks the CONSTRAINT,
//! conjunct by conjunct in order, whether to keep it; a pruned successor is still counted and
//! has its invariants checked. So an action cannot stop early on a branch the CONSTRAINT will
//! prune without changing what TLC counts, checks, prints or reports. What can be done early
//! is the asking: a conjunct that reads only variables already assigned has one value for
//! every successor the branch completes to, so the enumeration evaluates it once there
//! rather than once per successor, and each successor takes its verdict. An error that
//! conjunct raises is kept and raised for each successor in the place TLC raises it, after the
//! action is done and the conjuncts before it held; a branch that completes to no successor
//! never raises it, as TLC never evaluates it there.
//!
//! Only a conjunct whose value is the same wherever it is evaluated is asked early: one that
//! reaches no print, register, level, clock or randomness, and no operator that interns a new
//! string, which would rank strings TLC interns later differently. The conjuncts are asked in
//! order, so the first that cannot be asked early ends the early asking

use std::collections::BTreeSet;

use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::load::Program;
use crate::value::Value;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpDef, OpId, VarId};

/// One conjunct of the cfg's CONSTRAINTs, in the order TLC asks them
pub(crate) struct Conjunct {
    pub at: ConjunctAt,
    /// The variables it reads, when it may be asked before the successor is complete
    pub early: Option<Vec<VarId>>,
}

/// Where a conjunct's expression is: the call of the `j`th CONSTRAINT, or conjunct `k` of
/// the conjunction that is a CONSTRAINT's whole body, which evaluating the call evaluates in
/// turn with no frame
#[derive(Clone, Copy)]
pub(crate) enum ConjunctAt {
    Whole(usize),
    Part(OpId, usize),
}

impl ConjunctAt {
    /// The conjunct's expression
    pub fn expr(self, prog: &Program) -> &Expr {
        match self {
            ConjunctAt::Whole(j) => &prog.plan.constraints[j],
            ConjunctAt::Part(id, k) => match &(prog.hir.ops[id].body).kind {
                ExprKind::And(xs) => &xs[k],
                _ => unreachable!("a split constraint's body is a conjunction"),
            },
        }
    }
}

/// What a branch of the enumeration knows of its successors' CONSTRAINT
#[derive(Clone, Debug, Default)]
pub(crate) struct Known {
    /// How many conjuncts, in order, hold
    pub held: usize,
    /// The conjunct after those, when it was asked: false, or the error it raised
    pub decided: Option<Decided>,
}

impl Known {
    /// Nothing asked yet
    pub const NONE: Known = Known {
        held: 0,
        decided: None,
    };
}

/// Asks, in order, each conjunct after those `known` holds that may be asked early and reads
/// only variables `next` assigns, until one does not hold or the next cannot be asked yet
pub(crate) fn ask<'p>(m: &Machine<'p>, next: &[Option<Value>], known: &mut Known) {
    let prog: &'p Program = m.prog;
    while known.decided.is_none() {
        let Some(Conjunct {
            at,
            early: Some(vars),
        }) = prog.conjuncts.get(known.held)
        else {
            return;
        };
        if !vars.iter().all(|i| next[i.index()].is_some()) {
            return;
        }
        match holds(m, *at, &Ctx::succ(None, St::Partial(next))) {
            Ok(Ok(true)) => known.held += 1,
            Ok(Ok(false)) => known.decided = Some(Decided::False),
            Ok(Err(why)) => known.decided = Some(Decided::NotBoolean(why)),
            // a limit, the stack's depth here, a construct the interpreter declines, or an
            // error it cannot place yet: it is asked again later, where TLC asks it
            Err(Fault::EffectRequired | Fault::Unsupported(_) | Fault::MaybeEval(_)) => return,
            Err(
                f @ (Fault::Internal(_)
                | Fault::Eval(_)
                | Fault::Method(_)
                | Fault::Sourced(_)
                | Fault::Undefined(_)
                | Fault::Module(_)
                | Fault::Arithmetic(_, _)
                | Fault::EmptySequence(_)
                | Fault::Overflow(_)
                | Fault::Assert(_)),
            ) => known.decided = Some(Decided::Failed(f)),
        }
    }
}

/// Evaluates conjunct `at` in `cx` as TLC does where it asks the CONSTRAINT: whether it
/// holds, or TLC's words for a whole CONSTRAINT that is not a Boolean. A conjunct of a
/// CONSTRAINT's body is evaluated as the conjunction evaluates it, so one that is not a
/// Boolean raises the conjunction's own error
pub(crate) fn holds<'p>(m: &Machine<'p>, at: ConjunctAt, cx: &Ctx) -> R<Result<bool, String>> {
    let prog: &'p Program = m.prog;
    match at {
        ConjunctAt::Whole(_) => Ok(match m.eval(at.expr(prog), &None, cx)? {
            Value::Bool(b) => Ok(b),
            v => Err(format!(
                "A non-boolean expression ({}) was used as a formula",
                v.describe()
            )),
        }),
        ConjunctAt::Part(..) => m.bool(at.expr(prog), &None, cx).map(Ok),
    }
}

/// The verdict of the first conjunct that does not hold
#[derive(Clone, Debug)]
pub(crate) enum Decided {
    False,
    /// A whole CONSTRAINT that is not a Boolean, in TLC's words
    NotBoolean(String),
    Failed(Fault),
}

/// Whether a builtin's value or effect is the same wherever it is evaluated
pub(crate) fn pure(bi: BuiltinId) -> bool {
    match bi {
        // prints, registers, the level, the clock and randomness
        BuiltinId::Print
        | BuiltinId::PrintT
        | BuiltinId::TlcGet
        | BuiltinId::TlcSet
        | BuiltinId::DotDiGraph
        | BuiltinId::JavaTime
        | BuiltinId::RandomElement
        | BuiltinId::Any => false,
        // operators that may intern a new string, which ranks the strings interned after it
        BuiltinId::ToString | BuiltinId::Concat | BuiltinId::Tail | BuiltinId::SubSeq => false,
        // the Java operators, by what they do beyond their value
        BuiltinId::Java(j) => j.same_everywhere(),
        BuiltinId::Plus
        | BuiltinId::Minus
        | BuiltinId::Times
        | BuiltinId::Div
        | BuiltinId::Mod
        | BuiltinId::Pow
        | BuiltinId::Lt
        | BuiltinId::Gt
        | BuiltinId::Le
        | BuiltinId::Ge
        | BuiltinId::Range
        | BuiltinId::Neg
        | BuiltinId::Nat
        | BuiltinId::IntSet
        | BuiltinId::Real
        | BuiltinId::Union
        | BuiltinId::Intersect
        | BuiltinId::SetMinus
        | BuiltinId::Subseteq
        | BuiltinId::Subset
        | BuiltinId::BigUnion
        | BuiltinId::Domain
        | BuiltinId::Boolean
        | BuiltinId::Strings
        | BuiltinId::Seq
        | BuiltinId::Len
        | BuiltinId::Append
        | BuiltinId::Head
        | BuiltinId::SelectSeq
        | BuiltinId::IsFiniteSet
        | BuiltinId::Cardinality
        | BuiltinId::Assert
        | BuiltinId::ColonGt
        | BuiltinId::AtAt
        | BuiltinId::BagMethod(_)
        | BuiltinId::Permutations
        | BuiltinId::SortSeq
        | BuiltinId::TlcEval
        // the folds apply the operator they are passed, whose reads are the operator's own
        | BuiltinId::FoldSet
        | BuiltinId::FoldFunction
        | BuiltinId::FoldSeq
        | BuiltinId::FoldFunctionOnSet
        | BuiltinId::FoldLeft
        | BuiltinId::FoldRight
        | BuiltinId::FoldLeftDomain
        | BuiltinId::FoldRightDomain
        | BuiltinId::Quantify
        | BuiltinId::SelectInSeq
        | BuiltinId::SelectInSubSeq
        | BuiltinId::SelectLastInSeq
        | BuiltinId::SelectLastInSubSeq
        | BuiltinId::RemoveFirstMatch
        | BuiltinId::FoldBag => true,
    }
}

/// What an expression reads, through the operators it calls
#[derive(Clone, Debug, PartialEq, Eq)]
struct Reads {
    /// The variables, or None for every one (ENABLED, a prime)
    vars: Option<BTreeSet<VarId>>,
    pure: bool,
}

impl Reads {
    const NONE: Reads = Reads {
        vars: Some(BTreeSet::new()),
        pure: true,
    };

    fn join(&mut self, o: &Reads) {
        self.pure &= o.pure;
        match (&mut self.vars, &o.vars) {
            (Some(a), Some(b)) => a.extend(b.iter().copied()),
            (a, _) => *a = None,
        }
    }
}

fn reads(e: &Expr, ops: &[Reads]) -> Reads {
    let mut r = match &e.kind {
        ExprKind::Var(i) => Reads {
            vars: Some(BTreeSet::from([*i])),
            pure: true,
        },
        ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Enabled(_)
        | ExprKind::Unchanged(_) => Reads {
            vars: None,
            pure: true,
        },
        ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Temporal(..) => Reads {
            vars: None,
            pure: false,
        },
        ExprKind::Builtin(bi, _) => Reads {
            vars: Some(BTreeSet::new()),
            pure: pure(*bi),
        },
        ExprKind::Call(id, _) | ExprKind::OpRef(id) => ops[id.index()].clone(),
        _ => Reads::NONE,
    };
    // ENABLED reads every variable whatever its action names
    if !matches!(&e.kind, ExprKind::Enabled(_)) {
        e.each_child(&mut |c| r.join(&reads(c, ops)));
    }
    r
}

/// What each operator reads, through the ones it calls
fn op_reads(ops: &[OpDef]) -> Vec<Reads> {
    let mut out = vec![Reads::NONE; ops.len()];
    // the sets only grow, and purity only falls, so this reaches a fixed point
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            let r = reads(&op.body, &out);
            if r != out[i] {
                let mut j = out[i].clone();
                j.join(&r);
                if j != out[i] {
                    out[i] = j;
                    changed = true;
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The cfg's CONSTRAINTs `constraints` (each a call of a definition, plus any `_Possible!_Track`
/// calls appended for `_POSSIBLE`), split into their conjuncts in TLC's order, each marked with
/// what it reads when it may be asked early
pub(crate) fn conjuncts(ops: &[OpDef], constraints: &[Expr]) -> Vec<Conjunct> {
    let all = op_reads(ops);
    let mut out = Vec::new();
    for (j, c) in constraints.iter().enumerate() {
        let ExprKind::Call(id, args) = &c.kind else {
            unreachable!("a CONSTRAINT is a call of the definition the cfg names")
        };
        let op = &ops[id.index()];
        let early = |e: &Expr| {
            let r = reads(e, &all);
            r.vars.filter(|_| r.pure).map(|v| v.into_iter().collect())
        };
        match &op.body.kind {
            // a kept definition is computed once, so it is asked whole; `_Track` calls pass arguments
            ExprKind::And(xs)
                if !op.startup.keeps_value() && op.params.is_empty() && args.is_empty() =>
            {
                for (k, x) in xs.iter().enumerate() {
                    out.push(Conjunct {
                        at: ConjunctAt::Part(*id, k),
                        early: early(x),
                    });
                }
            }
            _ => out.push(Conjunct {
                at: ConjunctAt::Whole(j),
                early: early(c),
            }),
        }
    }
    out
}
