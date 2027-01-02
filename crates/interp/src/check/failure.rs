//! The failure that stops the search, and the verdict it gives

use std::rc::Rc;

use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::KeepCallStack;
use warpspec_abi::finalization::CheckEnd;

use crate::EvaluationDiagnostic;
use crate::action::{Act, Label};
use crate::error::{R, RecoveryGap, TlcError};
use crate::eval::Machine;
use crate::list::List;
use crate::startup::{ActionPart, InitialPart, Invariant, Ordinal};
use crate::value::Value;

use crate::check::judge::Breach;
use crate::check::recovery::RecoverFrom;
use crate::check::recovery::render::Head;
use crate::check::recovery::replay_stack;
use crate::check::report::{RecoveredTrace, Trace};
use crate::check::search::Search;
use crate::check::verdict::{
    CheckError, CheckRaised, InvariantErrorAt, NextCause, PropertyKind, Replay, Verdict,
};
use crate::check::witness::{Evidence, VerifiedFailure};
use crate::error::Fault;

/// Where a failure was met: a kept state, or a pruned one after its parent
#[derive(Clone)]
pub(super) enum At {
    Kept(u32),
    Pruned {
        parent: Option<u32>,
        state: List<Value>,
        action: Option<Label>,
    },
    /// A step from kept state `parent` to a state found before, which a `[][A]_v` is checked
    /// on all the same
    Seen {
        parent: u32,
        state: List<Value>,
        action: Label,
    },
}

/// The PROPERTY part a state or step violates
#[derive(Clone, Copy)]
pub(super) enum FailedPart {
    Initial(Ordinal<InitialPart>),
    Action(Ordinal<ActionPart>),
}

/// The failure that stops the search, met in TLC's order: a single worker's, which expands
/// the states in the order it found them and checks each successor as it generates it
pub(super) enum Failure {
    Deadlock(u32),
    /// The invariant that fails, where, and how
    Invariant(Ordinal<Invariant>, At, Breach),
    /// A kept state whose successors failed to compute
    Next(Broken),
    /// A PROPERTY part is false
    Property(FailedPart, At),
    /// Evaluating a PROPERTY's state predicate raised an error TLC raises too, on an initial
    /// state
    InitPropertyError {
        k: Ordinal<InitialPart>,
        at: At,
        message: CheckError,
        raised: CheckRaised,
    },
    /// Evaluating a `[][A]_v` action property raised an error TLC raises too, on a step
    ActionPropertyError {
        k: Ordinal<ActionPart>,
        at: At,
        message: CheckError,
        raised: CheckRaised,
    },
    /// TLC's liveness step on kept state `from` raised an error evaluating `atom`
    Liveness {
        from: u32,
        atom: String,
        error: TlcError,
        stacked: bool,
    },
}

impl Failure {
    /// Whether TLC records it with `keepCallStack` set, so that its liveness step on the
    /// state it was expanding decides whether TLC replays that state ([`KeepCallStack`]): an
    /// error computing a successor or in a constraint, or an invariant's. A violation, a
    /// deadlock or a successor left incomplete is not
    pub(super) fn keeps_call_stack(&self) -> bool {
        match self {
            Failure::Next(b) => b.cause != NextCause::Incomplete,
            Failure::Invariant(_, _, Breach::Error { .. })
            | Failure::InitPropertyError { .. }
            | Failure::ActionPropertyError { .. } => true,
            Failure::Invariant(_, _, Breach::False)
            | Failure::Deadlock(_)
            | Failure::Property(..)
            | Failure::Liveness { .. } => false,
        }
    }

    /// The state it was met at when the search kept it, a new successor TLC never queues
    pub(super) fn kept(&self) -> Option<u32> {
        match self {
            Failure::Invariant(_, At::Kept(id), _)
            | Failure::Property(_, At::Kept(id))
            | Failure::InitPropertyError {
                at: At::Kept(id), ..
            }
            | Failure::ActionPropertyError {
                at: At::Kept(id), ..
            } => Some(*id),
            Failure::Invariant(_, At::Pruned { .. } | At::Seen { .. }, _)
            | Failure::Property(_, At::Pruned { .. } | At::Seen { .. })
            | Failure::InitPropertyError {
                at: At::Pruned { .. } | At::Seen { .. },
                ..
            }
            | Failure::ActionPropertyError {
                at: At::Pruned { .. } | At::Seen { .. },
                ..
            }
            | Failure::Deadlock(_)
            | Failure::Next(_)
            | Failure::Liveness { .. } => None,
        }
    }
}

/// Computing the successors of kept state `from` failed
pub(super) struct Broken {
    pub(super) from: u32,
    /// Where generation failed, independent of the diagnostic class. Integer
    /// overflow retains its own diagnostic inside a composition.
    pub(super) in_compose: bool,
    /// The action TLC names it in
    pub(super) action: Option<Rc<str>>,
    pub(super) message: CheckError,
    pub(super) cause: NextCause,
    /// The successor TLC traces after `from`, `None` where Next left a variable unassigned,
    /// with its action; none for an error evaluating Next itself
    pub(super) successor: Option<(Rc<[Option<Value>]>, Label)>,
    /// The successor no fingerprint could be taken of, which TLC builds again after `from` and
    /// fails to print for the same reason
    pub(super) unprinted: Option<List<Value>>,
    /// TLC checks `from` for a deadlock once the error returns ([`Search::raised_first`])
    pub(super) then_deadlocked: bool,
}

impl Broken {
    /// Whether the successor TLC traces assigns every variable, so that checking or keeping it
    /// failed, and not Next
    pub(super) fn generated(&self) -> bool {
        self.successor.is_some() && self.cause != NextCause::Incomplete
    }
}

impl Machine<'_> {
    /// TLC names the action only when Next split into more than one action, and lists the
    /// variables by name, whatever order the spec declares them in (`TLCStateMut.getUnassigned`)
    pub(crate) fn incomplete_successor(&self, values: &[Option<Value>], act: &Act) -> String {
        let mut missing: Vec<_> = self
            .prog
            .hir
            .vars
            .iter()
            .zip(values)
            .filter_map(|(name, value)| value.is_none().then_some(name.as_str()))
            .collect();
        missing.sort_unstable();
        let subject = match self.actions.get().map(Vec::as_slice) {
            Some(actions @ [_, _, ..]) => {
                let name = actions[act.split() as usize].tlc_name();
                format!("action {name} of the next-state relation")
            }
            _ => "the next-state action".to_owned(),
        };
        let agreement = if missing.len() == 1 {
            "variable is"
        } else {
            "variables are"
        };
        format!(
            "Successor state is not completely specified by {subject}. The following {agreement} not defined: {}.",
            missing.join(", ")
        )
    }
}

impl Broken {
    /// The class a compiled run's claim gives this error: TLC's undefined identifier error
    /// keeps a class of its own there, though it exits as any other core error does
    pub(super) fn raised(&self) -> RaisedKind {
        match &self.message {
            CheckError::Raised(TlcError::Undefined(_)) => RaisedKind::Undefined,
            CheckError::Raised(
                TlcError::Eval(_)
                | TlcError::Method(_)
                | TlcError::Sourced(_)
                | TlcError::Module(_)
                | TlcError::Arithmetic(..)
                | TlcError::EmptySequence(_)
                | TlcError::Overflow(_)
                | TlcError::Assert(_),
            )
            | CheckError::NoChoice(_)
            | CheckError::NonBoolean(_)
            | CheckError::Incomplete(_)
            | CheckError::Unprintable(_) => self.cause.raised(),
        }
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// The verdict and trace for the failure that stopped the search
    pub(super) fn failed(&self, f: Failure) -> R<(Verdict, Option<Trace>)> {
        let f = E::accept(self, f)?;
        let decision = self.recover(RecoverFrom::Verified(&f))?;
        self.failed_after(f, (Replay::Quiet, None), decision)
    }

    /// [`Self::failed`], where TLC's replay of the failing step met `replay`
    pub(super) fn failed_after(
        &self,
        f: VerifiedFailure,
        (replay, caught): (Replay, Option<EvaluationDiagnostic>),
        decision: RecoveredTrace,
    ) -> R<(Verdict, Option<Trace>)> {
        // DFID keeps the original error and trace but the replay can change the exit
        let keep_call_stack = replay_stack(&decision.decided, replay);
        // a failed rebuild also leaves the original error in place
        let placed = |message| match (&caught, keep_call_stack) {
            (Some(diagnostic), KeepCallStack::Kept) if decision.rebuild_error.is_none() => {
                diagnostic.fault.clone()
            }
            _ => message,
        };
        let (verdict, mut trace) = match f.into_failure() {
            Failure::Deadlock(i) => {
                let path = self.path(&At::Kept(i));
                (Verdict::Deadlock, Some(self.render(&path, Head::Deadlock)?))
            }
            Failure::Invariant(k, at, breach) => {
                let name = self.props.invariants[k].name.clone();
                let path = self.path(&at);
                match breach {
                    Breach::Error { message, raised } => {
                        let t = self.render(&path, Head::InvariantError(&name))?;
                        (
                            Verdict::InvariantError {
                                invariant: name,
                                message,
                                at: if path.len() == 1 {
                                    InvariantErrorAt::Initial(
                                        raised.totals(self.stats.generated, None),
                                    )
                                } else {
                                    InvariantErrorAt::Successor(replay)
                                },
                            },
                            Some(t),
                        )
                    }
                    Breach::False => {
                        let t = self.render(&path, Head::Violated(&name))?;
                        (Verdict::Violated { invariant: name }, Some(t))
                    }
                }
            }
            Failure::Property(part, at) => {
                let (kind, part) = match part {
                    FailedPart::Initial(k) => (PropertyKind::Initial, &self.props.init_props[k]),
                    FailedPart::Action(k) => (PropertyKind::Action, &self.props.action_props[k]),
                };
                let property = part.name.clone();
                let t = self.render(&self.path(&at), Head::Property(kind, &property))?;
                (Verdict::PropertyViolated { kind, property }, Some(t))
            }
            Failure::InitPropertyError {
                k, message, raised, ..
            } => (
                Verdict::InitPropertyError {
                    atom: self.props.init_props[k].atom(),
                    message,
                    totals: raised.totals(self.stats.generated, None),
                },
                None,
            ),
            Failure::ActionPropertyError {
                k,
                at,
                message,
                raised,
            } => {
                let property = self.props.action_props[k].name.clone();
                let message = placed(message);
                let t = self.render(&self.path(&at), Head::ActionPropertyError(&property))?;
                let cause = match raised {
                    CheckRaised::Assert => NextCause::Assert,
                    CheckRaised::Module => NextCause::Module,
                    CheckRaised::Overflow => NextCause::Overflow,
                    CheckRaised::Method
                    | CheckRaised::Tlc
                    | CheckRaised::Sourced
                    | CheckRaised::Undefined
                    | CheckRaised::Runtime
                    | CheckRaised::NotBoolean => NextCause::Eval,
                };
                (
                    Verdict::ActionPropertyError {
                        property,
                        message,
                        cause,
                        keep_call_stack,
                    },
                    Some(t),
                )
            }
            Failure::Next(b) => {
                let path = self.path(&At::Kept(b.from));
                let generated = b.generated();
                let action = b.action.map(|a| a.to_string());
                let head = Head::Next(action.as_deref(), b.cause);
                let last = b
                    .successor
                    .map(|(vars, label)| (vars, Some(label), generated));
                let t = self.render_with(&path, last.as_ref(), head)?;
                let message = placed(b.message);
                (
                    Verdict::NextError {
                        action,
                        message,
                        cause: b.cause,
                        keep_call_stack,
                        then_deadlocked: b.then_deadlocked,
                    },
                    Some(t),
                )
            }
            Failure::Liveness {
                from,
                atom,
                error,
                stacked,
            } => {
                let path = self.path(&At::Kept(from));
                let t = self.render(
                    &path,
                    Head::Liveness(&atom, matches!(error, TlcError::Assert(_))),
                )?;
                (
                    Verdict::LivenessError {
                        atom,
                        error,
                        stacked,
                    },
                    Some(t),
                )
            }
        };
        if let Some(diagnostic) = caught {
            self.m.output.messages.borrow_mut().evaluation = Some(Box::new(diagnostic));
        }
        if let Some(t) = &mut trace {
            t.recovery = Some(decision);
        }
        Ok((verdict, trace))
    }
}

/// How a check that stopped at `f` ends, as TLC's finalizer rule reads it
pub(super) fn failure_end(f: &Failure) -> CheckEnd {
    match f {
        Failure::Deadlock(_) | Failure::Invariant(_, _, Breach::False) | Failure::Property(..) => {
            CheckEnd::Answered
        }
        Failure::Next(b) => CheckEnd::Raised {
            before_deadlock: b.cause.raised_before_deadlock(),
            then_deadlocked: b.then_deadlocked,
        },
        Failure::Invariant(_, _, Breach::Error { .. })
        | Failure::InitPropertyError { .. }
        | Failure::ActionPropertyError { .. }
        | Failure::Liveness { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
    }
}

/// The refusal of a trace whose recovery from fingerprints meets `what`, as TLC's does
pub(super) fn recovery(what: &str) -> Fault {
    Fault::unsupported(recovering(what))
}

/// The refusal of a trace where `gap`, which `what` describes, leaves TLC's recovery unknown
pub(super) fn recovery_gap(gap: RecoveryGap, what: &str) -> Fault {
    Fault::Recovery(gap, recovering(what))
}

fn recovering(what: &str) -> String {
    format!("{what} where TLC recovers the counterexample's states from their fingerprints")
}
