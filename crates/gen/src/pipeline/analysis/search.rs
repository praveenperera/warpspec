//! The executable part of startup: Init, Next's actions and every check with the frames it
//! reads its names in, all of them admitted as canonical values

use std::collections::HashMap;

use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetDef, LetGroup, OpId};
use warpspec_sema::startup::{
    ActiveCheck, CapturedBinding, CapturedOperator, CapturedScope, CompilerInput, DeferredBinding,
    StartupAction, TemporalAtom, TemporalTest,
};
use warpspec_value::canon::CanonValue;

use super::temporal_plan;
use crate::pipeline::types::DeclineReason;

/// One slot in a captured frame: an admitted canonical value or a lazy argument expression
pub(in crate::pipeline) enum CaptureSlot<'a> {
    Value(&'a CanonValue),
    Argument(&'a Expr, Vec<Capture<'a>>),
    /// An operator argument with the frames it reads
    Operator(PassedOperator<'a>, Vec<Capture<'a>>),
}

/// An operator argument a captured scope binds, read in the frames beside it
#[derive(Clone, Copy)]
pub(in crate::pipeline) enum PassedOperator<'a> {
    /// A reference to a module definition, or a LAMBDA
    Written(&'a Expr),
    /// A definition of the LET whose frame is the innermost
    Definition(&'a LetDef),
}

/// One lexical frame, with no unrepresentable deferred binding or failed admission left
pub(in crate::pipeline) enum Capture<'a> {
    Slots(Vec<CaptureSlot<'a>>),
    /// A LET's definitions, as the LET binds them where it is enumerated or evaluated
    /// ([`LetGroup::bound`])
    Definitions {
        group: &'a LetGroup,
        walked: bool,
    },
}

/// The predicate and its frames, in the order in which to push them
pub(in crate::pipeline) struct Scoped<'a, T> {
    pub root: &'a T,
    pub frames: Vec<Capture<'a>>,
}

/// The executable part of startup, shared by the solver and the specializer
pub(in crate::pipeline) struct SearchPlan<'a> {
    pub init: &'a Expr,
    pub actions: Vec<Scoped<'a, StartupAction<'a>>>,
    pub invariants: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// PROPERTY conjuncts checked on every initial state
    pub init_properties: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// `[][A]_v` PROPERTY conjuncts checked on every step Next generates
    pub action_properties: Vec<Scoped<'a, ActiveCheck<'a>>>,
    /// The liveness pass's state atoms, in schedule order
    pub state_atoms: Vec<Scoped<'a, TemporalAtom<'a>>>,
    /// The liveness pass's step atoms, in schedule order
    pub step_atoms: Vec<Scoped<'a, TemporalAtom<'a>>>,
}

/// The expressions a liveness atom evaluates
pub(super) fn tested<'a>(test: &TemporalTest<&'a Expr>) -> Vec<&'a Expr> {
    match *test {
        TemporalTest::Pred(p) | TemporalTest::Bare(p) => vec![p],
        TemporalTest::Enabled { act, sub }
        | TemporalTest::Angle { act, sub, .. }
        | TemporalTest::Square { act, sub }
        | TemporalTest::Implied { act, sub } => vec![act, sub],
    }
}

/// One slot of a frame whose deferred LET definitions and lazy argument expressions are resolved
enum PreparedSlot<'a> {
    Value(&'a Result<CanonValue, warpspec_value::canon::AdmissionError>),
    Argument(&'a Expr, Vec<PreparedFrame<'a>>),
    Operator(PassedOperator<'a>, Vec<PreparedFrame<'a>>),
}

/// The frozen input with the references to module definitions and the LAMBDAs it writes, which
/// a captured operator is found by
struct Sources<'a, 'i> {
    input: &'a CompilerInput<'i>,
    globals: HashMap<OpId, &'a Expr>,
    lambdas: HashMap<ExprId, &'a Expr>,
}

impl<'a, 'i> Sources<'a, 'i> {
    fn of(input: &'a CompilerInput<'i>) -> Self {
        let (mut globals, mut lambdas) = (HashMap::new(), HashMap::new());
        for &e in input.exprs.values() {
            match &e.kind {
                // one reference names the operator as any other does; the first keeps the
                // choice the same in every run
                ExprKind::OpRef(id) => {
                    let first = globals.entry(*id).or_insert(e);
                    if e.id() < first.id() {
                        *first = e;
                    }
                }
                ExprKind::Lambda(l) => {
                    lambdas.insert(l.body.id(), e);
                }
                _ => {}
            }
        }
        Sources {
            input,
            globals,
            lambdas,
        }
    }

    /// The captured operator `op`, whose scope `frames` resolves, innermost last
    fn operator(
        &self,
        op: CapturedOperator,
        frames: &[PreparedFrame<'a>],
    ) -> Option<PassedOperator<'a>> {
        match op {
            CapturedOperator::Global(id) => {
                self.globals.get(&id).copied().map(PassedOperator::Written)
            }
            CapturedOperator::Lambda(body) => {
                (self.lambdas.get(&body).copied()).map(PassedOperator::Written)
            }
            CapturedOperator::Definition(body) => match frames.last()? {
                PreparedFrame::Definitions { group, walked } => (group.bound(*walked))
                    .find(|d| d.body.id() == body)
                    .map(PassedOperator::Definition),
                PreparedFrame::Slots { .. } => None,
            },
        }
    }
}

/// A frame whose deferred LET definitions are resolved, before value admission runs
enum PreparedFrame<'a> {
    Slots {
        depth: usize,
        bindings: Vec<PreparedSlot<'a>>,
    },
    /// A LET's definitions, as the LET binds them where it is enumerated or evaluated
    /// ([`LetGroup::bound`])
    Definitions { group: &'a LetGroup, walked: bool },
}

/// Startup actions and invariants with deferred bindings resolved, ready for call-graph
/// construction and step-2 admission
pub(super) struct PreparedPlan<'a> {
    init: &'a Expr,
    actions: Vec<Prepared<'a, StartupAction<'a>>>,
    invariants: Vec<Prepared<'a, ActiveCheck<'a>>>,
    init_properties: Vec<Prepared<'a, ActiveCheck<'a>>>,
    action_properties: Vec<Prepared<'a, ActiveCheck<'a>>>,
    state_atoms: Vec<Prepared<'a, TemporalAtom<'a>>>,
    step_atoms: Vec<Prepared<'a, TemporalAtom<'a>>>,
}

/// One startup predicate and its frames, innermost last
type Prepared<'a, T> = (&'a T, Vec<PreparedFrame<'a>>);

/// `exprs` with the definitions and lazy argument expressions `frames` binds around them
fn framed<'a>(mut exprs: Vec<&'a Expr>, frames: &[PreparedFrame<'a>]) -> Vec<&'a Expr> {
    fn collect<'a>(frames: &[PreparedFrame<'a>], out: &mut Vec<&'a Expr>) {
        for frame in frames {
            match frame {
                PreparedFrame::Definitions { group, .. } => {
                    out.extend(group.defs.iter().map(|d| &d.body));
                }
                PreparedFrame::Slots { bindings, .. } => {
                    for binding in bindings {
                        match binding {
                            PreparedSlot::Argument(expr, inner)
                            | PreparedSlot::Operator(PassedOperator::Written(expr), inner) => {
                                out.push(*expr);
                                collect(inner, out);
                            }
                            // its LET's frame holds its body
                            PreparedSlot::Operator(PassedOperator::Definition(_), inner) => {
                                collect(inner, out);
                            }
                            PreparedSlot::Value(_) => {}
                        }
                    }
                }
            }
        }
    }
    collect(frames, &mut exprs);
    exprs
}

/// `roots` with the deferred bindings of each one's scope resolved
fn resolved<'a, T>(
    from: &Sources<'a, '_>,
    roots: &'a [T],
    scope: impl Fn(&'a T) -> &'a CapturedScope,
    label: impl Fn(&T) -> String,
) -> Result<Vec<Prepared<'a, T>>, DeclineReason> {
    roots
        .iter()
        .map(|r| Ok((r, resolve_deferred(from, scope(r), &|| label(r))?)))
        .collect()
}

/// `roots` with every value their frames hold admitted
fn admitted<'a, T>(
    roots: Vec<Prepared<'a, T>>,
    label: impl Fn(&T) -> String,
) -> Result<Vec<Scoped<'a, T>>, DeclineReason> {
    roots
        .into_iter()
        .map(|(root, frames)| {
            let frames = admit_frames(frames, &|| label(root))?;
            Ok(Scoped { root, frames })
        })
        .collect()
}

fn action_label(a: &StartupAction<'_>) -> String {
    format!("action {} at split {}", a.name, a.split)
}

fn invariant_label(c: &ActiveCheck<'_>) -> String {
    format!("invariant {}", c.source.name)
}

fn property_label(c: &ActiveCheck<'_>) -> String {
    format!("property {}", c.source.name)
}

fn atom_label(a: &TemporalAtom<'_>) -> String {
    format!("the liveness atom {}", a.label)
}

impl<'a> PreparedPlan<'a> {
    pub fn prepare(input: &'a CompilerInput<'_>) -> Result<Self, DeclineReason> {
        let Some(init) = &input.plan.init else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the specification states no initial predicate".into(),
            });
        };
        if input.plan.next.is_none() {
            return Err(DeclineReason::UnsupportedFeature {
                why: "the specification states no next-state action".into(),
            });
        }
        let checks = &input.checks;
        let (state, step) =
            temporal_plan(input).map_or((&[][..], &[][..]), |p| (&p.state, &p.step));
        let from = Sources::of(input);
        Ok(Self {
            init,
            actions: resolved(&from, &input.actions, |a| &a.scope, action_label)?,
            invariants: resolved(&from, &checks.invariants, |c| &c.scope, invariant_label)?,
            init_properties: resolved(&from, &checks.init, |c| &c.scope, property_label)?,
            action_properties: resolved(&from, &checks.action, |c| &c.scope, property_label)?,
            state_atoms: resolved(&from, state, |a| &a.scope, atom_label)?,
            step_atoms: resolved(&from, step, |a| &a.scope, atom_label)?,
        })
    }

    pub fn roots(&self, input: &'a CompilerInput<'_>) -> Vec<&'a Expr> {
        let plan = input.plan;
        let mut roots = vec![self.init];
        let checks = self
            .invariants
            .iter()
            .chain(&self.init_properties)
            .chain(&self.action_properties)
            .map(|(c, fs)| (vec![c.expr], fs));
        let atoms = self
            .state_atoms
            .iter()
            .chain(&self.step_atoms)
            .map(|(a, fs)| (tested(&a.test), fs));
        roots.extend(self.steps());
        roots.extend(
            checks
                .chain(atoms)
                .flat_map(|(exprs, frames)| framed(exprs, frames)),
        );
        roots.extend(input.checks.constraints.iter().map(|c| c.expr));
        roots.extend(input.checks.action_constraints.iter().map(|c| c.expr));
        // startup supplies the evaluated group, only ordinary reads need the definition
        roots.extend(&plan.view);
        roots
    }

    /// The next-state actions, with the definitions their frames carry
    pub fn steps(&self) -> Vec<&'a Expr> {
        (self.actions.iter())
            .flat_map(|(a, frames)| framed(vec![a.expr], frames))
            .collect()
    }

    pub fn admit(self) -> Result<SearchPlan<'a>, DeclineReason> {
        Ok(SearchPlan {
            init: self.init,
            actions: admitted(self.actions, action_label)?,
            invariants: admitted(self.invariants, invariant_label)?,
            init_properties: admitted(self.init_properties, property_label)?,
            action_properties: admitted(self.action_properties, property_label)?,
            state_atoms: admitted(self.state_atoms, atom_label)?,
            step_atoms: admitted(self.step_atoms, atom_label)?,
        })
    }
}

/// Resolve each captured frame's deferred bindings against the frozen program's LET groups
/// without inspecting startup value admission yet
fn resolve_deferred<'a>(
    from: &Sources<'a, '_>,
    scope: &'a CapturedScope,
    label: &dyn Fn() -> String,
) -> Result<Vec<PreparedFrame<'a>>, DeclineReason> {
    let mut frames = Vec::with_capacity(scope.frames.len());
    for (depth, frame) in scope.frames.iter().enumerate() {
        if let Some(CapturedBinding::Deferred(DeferredBinding::Definition(first_id))) =
            frame.first()
            && let Some(&group) = from.input.let_groups.get(first_id)
            && group.defs.len() == frame.len()
            && let Some(walked) = [true, false].into_iter().find(|walked| {
                frame
                    .iter()
                    .zip(group.bound(*walked))
                    .all(|(binding, def)| {
                        matches!(
                            binding,
                            CapturedBinding::Deferred(DeferredBinding::Definition(id))
                                if *id == def.body.id()
                        )
                    })
            })
        {
            frames.push(PreparedFrame::Definitions { group, walked });
            continue;
        }
        let mut slots = Vec::with_capacity(frame.len());
        for (index, binding) in frame.iter().enumerate() {
            match binding {
                CapturedBinding::Value(value) => slots.push(PreparedSlot::Value(value)),
                CapturedBinding::Argument(id, inner) => {
                    let Some(&expr) = from.input.exprs.get(id) else {
                        return Err(DeclineReason::UnsupportedFeature {
                            why: format!(
                                "{} capture {depth}:{index} names an unresolved argument expression",
                                label()
                            ),
                        });
                    };
                    let inner = resolve_deferred(from, inner, label)?;
                    slots.push(PreparedSlot::Argument(expr, inner));
                }
                CapturedBinding::Operator(op, inner) => {
                    let inner = resolve_deferred(from, inner, label)?;
                    let Some(op) = from.operator(*op, &inner) else {
                        return Err(DeclineReason::UnsupportedFeature {
                            why: format!(
                                "{} capture {depth}:{index} names an unresolved operator",
                                label()
                            ),
                        });
                    };
                    slots.push(PreparedSlot::Operator(op, inner));
                }
                CapturedBinding::Deferred(kind) => {
                    return Err(DeclineReason::UnsupportedFeature {
                        why: format!("{} capture {depth}:{index} is a deferred {kind:?}", label()),
                    });
                }
            }
        }
        frames.push(PreparedFrame::Slots {
            depth,
            bindings: slots,
        });
    }
    frames.reverse();
    Ok(frames)
}

fn admit_frames<'a>(
    prepared: Vec<PreparedFrame<'a>>,
    label: &dyn Fn() -> String,
) -> Result<Vec<Capture<'a>>, DeclineReason> {
    let mut frames = Vec::with_capacity(prepared.len());
    for frame in prepared {
        match frame {
            PreparedFrame::Definitions { group, walked } => {
                frames.push(Capture::Definitions { group, walked });
            }
            PreparedFrame::Slots { depth, bindings } => {
                let mut slots = Vec::with_capacity(bindings.len());
                for (index, binding) in bindings.into_iter().enumerate() {
                    match binding {
                        PreparedSlot::Value(Ok(value)) => slots.push(CaptureSlot::Value(value)),
                        PreparedSlot::Value(Err(err)) => {
                            return Err(DeclineReason::StartupAdmission {
                                slot: format!("{} capture {depth}:{index}", label()),
                                err: err.clone(),
                            });
                        }
                        PreparedSlot::Argument(expr, inner) => {
                            slots.push(CaptureSlot::Argument(expr, admit_frames(inner, label)?));
                        }
                        PreparedSlot::Operator(op, inner) => {
                            slots.push(CaptureSlot::Operator(op, admit_frames(inner, label)?));
                        }
                    }
                }
                frames.push(Capture::Slots(slots));
            }
        }
    }
    Ok(frames)
}
