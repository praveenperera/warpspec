//! Small checks compared with the TLA+ interpreter step by step on every compiled engine, and
//! compiler faults planted in their LIR, each of which that comparison must name
//!
//! Each model's verdict and counts are the ones TLC 2 gives with one worker

#[path = "support/parity.rs"]
mod parity;
#[path = "support/plant.rs"]
mod plant;
#[path = "support/steps.rs"]
mod steps;

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use parity::{Counts, End, invariant_error, on_checker_stack, violated};
use plant::{Node, plant};
use steps::{
    At, Check, Concrete, ENGINES, Ending, Fault, FaultSite, Model, StepDiff, Stops, Tally, compare,
};
use warpspec_abi::{FAULT_ASSERT, FAULT_EVAL, FaultCause, FaultStage, GENERATED_SITE, RaisedKind};
use warpspec_lir::VerifiedModule;
use warpspec_lir::ir::{BinOp, Expr, ExprKind, HostFn, SinkCall, Stmt, Ty};

const BRANCHES: Model = Model {
    name: "Branches",
    extends: "Naturals",
    variables: &["x", "y"],
    body: r"Init == x \in 0..1 /\ y = FALSE
Step == \E d \in 1..2 : x + d <= 5 /\ x' = x + d /\ y' = y
Flip == y' = ~y /\ x' = x
Halve == x' = x \div 2 /\ UNCHANGED y
Next == Step \/ Flip \/ Halve \/ Flip",
    ..Model::EMPTY
};

/// Each guard hides an operand that raises an error, and a disjunction inside an action
/// generates a successor for each side that holds
const GUARDS: Model = Model {
    name: "Guards",
    extends: "Integers",
    variables: &["x", "f"],
    body: r"Init == x = 0 /\ f = [i \in 1..3 |-> i]
Divide == x /= 0 /\ 12 \div x > 3 /\ x' = x - 1 /\ f' = f
Look == x \in DOMAIN f /\ f[x] = x /\ x' = x + 2 /\ f' = [f EXCEPT ![x] = 0]
Either == (x < 3 \/ x > 1) /\ x' = (x + 1) % 6 /\ UNCHANGED f
Choose == x' = (IF x = 0 THEN 4 ELSE 12 \div x) % 5 /\ UNCHANGED f
Next == Divide \/ Look \/ Either \/ Choose",
    ..Model::EMPTY
};

const VIOLATION: Model = Model {
    name: "Violation",
    extends: "Naturals",
    variables: &["x", "y"],
    body: r"Init == x = 0 /\ y = 0
Up == x < 6 /\ x' = x + 1 /\ y' = y
Over == y < 2 /\ y' = y + 1 /\ x' = x
Next == Up \/ Over
Small == x <= 9
Apart == x + y /= 5",
    invariants: &["Small", "Apart"],
    ..Model::EMPTY
};

const CHECK_RAISES: Model = Model {
    name: "CheckRaises",
    extends: "Integers",
    variables: &["x"],
    body: r"Init == x = 3
Next == \E d \in {1, 2} : x' = x - d /\ x' >= 0
Bounded == x <= 3
Divides == 6 \div x > 0",
    invariants: &["Bounded", "Divides"],
    ..Model::EMPTY
};

const NEXT_RAISES: Model = Model {
    name: "NextRaises",
    extends: "Naturals",
    variables: &["x", "f"],
    body: r"Init == x = 1 /\ f = [i \in 1..3 |-> 4 - i]
Move == x' = x + 1 /\ f' = f
Apply == x' = f[x] /\ f' = f
Next == x < 5 /\ (Move \/ Apply)",
    ..Model::EMPTY
};

const MODULE_RAISES: Model = Model {
    name: "ModuleRaises",
    extends: "Naturals, Sequences, TLC",
    variables: &["q", "n"],
    body: r#"Init == q = <<1, 2>> /\ n = 0
Drop == q' = Tail(q) /\ n' = n
Count == n < 2 /\ n' = n + 1 /\ Assert(Len(q) + n < 3, "too many") /\ q' = q
Next == Count \/ Drop"#,
    ..Model::EMPTY
};

const UNASSIGNED: Model = Model {
    name: "Unassigned",
    extends: "Naturals",
    variables: &["x", "y"],
    body: r"Init == x = 0 /\ y = 0
Both == x < 2 /\ x' = x + 1 /\ y' = 1 - y
One == x = 1 /\ x' = 0
Next == Both \/ One",
    ..Model::EMPTY
};

const PRINTS: Model = Model {
    name: "Prints",
    extends: "Naturals, TLC",
    variables: &["x"],
    body: r#"Init == x = 0 /\ PrintT("init")
Up == PrintT(<<"up", x>>) /\ x < 3 /\ x' = x + 1 /\ PrintT(<<"to", x'>>)
Back == x > 1 /\ PrintT(<<"back", x>>) /\ x' = 0
Next == Up \/ Back"#,
    ..Model::EMPTY
};

/// The invariant fails on some rejected successors and holds on the others
const CONSTRAINED: Model = Model {
    name: "Constrained",
    extends: "Naturals",
    variables: &["x", "y"],
    body: r"Init == x \in 0..5 /\ y = 0
Up == x' = x + 1 /\ y' = y
Side == y' = y + x /\ x' = x
Next == Up \/ Side
Low == x < 4
Narrow == y < 4
NoLeap == y' - y < 3
Inv == x + y /= 6",
    invariants: &["Inv"],
    constraints: &["Low", "Narrow"],
    action_constraints: &["NoLeap"],
    ..Model::EMPTY
};

const CONSTRAINT_RAISES: Model = Model {
    name: "ConstraintRaises",
    extends: "Integers",
    variables: &["x"],
    body: r"Init == x = 4
Next == \E d \in {1, 2} : x' = x - d
Fits == 8 \div x < 5",
    constraints: &["Fits"],
    ..Model::EMPTY
};

const VIEWED: Model = Model {
    name: "Viewed",
    extends: "Naturals",
    variables: &["x", "steps"],
    body: r"Init == x = 0 /\ steps = 0
Next == \E d \in 1..3 : x' = (x + d) % 5 /\ steps' = (steps + 1) % 4
Shown == <<x, steps % 2>>",
    view: Some("Shown"),
    ..Model::EMPTY
};

const COMPOUND: Model = Model {
    name: "Compound",
    extends: "Naturals, Sequences, FiniteSets",
    variables: &["set", "fun", "rec", "seq"],
    body: r#"Init == set = {} /\ fun = [k \in {"a", "b"} |-> 0] /\ rec = [on |-> FALSE, n |-> 0] /\ seq = <<>>
Add == \E e \in 1..3 \ set : Cardinality(set) < 2 /\ set' = set \cup {e} /\ UNCHANGED <<fun, rec, seq>>
Bump == \E k \in DOMAIN fun : fun[k] = 0 /\ Cardinality(set) = 2 /\ fun["b"] = 0 /\ fun' = [fun EXCEPT ![k] = 2] /\ UNCHANGED <<set, rec, seq>>
Turn == rec.n = 0 /\ fun["a"] = 2 /\ rec' = [on |-> ~rec.on, n |-> fun["a"]] /\ UNCHANGED <<set, fun, seq>>
Push == Len(seq) < 1 /\ rec.on /\ seq' = Append(seq, set) /\ UNCHANGED <<set, fun, rec>>
Next == Add \/ Bump \/ Turn \/ Push"#,
    ..Model::EMPTY
};

/// TLC goes on past the widest value the asked width holds
const PAST_WIDTH: Model = Model {
    name: "PastWidth",
    extends: "Naturals",
    variables: &["x", "y"],
    body: r"Init == x = 0 /\ y = 1
Next == x < 12 /\ x' = x + 1 /\ y' = y + 7",
    int_bits: Some(5),
    ..Model::EMPTY
};

const SET_SIZE: Model = Model {
    name: "SetSize",
    extends: "Naturals, FiniteSets",
    variables: &["x"],
    body: r"Init == x = 4
Next == x > 0 /\ x' = x - 1 /\ Cardinality({i \in 1..12 : i > x}) > 0",
    max_set_size: Some(10),
    ..Model::EMPTY
};

/// What a model's search ends with, and the paths its step-by-step comparison meets
struct Expected {
    model: Model,
    end: End,
    counts: Counts,
    tally: Tally,
}

fn models() -> Vec<Expected> {
    let none = Tally::default();
    let row = |model, end, counts, tally| Expected {
        model,
        end,
        counts,
        tally,
    };
    vec![
        row(
            BRANCHES,
            End::Pass,
            (12, 56, 4),
            Tally {
                states: 12,
                kept: 54,
                repeated: 12,
                ..none
            },
        ),
        row(
            GUARDS,
            End::Pass,
            (48, 141, 9),
            Tally {
                states: 48,
                kept: 140,
                repeated: 32,
                ..none
            },
        ),
        row(
            VIOLATION,
            violated("Apart"),
            (13, 18, 6),
            Tally {
                states: 15,
                kept: 21,
                violated: 3,
                ..none
            },
        ),
        row(
            CHECK_RAISES,
            invariant_error("Divides"),
            (4, 5, 3),
            Tally {
                states: 4,
                kept: 5,
                check_raised: 1,
                ..none
            },
        ),
        row(
            NEXT_RAISES,
            End::NextError,
            (5, 8, 4),
            Tally {
                states: 5,
                kept: 7,
                faults: 1,
                ..none
            },
        ),
        row(
            MODULE_RAISES,
            End::NextError,
            (3, 3, 2),
            Tally {
                states: 8,
                kept: 9,
                faults: 4,
                ..none
            },
        ),
        row(
            UNASSIGNED,
            End::NextError,
            (3, 4, 3),
            Tally {
                states: 3,
                kept: 2,
                faults: 1,
                ..none
            },
        ),
        row(
            PRINTS,
            End::Pass,
            (4, 6, 4),
            Tally {
                states: 4,
                kept: 5,
                prints: 10,
                ..none
            },
        ),
        row(
            CONSTRAINED,
            violated("Inv"),
            (6, 14, 2),
            Tally {
                states: 13,
                kept: 15,
                rejected: 8,
                rejected_failing: 3,
                violated: 1,
                ..none
            },
        ),
        row(
            CONSTRAINT_RAISES,
            End::NextError,
            (3, 7, 2),
            Tally {
                states: 3,
                kept: 3,
                rejected: 2,
                faults: 1,
                ..none
            },
        ),
        row(
            VIEWED,
            End::Pass,
            (10, 31, 4),
            Tally {
                states: 10,
                kept: 30,
                merged: 13,
                ..none
            },
        ),
        row(
            COMPOUND,
            End::Pass,
            (28, 37, 7),
            Tally {
                states: 28,
                kept: 36,
                ..none
            },
        ),
        row(
            PAST_WIDTH,
            End::Pass,
            (13, 13, 13),
            Tally {
                states: 9,
                kept: 8,
                withheld: 1,
                ..none
            },
        ),
        row(
            SET_SIZE,
            End::NextError,
            (4, 4, 4),
            Tally {
                states: 4,
                kept: 3,
                faults: 1,
                ..none
            },
        ),
    ]
}

/// Runs `check` on each of `items`, a few at once, and gives every failure it reports
fn failures<T: Sync>(items: &[T], check: impl Fn(&T) -> Vec<String> + Sync) -> Vec<String> {
    const WORKERS: usize = 4;
    let next = AtomicUsize::new(0);
    let failed = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                on_checker_stack(|| {
                    while let Some(item) = items.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let found = check(item);
                        failed.lock().expect("no poisoned list").extend(found);
                    }
                });
            });
        }
    });
    failed.into_inner().expect("no poisoned list")
}

/// Every engine gives the interpreter's successors, checks, errors and prints from every
/// state, and the models together meet each kind of path
#[test]
fn every_engine_steps_as_the_interpreter_does() {
    let met = Mutex::new(Tally::default());
    let models = models();
    let failed = failures(&models, |expected| {
        let model = &expected.model;
        let reference = model.reference();
        let mut failed = Vec::new();
        let answer = (End::from(&reference.verdict), reference.counts);
        if answer != (expected.end.clone(), expected.counts) {
            failed.push(format!("{}: the interpreter gives {answer:?}", model.name));
        }
        let compiled = model.compile();
        let layout = compiled.package.layout();
        let stops = match expected.tally.withheld {
            0 => Stops::Refused,
            _ => Stops::Allowed,
        };
        for m in compiled.modules() {
            for engine in ENGINES {
                match compare(model, &reference, m, layout, engine, stops) {
                    Ok(tally) => {
                        if tally != expected.tally {
                            failed.push(format!("{} on {engine:?}: {tally:?}", model.name));
                        }
                        *met.lock().expect("no poisoned tally") += tally;
                    }
                    Err(divergence) => failed.push(divergence.to_string()),
                }
            }
        }
        failed
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));

    let met = met.into_inner().expect("no poisoned tally");
    let Tally {
        states,
        kept,
        repeated,
        rejected,
        rejected_failing,
        merged,
        violated,
        check_raised,
        faults,
        prints,
        withheld,
    } = met;
    for (path, count) in [
        ("states", states),
        ("kept successors", kept),
        ("repeated successors", repeated),
        ("rejected successors", rejected),
        ("rejected successors that fail a check", rejected_failing),
        ("states a VIEW merges", merged),
        ("invariant violations", violated),
        ("invariant errors", check_raised),
        ("successor errors", faults),
        ("prints", prints),
        ("encoding stops", withheld),
    ] {
        assert!(count > 0, "no model meets {path}: {met:?}");
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Planted {
    /// A store that also clears the high bit of the field after its own
    WideClear,
    /// A bound of a stored value's range check, below values the field holds
    NarrowRange,
    /// A guard taken as true
    MissingGuard,
    /// An action whose successor never reaches the sink
    DroppedSuccessor,
    /// Two actions walked in the other order
    SwappedActions,
    /// An evaluation error reported as a false Assert
    WrongFault,
    /// An error computing a successor placed on a successor already counted
    WrongFaultSite,
    /// A primed variable never stored, which leaves its old value
    StaleWrite,
    /// An invariant that compares with another constant
    WrongInvariant,
    /// An invariant that reads one variable from another's bits
    WrongSlotRead,
    /// A print switched off
    LostPrint,
    /// A VIEW key that reads one variable from another's bits
    WrongKey,
}

const PLANTED: [Planted; 12] = [
    Planted::WideClear,
    Planted::NarrowRange,
    Planted::MissingGuard,
    Planted::DroppedSuccessor,
    Planted::SwappedActions,
    Planted::WrongFault,
    Planted::WrongFaultSite,
    Planted::StaleWrite,
    Planted::WrongInvariant,
    Planted::WrongSlotRead,
    Planted::LostPrint,
    Planted::WrongKey,
];

/// The functions that walk an action's successors, for the search and for a trace
fn walks(name: &str) -> bool {
    matches!(name, "successors" | "build_walk")
}

fn searches(name: &str) -> bool {
    name == "successors"
}

fn apart(name: &str) -> bool {
    name == "check_invariant_2"
}

fn is_int(e: &Expr, value: i128) -> bool {
    matches!(e.kind, ExprKind::Int(n) if n == value)
}

/// Replaces the right operand `from` of an `op` by `to`
fn operand(node: Node<'_>, op: BinOp, from: i128, to: i128) -> bool {
    if let Node::Expr(e) = node
        && let ExprKind::Binary(found, _, right) = &mut e.kind
        && *found == op
        && is_int(right, from)
    {
        right.kind = ExprKind::Int(to);
        return true;
    }
    false
}

fn emits(s: &Stmt) -> bool {
    matches!(s, Stmt::Expr(e) if matches!(e.kind, ExprKind::Sink(SinkCall::Emit(_))))
}

impl Planted {
    fn model(self) -> Model {
        match self {
            Self::WideClear
            | Self::NarrowRange
            | Self::DroppedSuccessor
            | Self::SwappedActions
            | Self::StaleWrite
            | Self::WrongInvariant
            | Self::WrongSlotRead => VIOLATION,
            Self::MissingGuard | Self::LostPrint => PRINTS,
            Self::WrongFault | Self::WrongFaultSite => NEXT_RAISES,
            Self::WrongKey => VIEWED,
        }
    }

    /// Plants the fault in every function a faulty pass would lower the same way
    fn plant(self, raw: &VerifiedModule) -> [VerifiedModule; 2] {
        match self {
            // `x` takes bits 0 to 2 of the state, and `y`, which a step of `x` leaves alone,
            // bits 3 and 4
            Self::WideClear => plant(raw, walks, 2, |n| {
                operand(n, BinOp::BitAnd, i128::from(!7u64), i128::from(!0b10111u64))
            }),
            Self::NarrowRange => plant(raw, walks, 2, |n| operand(n, BinOp::Le, 6, 3)),
            Self::MissingGuard => plant(raw, walks, 2, |node| {
                if let Node::Expr(e) = node
                    && matches!(&e.kind, ExprKind::Binary(BinOp::Gt, _, k) if is_int(k, 1))
                {
                    e.kind = ExprKind::Bool(true);
                    return true;
                }
                false
            }),
            Self::DroppedSuccessor => {
                let mut dropped = false;
                plant(raw, searches, 1, |node| match node {
                    Node::Block(b) if !dropped && b.stmts.iter().any(emits) => {
                        b.stmts.retain(|s| !emits(s));
                        dropped = true;
                        true
                    }
                    Node::Block(_) | Node::Expr(_) => false,
                })
            }
            Self::SwappedActions => plant(raw, searches, 1, |node| {
                let Node::Block(b) = node else { return false };
                let is_action = |s: &Stmt| matches!(s, Stmt::Block(_));
                let Some(first) = b.stmts.iter().position(is_action) else {
                    return false;
                };
                assert!(is_action(&b.stmts[first + 1]), "two actions in a row");
                b.stmts.swap(first, first + 1);
                true
            }),
            Self::WrongFault => plant(raw, walks, 1, |node| {
                // a stopped build packs its fault code above its outcome
                if let Node::Expr(e) = node
                    && let ExprKind::Int(n) = &mut e.kind
                    && *n >> 32 == i128::from(FAULT_EVAL)
                {
                    *n = *n & i128::from(u32::MAX) | i128::from(FAULT_ASSERT) << 32;
                    return true;
                }
                false
            }),
            Self::WrongFaultSite => plant(raw, walks, 1, |node| {
                // a build that stops writes its site alone, where its caller asks for one
                if let Node::Block(b) = node
                    && let [Stmt::Assign { value, .. }] = b.stmts.as_mut_slice()
                    && value.ty == Ty::Int(warpspec_lir::ir::Int::U64)
                    && is_int(value, 0)
                {
                    value.kind = ExprKind::Int(GENERATED_SITE.into());
                    return true;
                }
                false
            }),
            Self::StaleWrite => plant(raw, walks, 2, |node| {
                // the store that shifts a value to where `y` starts
                let stores_y = |s: &Stmt| {
                    matches!(s, Stmt::Assign { value, .. } if matches!(
                        &value.kind,
                        ExprKind::Binary(BinOp::BitOr, _, stored) if matches!(
                            &stored.kind,
                            ExprKind::Binary(BinOp::Shl, _, by) if is_int(by, 3)
                        )
                    ))
                };
                let Node::Block(b) = node else { return false };
                let before = b.stmts.len();
                b.stmts.retain(|s| !stores_y(s));
                b.stmts.len() < before
            }),
            Self::WrongInvariant => plant(raw, apart, 1, |node| {
                if let Node::Expr(e) = node
                    && is_int(e, 5)
                {
                    e.kind = ExprKind::Int(4);
                    return true;
                }
                false
            }),
            Self::WrongSlotRead => plant(raw, apart, 1, |n| operand(n, BinOp::Shr, 3, 0)),
            Self::LostPrint => plant(raw, searches, 1, |node| {
                if let Node::Expr(e) = node
                    && let ExprKind::Host(HostFn::PrBegin, args) = &mut e.kind
                    && is_int(&args[1], 2)
                {
                    args[0].kind = ExprKind::Bool(false);
                    return true;
                }
                false
            }),
            Self::WrongKey => plant(
                raw,
                |name| name.starts_with("fingerprint"),
                2,
                |n| operand(n, BinOp::Shr, 3, 0),
            ),
        }
    }

    /// The step the comparison must stop at, the action it must name and the difference
    fn found(self) -> (At, Option<&'static str>, StepDiff) {
        let state = |values: &[&str]| Concrete(values.iter().map(ToString::to_string).collect());
        let at = |step, values: &[&str]| At::State(step, state(values));
        let apply = |raised, site| {
            Ending::Raised(Fault {
                raised,
                stage: FaultStage::Next,
                site,
                action: Some("Next".into()),
            })
        };
        let fault = |found| StepDiff::FaultMismatch {
            expected: apply(RaisedKind::Core, FaultSite::Computing),
            found,
        };
        match self {
            Self::WideClear => (
                at(5, &["0", "2"]),
                Some("Up"),
                StepDiff::StateValueMismatch {
                    ordinal: 0,
                    variable: "y".into(),
                    expected: "2".into(),
                    found: "0".into(),
                },
            ),
            Self::NarrowRange => (
                at(6, &["3", "0"]),
                Some("Up"),
                StepDiff::UnexpectedStop(FaultCause::EncodingLimit),
            ),
            Self::MissingGuard => (
                at(0, &["0"]),
                Some("Back"),
                StepDiff::ExtraSuccessor {
                    ordinal: 1,
                    found: state(&["0"]),
                },
            ),
            Self::DroppedSuccessor => (
                at(0, &["0", "0"]),
                None,
                StepDiff::MissingSuccessor {
                    ordinal: 0,
                    expected: state(&["1", "0"]),
                },
            ),
            Self::SwappedActions => (
                at(0, &["0", "0"]),
                Some("Up"),
                StepDiff::SuccessorOrder {
                    ordinal: 0,
                    expected: state(&["1", "0"]),
                    found: state(&["0", "1"]),
                },
            ),
            Self::WrongFault => (
                at(3, &["4", "<<3, 2, 1>>"]),
                Some("Next"),
                fault(apply(RaisedKind::Assert, FaultSite::Computing)),
            ),
            Self::WrongFaultSite => (
                at(3, &["4", "<<3, 2, 1>>"]),
                Some("Next"),
                fault(apply(RaisedKind::Core, FaultSite::Counted)),
            ),
            Self::StaleWrite => (
                at(0, &["0", "0"]),
                Some("Over"),
                StepDiff::StateValueMismatch {
                    ordinal: 1,
                    variable: "y".into(),
                    expected: "1".into(),
                    found: "0".into(),
                },
            ),
            Self::WrongInvariant => (
                at(9, &["4", "0"]),
                None,
                StepDiff::InvariantMismatch {
                    expected: Check::Holds,
                    found: Check::Violated("Apart".into()),
                },
            ),
            Self::WrongSlotRead => (
                at(12, &["5", "0"]),
                None,
                StepDiff::InvariantMismatch {
                    expected: Check::Violated("Apart".into()),
                    found: Check::Holds,
                },
            ),
            Self::LostPrint => (
                at(0, &["0"]),
                None,
                StepDiff::PrintMismatch {
                    ordinal: 1,
                    expected: Some(vec![r#"<<"to", 1>>"#.into()]),
                    found: None,
                },
            ),
            Self::WrongKey => (
                at(4, &["2", "2"]),
                None,
                StepDiff::KeyMismatch {
                    expected: Some(state(&["2", "2"])),
                    found: Some(state(&["4", "2"])),
                },
            ),
        }
    }
}

/// The comparison stops at the first step each fault changes, for the reason the fault gives,
/// on the raw and the optimized LIR of both engines
#[test]
fn every_planted_fault_is_named() {
    let named = PLANTED.map(|_| AtomicUsize::new(0));
    let failed = failures(&PLANTED, |&fault| {
        let model = fault.model();
        let reference = model.reference();
        let compiled = model.compile();
        let layout = compiled.package.layout();
        let mut failed = Vec::new();
        for m in &fault.plant(compiled.modules()[0]) {
            for engine in ENGINES {
                let compared = compare(&model, &reference, m, layout, engine, Stops::Refused);
                let found = match compared {
                    Ok(tally) => {
                        failed.push(format!("{fault:?} on {engine:?} goes unnoticed: {tally:?}"));
                        continue;
                    }
                    Err(found) => found,
                };
                let (at, action, diff) = fault.found();
                if (&found.at, found.action.as_deref(), &found.diff) == (&at, action, &diff) {
                    named[fault as usize].fetch_add(1, Ordering::Relaxed);
                } else {
                    failed.push(format!("{fault:?}: {found}"));
                }
            }
        }
        failed
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    for (fault, named) in PLANTED.iter().zip(named) {
        assert_eq!(named.into_inner(), 2 * ENGINES.len(), "{fault:?}");
    }
}
