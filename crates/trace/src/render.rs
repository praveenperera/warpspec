//! A counterexample as TLC prints it, and as the runner's JSON (host/src/trace.rs `render`)

use serde_json::{Value, json};

use crate::layout::Layout;
use crate::search::{End, Path, PrunedEnd, Target};
use crate::value::{Val, object};

/// How a state failed an invariant
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvKind {
    /// The invariant is false
    Violated,
    /// Evaluating it raised an error TLC raises too, such as a failed Assert
    EvalError,
    /// Evaluating it gave a value outside the state encoding
    Overflow,
}

/// What a trace leads to, as the run reported it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The invariant `name` failed with invariant code `code`
    Invariant {
        code: u32,
        kind: InvKind,
        name: String,
    },
    Deadlock,
    /// Building a successor of the last state overflowed the encoding
    Overflow,
    /// Building a successor of the last state raised an error TLC raises too, rather than
    /// overflowing the encoding; the path's end names the slot
    Raised(Raised),
}

/// Which error a successor raised, which TLC gives exit codes apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Raised {
    /// An Assert whose first argument is FALSE
    Assert,
    /// An error TLC's core evaluator raises, such as a function applied outside its domain
    Error,
    /// An error a standard module's operator raises, such as `\div` by zero
    Module,
    /// An unassigned identifier/prime error (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`)
    Undefined,
    /// An evaluation error whose core vs module class the generator could not prove statically
    Unknown,
}

impl Raised {
    /// The error a model's `fault` code names, or `None` for one the encoding failed
    pub fn of_fault(code: u32) -> Option<Self> {
        match warpspec_abi::FaultCause::from_code(code)?.raised()? {
            warpspec_abi::RaisedKind::Assert => Some(Self::Assert),
            warpspec_abi::RaisedKind::Core => Some(Self::Error),
            warpspec_abi::RaisedKind::Module => Some(Self::Module),
            warpspec_abi::RaisedKind::Undefined => Some(Self::Undefined),
            warpspec_abi::RaisedKind::Unknown => Some(Self::Unknown),
        }
    }

    /// Its wire name in the trace's `violation.raised`
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Assert => warpspec_abi::RaisedKind::Assert.as_wire(),
            Self::Error => warpspec_abi::RaisedKind::Core.as_wire(),
            Self::Module => warpspec_abi::RaisedKind::Module.as_wire(),
            Self::Undefined => warpspec_abi::RaisedKind::Undefined.as_wire(),
            Self::Unknown => warpspec_abi::RaisedKind::Unknown.as_wire(),
        }
    }
}

/// The bits of a model's `fault` code that name its kind; the bits above flag the check stage
/// that raised it (`FAULT_CONSTRAINT`, `FAULT_ACTION_CONSTRAINT`) and by what (`FAULT_MODULE`,
/// `FAULT_UNDEFINED`, `FAULT_UNKNOWN`)
pub const FAULT_KIND: u32 = warpspec_abi::FAULT_KIND_MASK;

/// The model's `FAULT_EVAL`: a check of an error TLC raises failed
pub const FAULT_EVAL: u32 = warpspec_abi::FAULT_EVAL;

/// The model's `FAULT_ASSERT`: an Assert's first argument was FALSE
pub const FAULT_ASSERT: u32 = warpspec_abi::FAULT_ASSERT;

/// The model's `FAULT_MODULE`: flags a `FAULT_EVAL` a standard module's operator raised
pub const FAULT_MODULE: u32 = warpspec_abi::FAULT_MODULE;

/// The model's `FAULT_UNDEFINED`: flags a `FAULT_EVAL` an unassigned primed variable raised
pub const FAULT_UNDEFINED: u32 = warpspec_abi::FAULT_UNDEFINED;

/// The model's `FAULT_UNKNOWN`: flags a `FAULT_EVAL` whose core vs module class is unknown
pub const FAULT_UNKNOWN: u32 = warpspec_abi::FAULT_UNKNOWN;

impl Failure {
    /// The state the trace search looks for
    pub fn target(&self) -> Target {
        match self {
            Failure::Invariant { code, .. } => Target::Invariant(*code),
            Failure::Deadlock => Target::Deadlock,
            Failure::Overflow => Target::Overflow,
            Failure::Raised(_) => Target::Overflow,
        }
    }
}

/// A trace ready to print: TLC's text and the runner's JSON
/// (`{"violation": {"kind", "name"}, "trace": [step]}`)
#[derive(Clone, Debug, PartialEq)]
pub struct Rendered {
    pub text: String,
    pub json: Value,
}

/// A state of a trace: its variables, the slot into it, and whether the CONSTRAINT prunes it
type Shown<'a> = (Vec<(&'a str, Val)>, Option<u32>, bool);

/// `path`, decoded with `layout`, as TLC prints a counterexample and as JSON. A path that ends
/// at a pruned state takes that state's values in `pruned`, one per variable in the layout's
/// order, which the caller decodes apart: a state the CONSTRAINT prunes may hold values
/// outside the encoding the layout decodes
pub fn render(
    layout: &Layout,
    path: &Path,
    failure: &Failure,
    pruned: Option<&[Val]>,
) -> Result<Rendered, String> {
    render_with(layout, path, failure, pruned, None)
}

/// Render a packed trace with the arena that produced its state words
pub fn render_with(
    layout: &Layout,
    path: &Path,
    failure: &Failure,
    pruned: Option<&[Val]>,
    handle: Option<&dyn Fn(u32) -> Option<Val>>,
) -> Result<Rendered, String> {
    let n = path.states.len();
    if path.slots.len() != n.saturating_sub(1)
        || (n == 0) != matches!(path.end, End::Pruned(PrunedEnd::Init(_)))
        || pruned.is_some() != matches!(path.end, End::Pruned(_))
    {
        return Err("trace states, actions and endpoint disagree".into());
    }
    let mut site = None;
    use warpspec_abi::ViolationKind;
    let (kind, name, head) = match failure {
        Failure::Deadlock => (
            ViolationKind::Deadlock.as_wire(),
            None,
            "Error: Deadlock reached.".to_string(),
        ),
        Failure::Overflow => match path.end {
            End::Overflow(k, at) => {
                site = at;
                let a = op_name(layout.slot_name(k));
                (
                    warpspec_abi::FaultCause::EncodingLimit.violation_kind(),
                    Some(a),
                    format!(
                        "Error: Encoding overflow computing a successor of state {n} with action {a}"
                    ),
                )
            }
            _ => (
                warpspec_abi::FaultCause::EncodingLimit.violation_kind(),
                None,
                format!("Error: Encoding overflow computing a successor of state {n}"),
            ),
        },
        // the host runner's words for the same failures (host/src/trace.rs)
        Failure::Raised(raised) => {
            let End::Overflow(k, at) = path.end else {
                return Err("a raised error with no slot that raised it".into());
            };
            // the site tells an error TLC raises inside an action composition from the rest
            site = at;
            let a = op_name(layout.slot_name(k));
            match raised {
                Raised::Assert => (
                    warpspec_abi::FaultCause::AssertFalse.violation_kind(),
                    Some(a),
                    format!(
                        "Error: The first argument of Assert evaluated to FALSE computing a successor of state {n} with action {a}"
                    ),
                ),
                Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown => (
                    warpspec_abi::FaultCause::EvalError.violation_kind(),
                    Some(a),
                    format!(
                        "Error: Evaluating action {a} failed computing a successor of state {n}"
                    ),
                ),
            }
        }
        Failure::Invariant {
            kind: InvKind::Violated,
            name,
            ..
        } => (
            ViolationKind::Invariant.as_wire(),
            Some(name.as_str()),
            format!("Error: Invariant {name} is violated"),
        ),
        Failure::Invariant {
            kind: InvKind::EvalError,
            name,
            ..
        } => (
            ViolationKind::InvariantEvaluation.as_wire(),
            Some(name.as_str()),
            format!("Error: Evaluating invariant {name} failed"),
        ),
        Failure::Invariant {
            kind: InvKind::Overflow,
            name,
            ..
        } => (
            ViolationKind::InvariantOverflow.as_wire(),
            Some(name.as_str()),
            format!("Error: Encoding overflow evaluating invariant {name}"),
        ),
    };
    // each state's variables with the slot into it, the pruned one it ends in last
    let mut shown: Vec<Shown> = path
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| {
            Ok((
                layout.try_decode_with(s, handle)?,
                i.checked_sub(1).map(|j| path.slots[j]),
                false,
            ))
        })
        .collect::<Result<_, String>>()?;
    if let End::Pruned(end) = &path.end {
        let vals = pruned.ok_or("the pruned state the trace ends in was not decoded")?;
        let names: Vec<&str> = layout.var_names().collect();
        if vals.len() != names.len() {
            return Err(format!(
                "the pruned state the trace ends in decoded {} values for {} variables",
                vals.len(),
                names.len()
            ));
        }
        let slot = match end {
            PrunedEnd::Successor { slot, .. } => {
                if n == 0 {
                    return Err("a pruned successor with no state before it".into());
                }
                Some(*slot)
            }
            PrunedEnd::Init(_) => None,
        };
        shown.push((
            names.into_iter().zip(vals.iter().cloned()).collect(),
            slot,
            true,
        ));
    }
    let violated = matches!(
        failure,
        Failure::Invariant {
            kind: InvKind::Violated,
            ..
        }
    );
    let mut text = head;
    let mut steps = Vec::new();
    let total = shown.len();
    for (i, (vars, slot, is_pruned)) in shown.iter().enumerate() {
        let action = slot.map_or("Initial predicate", |k| layout.slot_name(k));
        // TLC words a false invariant on an initial state apart
        if violated && total == 1 {
            text.push_str(" by the initial state:\n");
        } else {
            if i == 0 {
                text.push_str(if matches!(failure, Failure::Deadlock) {
                    "\n"
                } else {
                    ".\n"
                });
                text.push_str("Error: The behavior up to this point is:\n");
            }
            text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        }
        text.push_str(&fmt_vars(vars));
        text.push_str("\n\n");
        let mut step = step_json(vars, i + 1, action, *slot);
        if *is_pruned && let Value::Object(o) = &mut step {
            // the search never keeps this state, so no further step leaves it
            o.insert("pruned".into(), json!(true));
        }
        steps.push(step);
    }
    let mut violation = json!({"kind": kind, "name": name});
    if let (Failure::Raised(r), Value::Object(o)) = (failure, &mut violation) {
        // the host runner names every raised evaluation error class and stage explicitly
        o.insert("raised".into(), json!(r.as_wire()));
        o.insert(
            "stage".into(),
            json!(warpspec_abi::FaultStage::Next.as_wire()),
        );
    }
    if let (Some(at), Value::Object(o)) = (site, &mut violation) {
        // the CPU runner names an overflow's site the same way
        o.insert("site".into(), json!(at));
    }
    Ok(Rendered {
        text,
        json: json!({
            "trace": steps,
            "violation": violation,
        }),
    })
}

/// The operator an action names, as TLC 1.7 prints a step: `Send` for the call
/// `Send(p1,0)` a slot of TLC's split Next is named by
pub fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

/// A step's `action`, its operator, and where the action is a call with constant arguments,
/// its `call`
pub(crate) fn action_fields(action: &str) -> Vec<(String, Value)> {
    let mut out = vec![("action".to_string(), json!(op_name(action)))];
    if action.contains('(') {
        out.push(("call".to_string(), json!(action)));
    }
    out
}

/// A state's variables as TLC prints a state: one `/\\ name = value` line per variable, or
/// just `name = value` for a lone variable
pub(crate) fn fmt_vars(vars: &[(&str, Val)]) -> String {
    let lone = vars.len() == 1;
    let lines: Vec<String> = vars
        .iter()
        .map(|(n, v)| {
            let prefix = if lone { "" } else { "/\\ " };
            format!("{prefix}{n} = {v}")
        })
        .collect();
    lines.join("\n")
}

/// One decoded state as JSON, `number` counting from 1 as TLC does, with stable metadata keys
pub(crate) fn step_json(
    vars: &[(&str, Val)],
    number: usize,
    action: &str,
    slot: Option<u32>,
) -> Value {
    let mut step = action_fields(action);
    step.extend([
        ("state".to_string(), json!(number)),
        (
            "tla".to_string(),
            object(vars.iter().map(|(n, v)| (n.to_string(), json!(v.to_tla())))),
        ),
        (
            "vars".to_string(),
            object(vars.iter().map(|(n, v)| (n.to_string(), v.to_json()))),
        ),
    ]);
    if let Some(k) = slot {
        step.push(("slot".to_string(), json!(k)));
    }
    step.sort_by(|a, b| a.0.cmp(&b.0));
    object(step)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::{Lay, Pos, Ty, Var};

    fn jugs() -> Layout {
        jugs_named(&["FillSmallJug", "FillBigJug"])
    }

    /// `jugs` with these slot names
    fn jugs_named(slots: &[&str]) -> Layout {
        let leaf = |off| Lay::Leaf {
            at: Pos {
                word: 0,
                off,
                width: 3,
            },
            ty: Ty::Int { lo: 0 },
        };
        Layout::new(
            1,
            vec![
                Var {
                    name: "big".into(),
                    lay: leaf(0),
                },
                Var {
                    name: "small".into(),
                    lay: leaf(3),
                },
            ],
            slots.iter().map(|s| s.to_string()).collect(),
            vec![],
        )
        .unwrap()
    }

    #[test]
    fn requires_one_action_between_consecutive_states() {
        for slots in [vec![], vec![1, 1]] {
            let path = Path {
                states: vec![vec![0], vec![5]],
                slots,
                end: End::Last,
            };
            assert_eq!(
                render(&jugs(), &path, &Failure::Deadlock, None),
                Err("trace states, actions and endpoint disagree".into())
            );
        }
    }

    #[test]
    fn renders_as_the_cpu_runner() {
        let invalid = Path {
            states: vec![vec![]],
            slots: vec![],
            end: End::Last,
        };
        assert!(render(&jugs(), &invalid, &Failure::Deadlock, None).is_err());
        let path = Path {
            states: vec![vec![0], vec![5]],
            slots: vec![1],
            end: End::Last,
        };
        let f = Failure::Invariant {
            code: 1,
            kind: InvKind::Violated,
            name: "NotSolved".into(),
        };
        let r = render(&jugs(), &path, &f, None).unwrap();
        assert_eq!(
            r.text,
            "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\nState 2: <FillBigJug>\n/\\ big = 5\n/\\ small = 0\n\n"
        );
        assert_eq!(
            r.json.to_string(),
            r#"{"trace":[{"action":"Initial predicate","state":1,"tla":{"big":"0","small":"0"},"vars":{"big":0,"small":0}},{"action":"FillBigJug","slot":1,"state":2,"tla":{"big":"5","small":"0"},"vars":{"big":5,"small":0}}],"violation":{"kind":"invariant","name":"NotSolved"}}"#
        );

        let init = Path {
            states: vec![vec![0]],
            slots: vec![],
            end: End::Last,
        };
        assert_eq!(
            render(&jugs(), &init, &f, None).unwrap().text,
            "Error: Invariant NotSolved is violated by the initial state:\n/\\ big = 0\n/\\ small = 0\n\n"
        );
        let over_path = Path {
            end: End::Overflow(0, None),
            ..path.clone()
        };
        let over = render(&jugs(), &over_path, &Failure::Overflow, None).unwrap();
        assert!(
            over.text.starts_with(
                "Error: Encoding overflow computing a successor of state 2 with action FillSmallJug.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n"
            ),
            "{}",
            over.text
        );
        assert_eq!(
            over.json["violation"].to_string(),
            r#"{"kind":"encoding overflow","name":"FillSmallJug"}"#
        );
        let sited = Path {
            end: End::Overflow(0, Some(3)),
            ..path.clone()
        };
        let sited = render(&jugs(), &sited, &Failure::Overflow, None).unwrap();
        assert_eq!(
            sited.json["violation"].to_string(),
            r#"{"kind":"encoding overflow","name":"FillSmallJug","site":3}"#
        );
        let dead = render(&jugs(), &init, &Failure::Deadlock, None).unwrap();
        assert!(
            dead.text
                .starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n")
        );
        assert_eq!(
            dead.json["violation"],
            json!({"kind": "deadlock", "name": null})
        );
        let eval = Failure::Invariant {
            code: 1 | (1 << 30),
            kind: InvKind::EvalError,
            name: "Inv".into(),
        };
        assert!(render(&jugs(), &init, &eval, None).unwrap().text.starts_with(
            "Error: Evaluating invariant Inv failed.\nError: The behavior up to this point is:\n"
        ));
    }

    /// A slot named by a call with constant arguments prints as its operator, as TLC 1.7
    /// prints it, and keeps the call in its JSON `call`
    #[test]
    fn names_a_call_by_its_operator() {
        let path = Path {
            states: vec![vec![0], vec![5]],
            slots: vec![1],
            end: End::Last,
        };
        let f = Failure::Invariant {
            code: 1,
            kind: InvKind::Violated,
            name: "NotSolved".into(),
        };
        let r = render(&jugs_named(&["Fill(small)", "Fill(big)"]), &path, &f, None).unwrap();
        assert!(r.text.contains("State 2: <Fill>\n"));
        assert_eq!(r.json["trace"][1]["action"], "Fill");
        assert_eq!(r.json["trace"][1]["call"], "Fill(big)");
        assert!(r.json["trace"][0].get("call").is_none());
    }

    /// A path that ends at a pruned state shows it last, from the values the caller decoded,
    /// marked as one no step leaves; a pruned initial state alone reads as an initial state's
    #[test]
    fn renders_a_pruned_end() {
        let f = Failure::Invariant {
            code: 1,
            kind: InvKind::Violated,
            name: "Small".into(),
        };
        let path = Path {
            states: vec![vec![0]],
            slots: vec![],
            end: End::Pruned(PrunedEnd::Successor {
                slot: 1,
                it: vec![0],
            }),
        };
        // 9 does not fit the layout's 3 bits, which a pruned state may hold
        let vals = [Val::Int(9), Val::Int(0)];
        let r = render(&jugs(), &path, &f, Some(&vals)).unwrap();
        assert_eq!(
            r.text,
            "Error: Invariant Small is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\nState 2: <FillBigJug>\n/\\ big = 9\n/\\ small = 0\n\n"
        );
        assert_eq!(
            r.json["trace"][1],
            json!({"action": "FillBigJug", "pruned": true, "slot": 1, "state": 2,
                   "tla": {"big": "9", "small": "0"}, "vars": {"big": 9, "small": 0}})
        );
        assert!(render(&jugs(), &path, &f, None).is_err());
        assert!(render(&jugs(), &path, &f, Some(&vals[..1])).is_err());

        let init = crate::search::pruned_init(0);
        let r = render(&jugs(), &init, &f, Some(&vals)).unwrap();
        assert_eq!(
            r.text,
            "Error: Invariant Small is violated by the initial state:\n/\\ big = 9\n/\\ small = 0\n\n"
        );
        assert_eq!(r.json["trace"][0]["pruned"], true);
        assert!(r.json["trace"][0].get("slot").is_none());
    }
}
