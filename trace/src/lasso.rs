//! A liveness counterexample, a lasso, as TLC prints it and as the runner's JSON
//! (host/src/trace.rs `render_lasso`), with the action of each step found through any
//! backend's successor function
//!
//! The liveness pass records which states a lasso passes through but not which action took
//! each step, so the slot between two states is the first one that builds the second from
//! the first, in the order Next emits them, as the CPU runner's `slot_between` finds it

use std::fmt;

use serde_json::json;

use crate::layout::Layout;
use crate::render::{Rendered, action_fields, op_name, step_json};
use crate::search::Expand;
use crate::value::object;

/// A lasso's states, stuttering steps dropped: `stem` (from an initial state, possibly empty)
/// leads into `cycle` (never empty), whose last state steps back to its first
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lasso {
    pub stem: Vec<Vec<u64>>,
    pub cycle: Vec<Vec<u64>>,
}

impl Lasso {
    /// Steps from an initial state to the first state of the cycle
    pub fn stem_steps(&self) -> u64 {
        self.stem.len() as u64
    }

    /// Steps once around the cycle, 1 for a state that stutters forever
    pub fn cycle_steps(&self) -> u64 {
        self.cycle.len() as u64
    }
}

/// Why a lasso could not be rendered
#[derive(Debug)]
pub enum Error<E> {
    /// No action of Next builds state `to` (1-based, as printed) from the state before it
    NoStep { to: usize },
    /// The lasso has no cycle, or the behavior no step
    Empty,
    /// The backend failed
    Expand(E),
}

impl<E: fmt::Display> fmt::Display for Error<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::NoStep { to } => {
                write!(
                    f,
                    "no action builds lasso state {to} from the state before it"
                )
            }
            Error::Empty => write!(f, "the counterexample has no step"),
            Error::Expand(e) => write!(f, "{e}"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for Error<E> {}

/// `lasso`, the counterexample to the temporal property `property`, decoded with `layout`, with
/// each step's action found by `x`
pub fn render_lasso<X: Expand>(
    x: &mut X,
    layout: &Layout,
    property: &str,
    lasso: &Lasso,
) -> Result<Rendered, Error<X::Error>> {
    if lasso.cycle.is_empty() {
        return Err(Error::Empty);
    }
    let all: Vec<&[u64]> = lasso
        .stem
        .iter()
        .chain(&lasso.cycle)
        .map(Vec::as_slice)
        .collect();
    // each step, and the cycle's step back to its start unless it is one state stuttering
    let mut steps: Vec<(&[u64], &[u64])> = all.windows(2).map(|w| (w[0], w[1])).collect();
    if lasso.cycle.len() > 1 {
        steps.push((all[all.len() - 1], &lasso.cycle[0]));
    }
    let slots = slots_between(x, &steps).map_err(Error::Expand)?;
    let slot = |i: usize| slots[i].ok_or(Error::NoStep { to: i + 2 });

    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let (mut stem, mut cycle) = (Vec::new(), Vec::new());
    for (i, s) in all.iter().enumerate() {
        let k = match i {
            0 => None,
            _ => Some(slot(i - 1)?),
        };
        let action = k.map_or("Initial predicate", |k| layout.slot_name(k));
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        text.push_str(&layout.fmt_state(s));
        text.push_str("\n\n");
        let step = step_json(&layout.decode(s), i + 1, action, k);
        if i < lasso.stem.len() {
            stem.push(step);
        } else {
            cycle.push(step);
        }
    }

    let (first, last) = (lasso.stem.len() + 1, all.len());
    // a one-state cycle repeats that state, which TLC prints as stuttering even when an action
    // of Next leaves it unchanged
    let back_to = if lasso.cycle.len() == 1 {
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
    } else {
        let k = slot(steps.len() - 1).map_err(|_| Error::NoStep { to: first })?;
        let name = layout.slot_name(k);
        text.push_str(&format!("Back to state {first}: <{}>\n\n", op_name(name)));
        let mut back = action_fields(name);
        back.extend([
            ("state".to_string(), json!(first)),
            ("slot".to_string(), json!(k)),
        ]);
        object(back)
    };
    Ok(Rendered {
        text,
        json: json!({"stem": stem, "cycle": cycle, "back_to": back_to}),
    })
}

/// The initial state `state` that violates an initial-state conjunct of the PROPERTY
/// `property`, decoded with `layout`, as TLC prints it (host/src/trace.rs
/// `render_initial_property`) and as JSON (`{"violation": {"kind": "initial", "name"},
/// "trace": [step]}`, a safety trace's shape)
pub fn render_initial(layout: &Layout, property: &str, state: &[u64]) -> Rendered {
    let action = "Initial predicate";
    Rendered {
        text: format!(
            "Error: Property {property} is violated by the initial state:\n{}\n\n",
            layout.fmt_state(state)
        ),
        json: json!({
            "trace": [step_json(&layout.decode(state), 1, action, None)],
            "violation": {"kind": "initial", "name": property},
        }),
    }
}

/// `states`, a behavior from an initial state whose last step violates the `[][A]_v`
/// PROPERTY `property`, decoded with `layout`, as TLC prints it and as JSON
/// (`{"violation": {"kind": "action", "name"}, "trace": [step]}`, a safety trace's shape), with
/// each step's action found by `x`
pub fn render_action<X: Expand>(
    x: &mut X,
    layout: &Layout,
    property: &str,
    states: &[Vec<u64>],
) -> Result<Rendered, Error<X::Error>> {
    // a violation is a step, so it takes two states
    if states.len() < 2 {
        return Err(Error::Empty);
    }
    let steps: Vec<(&[u64], &[u64])> = states
        .windows(2)
        .map(|w| (w[0].as_slice(), w[1].as_slice()))
        .collect();
    let slots = slots_between(x, &steps).map_err(Error::Expand)?;
    let mut text = format!(
        "Error: Action property {property} is violated.\nError: The behavior up to this point is:\n"
    );
    let mut trace = Vec::new();
    for (i, s) in states.iter().enumerate() {
        let k = match i {
            0 => None,
            _ => Some(slots[i - 1].ok_or(Error::NoStep { to: i + 1 })?),
        };
        let action = k.map_or("Initial predicate", |k| layout.slot_name(k));
        text.push_str(&format!("State {}: <{action}>\n", i + 1));
        text.push_str(&layout.fmt_state(s));
        text.push_str("\n\n");
        trace.push(step_json(&layout.decode(s), i + 1, action, k));
    }
    Ok(Rendered {
        text,
        json: json!({
            "trace": trace,
            "violation": {"kind": "action", "name": property},
        }),
    })
}

/// For each step `(from, to)`, the first slot whose successor of `from` is `to`, expanding
/// each distinct `from` once
fn slots_between<X: Expand>(
    x: &mut X,
    steps: &[(&[u64], &[u64])],
) -> Result<Vec<Option<u32>>, X::Error> {
    let w = x.words().max(1);
    let mut froms: Vec<&[u64]> = Vec::new();
    for (f, _) in steps {
        if !froms.contains(f) {
            froms.push(f);
        }
    }
    // the kids of each `from`, with their slots, in Next's order
    let mut found: Vec<Vec<(u32, Vec<u64>)>> = vec![Vec::new(); froms.len()];
    let run = x.max_run().max(1);
    let mut start = 0;
    while start < froms.len() {
        let len = run.min(froms.len() - start);
        let words: Vec<u64> = froms[start..start + len].concat();
        let out = x.expand(&words)?;
        let done = out.done.clamp(1, len);
        for k in 0..out.kids.len() {
            let p = out.parents[k] as usize;
            if p < done {
                found[start + p].push((out.slots[k], out.kids.words[k * w..(k + 1) * w].to_vec()));
            }
        }
        start += done;
    }
    Ok(steps
        .iter()
        .map(|(f, t)| {
            let i = froms
                .iter()
                .position(|g| g == f)
                .expect("every from was expanded");
            found[i].iter().find(|(_, s)| s == t).map(|&(k, _)| k)
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::{Lay, Pos, Ty, Var};
    use crate::search::{Expansion, States};

    /// x counts mod 3 by Inc (slot 0), and Reset (slot 1) takes 2 back to 0
    struct Ring;

    impl Expand for Ring {
        type Error = String;

        fn words(&self) -> usize {
            1
        }

        fn init(&mut self) -> Result<States, String> {
            unreachable!("the lasso needs no initial states")
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            let mut e = Expansion {
                done: states.len(),
                ..Expansion::default()
            };
            for (i, &x) in states.iter().enumerate() {
                let mut kid = |slot: u32, t: u64| {
                    e.kids.words.push(t);
                    e.kids.fingerprints.push(t);
                    e.kids.codes.push(0);
                    e.parents.push(i as u32);
                    e.slots.push(slot);
                };
                if x < 2 {
                    kid(0, x + 1);
                } else {
                    kid(1, 0);
                }
            }
            Ok(e)
        }

        fn max_run(&self) -> usize {
            // one state a call, so the expansion runs in parts
            1
        }
    }

    fn ring() -> Layout {
        ring_named(&["Inc", "Reset"])
    }

    /// `ring` with these slot names
    fn ring_named(slots: &[&str]) -> Layout {
        Layout::new(
            1,
            vec![Var {
                name: "x".into(),
                lay: Lay::Leaf {
                    at: Pos {
                        word: 0,
                        off: 0,
                        width: 2,
                    },
                    ty: Ty::Int { lo: 0 },
                },
            }],
            slots.iter().map(|s| s.to_string()).collect(),
            vec![],
        )
        .unwrap()
    }

    #[test]
    fn renders_as_the_cpu_runner() {
        let lasso = Lasso {
            stem: vec![vec![0]],
            cycle: vec![vec![1], vec![2], vec![0]],
        };
        let r = render_lasso(&mut Ring, &ring(), "Stops", &lasso).unwrap();
        assert_eq!(
            r.text,
            "Error: Temporal property Stops was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Inc>\nx = 1\n\nState 3: <Inc>\nx = 2\n\nState 4: <Reset>\nx = 0\n\nBack to state 2: <Inc>\n\n"
        );
        assert_eq!(r.json["stem"].as_array().unwrap().len(), 1);
        assert_eq!(r.json["cycle"][2]["slot"], 1);
        assert_eq!(
            r.json["back_to"],
            json!({"state": 2, "action": "Inc", "slot": 0})
        );

        // one state repeated forever is stuttering
        let stutter = Lasso {
            stem: vec![vec![0]],
            cycle: vec![vec![1]],
        };
        let r = render_lasso(&mut Ring, &ring(), "Stops", &stutter).unwrap();
        assert!(
            r.text
                .ends_with("State 2: <Inc>\nx = 1\n\nState 3: Stuttering\n")
        );
        assert_eq!(
            r.json["back_to"],
            json!({"state": 2, "action": "Stuttering"})
        );

        // a step no action takes is an error, not a made-up action
        let bad = Lasso {
            stem: vec![vec![0]],
            cycle: vec![vec![2], vec![0]],
        };
        assert!(matches!(
            render_lasso(&mut Ring, &ring(), "Stops", &bad),
            Err(Error::NoStep { to: 2 })
        ));
    }

    #[test]
    fn renders_an_action_property_as_tlc() {
        let behavior = [vec![0], vec![1], vec![2], vec![0]];
        let r = render_action(&mut Ring, &ring(), "Grows", &behavior).unwrap();
        assert_eq!(
            r.text,
            "Error: Action property Grows is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Inc>\nx = 1\n\nState 3: <Inc>\nx = 2\n\nState 4: <Reset>\nx = 0\n\n"
        );
        assert_eq!(r.json["trace"][3]["slot"], 1);
        assert_eq!(
            r.json["violation"],
            json!({"kind": "action", "name": "Grows"})
        );

        // the step that violates it is required, and must be one Next takes
        assert!(matches!(
            render_action(&mut Ring, &ring(), "Grows", &[vec![0]]),
            Err(Error::Empty)
        ));
        assert!(matches!(
            render_action(&mut Ring, &ring(), "Grows", &[vec![0], vec![2]]),
            Err(Error::NoStep { to: 2 })
        ));
    }

    /// An initial state that violates a PROPERTY's initial predicate prints as the CPU
    /// runner's `render_initial_property` prints it, and as a one-state safety trace
    #[test]
    fn renders_an_initial_property_as_tlc() {
        let r = render_initial(&ring(), "P", &[1]);
        assert_eq!(
            r.text,
            "Error: Property P is violated by the initial state:\nx = 1\n\n"
        );
        assert_eq!(
            r.json,
            json!({
                "trace": [{"state": 1, "action": "Initial predicate", "tla": {"x": "1"}, "vars": {"x": 1}}],
                "violation": {"kind": "initial", "name": "P"},
            })
        );
    }

    /// A slot named by a call with constant arguments prints as its operator, as the CPU
    /// runner prints it, and keeps the call in its JSON `call`
    #[test]
    fn names_a_call_by_its_operator() {
        let lasso = Lasso {
            stem: vec![vec![0]],
            cycle: vec![vec![1], vec![2], vec![0]],
        };
        let layout = ring_named(&["Inc(1)", "Reset"]);
        let r = render_lasso(&mut Ring, &layout, "Stops", &lasso).unwrap();
        assert!(r.text.contains("State 2: <Inc>\n"));
        assert!(r.text.ends_with("Back to state 2: <Inc>\n\n"));
        assert_eq!(
            r.json["cycle"][0],
            json!({"state": 2, "action": "Inc", "call": "Inc(1)", "slot": 0, "tla": {"x": "1"}, "vars": {"x": 1}})
        );
        assert_eq!(r.json["cycle"][2]["action"], "Reset");
        assert!(r.json["cycle"][2].get("call").is_none());
        assert_eq!(
            r.json["back_to"],
            json!({"state": 2, "action": "Inc", "call": "Inc(1)", "slot": 0})
        );
    }
}
