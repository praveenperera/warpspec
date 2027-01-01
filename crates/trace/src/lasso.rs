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
use crate::render::{Rendered, action_fields, fmt_vars, op_name, step_json};
use crate::row::{Event, Replay, RowEnd};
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
    /// A state does not match the model layout
    Decode(String),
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
            Error::Decode(e) => f.write_str(e),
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
    let decoded = all
        .iter()
        .map(|s| layout.try_decode(s).map_err(Error::Decode))
        .collect::<Result<Vec<_>, _>>()?;
    // each step, and the cycle's step back to its start unless it is one state stuttering
    let mut steps: Vec<(&[u64], &[u64])> = all.windows(2).map(|w| (w[0], w[1])).collect();
    if lasso.cycle.len() > 1 {
        steps.push((all[all.len() - 1], &lasso.cycle[0]));
    }
    let slots = slots_between(x, &steps)?;
    let slot = |i: usize| slots[i].ok_or(Error::NoStep { to: i + 2 });

    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let (mut stem, mut cycle) = (Vec::new(), Vec::new());
    for (i, vars) in decoded.iter().enumerate() {
        let k = match i {
            0 => None,
            _ => Some(slot(i - 1)?),
        };
        let action = k.map_or("Initial predicate", |k| layout.slot_name(k));
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        text.push_str(&fmt_vars(vars));
        text.push_str("\n\n");
        let step = step_json(vars, i + 1, action, k);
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
pub fn render_initial(layout: &Layout, property: &str, state: &[u64]) -> Result<Rendered, String> {
    let vars = layout.try_decode(state)?;
    let action = "Initial predicate";
    Ok(Rendered {
        text: format!(
            "Error: Property {property} is violated by the initial state:\n{}\n\n",
            fmt_vars(&vars)
        ),
        json: json!({
            "trace": [step_json(&vars, 1, action, None)],
            "violation": {"kind": "initial", "name": property},
        }),
    })
}

/// For each step `(from, to)`, the first slot whose successor of `from` is `to`, expanding
/// each distinct `from` once
fn slots_between<X: Expand>(
    x: &mut X,
    steps: &[(&[u64], &[u64])],
) -> Result<Vec<Option<u32>>, Error<X::Error>> {
    let mut froms: Vec<&[u64]> = Vec::new();
    for (f, _) in steps {
        if !froms.contains(f) {
            froms.push(f);
        }
    }
    // the kids of each `from`, with their slots, in Next's order
    let mut found: Vec<Vec<(u32, Vec<u64>)>> = vec![Vec::new(); froms.len()];
    let run = x.max_run().max(1);
    let mut replay = Replay::new(x);
    let mut start = 0;
    while start < froms.len() {
        let len = run.min(froms.len() - start);
        let words: Vec<u64> = froms[start..start + len].concat();
        let mut batch = replay.labels(&words).map_err(|e| match e {
            crate::search::Error::Expand(source) => Error::Expand(source),
            other => Error::Decode(other.to_string()),
        })?;
        while let Some(mut row) = batch.next_row() {
            for event in row.events() {
                if let Event::Kept { slot, kid } = event {
                    found[start].push((slot, kid.state.to_vec()));
                }
            }
            let end = row.finish().map_err(|why| Error::Decode(why.into()))?;
            if matches!(end, RowEnd::Cut(_))
                && steps.iter().any(|&(from, to)| {
                    from == froms[start] && !found[start].iter().any(|(_, s)| s == to)
                })
            {
                return Err(Error::Decode(
                    "a lasso step is beyond the verified prefix".into(),
                ));
            }
            start += 1;
        }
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

    #[test]
    fn invalid_words_are_not_rendered_or_expanded() {
        let layout = ring();
        assert!(render_initial(&layout, "P", &[4]).is_err());
        let lasso = Lasso {
            stem: vec![vec![]],
            cycle: vec![vec![0]],
        };
        assert!(matches!(
            render_lasso(&mut Ring, &layout, "P", &lasso),
            Err(Error::Decode(_))
        ));
    }

    /// x counts mod 3 by Inc (slot 0), and Reset (slot 1) takes 2 back to 0
    struct Ring;

    impl Expand for Ring {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            true
        }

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
            let mut e = Expansion::default();
            for (i, &x) in states.iter().enumerate() {
                let (slot, t) = if x < 2 { (0, x + 1) } else { (1, 0) };
                e.push_kept(i as u32, slot, &[t], t.into(), 0);
                e.finish_parent(i, false, None);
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

    /// An initial state that violates a PROPERTY's initial predicate prints as the CPU
    /// runner's `render_initial_property` prints it, and as a one-state safety trace
    #[test]
    fn renders_an_initial_property_as_tlc() {
        let r = render_initial(&ring(), "P", &[1]).unwrap();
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
