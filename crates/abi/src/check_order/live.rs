//! Where TLC evaluates the atoms of a model's PROPERTIES among the search's other checks
//!
//! A model's atom functions answer a 1-based code for the first atom that raised and set a bit
//! for each that held before it. This module decides from them which check TLC fails first, for
//! every engine: the CPU's liveness recorders and the settlement of a GPU search

/// When TLC first evaluates a state atom on a state, which places an error evaluating it among
/// the search's other failures
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomAt {
    /// As TLC finds the state, the atom a tableau's (`LiveCheck.addInitState` and the tableau
    /// nodes' consistency in `addNextState`): on an initial state before its invariants, and on
    /// a successor once its source state's successors and their checks are done
    Found,
    /// On an initial state, as a PROPERTY's initial predicate, after its invariants
    Initial,
    /// As TLC expands the state, once its successors and their checks are done
    /// (`OrderOfSolution.checkState` and `checkAction` in `LiveCheck.addNextState`)
    Expanded,
}

/// One of TLC's liveness solutions (`OrderOfSolution`)
#[derive(Clone, Copy, Debug)]
pub struct Solution<'a, N> {
    /// `checkAction`'s atoms, `atom << 1 | step`
    pub action: &'a [u32],
    /// `checkState`'s state atoms
    pub state: &'a [u32],
    /// How many of `nodes`, the first ones, are initial
    pub init_nodes: usize,
    /// The tableau's nodes, each an ordered list of state literals `atom << 1 | positive`
    pub nodes: &'a [N],
}

/// Whether the atom of 0-based index `atom` holds in `bits`
#[inline]
pub fn atom_holds(bits: &[u64], atom: u32) -> bool {
    bits.get((atom / 64) as usize)
        .is_some_and(|w| (w >> (atom % 64)) & 1 != 0)
}

/// Whether walking `node`'s ordered state literals `atom << 1 | positive` reaches `atom`
/// before an earlier literal evaluates false according to `bit` (`TBGraphNode.isConsistent`)
pub fn node_reaches(node: &[u32], atom: u32, bit: &impl Fn(u32) -> bool) -> bool {
    for &lit in node {
        let a = lit >> 1;
        if a == atom {
            return true;
        }
        if bit(a) != (lit & 1 != 0) {
            return false;
        }
    }
    false
}

/// When TLC first evaluates the state atom of `code`, a live function's 1-based error code, on
/// an initial state (`initial`) or another, given `bit` reading the atoms evaluated before it.
/// `init_props` are the PROPERTIES' initial predicates. `None` for no error
pub fn atom_at<'a, N: AsRef<[u32]> + 'a, T>(
    solutions: impl IntoIterator<Item = Solution<'a, N>>,
    init_props: &[(T, u32)],
    code: u32,
    initial: bool,
    bit: impl Fn(u32) -> bool,
) -> Option<AtomAt> {
    let atom = code.checked_sub(1)?;
    let in_tableau = solutions.into_iter().any(|s| {
        let nodes = if initial {
            &s.nodes[..s.init_nodes.min(s.nodes.len())]
        } else {
            s.nodes
        };
        nodes.iter().any(|n| node_reaches(n.as_ref(), atom, &bit))
    });
    Some(if in_tableau {
        AtomAt::Found
    } else if initial && init_props.iter().any(|&(_, k)| k == atom) {
        AtomAt::Initial
    } else {
        AtomAt::Expanded
    })
}

/// Outcome of checking a PROPERTY's conjuncts in cfg order on a state or a step
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PropCheck {
    /// Every conjunct holds
    Holds,
    /// The conjunct of this index is false
    Violated(usize),
    /// Evaluating the conjunct of this index raised
    Raised(usize),
}

/// The first of `props` that fails, for a model function that evaluates only them, in cfg
/// order, and stops at the one that raises: the PROPERTIES' initial predicates alone, or the
/// `[][A]_v` conjuncts a step evaluates after every other step atom
#[inline]
pub fn first_failed_prop<T>(props: &[(T, u32)], code: u32, bits: &[u64]) -> PropCheck {
    for (k, &(_, atom)) in props.iter().enumerate() {
        if code == atom + 1 {
            return PropCheck::Raised(k);
        }
        if !atom_holds(bits, atom) {
            return PropCheck::Violated(k);
        }
    }
    PropCheck::Holds
}

/// What TLC's liveness step on an expanded state reads, in `LiveCheck.addNextState`: the
/// state's distinct kept successors in generation order, then the state itself where it is not
/// among them
pub trait NextStates {
    /// How many states the step goes to
    fn count(&self) -> usize;
    /// The 1-based code of the state atom that raised on the expanded state, 0 for none
    fn source(&mut self) -> u32;
    /// The 1-based code of the step atom that raised on the step to state `i`, 0 for none
    fn step(&mut self, i: usize) -> u32;
    /// The 1-based code of the state atom that raised on state `i`, 0 for none, with the bits
    /// of those that hold
    fn state(&mut self, i: usize) -> (u32, &[u64]);
}

/// What the atom that raised in TLC's liveness step was evaluated on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RaisedOn {
    /// The expanded state
    Source,
    /// The step to this one of the next states
    Step(usize),
    /// This one of the next states
    State(usize),
}

/// A state or step atom, by 1-based code among its kind, that raised in TLC's liveness step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepRaised {
    /// The atom's code
    pub code: u32,
    /// What it was evaluated on, a step for a step atom
    pub on: RaisedOn,
}

impl<N: AsRef<[u32]>> Solution<'_, N> {
    /// The first atom that raises as `LiveCheck.addNextState` takes this solution's turn:
    /// `checkAction` on each step, `checkState` on the expanded state, then each tableau node on
    /// each next state
    pub fn first_raised(&self, next: &mut impl NextStates) -> Option<StepRaised> {
        let on_source = |source: u32, atom: u32| {
            (source == atom + 1).then_some(StepRaised {
                code: source,
                on: RaisedOn::Source,
            })
        };
        if !self.action.is_empty() {
            let source = next.source();
            for i in 0..next.count() {
                let step = next.step(i);
                for &entry in self.action {
                    let atom = entry >> 1;
                    let raised = if entry & 1 == 0 {
                        on_source(source, atom)
                    } else {
                        (step == atom + 1).then_some(StepRaised {
                            code: step,
                            on: RaisedOn::Step(i),
                        })
                    };
                    if raised.is_some() {
                        return raised;
                    }
                }
            }
        }
        if !self.state.is_empty() {
            let source = next.source();
            if let Some(raised) = self.state.iter().find_map(|&atom| on_source(source, atom)) {
                return Some(raised);
            }
        }
        for node in self.nodes {
            for i in 0..next.count() {
                let (code, bits) = next.state(i);
                if code != 0 && node_reaches(node.as_ref(), code - 1, &|a| atom_holds(bits, a)) {
                    return Some(StepRaised {
                        code,
                        on: RaisedOn::State(i),
                    });
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;

    /// A step whose atoms raise where given, the next states' with the bits beside them
    struct Script {
        source: u32,
        steps: Vec<u32>,
        states: Vec<(u32, u64)>,
        bits: [u64; 1],
    }

    impl Script {
        fn new(source: u32, steps: &[u32], states: &[(u32, u64)]) -> Self {
            Self {
                source,
                steps: steps.into(),
                states: states.into(),
                bits: [0],
            }
        }
    }

    impl NextStates for Script {
        fn count(&self) -> usize {
            self.steps.len()
        }

        fn source(&mut self) -> u32 {
            self.source
        }

        fn step(&mut self, i: usize) -> u32 {
            self.steps[i]
        }

        fn state(&mut self, i: usize) -> (u32, &[u64]) {
            self.bits = [self.states[i].1];
            (self.states[i].0, &self.bits)
        }
    }

    const fn lit(atom: u32, positive: bool) -> u32 {
        atom << 1 | positive as u32
    }

    #[test]
    fn a_solution_raises_in_action_state_and_tableau_order() {
        let nodes: &[&[u32]] = &[&[lit(0, true), lit(2, true)], &[lit(1, true)]];
        // checkAction reads state atom 3 and step atom 0, checkState state atom 4
        let all = Solution {
            action: &[3 << 1, 1],
            state: &[4],
            init_nodes: 1,
            nodes,
        };
        let raised = |code, on| Some(StepRaised { code, on });
        for (mut next, expected) in [
            (Script::new(0, &[0, 0], &[(0, 0), (0, 0)]), None),
            // an atom no part of the solution reads
            (Script::new(6, &[2, 2], &[(6, 0), (6, 0)]), None),
            // the second step raises, after every check of the first
            (
                Script::new(5, &[0, 1], &[(3, 1), (0, 0)]),
                raised(1, RaisedOn::Step(1)),
            ),
            (
                Script::new(4, &[1, 0], &[(0, 0), (0, 0)]),
                raised(4, RaisedOn::Source),
            ),
            (
                Script::new(5, &[0, 0], &[(3, 1), (0, 0)]),
                raised(5, RaisedOn::Source),
            ),
            // node 0 stops at its false first literal on state 0 and reaches the atom on state 1
            (
                Script::new(0, &[0, 0], &[(3, 0), (3, 1)]),
                raised(3, RaisedOn::State(1)),
            ),
            // node 0 is tried on every state before node 1
            (
                Script::new(0, &[0, 0], &[(2, 1), (3, 1)]),
                raised(3, RaisedOn::State(1)),
            ),
        ] {
            assert_eq!(all.first_raised(&mut next), expected);
        }
    }

    #[test]
    fn a_step_to_no_state_raises_only_what_check_state_reads() {
        let nodes: &[&[u32]] = &[&[lit(0, true)]];
        let solution = |state| Solution {
            action: &[0],
            state,
            init_nodes: 1,
            nodes,
        };
        let mut none = Script::new(1, &[], &[]);
        assert_eq!(solution(&[]).first_raised(&mut none), None);
        assert_eq!(
            solution(&[0]).first_raised(&mut none),
            Some(StepRaised {
                code: 1,
                on: RaisedOn::Source
            })
        );
    }

    #[test]
    fn an_atom_is_placed_by_the_first_check_that_reaches_it() {
        let nodes: &[&[u32]] = &[&[lit(0, true), lit(1, true)], &[lit(2, true)]];
        let at = |code, initial, bits: u64| {
            let solution = Solution {
                action: &[],
                state: &[],
                init_nodes: 1,
                nodes,
            };
            atom_at([solution], &[("P", 3)], code, initial, |a| {
                atom_holds(&[bits], a)
            })
        };
        assert_eq!(at(0, true, 1), None);
        assert_eq!(at(2, true, 1), Some(AtomAt::Found));
        // the literal before it is false, so the node never reads it
        assert_eq!(at(2, true, 0), Some(AtomAt::Expanded));
        // only a node that is not initial reads atom 2
        assert_eq!(at(3, true, 1), Some(AtomAt::Expanded));
        assert_eq!(at(3, false, 1), Some(AtomAt::Found));
        assert_eq!(at(4, true, 1), Some(AtomAt::Initial));
        assert_eq!(at(4, false, 1), Some(AtomAt::Expanded));
    }

    #[test]
    fn the_first_failed_property_is_the_one_reported() {
        let props = [("P", 2), ("Q", 65)];
        let holds = [1 << 2, 1 << 1];
        assert_eq!(first_failed_prop(&props, 0, &holds), PropCheck::Holds);
        assert_eq!(
            first_failed_prop(&props, 0, &[1 << 2, 0]),
            PropCheck::Violated(1)
        );
        assert_eq!(
            first_failed_prop(&props, 66, &[1 << 2, 0]),
            PropCheck::Raised(1)
        );
        // a false conjunct before the one that raised is TLC's answer
        assert_eq!(
            first_failed_prop(&props, 66, &[0, 0]),
            PropCheck::Violated(0)
        );
        // another atom's code says nothing of a conjunct
        assert_eq!(first_failed_prop(&props, 1, &holds), PropCheck::Holds);
    }
}
