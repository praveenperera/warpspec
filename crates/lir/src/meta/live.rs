//! The liveness pass's tables and the signatures of the atom functions that fill their bits

use serde::{Deserialize, Serialize};

use warpspec_abi::check_order::live::{self, AtomAt};

use super::{AtomError, AtomPhase, InitPropCheck};
use crate::ir::{Func, Int, Live, Pass, Ty};

/// The two functions every lowered liveness pass has, which set atom bits in `out`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LiveEntry {
    /// `live_state(s, init, out)`
    State,
    /// `live_step(s, t, real, out)`
    Step,
}

impl LiveEntry {
    pub(crate) const ALL: [Self; 2] = [Self::State, Self::Step];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::State => "live_state",
            Self::Step => "live_step",
        }
    }

    pub(crate) fn of(self, live: &Live) -> Option<&Func> {
        live.funcs.iter().find(|f| f.name == self.name())
    }

    /// Whether `f` has the signature the liveness runners call over states of `words` words,
    /// 0 for a module of no states, whose state width is then its own
    pub(crate) fn matches(self, f: &Func, live: &Live, words: u64) -> bool {
        let array = |t: &Ty, n: u64| matches!(t.array(), Some((Ty::Int(Int::U64), m)) if m == n);
        let state = |pass: Pass, t: &Ty| {
            pass == Pass::Ref
                && (array(t, words)
                    || words == 0 && matches!(t.array(), Some((Ty::Int(Int::U64), _))))
        };
        let out = match self {
            Self::State => live.state_words(),
            Self::Step => live.step_words(),
        };
        let params: Option<Vec<(Pass, &Ty)>> = f
            .params
            .iter()
            .map(|p| f.locals.get(p.local.0 as usize).map(|d| (p.pass, &d.ty)))
            .collect();
        let states = match self {
            Self::State => 1,
            Self::Step => 2,
        };
        let Some([of @ .., (Pass::Value, Ty::Bool), (Pass::RefMut, bits)]) = params.as_deref()
        else {
            return false;
        };
        !f.sink
            && f.ret == Ty::Int(Int::U32)
            && of.len() == states
            && of.iter().all(|(pass, t)| state(*pass, t))
            && array(bits, out)
    }
}

/// Validate that a lowered liveness pass has both atom entry points and well-formed tables
pub fn lowered_liveness_tables(live: &Live) -> Result<LiveMeta, String> {
    if LiveEntry::ALL.iter().any(|entry| entry.of(live).is_none()) {
        return Err("the liveness pass lacks an atom entry point".into());
    }
    live.meta()
}

/// The `live` module's tables (`crates/lir/src/rust_emit/runner.rs` `live`), as the liveness
/// kernels read them; [`crate::ir::Live`] serializes as this
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct LiveMeta {
    /// Atoms over one state, then atoms over a step `s -> t`
    pub state_atoms: u32,
    pub step_atoms: u32,
    /// Labels of the state atoms, then the step atoms
    pub atom_names: Vec<String>,
    /// The SPECIFICATION's fairness constraints
    pub fair: Vec<Fair>,
    /// Property conjuncts checked on the initial states: (property, state atom)
    pub init: Vec<(String, u32)>,
    /// `[][A]_v` property conjuncts checked on every step Next generates: (property, step atom)
    pub action: Vec<(String, u32)>,
    /// One tableau per liveness check
    pub checks: Vec<Check>,
    /// TLC's liveness solutions (`OrderOfSolution[]`), in evaluation order
    pub solutions: Vec<Solution>,
    /// Under a VIEW, the state atoms the tableaux read, which TLC tests on each successor as
    /// Next generates it (`live_tableau`); empty otherwise
    #[serde(default)]
    pub tableau_atoms: Vec<u32>,
    /// Per-check safety-temporal accepting sink node index (`u32::MAX` for none), parallel to
    /// [`Self::checks`]; empty when no check has a safety sink or on older generated models
    #[serde(default)]
    pub safety_sinks: Vec<u32>,
}

/// One TLC liveness solution: its `checkAction` entries (`atom << 1 | step`), its `checkState`
/// state atoms, and its particle-tableau nodes (the first `init_nodes` initial), each an
/// ordered list of state literals `atom << 1 | positive`
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Solution {
    pub action: Vec<u32>,
    pub state: Vec<u32>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
}

/// `WF_v(A)` or `SF_v(A)`: the state atom `ENABLED <<A>>_v` and the step atom `<<A>>_v`
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Fair {
    pub strong: bool,
    pub enabled: u32,
    pub step: u32,
}

/// One liveness check: the property, its tableau's nodes and acceptance sets (lists of node
/// indices)
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Check {
    pub property: String,
    pub nodes: Vec<Node>,
    pub accept: Vec<Vec<u32>>,
}

/// A tableau node: whether a behavior may start in it, its literals
/// (`atom << 2 | step << 1 | positive`) and its successors
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Node {
    pub init: bool,
    pub lits: Vec<u32>,
    pub succ: Vec<u32>,
}

/// An atom of the liveness pass, by its index among those of its kind
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Atom {
    /// Over one state
    State(u32),
    /// Over a step `s -> t`
    Step(u32),
}

impl Atom {
    fn new(index: u32, step: bool) -> Self {
        if step {
            Self::Step(index)
        } else {
            Self::State(index)
        }
    }
}

/// An atom and the value a tableau node requires of it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Literal {
    pub atom: Atom,
    pub positive: bool,
}

impl Node {
    /// The node's literals, decoded
    pub fn literals(&self) -> impl Iterator<Item = Literal> {
        self.lits.iter().map(|&l| Literal {
            atom: Atom::new(l >> 2, l & 2 != 0),
            positive: l & 1 != 0,
        })
    }
}

impl Solution {
    /// The `checkAction` atoms, decoded
    pub fn actions(&self) -> impl Iterator<Item = Atom> {
        self.action.iter().map(|&a| Atom::new(a >> 1, a & 1 != 0))
    }

    /// The literals of one of [`Self::nodes`], decoded
    pub fn literals(node: &[u32]) -> impl Iterator<Item = Literal> {
        node.iter().map(|&l| Literal {
            atom: Atom::State(l >> 1),
            positive: l & 1 != 0,
        })
    }

    /// Whether a node of `nodes` reads state atom `a`
    fn reads(nodes: &[Vec<u32>], a: u32) -> bool {
        nodes
            .iter()
            .flat_map(|nd| Self::literals(nd))
            .any(|l| l.atom == Atom::State(a))
    }

    /// Whether expanding a state tests state atom `a`, in `checkAction` or `checkState`
    fn expands(&self, a: u32) -> bool {
        self.state.contains(&a) || self.actions().any(|x| x == Atom::State(a))
    }
}

impl LiveMeta {
    /// Whether the PROPERTIES need TLC's liveness checker, not only checks on the initial
    /// states and on each step
    pub fn checks_temporal(&self) -> bool {
        !self.checks.is_empty() || !self.solutions.is_empty() || !self.fair.is_empty()
    }

    /// Whether a finite behavior can violate one of the PROPERTIES, which TLC then reports from
    /// the search itself, at the first such state. With fairness it checks cycles alone
    pub fn has_safety_temporal(&self) -> bool {
        self.fair.is_empty() && self.safety_sinks.iter().any(|&s| s != u32::MAX)
    }

    /// u64 words of state atom bits per state, one at least
    pub fn state_words(&self) -> usize {
        (self.state_atoms as usize).div_ceil(64).max(1)
    }

    /// u64 words of step atom bits per edge, one at least
    pub fn step_words(&self) -> usize {
        (self.step_atoms as usize).div_ceil(64).max(1)
    }

    /// [`Self::solutions`] as TLC's check order reads them
    pub fn ordered_solutions(&self) -> impl Iterator<Item = live::Solution<'_, Vec<u32>>> {
        self.solutions.iter().map(|s| live::Solution {
            action: &s.action,
            state: &s.state,
            init_nodes: s.init_nodes,
            nodes: &s.nodes,
        })
    }

    /// When TLC first evaluates the state atom of `code`, as [`live::atom_at`] says
    pub fn atom_at(&self, code: u32, initial: bool, bit: impl Fn(u32) -> bool) -> Option<AtomAt> {
        live::atom_at(self.ordered_solutions(), &self.init, code, initial, bit)
    }

    /// Whether every index in the tables is in range: a name per atom, fairness and property
    /// atoms of their kind, and literals, successors and acceptance sets within their check.
    /// The model ABI passes the atom names without a length, so a host reads exactly
    /// `state_atoms + step_atoms` of them
    pub fn check(&self) -> Result<(), String> {
        let (sa, ea) = (self.state_atoms, self.step_atoms);
        let names = self.atom_names.len();
        if Some(names) != (sa as usize).checked_add(ea as usize) {
            return Err(format!(
                "{names} atom names for {sa} state and {ea} step atoms"
            ));
        }
        let atom = |atom: Atom, what: &str| {
            let (kind, a, n) = match atom {
                Atom::State(a) => ("state", a, sa),
                Atom::Step(a) => ("step", a, ea),
            };
            if a < n {
                Ok(())
            } else {
                Err(format!("{what} names {kind} atom {a} of {n}"))
            }
        };
        for f in &self.fair {
            atom(Atom::State(f.enabled), "a fairness constraint")?;
            atom(Atom::Step(f.step), "a fairness constraint")?;
        }
        for (p, a) in &self.init {
            atom(Atom::State(*a), p)?;
        }
        for (p, a) in &self.action {
            atom(Atom::Step(*a), p)?;
        }
        for c in &self.checks {
            let n = c.nodes.len();
            let node = |q: &u32| {
                if (*q as usize) < n {
                    Ok(())
                } else {
                    Err(format!("{} names node {q} of {n}", c.property))
                }
            };
            for nd in &c.nodes {
                for literal in nd.literals() {
                    atom(literal.atom, &c.property)?;
                }
                nd.succ.iter().try_for_each(node)?;
            }
            c.accept.iter().flatten().try_for_each(node)?;
        }
        if !self.safety_sinks.is_empty() {
            if self.safety_sinks.len() != self.checks.len() {
                return Err(format!(
                    "{} safety_sinks for {} checks",
                    self.safety_sinks.len(),
                    self.checks.len()
                ));
            }
            for (k, &sink) in self.safety_sinks.iter().enumerate() {
                if sink != u32::MAX {
                    let nodes = &self.checks[k].nodes;
                    if (sink as usize) >= nodes.len() {
                        return Err(format!(
                            "{} safety_sink {sink} past {} nodes",
                            self.checks[k].property,
                            nodes.len()
                        ));
                    }
                    let nd = &nodes[sink as usize];
                    if !nd.lits.is_empty() || nd.succ != [sink] {
                        return Err(format!(
                            "{} safety_sink node {sink} is not a literal-free self-loop",
                            self.checks[k].property
                        ));
                    }
                    if !self.checks[k].accept.iter().all(|acc| acc.contains(&sink)) {
                        return Err(format!(
                            "{} safety_sink node {sink} is not accepting",
                            self.checks[k].property
                        ));
                    }
                    if nodes
                        .iter()
                        .flat_map(Node::literals)
                        .any(|l| matches!(l.atom, Atom::Step(_)))
                    {
                        return Err(format!(
                            "{} safety_sink tableau contains a step literal",
                            self.checks[k].property
                        ));
                    }
                }
            }
        }
        for &a in &self.tableau_atoms {
            atom(Atom::State(a), "the tableaux's atoms")?;
        }
        for (k, s) in self.solutions.iter().enumerate() {
            let what = format!("solution {k}");
            for a in s.actions() {
                atom(a, &what)?;
            }
            for &a in &s.state {
                atom(Atom::State(a), &what)?;
            }
            if s.init_nodes > s.nodes.len() {
                return Err(format!(
                    "{what} names {} initial nodes of {}",
                    s.init_nodes,
                    s.nodes.len()
                ));
            }
            for literal in s.nodes.iter().flat_map(|nd| Solution::literals(nd)) {
                atom(literal.atom, &what)?;
            }
        }
        Ok(())
    }

    /// Whether state atom `code - 1` (from a live function's 1-based error code) is only
    /// evaluated on an initial state in `LiveCheck.addInitState` (never in an expansion-time
    /// check or non-initial tableau node)
    pub fn only_found_on_init(&self, code: u32) -> bool {
        let Some(a) = code.checked_sub(1) else {
            return false;
        };
        let init_nodes = |s: &Solution| s.init_nodes.min(s.nodes.len());
        let in_init_tab = self
            .solutions
            .iter()
            .any(|s| Solution::reads(&s.nodes[..init_nodes(s)], a));
        let in_expanded = self
            .solutions
            .iter()
            .any(|s| s.expands(a) || Solution::reads(&s.nodes[init_nodes(s)..], a));
        in_init_tab && !in_expanded
    }

    /// Whether state atom `code - 1` (from a live function's 1-based error code) is only
    /// evaluated in a tableau on non-initial states (never as an expansion-time `checkAction`
    /// or `checkState` atom), so a GPU recording error on admission is unambiguous
    pub fn only_found_on_admission(&self, code: u32) -> bool {
        let Some(a) = code.checked_sub(1) else {
            return false;
        };
        let in_tab = self.solutions.iter().any(|s| Solution::reads(&s.nodes, a));
        let in_expanded = self.solutions.iter().any(|s| s.expands(a));
        in_tab && !in_expanded
    }

    /// The label of state atom `code - 1` (`base` 0) or step atom `code - 1` (`base`
    /// `state_atoms`), from a live function's 1-based error code
    pub fn atom_name(&self, base: u32, code: u32) -> &str {
        (base + code)
            .checked_sub(1)
            .and_then(|i| self.atom_names.get(i as usize))
            .map_or("?", String::as_str)
    }

    /// The error evaluating state atom `code - 1` (`base` 0) or step atom `code - 1` (`base`
    /// `state_atoms`) raised, in `phase`
    pub fn atom_error(&self, base: u32, code: u32, phase: AtomPhase) -> AtomError {
        AtomError {
            atom: self.atom_name(base, code).to_string(),
            phase,
        }
    }

    /// Checks [`LiveMeta::init`] in cfg order against `bits` and `live_state`'s 1-based error
    /// `err` (0 when every atom evaluated). Relies on `live_state` evaluating state atoms in
    /// ascending index order and stopping at the first error `err`, so an atom `a` was
    /// evaluated iff `err == 0 || a + 1 < err`
    pub fn check_init_props(&self, bits: &[u64], err: u32) -> InitPropCheck {
        warpspec_abi::check_init_props(&self.init, bits, err)
    }
}
