//! What a GPU backend's host needs to know about a lowered model besides its code: words
//! per state, Init's states, the invariants' names, how a stopped search reads and the
//! liveness pass the PROPERTIES need. The generator writes it as JSON beside the MSL or CUDA
//! C++ it lowers, and the Metal and CUDA hosts read it back through [`ModelMeta::parse`]

use serde::{Deserialize, Serialize};

/// What the host needs to know about a model besides its code
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ModelMeta {
    /// The model's name, for reports
    pub name: String,
    /// u64 words per state
    pub words: usize,
    /// Init's states that satisfy the CONSTRAINT, `words` words each
    pub init: Vec<u64>,
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    pub check_deadlock: bool,
    /// The cfg's invariants, in the order `invariants_hold` numbers them from 1
    pub invariant_names: Vec<String>,
    /// Flags on an invariant code for an evaluation error, or a value outside the encoding
    pub inv_eval_error: u32,
    pub inv_overflow: u32,
    /// The liveness pass the cfg's PROPERTIES need, or None when they need none. Required, so
    /// metadata that predates it fails to parse unless it goes through [`ModelMeta::parse`]
    // an explicit deserializer, since serde reads a missing Option field as None
    #[serde(deserialize_with = "Option::deserialize")]
    pub liveness: Option<Liveness>,
    /// Whether the cfg has a SYMMETRY, under which Init's states are seeded in order
    pub symmetry: bool,
    /// Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for
    /// several: a host refuses the modes that need one state per fingerprint. Absent when false
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub view: bool,
    /// Whether TLC stops with an error evaluating the VIEW of an initial state once Init's
    /// states before it are checked, as a host must stop too. Absent when false
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub view_init_error: bool,
    /// The widest integer the model's code holds, in bits, which decides whether a compiler
    /// without 128-bit integers can take it; 0 from a generator that predates it, whose
    /// lowerings held nothing wider than the platform's compiler
    #[serde(default)]
    pub int_bits: u32,
    /// For a model that calls the checker's runtime as it runs TLC's `TLCGet`, `TLCSet`,
    /// `Print` or `PrintT`; absent from the metadata of every other model
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub runtime: Option<Runtime>,
    /// The checks TLC makes on the states CONSTRAINT or ACTION_CONSTRAINT prunes, and whether
    /// the lowered code makes them; [`Pruned::None`] for a model without any, and absent then
    #[serde(default, skip_serializing_if = "Pruned::is_none")]
    pub pruned: Pruned,
}

/// The checks a model makes on the states CONSTRAINT or ACTION_CONSTRAINT prunes, as the
/// lowered code has them
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Pruned {
    /// The model has no such checks
    #[default]
    None,
    /// It has them, and the lowered code skips them, so a backend that searches with it would
    /// pass a violation only a pruned state shows: a host refuses it
    Skipped,
    /// The lowered code makes them, reporting each failure to its sink's `pruned`
    Checked(PrunedCodes),
}

impl Pruned {
    pub fn is_none(&self) -> bool {
        matches!(self, Pruned::None)
    }

    /// The codes, for a model whose lowered code checks pruned states
    pub fn codes(&self) -> Option<&PrunedCodes> {
        match self {
            Pruned::Checked(c) => Some(c),
            Pruned::None | Pruned::Skipped => None,
        }
    }
}

/// How the codes of failed checks on pruned states read (host/src/generated.rs `PrunedFail`)
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct PrunedCodes {
    /// Init's states the CONSTRAINT prunes that fail a check, one code each
    pub init: Vec<u32>,
    /// For each of `init`, how many of Init's kept states Init lists before it, as TLC checks
    /// them in Init's order; None where the model does not say
    #[serde(default)]
    pub init_at: Option<Vec<u32>>,
    /// The flag set in the code of a failed PROPERTY conjunct rather than an invariant
    pub property: u32,
    /// The code of a successor whose sequence its slot cut short, 0 when no slot does
    pub truncated: u32,
    /// The words of the family cursor a pruned successor's trace record carries
    #[serde(default = "one")]
    pub cursor_words: usize,
}

fn one() -> usize {
    1
}

/// A failed check on a pruned state, parsed from its nonzero code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedFail {
    /// An `invariants_hold` code
    Invariant(u32),
    /// A PROPERTY conjunct, which only the liveness pass checks
    Property,
    /// A sequence cut short at its capacity, which stops a run as an encoding overflow
    Truncated,
}

impl PrunedCodes {
    /// The failure the nonzero `code` names
    pub fn parse(&self, code: u32) -> PrunedFail {
        if self.truncated != 0 && code == self.truncated {
            PrunedFail::Truncated
        } else if code & self.property == 0 {
            PrunedFail::Invariant(code)
        } else {
            PrunedFail::Property
        }
    }

    /// What Init's pruned states fail, as a search folds them into its first level: error bits
    /// (1 for an invariant, 4 for a sequence cut short) and the lowest invariant code
    pub fn init_failure(&self) -> Stop {
        let mut stop = Stop { err: 0, inv: 0 };
        for &c in &self.init {
            match self.parse(c) {
                PrunedFail::Invariant(c) => {
                    stop.err |= 1;
                    stop.inv = first_failure(stop.inv, c);
                }
                PrunedFail::Truncated => stop.err |= 4,
                PrunedFail::Property => {}
            }
        }
        stop
    }
}

/// The failure of two invariant codes that a run reports: the lowest, 0 being none
pub fn first_failure(a: u32, b: u32) -> u32 {
    match (a, b) {
        (0, x) | (x, 0) => x,
        (a, b) => a.min(b),
    }
}

/// What the runner needs to know of a model that calls the checker's runtime
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Runtime {
    /// The search must run on one worker, as the model writes TLC's registers
    pub one_worker: bool,
}

/// The liveness pass of a model whose PROPERTIES need one
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Liveness {
    /// The `live` module's atoms are in the code as `live_state` and `live_step`
    Lowered(LiveMeta),
    /// The backend cannot run the pass, for the reason given; the CPU checks liveness
    Unsupported(String),
}

/// The `live` module's tables (gen/src/emit.rs `live`), as the liveness kernels read them;
/// [`crate::ir::Live`] serializes as this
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

impl LiveMeta {
    /// u64 words of state atom bits per state, one at least
    pub fn state_words(&self) -> usize {
        (self.state_atoms as usize).div_ceil(64).max(1)
    }

    /// u64 words of step atom bits per edge, one at least
    pub fn step_words(&self) -> usize {
        (self.step_atoms as usize).div_ceil(64).max(1)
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
        let atom = |a: u32, step: bool, what: &str| {
            let n = if step { ea } else { sa };
            if a < n {
                Ok(())
            } else {
                let kind = if step { "step" } else { "state" };
                Err(format!("{what} names {kind} atom {a} of {n}"))
            }
        };
        for f in &self.fair {
            atom(f.enabled, false, "a fairness constraint")?;
            atom(f.step, true, "a fairness constraint")?;
        }
        for (p, a) in &self.init {
            atom(*a, false, p)?;
        }
        for (p, a) in &self.action {
            atom(*a, true, p)?;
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
                for l in &nd.lits {
                    atom(l >> 2, l & 2 != 0, &c.property)?;
                }
                nd.succ.iter().try_for_each(node)?;
            }
            c.accept.iter().flatten().try_for_each(node)?;
        }
        Ok(())
    }

    /// The label of state atom `code - 1` (`base` 0) or step atom `code - 1` (`base`
    /// `state_atoms`), from a live function's 1-based error code
    pub fn atom_name(&self, base: u32, code: u32) -> &str {
        (base + code)
            .checked_sub(1)
            .and_then(|i| self.atom_names.get(i as usize))
            .map_or("?", String::as_str)
    }
}

/// Why a search stopped before exhausting the state space: the kernels' error bits, and the
/// code of the first invariant that failed when one did
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    pub err: u64,
    pub inv: u32,
}

/// The error bit of a search its host stopped after Init's level, Init's own states having
/// passed, because the model's `INIT_ERROR` says the cfg's VIEW fails on the initial state
/// after them, where TLC stops (exit 75). No kernel sets it, and it sits above the bits the
/// kernels and Metal's liveness pass use
pub const ERR_INIT_VIEW: u64 = 1 << 9;

/// What a checker error naming an invariant's evaluation error ends with when an initial
/// state raised it, as host/src/generated.rs `INIT_SUFFIX` says
pub const INIT_SUFFIX: &str = " on an initial state";

/// What the runner says of `ERR_INIT_VIEW`, as host/src/generated.rs `INIT_VIEW_ERROR` does
pub const INIT_VIEW_ERROR: &str = "error evaluating the cfg's VIEW on an initial state";

/// States each of a GPU search's two frontier buffers holds by default, for a narrow state
pub const DEFAULT_FRONTIER: u64 = 1 << 24;

/// A search mode a VIEW breaks, which every backend refuses in the CPU runner's words
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewMode {
    /// `--compact`, and so `--spill`, checks the invariants of states whose view the compact
    /// set already holds
    Compact,
    /// `--simulate` would start walks only from the one initial state kept for each view
    Simulate,
}

impl ViewMode {
    /// Why the mode refuses a model with a VIEW, as host/src/generated.rs says it
    pub fn why(self) -> &'static str {
        match self {
            ViewMode::Compact => {
                "--compact under the cfg's VIEW is not supported: a compact run checks the invariants of states whose view it has already seen, so it can report a violation TLC does not"
            }
            ViewMode::Simulate => {
                "--simulate under the cfg's VIEW is not supported: the model's initial states are deduplicated by view, so a walk could not start from every one"
            }
        }
    }
}

/// The error bit of a failed invariant, whose code `Stop::inv` holds, as every kernel sets it
pub const ERR_INVARIANT: u64 = 1;

impl Stop {
    /// The stop of a search that failed the invariant with `code`
    pub fn invariant(code: u32) -> Self {
        Self {
            err: ERR_INVARIANT,
            inv: code,
        }
    }

    /// The stop of a search that checked Init's states clean and stops where `INIT_ERROR`
    /// says the VIEW of the next initial state fails
    pub fn init_view() -> Self {
        Self {
            err: ERR_INIT_VIEW,
            inv: 0,
        }
    }
}

/// Why a state failed the invariants, from a nonzero `invariants_hold` code
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvFailure {
    Violated(String),
    EvalError(String),
    Overflow(String),
}

impl std::fmt::Display for InvFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Violated(n) => write!(f, "invariant violated: {n}"),
            Self::EvalError(n) => write!(f, "error evaluating invariant {n}"),
            Self::Overflow(n) => write!(f, "encoding overflow in invariant {n}"),
        }
    }
}

impl ModelMeta {
    /// The metadata of the lowered module `module`, named `name` in reports, whose PROPERTIES
    /// need `liveness`
    pub fn new(name: &str, module: &crate::ir::Module, liveness: Option<Liveness>) -> Self {
        let m = &module.meta;
        Self {
            name: name.to_string(),
            words: m.words as usize,
            init: m.init.clone(),
            init_generated: m.init_generated,
            check_deadlock: m.check_deadlock,
            invariant_names: m.invariant_names.clone(),
            inv_eval_error: m.inv_eval_error,
            inv_overflow: m.inv_overflow,
            liveness,
            symmetry: m.symmetry,
            view: m.view,
            view_init_error: m.view_init_error,
            int_bits: module.widest_int(),
            runtime: m.runtime.then_some(Runtime {
                one_worker: m.one_worker,
            }),
            pruned: match (m.pruned_checks, m.pruned_lowered) {
                (false, _) => Pruned::None,
                (true, false) => Pruned::Skipped,
                (true, true) => Pruned::Checked(PrunedCodes {
                    init: m.init_pruned.clone(),
                    init_at: m.init_pruned_at.clone(),
                    property: m.pruned_property,
                    truncated: m.pruned_truncated,
                    cursor_words: crate::traced::cursor_words(module),
                }),
            },
        }
    }

    /// Parses the generator's metadata. A generator older than the liveness lowering writes
    /// `"live": true` where this one writes `liveness`; such a model's liveness counts as not
    /// lowered, so the CPU checks it rather than a GPU passing it unchecked
    pub fn parse(mut json: serde_json::Value) -> Result<Self, serde_json::Error> {
        if let Some(o) = json.as_object_mut()
            && !o.contains_key("liveness")
            && let Some(live) = o.remove("live")
        {
            let liveness = match live.as_bool() {
                Some(false) => serde_json::Value::Null,
                _ => serde_json::json!({
                    "unsupported": "the model was lowered by a generator that predates the GPU liveness pass; update tla-gpu-gen or clear the cache"
                }),
            };
            o.insert("liveness".into(), liveness);
        }
        // a generator that predates the GPU's checks of pruned states wrote whether the model
        // has them, which its lowering skipped
        if let Some(o) = json.as_object_mut()
            && !o.contains_key("pruned")
            && let Some(had) = o.remove("pruned_checks")
            && had.as_bool() == Some(true)
        {
            o.insert("pruned".into(), serde_json::json!("skipped"));
        }
        serde_json::from_value(json)
    }

    /// Whether the cfg's PROPERTIES need the liveness pass
    pub fn live(&self) -> bool {
        self.liveness.is_some()
    }

    pub fn init_states(&self) -> usize {
        self.init.len() / self.words.max(1)
    }

    /// The failure an `invariants_hold` code names, as host/src/generated.rs `InvFailure::parse`
    pub fn inv_failure(&self, code: u32) -> Option<InvFailure> {
        let i = code & !(self.inv_eval_error | self.inv_overflow);
        let name = (i as usize)
            .checked_sub(1)
            .and_then(|i| self.invariant_names.get(i))?
            .clone();
        Some(if code & self.inv_overflow != 0 {
            InvFailure::Overflow(name)
        } else if code & self.inv_eval_error != 0 {
            InvFailure::EvalError(name)
        } else {
            InvFailure::Violated(name)
        })
    }

    /// The states each of a GPU search's two frontier buffers holds when `--frontier` leaves
    /// it free, with `budget` bytes for the two: `DEFAULT_FRONTIER`, halved until two
    /// frontiers of this model's states fit, so a wide state does not ask for more memory than
    /// the GPU has before the search starts, and never fewer than Init's states. A search
    /// whose frontier fills restarts with a bigger one where the backend can
    pub fn default_frontier(&self, budget: u64) -> u64 {
        let state = 8 * self.words.max(1) as u64;
        let mut f = DEFAULT_FRONTIER;
        while f > 1 && f.saturating_mul(2 * state) > budget {
            f /= 2;
        }
        f.max((self.init_states() as u64).next_power_of_two())
    }

    /// Refuses `mode` for a model with a VIEW, with the reason
    pub fn refuse_under_view(&self, mode: ViewMode) -> Result<(), &'static str> {
        if self.view { Err(mode.why()) } else { Ok(()) }
    }

    /// The runner's `checker error: ...` message for a stopped search, worded as the CPU and
    /// CUDA drivers word it (host/src/main.rs `err_message`), so the CLI ranks it the same way
    pub fn stop_message(&self, stop: &Stop) -> String {
        self.stop_message_at(stop, false)
    }

    /// `stop_message` for a search that stopped at Init's level when `initial`: an error
    /// evaluating an invariant there is one TLC raises computing the initial states (exit 75),
    /// which the message ends with [`INIT_SUFFIX`] to say, as the CPU runner's does
    pub fn stop_message_at(&self, stop: &Stop, initial: bool) -> String {
        let inv = match self.inv_failure(stop.inv) {
            Some(f @ InvFailure::EvalError(_)) if initial => format!("{f}{INIT_SUFFIX}"),
            Some(f) => f.to_string(),
            None => "invariant violated".to_string(),
        };
        let names: [(u64, &str); 7] = [
            (ERR_INVARIANT, &inv),
            (2, "frontier full"),
            (4, "encoding overflow"),
            (8, "table full"),
            (16, "deadlock"),
            (32, "compact set full"),
            (ERR_INIT_VIEW, INIT_VIEW_ERROR),
        ];
        let hit: Vec<&str> = names
            .iter()
            .filter(|(b, _)| stop.err & b != 0)
            .map(|(_, s)| *s)
            .collect();
        format!("checker error: {}", hit.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A narrow state takes the default frontier; a wide one halves it until two fit the
    /// budget, never below Init's states
    #[test]
    fn the_default_frontier_fits_the_budget() {
        let mut m = meta();
        let budget = 16 << 30;
        assert_eq!(m.default_frontier(budget), DEFAULT_FRONTIER);
        // 70 words: 2^24 states of 560 bytes, two frontiers, take 18.8 GB
        m.words = 70;
        assert_eq!(m.default_frontier(budget), 1 << 23);
        // 512 words: 4 KiB a state
        m.words = 512;
        assert_eq!(m.default_frontier(budget), 1 << 21);
        assert!(2 * 8 * 512 * m.default_frontier(budget) <= budget);
        // Init's states fit whatever the budget
        m.init = vec![0; 512 * 3];
        assert_eq!(m.default_frontier(0), 4);
    }

    fn meta() -> ModelMeta {
        ModelMeta {
            name: "m".into(),
            words: 1,
            init: vec![0],
            init_generated: 1,
            check_deadlock: true,
            invariant_names: vec!["TypeOK".into(), "Safe".into()],
            inv_eval_error: 1 << 30,
            inv_overflow: 1 << 29,
            liveness: None,
            runtime: None,
            pruned: Pruned::None,
            symmetry: false,
            view: false,
            view_init_error: false,
            int_bits: 64,
        }
    }

    /// Metadata from a generator that predates the liveness lowering never reads as a model
    /// without liveness checks
    #[test]
    fn older_metadata_leaves_liveness_to_the_cpu() {
        let mut json = serde_json::to_value(meta()).expect("serialize");
        let o = json.as_object_mut().expect("an object");
        o.remove("liveness");
        let with = |live: Option<bool>| {
            let mut j = json.clone();
            if let Some(l) = live {
                j["live"] = serde_json::json!(l);
            }
            ModelMeta::parse(j)
        };
        assert!(matches!(
            with(Some(true)).expect("parses").liveness,
            Some(Liveness::Unsupported(_))
        ));
        assert_eq!(with(Some(false)).expect("parses").liveness, None);
        assert!(with(None).is_err());
        assert_eq!(
            ModelMeta::parse(serde_json::to_value(meta()).expect("serialize")).expect("parses"),
            meta()
        );
    }

    /// The model ABI reads `state_atoms + step_atoms` names with no length, and indices
    /// straight into its tables, so tables that disagree are refused before any host sees them
    #[test]
    fn inconsistent_liveness_tables_are_refused() {
        let good = LiveMeta {
            state_atoms: 2,
            step_atoms: 1,
            atom_names: vec!["p".into(), "q".into(), "<<A>>_v".into()],
            fair: vec![Fair {
                strong: false,
                enabled: 1,
                step: 0,
            }],
            init: vec![("Init".into(), 0)],
            action: vec![("Act".into(), 0)],
            checks: vec![Check {
                property: "Live".into(),
                nodes: vec![Node {
                    init: true,
                    lits: vec![1 << 2 | 1, 2],
                    succ: vec![0],
                }],
                accept: vec![vec![0]],
            }],
        };
        assert_eq!(good.check(), Ok(()));
        let bad = |edit: fn(&mut LiveMeta)| {
            let mut l = good.clone();
            edit(&mut l);
            l.check().expect_err("refused")
        };
        assert_eq!(
            bad(|l| {
                l.atom_names.pop();
            }),
            "2 atom names for 2 state and 1 step atoms"
        );
        assert!(bad(|l| l.fair[0].step = 1).contains("step atom 1 of 1"));
        assert!(bad(|l| l.init[0].1 = 2).contains("state atom 2 of 2"));
        assert!(bad(|l| l.checks[0].nodes[0].lits[0] = 1 << 2 | 2).contains("step atom 1"));
        assert!(bad(|l| l.checks[0].nodes[0].succ[0] = 1).contains("node 1 of 1"));
        assert!(bad(|l| l.checks[0].accept[0][0] = 3).contains("node 3 of 1"));
    }

    #[test]
    fn stop_messages_match_the_runner() {
        let m = meta();
        assert_eq!(
            m.stop_message(&Stop { err: 1, inv: 2 }),
            "checker error: invariant violated: Safe"
        );
        assert_eq!(
            m.stop_message(&Stop {
                err: 1 | 16,
                inv: 1 | (1 << 30)
            }),
            "checker error: error evaluating invariant TypeOK, deadlock"
        );
        assert_eq!(
            m.stop_message(&Stop { err: 4, inv: 0 }),
            "checker error: encoding overflow"
        );
        assert_eq!(
            m.stop_message(&Stop {
                err: 1,
                inv: 2 | (1 << 29)
            }),
            "checker error: encoding overflow in invariant Safe"
        );
        // at Init, an evaluation error is one computing the initial states
        let eval = Stop {
            err: 1,
            inv: 1 | (1 << 30),
        };
        assert_eq!(
            m.stop_message_at(&eval, true),
            "checker error: error evaluating invariant TypeOK on an initial state"
        );
        assert_eq!(
            m.stop_message_at(&Stop { err: 1, inv: 2 }, true),
            "checker error: invariant violated: Safe"
        );
    }
}
