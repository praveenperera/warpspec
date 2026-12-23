//! Both executables walk their own graph, including successors beyond a failing check, then
//! the states they met with random bits flipped, which break invariants and encodings

use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

type Fault = (u32, u32, u64, Vec<u64>);

#[derive(Default)]
pub struct Row {
    pub hash: u64,
    pub invariant: u32,
    pub count: u32,
    pub generated: u64,
    pub states: Vec<Vec<u64>>,
    pub overflows: u64,
    pub pruned: Vec<u32>,
    pub trace: Vec<(u32, Vec<u64>)>,
    pub fault: Option<Fault>,
    pub atoms: Vec<(u32, Vec<u64>)>,
}

/// What Init gives a build
pub struct Start {
    /// The states the CONSTRAINT keeps
    pub states: Vec<Vec<u64>>,
    /// The states Init generated, kept or not
    pub generated: u64,
    /// The code of each state the CONSTRAINT prunes that fails a check
    pub pruned: Vec<u32>,
    /// The place in Init's order of each kept state, then of each pruned one
    pub places: Vec<u32>,
}

/// How much of a graph to walk
#[derive(Clone, Copy)]
pub enum Reach {
    /// All of it, which must be small
    Whole,
    /// The first states in breadth-first order, and each again with one to three bits flipped
    Flipped(usize),
}

/// Which state a walk probes
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum At {
    Init,
    Later,
    /// The state may hold no value of the model
    Flipped,
}

/// What a walk found
#[derive(Debug, PartialEq, Eq)]
pub struct Walked {
    /// One line a probe
    pub log: String,
    /// The flipped states a probe answered
    pub flipped: u32,
    /// The flipped states that broke an invariant
    pub broken: u32,
}

/// The line before the flipped states'
pub const FLIPPED: &str = "flipped:\n";

/// The line of a flipped state the probe gave no row for
pub const LEFT_OUT: &str = "left out";

impl Reach {
    /// The argument that names it to the reference executable
    pub fn arg(self) -> String {
        match self {
            Reach::Whole => "whole".into(),
            Reach::Flipped(limit) => limit.to_string(),
        }
    }

    /// The reach an argument names
    #[allow(
        dead_code,
        reason = "the test includes this module for its types and only the runners parse one"
    )]
    pub fn of_arg(arg: &str) -> Self {
        match arg {
            "whole" => Reach::Whole,
            limit => Reach::Flipped(limit.parse().expect("a state limit")),
        }
    }
}

/// Walks the graph `probe` spans from `start`; a probe may give no row for a flipped state only
pub fn walk(
    start: Start,
    reach: Reach,
    mut probe: impl FnMut(&[u64], At) -> Option<Row>,
) -> Walked {
    let Start {
        states,
        mut generated,
        pruned,
        places,
    } = start;
    // a graph with no state compares nothing, unless Init's only failures are pruned states
    assert!(!states.is_empty() || !pruned.is_empty());
    let mut log = format!("generated={generated} pruned={pruned:?} places={places:?}\n");
    let mut queue: VecDeque<_> = states.into_iter().map(|s| (s, 1)).collect();
    let mut seen = HashSet::new();
    let mut met = Vec::new();
    let mut depth = 0;
    let limit = match reach {
        Reach::Whole => usize::MAX,
        Reach::Flipped(limit) => limit,
    };
    while met.len() < limit
        && let Some((s, level)) = queue.pop_front()
    {
        let at = if level == 1 { At::Init } else { At::Later };
        let row = probe(&s, at).expect("a reachable state has a row");
        if !seen.insert(row.hash) {
            continue;
        }
        depth = level;
        generated += row.generated;
        writeln!(log, "{level} {}", line(&s, &row)).unwrap();
        met.push(s);
        queue.extend(row.states.into_iter().map(|t| (t, level + 1)));
    }
    writeln!(log, "{} {generated} {depth}", seen.len()).unwrap();
    let (mut flipped, mut broken) = (0, 0);
    match reach {
        Reach::Whole => assert!(seen.len() <= 512, "a graph this large needs a limit"),
        Reach::Flipped(_) => {
            log.push_str(FLIPPED);
            // a small deterministic generator, so both executables flip the same bits
            let mut rng = 0x9e37_79b9_7f4a_7c15u64;
            let mut next = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            for s in &met {
                for flips in 1..4 {
                    let mut t = s.clone();
                    for _ in 0..flips {
                        let bit = next() as usize % (64 * t.len());
                        t[bit / 64] ^= 1 << (bit % 64);
                    }
                    match probe(&t, At::Flipped) {
                        Some(row) => {
                            flipped += 1;
                            broken += u32::from(row.invariant != 0);
                            writeln!(log, "{}", line(&t, &row)).unwrap();
                        }
                        None => writeln!(log, "{LEFT_OUT}").unwrap(),
                    }
                }
            }
        }
    }
    Walked {
        log,
        flipped,
        broken,
    }
}

fn line(s: &[u64], row: &Row) -> String {
    format!(
        "{s:?} hash={} invariant={} successors={} generated={} states={:?} overflows={} pruned={:?} trace={:?} fault={:?} atoms={:?}",
        row.hash,
        row.invariant,
        row.count,
        row.generated,
        row.states,
        row.overflows,
        row.pruned,
        row.trace,
        row.fault,
        row.atoms
    )
}
