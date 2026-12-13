//! Both executables walk their own graph, including successors beyond a failing check

use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

type Fault = (u32, Option<u32>, u64, Vec<u64>);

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

pub fn walk(
    init: Vec<Vec<u64>>,
    mut generated: u64,
    mut probe: impl FnMut(&[u64], bool) -> Row,
) -> String {
    let mut queue: VecDeque<_> = init.into_iter().map(|s| (s, 1)).collect();
    let mut seen = HashSet::new();
    let mut depth = 0;
    let mut log = String::new();
    while let Some((s, level)) = queue.pop_front() {
        let row = probe(&s, level == 1);
        if !seen.insert(row.hash) {
            continue;
        }
        assert!(seen.len() <= 512);
        depth = level;
        generated += row.generated;
        writeln!(log, "{level} {s:?} hash={} invariant={} successors={} generated={} states={:?} overflows={} pruned={:?} trace={:?} fault={:?} atoms={:?}", row.hash, row.invariant, row.count, row.generated, row.states, row.overflows, row.pruned, row.trace, row.fault, row.atoms).unwrap();
        queue.extend(row.states.into_iter().map(|t| (t, level + 1)));
    }
    assert!(!seen.is_empty());
    writeln!(log, "{} {generated} {depth}", seen.len()).unwrap();
    log
}
