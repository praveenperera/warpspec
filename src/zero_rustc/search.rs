//! Sequential search shared by native code and the standalone Rust model
use std::collections::HashSet;

pub enum Event {
    Generated,
    Kept(Vec<u64>),
    Pruned(u32),
    Fault,
}

pub trait Model {
    fn invariant(&self, state: &[u64]) -> u32;
    fn expand(&self, state: &[u64], events: &mut Vec<Event>) -> u32;
}

#[derive(Debug, PartialEq)]
pub enum End {
    Passed,
    Invariant(u32),
    Pruned(u32),
    Deadlock,
    Fault,
}
#[derive(Debug)]
pub struct Search {
    pub generated: u64,
    pub depth: u64,
    pub queue: u64,
    pub initial: u64,
    pub widest: u64,
    pub states: Vec<(Vec<u64>, Option<usize>)>,
    pub last: Option<usize>,
    pub end: End,
}

pub fn search(
    m: &impl Model,
    init: &[u64],
    words: usize,
    generated: u64,
    deadlock: bool,
) -> Search {
    let mut seen = HashSet::new();
    let mut r = Search {
        generated,
        depth: 1,
        queue: 0,
        initial: 0,
        widest: 0,
        states: vec![],
        last: None,
        end: End::Passed,
    };
    for s in init.chunks_exact(words) {
        if seen.insert(s.to_vec()) {
            r.states.push((s.to_vec(), None));
            r.initial += 1;
            let code = m.invariant(s);
            if code != 0 {
                r.last = Some(r.states.len() - 1);
                r.end = End::Invariant(code);
                return r;
            }
        }
    }
    let mut head = 0;
    let mut events = vec![];
    while head < r.states.len() {
        let tail = r.states.len();
        r.widest = r.widest.max((tail - head) as u64);
        while head < tail {
            r.last = Some(head);
            r.queue = (r.states.len() - head - 1) as u64;
            let n = m.expand(&r.states[head].0, &mut events);
            for ev in events.drain(..) {
                match ev {
                    Event::Generated => r.generated = r.generated.saturating_add(1),
                    Event::Kept(s) => {
                        if !seen.insert(s.clone()) {
                            continue;
                        }
                        let code = m.invariant(&s);
                        r.states.push((s, Some(head)));
                        if code != 0 {
                            r.end = End::Invariant(code);
                            r.last = Some(r.states.len() - 1);
                            r.depth += 1;
                            return r;
                        }
                        r.queue += 1;
                    }
                    Event::Pruned(code) => {
                        if code != 0 {
                            r.depth += u64::from(r.states.len() > tail);
                            r.end = End::Pruned(code);
                            return r;
                        }
                    }
                    Event::Fault => {
                        r.end = End::Fault;
                        return r;
                    }
                }
            }
            if n == 0 && deadlock {
                r.depth += u64::from(r.states.len() > tail);
                r.end = End::Deadlock;
                return r;
            }
            head += 1;
        }
        if tail < r.states.len() {
            r.depth += 1
        }
    }
    r.last = None;
    r
}
