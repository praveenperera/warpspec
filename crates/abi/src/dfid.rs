//! Iterative deepening over discovery numbers shared by the CPU searches
use std::vec::Vec;

struct Mark {
    depth: usize,
    expanded: u64,
    done: bool,
}

/// The standalone driver carries the concrete state along each edge for its
/// trace. The ordered driver already records states and needs only their IDs
pub struct Traversal<S> {
    bound: u64,
    iteration: u64,
    marks: Vec<Mark>,
    level_start: usize,
    pending: Vec<(usize, S)>,
    path: Vec<S>,
    siblings: usize,
    all_done: bool,
}

impl<S: Copy> Traversal<S> {
    /// Start before the first iteration with a bound in states
    pub fn new(bound: u64) -> Self {
        Self {
            bound,
            iteration: 0,
            marks: Vec::new(),
            level_start: 0,
            pending: Vec::new(),
            path: Vec::new(),
            siblings: 0,
            all_done: true,
        }
    }

    /// Assign the next discovery to the current depth
    pub fn discover(&mut self) -> usize {
        let id = self.marks.len();
        self.marks.push(Mark {
            depth: self.path.len(),
            expanded: 0,
            done: false,
        });
        id
    }

    /// Whether the last iteration discovered no states
    pub fn exhausted(&self) -> bool {
        self.marks.len() == self.level_start
    }

    /// Each iteration discovers one new depth. Stop when it was empty or the
    /// next behavior would exceed the requested number of states
    pub fn next(&mut self, roots: &[S]) -> Option<(usize, S)> {
        loop {
            while let Some((id, state)) = self.pending.pop() {
                let mark = &mut self.marks[id];
                if mark.done || mark.expanded == self.iteration {
                    continue;
                }
                mark.expanded = self.iteration;
                self.path.truncate(mark.depth);
                self.path.push(state);
                self.siblings = self.pending.len();
                self.all_done = true;
                return Some((id, state));
            }
            if self.exhausted() || self.iteration + 1 >= self.bound {
                return None;
            }
            self.iteration += 1;
            self.level_start = self.marks.len();
            self.pending.extend(roots.iter().copied().enumerate().rev());
        }
    }

    /// Record a kept edge in emission order
    pub fn successor(&mut self, id: usize, state: S) {
        let mark = &self.marks[id];
        self.all_done &= mark.done;
        if !mark.done && mark.depth == self.path.len() && (mark.depth as u64) < self.iteration {
            self.pending.push((id, state));
        }
    }

    /// Finalize this parent before selecting another one
    pub fn expanded(&mut self, id: usize) {
        self.pending[self.siblings..].reverse();
        self.marks[id].done = self.all_done;
    }

    /// Current path from a root to the parent
    pub fn path(&self) -> &[S] {
        &self.path
    }
    /// Number of distinct discoveries
    pub fn discoveries(&self) -> usize {
        self.marks.len()
    }
    /// Discoveries before the current iteration
    pub fn level_start(&self) -> usize {
        self.level_start
    }
    /// Current iteration in edges
    pub fn iteration(&self) -> u64 {
        self.iteration
    }
    /// Maximum behavior length in states
    pub fn bound(&self) -> u64 {
        self.bound
    }
}
