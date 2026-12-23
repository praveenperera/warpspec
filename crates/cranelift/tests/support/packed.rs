//! Compiled beside the standalone Rust emitted from the same packed module as the JIT

mod model;
mod walk;

use std::panic::{AssertUnwindSafe, catch_unwind, set_hook};
use std::sync::Once;

use model::State;
use walk::{At, Reach, Row, Start};

impl model::Sink for Row {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn emit(&mut self, s: &State) {
        self.states.push(s.to_vec());
    }
    fn overflow(&mut self) {
        self.overflows += 1;
    }
    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

struct Trace<'a>(&'a State, &'a mut Row);

impl model::TraceSink for Trace<'_> {
    fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool {
        for _ in 0..copies {
            self.1.trace.push((slot, state.to_vec()));
        }
        false
    }

    fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool {
        let code = if check {
            model::trace_fault(self.0, slot, cursor.try_into().unwrap())
        } else {
            model::FAULT_OVERFLOW
        };
        let recorded = if cfg!(family) {
            cursor.to_vec()
        } else {
            Vec::new()
        };
        self.1
            .fault
            .get_or_insert_with(|| (slot, code, site, recorded));
        false
    }

    fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
        unreachable!("the builds-only walk does not run pruned checks")
    }

    fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
        unreachable!("the builds-only walk reports no ordered builds")
    }
}

fn row(s: &[u64], at: At) -> Row {
    let s: &State = s.try_into().unwrap();
    let mut row = Row {
        hash: model::fingerprint(s),
        invariant: model::invariants_hold(s),
        ..Row::default()
    };
    row.count = model::successors(s, &mut row);
    if at != At::Flipped {
        model::traced_builds(s, &mut Trace(s, &mut row));
    }
    row
}

/// The row of a state, none for a flipped one that sends an index out of bounds
fn probe(s: &[u64], at: At) -> Option<Row> {
    match at {
        At::Init | At::Later => Some(row(s, at)),
        At::Flipped => {
            // every panic from here on is one the walk leaves out
            static QUIET: Once = Once::new();
            QUIET.call_once(|| set_hook(Box::new(|_| {})));
            catch_unwind(AssertUnwindSafe(|| row(s, at))).ok()
        }
    }
}

fn main() {
    let reach = Reach::of_arg(&std::env::args().nth(1).expect("a reach"));
    let start = Start {
        states: model::INIT.iter().map(|s| s.to_vec()).collect(),
        generated: model::INIT_GENERATED,
        pruned: model::INIT_PRUNED.to_vec(),
        places: model::INIT_AT.to_vec(),
    };
    print!("{}", walk::walk(start, reach, probe).log);
}
