//! Compiled beside the standalone Rust emitted from the same packed module as the JIT

mod model;
mod walk;

use model::State;
use walk::Row;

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

fn probe(s: &[u64], _: bool) -> Row {
    let s: &State = s.try_into().unwrap();
    let mut row = Row {
        hash: model::fingerprint(s),
        invariant: model::invariants_hold(s),
        ..Row::default()
    };
    row.count = model::successors(s, &mut row);
    model::traced_builds(s, &mut Trace(s, &mut row));
    row
}

fn main() {
    let init = model::INIT.iter().map(|s| s.to_vec()).collect();
    print!("{}", walk::walk(init, model::INIT_GENERATED, probe));
}
