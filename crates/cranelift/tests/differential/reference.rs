//! Compiled beside the generated model by the differential test

mod model;
mod walk;

use model::{Params, State, live, trace};
use walk::{At, Reach, Row, Start};

impl model::Sink for Row {
    const PRUNED: bool = true;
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

fn probe(s: &[u64], at: At) -> Option<Row> {
    assert!(at != At::Flipped, "a handle flipped at random names no value");
    let init = at == At::Init;
    let s: &State = s.try_into().unwrap();
    let mut row = Row {
        hash: model::fingerprint(s),
        invariant: model::invariants_hold(s, &Params),
        ..Row::default()
    };
    row.count = model::successors(s, &Params, &mut row);
    trace::successors(s, |k, t| row.trace.push((k, t.to_vec())));
    trace::overflows(s, false, |k, fault, site, it| {
        row.fault
            .get_or_insert_with(|| (k, fault, site, it.to_vec()));
    });
    if live::ON {
        let mut bits = vec![0; live::STATE_ATOMS.div_ceil(64).max(1)];
        row.atoms.push((live::state(s, init, &mut bits), bits));
        for t in &row.states {
            let mut bits = vec![0; live::STEP_ATOMS.div_ceil(64).max(1)];
            row.atoms.push((
                live::step(s, t.as_slice().try_into().unwrap(), true, &mut bits),
                bits,
            ));
        }
    }
    Some(row)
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
