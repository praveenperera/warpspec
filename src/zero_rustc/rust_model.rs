mod driver {
    use super::search::{End, Event, Model, search};
    use super::{Sink, State, invariants_hold, successors};
    struct Rust;
    struct Output<'a>(&'a mut Vec<Event>);
    impl Sink for Output<'_> {
        fn generated(&mut self) {
            self.0.push(Event::Generated)
        }
        fn emit(&mut self, s: &State) {
            self.0.push(Event::Kept(s.to_vec()))
        }
        fn overflow(&mut self) {
            self.0.push(Event::Fault)
        }
        fn pruned(&mut self, c: u32) {
            self.0.push(Event::Pruned(c))
        }
    }
    impl Model for Rust {
        fn invariant(&self, s: &[u64]) -> u32 {
            invariants_hold(s.try_into().unwrap())
        }
        fn expand(&self, s: &[u64], e: &mut Vec<Event>) -> u32 {
            successors(s.try_into().unwrap(), &mut Output(e))
        }
    }
    pub fn run(init: &[u64], words: usize, generated: u64, deadlock: bool, keep_seen: bool) {
        let r = search(&Rust, init, words, generated, deadlock);
        let (kind, code) = match r.end {
            End::Passed => ("passed", 0),
            End::Invariant(c) => ("invariant", c),
            End::Pruned(c) => ("pruned", c),
            End::Deadlock => ("deadlock", 0),
            End::Fault => ("fault", 0),
        };
        println!(
            "{} {} {} {} {} {} {}",
            r.generated,
            r.states.len(),
            r.depth,
            r.initial,
            r.widest,
            kind,
            code
        );
        if keep_seen && r.end == End::Passed {
            for (s, _) in &r.states {
                for word in s {
                    print!("{word} ")
                }
                println!();
            }
        }
        let mut last = r.last;
        while let Some(i) = last {
            let (s, p) = &r.states[i];
            for word in s {
                print!("{word} ")
            }
            println!();
            last = *p;
        }
    }
}
