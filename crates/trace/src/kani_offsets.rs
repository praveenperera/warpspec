use super::*;
use warpspec_abi::{self as abi, BuildOutcome as Kind, trace_recovery::BuildOutcome as Event};

#[derive(Clone, Copy)]
struct Input {
    kind: Kind,
    count: u32,
    code: u32,
    site: u64,
}

impl Input {
    fn any() -> Self {
        Self {
            kind: Kind::from_bits(kani::any()),
            count: kani::any::<u32>() % 3,
            code: kani::any(),
            site: kani::any(),
        }
    }

    fn packed(self) -> abi::DecodedBuild {
        abi::decode_build(abi::pack_build(self.kind, self.count))
    }

    // serial oracle uses the input before packing, with check failure taking precedence
    fn serial(self) -> Option<(u32, Event)> {
        let event = match self.kind {
            Kind::Disabled => return None,
            Kind::Overflow => Event::Failed {
                fault: self.code,
                site: self.site,
            },
            _ if self.count == 0 => Event::Fork,
            Kind::Constrained => Event::Pruned { code: self.code },
            Kind::Intermediate => Event::Intermediate,
            Kind::Built => Event::Kept,
        };
        Some((self.count.max(1), event))
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn ordered_sequence() {
    let inputs = [Input::any(), Input::any(), Input::any()];
    let mut counts = [0; 2];
    for (i, b) in inputs.iter().enumerate() {
        counts[i / 2] = abi::saturating_copies_add(counts[i / 2], b.packed().copies);
    }
    let offsets = OrderedOffsets::new(&counts, usize::MAX).unwrap();
    let starts = offsets.starts();
    let mut serial = 0;
    for parent in 0..2 {
        let mut at = starts[parent] as usize;
        assert!(at == serial);
        for slot in 2 * parent..(2 * parent + 2).min(3) {
            let b = inputs[slot];
            let Some((copies, expected)) = b.serial() else {
                assert!(b.packed().copies == 0);
                continue;
            };
            let decoded = b.packed();
            assert!(copies == decoded.copies);
            for copy in 0..decoded.copies {
                let event = match decoded.outcome {
                    Kind::Disabled => unreachable!(),
                    Kind::Overflow => Event::Failed {
                        fault: b.code,
                        site: decoded.overflow_site(b.site),
                    },
                    _ if decoded.fork_overflow => Event::Fork,
                    Kind::Intermediate => Event::Intermediate,
                    Kind::Built => Event::Kept,
                    Kind::Constrained => Event::Pruned { code: b.code },
                };
                let (tag, code, site) = event.operands();
                assert!(Event::of_event(tag, code, site) == Some(expected));
                assert!(at == serial + copy as usize);
                assert!(
                    at >= starts[parent] as usize
                        && at < offsets.ends()[parent]
                        && at < offsets.total()
                );
                at += 1;
            }
            serial += copies as usize;
        }
        assert!(at == offsets.ends()[parent] && at == serial);
    }
    assert!(serial == offsets.total());
    kani::cover!(counts[0] == 0 && counts[1] == 2);
    kani::cover!(serial == 6);
    kani::cover!(
        inputs[0].kind == Kind::Built && inputs[0].count == 0 && inputs[1].kind == Kind::Overflow
    );
    kani::cover!(
        inputs[1].kind == Kind::Constrained && inputs[1].count == 2 && inputs[1].code != 0
    );
}

#[kani::proof]
#[kani::unwind(3)]
fn saturation() {
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    let sum = u64::from(a) + u64::from(b);
    let result = OrderedOffsets::new(&[1, abi::saturating_copies_add(a, b)], usize::MAX);
    if sum >= u64::from(SATURATED) {
        assert!(matches!(result, Err(Saturated { state: 1 })));
    } else {
        assert!(result.unwrap().total() as u64 == 1 + sum);
    }
    kani::cover!(sum == u64::from(SATURATED));
    kani::cover!(sum > u64::from(SATURATED));
}

#[kani::proof]
#[kani::unwind(3)]
fn split_rows() {
    let offsets = OrderedOffsets::new(&[1, 1], 2).unwrap();
    let record = |slot| Build {
        slot,
        copy: 0,
        cursor: Vec::new(),
        result: crate::Candidate::Pruned {
            state: Vec::new(),
            code: slot,
        },
    };
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    let rows = offsets.rows(vec![record(a), record(b)]).unwrap();
    assert!(rows.len() == 2 && rows[0].len() == 1 && rows[1].len() == 1);
    assert!(rows[0][0].slot == a && rows[1][0].slot == b);
    kani::cover!(a > b);
}

#[kani::proof]
#[kani::unwind(3)]
fn budget() {
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    kani::assume(a < SATURATED && b < SATURATED);
    let budget: usize = kani::any();
    let offsets = OrderedOffsets::new(&[a, b], budget).unwrap();
    let both = a as usize + b as usize;
    assert!(offsets.ends()[0] == a as usize);
    if both > budget {
        assert!(offsets.ends().len() == 1 && offsets.total() == a as usize);
    } else {
        assert!(offsets.ends().len() == 2 && offsets.total() == both);
    }
    kani::cover!(a as usize > budget);
    kani::cover!(both > u32::MAX as usize && both <= budget);
}
