use super::*;
use warpspec_abi::{self as abi, BuildOutcome as Kind};

#[kani::proof]
#[kani::unwind(4)]
fn cursor_column() {
    let family = usize::from(kani::any::<u8>() % 4);
    let width = cursor_width(family);
    assert!(width == if family == 0 { 1 } else { family });
    let n = usize::from(kani::any::<u8>() % 3) + 1;
    let mut r = OrderedRecords::zeroed(n, 1, width);
    assert!(r.cursor.len() == n * width);
    let i = kani::any::<usize>();
    kani::assume(i < n);
    for j in 0..width {
        r.cursor[i * width + j] = kani::any();
    }
    kani::cover!(width == 3 && i == 2);
}

// the display count pass sees the constrained build once, even when ordered emission
// writes two copies. A fork hides the underlying check in the ordered stream
#[kani::proof]
#[kani::unwind(4)]
fn prune_count() {
    let code: u32 = kani::any();
    let count = 1 + u32::from(kani::any::<bool>());
    let inv = code != 0 && code != abi::PRUNED_TRUNCATED && code & abi::PRUNED_PROPERTY == 0;
    let truncated = code == abi::PRUNED_TRUNCATED;
    let mut c = TraceCounts {
        kids: vec![0],
        generated: vec![count],
        npruned: vec![u32::from(inv)],
        over: vec![if truncated { 0 } else { NO_SLOT }],
        site: vec![if truncated { TRUNCATED_SITE } else { NO_SITE }],
    };
    let build = |copy| Build {
        slot: 0,
        copy,
        cursor: Vec::new(),
        result: Candidate::Pruned {
            state: Vec::new(),
            code,
        },
    };
    let records = [build(0), build(1)];
    let row = &records[..count as usize];
    assert!(c.agrees(0, row, PrunedCodes::CANONICAL));
    c.npruned[0] += 1;
    assert!(!c.agrees(0, row, PrunedCodes::CANONICAL));
    kani::cover!(inv && count == 2);
    kani::cover!(truncated);
    kani::cover!(code == abi::PRUNED_PROPERTY | 1);
}

#[kani::proof]
#[kani::unwind(7)]
fn ordered_record() {
    let kind = Kind::from_bits(kani::any());
    kani::assume(kind != Kind::Disabled);
    let count = u32::from(kani::any::<bool>());
    let site = u64::from(kani::any::<u32>()) + 1;
    let code: u32 = kani::any();
    let b = abi::decode_build(abi::pack_build(kind, count));
    let outcome = match b.outcome {
        Kind::Overflow => Outcome::Failed {
            fault: abi::FAULT_OVERFLOW,
            site: b.overflow_site(site),
        },
        _ if b.fork_overflow => Outcome::Fork,
        Kind::Constrained => Outcome::Pruned { code },
        Kind::Intermediate => Outcome::Intermediate,
        Kind::Built => Outcome::Kept,
        Kind::Disabled => unreachable!(),
    };
    let mut r = OrderedRecords::zeroed(1, 1, 2);
    (r.outcome[0], r.code[0], r.site[0]) = outcome.operands();
    let inv: u32 = kani::any();
    r.inv[0] = inv;
    r.cursor[1] = site;
    let row = r.row(0..1, 1, 2).unwrap();
    assert!(row.len() == 1 && row[0].cursor[1] == site);
    match row[0].result {
        Candidate::Overflow { site: at, .. } => {
            assert!(if kind == Kind::Overflow {
                at == site
            } else {
                count == 0 && at == abi::FORK_SITE
            });
        }
        Candidate::Pruned { code: c, .. } => {
            assert!(kind == Kind::Constrained && count == 1 && c == code);
        }
        Candidate::Intermediate => {
            assert!(kind == Kind::Intermediate && count == 1);
        }
        Candidate::Kept { code: c, .. } => {
            assert!(kind == Kind::Built && count == 1 && c == inv && inv != abi::INV_OVERFLOW);
        }
        Candidate::Trapped(_) => {
            assert!(kind == Kind::Built && count == 1 && inv == abi::INV_OVERFLOW);
        }
        _ => unreachable!(),
    }
    kani::cover!(kind == Kind::Overflow && count == 0);
    kani::cover!(kind == Kind::Constrained && count == 0);
}

#[kani::proof]
#[kani::unwind(3)]
fn first_stop() {
    let site = u64::from(kani::any::<u32>()) + 1;
    let fork = abi::FORK_SITE;
    let first_fork: bool = kani::any();
    let (a, b) = if first_fork {
        (fork, site)
    } else {
        (site, fork)
    };
    let fail = |slot, site| Build {
        slot,
        copy: 0,
        cursor: Vec::new(),
        result: Candidate::Overflow {
            site,
            state: Vec::new(),
            reason: None,
        },
    };
    let row = [fail(0, a), fail(1, b)];
    let kept: bool = kani::any();
    let pruned: bool = kani::any();
    let mut c = TraceCounts {
        kids: vec![kept.into()],
        generated: vec![2],
        npruned: vec![pruned.into()],
        over: vec![0],
        site: vec![a],
    };
    assert!(c.agrees(0, &row, PrunedCodes::CANONICAL) == !(kept && pruned));
    c.site[0] = b;
    assert!(!c.agrees(0, &row, PrunedCodes::CANONICAL));
    kani::cover!(first_fork && kept && !pruned);
    kani::cover!(!first_fork && pruned && !kept);
}

#[kani::proof]
fn column_bytes() {
    let n = kani::any::<u32>();
    let width = kani::any::<u32>();
    let bytes = u128::from(u64::from(n) * u64::from(width)) * 8;
    assert!(column_fits(n as usize, width as usize) == (bytes <= isize::MAX as u128));
    kani::cover!(bytes > u128::from(u64::MAX));
}

#[kani::proof]
#[kani::unwind(4)]
fn row_byte_offsets() {
    let counts: [u32; 2] = kani::any();
    kani::assume(counts[0] != SATURATED && counts[1] != SATURATED);
    let width = 1usize << (kani::any::<u8>() % 33);
    let offsets = OrderedOffsets::new(&counts, usize::MAX).unwrap();
    let starts = offsets.starts();
    let total = u128::from(counts[0]) + u128::from(counts[1]);
    let bytes = total * width as u128 * 8;
    let fits = column_fits(offsets.total(), width);
    assert!(fits == (bytes <= isize::MAX as u128));
    if fits {
        let offset = starts[1] as usize * width * 8;
        let len = counts[1] as usize * width * 8;
        assert!(starts[0] == 0 && starts[1] == u64::from(counts[0]));
        assert!((offset + len) as u128 == bytes);
    }
    kani::cover!(fits && total > u128::from(u32::MAX));
    kani::cover!(!fits && bytes > u128::from(u64::MAX));
}
