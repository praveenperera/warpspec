use std::cell::Cell;

use super::{Allocation, Copies, CopyError, SetOp, Target, copy_entries, entries};

const N: usize = 12;

fn bound() -> u64 {
    match kani::any::<u8>() {
        0 => 1,
        1 => 9,
        2 => 10,
        _ => 11,
    }
}

#[derive(Clone, Copy, Default)]
struct List {
    items: [u8; N],
    len: usize,
}

impl List {
    fn any() -> Self {
        let len = kani::any::<u8>() as usize;
        kani::assume(len <= N);
        let items: [u8; N] = kani::any();
        let mut i = 0;
        while i < N {
            kani::assume(items[i] < 3);
            i += 1;
        }
        Self { items, len }
    }

    fn raw(&self) -> &[u8] {
        let slice = self.items.get(..self.len);
        assert!(slice.is_some());
        slice.unwrap_or_default()
    }

    fn members(&self) -> u8 {
        let mut bits = 0;
        let mut i = 0;
        while i < self.len {
            let x = self.items[i];
            i += 1;
            bits |= 1 << x;
        }
        bits
    }

    fn normalized(&self) -> Self {
        let mut out = List::default();
        let bits = self.members();
        let mut x = 0;
        while x < 3 {
            if bits & (1 << x) != 0 {
                out.push(x);
            }
            x += 1;
        }
        out
    }

    fn push(&mut self, x: u8) {
        self.items[self.len] = x;
        self.len += 1;
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stop {
    Body,
    Growth,
}

// One nonzero nibble per evaluation, membership probe or successful append.
fn record(log: &Cell<u128>, event: u8) {
    log.set((log.get() << 4) | event as u128);
}

struct Reference {
    list: List,
    log: u128,
    stop: Result<(), Stop>,
}

impl Reference {
    fn new() -> Self {
        Self {
            list: List::default(),
            log: 0,
            stop: Ok(()),
        }
    }

    fn event(&mut self, code: u8) {
        self.log = 16 * self.log + code as u128;
    }

    fn append(&mut self, x: u8, bound: u64) -> bool {
        if self.list.len >= 10 && self.list.len as u64 >= bound {
            self.stop = Err(Stop::Growth);
            return false;
        }
        self.list.push(x);
        self.event(4 + x);
        true
    }

    fn check(&self, actual: &List, log: u128, stop: Result<(), Stop>) {
        assert!(self.stop == stop);
        assert!(self.log == log);
        assert!(self.list.len == actual.len);
        let mut present = [false; 3];
        let mut i = 0;
        while i < self.list.len {
            let x = self.list.items[i];
            assert!(actual.items[i] == x);
            present[x as usize] = true;
            i += 1;
        }
        let normalized = actual.normalized();
        let mut n = 0;
        let mut x = 0;
        while x < 3 {
            if present[x] {
                assert!(normalized.items[n] as usize == x);
                n += 1;
            }
            x += 1;
        }
        assert!(normalized.len == n);
    }
}

fn collect<const FILTER: bool>() {
    let inputs = List::any();
    let keep: u16 = if FILTER { kani::any() } else { u16::MAX };
    let fault = kani::any::<u8>() as usize;
    let bound = bound();
    let log = Cell::new(0);
    let mut actual = List::default();
    let mut vector = Allocation::Growing.start();
    let mut i = 0;
    let mut evaluate = |x: &u8| {
        record(&log, 1 + x);
        let index = i;
        i += 1;
        if index == fault {
            Err(Stop::Body)
        } else {
            Ok(keep & (1 << index) != 0)
        }
    };
    let mut append = |x: u8| {
        vector = vector.append(bound).ok_or(Stop::Growth)?;
        actual.push(x);
        record(&log, 4 + x);
        Ok(())
    };
    let stop = if FILTER {
        entries::filter(inputs.raw(), evaluate, |x| append(*x))
    } else {
        entries::map(inputs.raw(), |x| evaluate(x).map(|_| *x), append)
    };

    let mut expected = Reference::new();
    let mut j = 0;
    while j < inputs.len {
        let x = inputs.items[j];
        expected.event(1 + x);
        if j == fault {
            expected.stop = Err(Stop::Body);
            break;
        }
        if keep & (1 << j) != 0 && !expected.append(x, bound) {
            break;
        }
        j += 1;
    }
    expected.check(&actual, log.get(), stop);
    kani::cover!(inputs.len == 10 && stop == Ok(()));
    kani::cover!(bound == 10 && stop == Err(Stop::Growth));
    kani::cover!(bound == 10 && actual.len == 10 && stop == Err(Stop::Body));
    kani::cover!(bound == 11 && actual.len == 11 && stop == Ok(()));
}

#[kani::proof]
#[kani::unwind(14)]
fn set_map() {
    collect::<false>();
}

#[kani::proof]
#[kani::unwind(14)]
fn set_filter() {
    collect::<true>();
}

fn presence(list: &List) -> [bool; 3] {
    let mut seen = [false; 3];
    let mut i = 0;
    while i < list.len {
        seen[list.items[i] as usize] = true;
        i += 1;
    }
    seen
}

fn snapshot(source: &List, normalized: bool) -> List {
    if !normalized {
        return *source;
    }
    let mut list = List::default();
    let seen = presence(source);
    let mut x = 0;
    while x < 3 {
        if seen[x] {
            list.push(x as u8);
        }
        x += 1;
    }

    list
}

fn combine(
    op: SetOp,
    left: &List,
    right: &List,
    prior: bool,
    other_prior: bool,
    bound: u64,
    expected: Reference,
) {
    let a = left.normalized();
    let b = right.normalized();
    let receiver = if prior { &a } else { left };
    let left_mask = left.members();
    let right_mask = right.members();
    let log = Cell::new(0);
    let mut actual = List::default();
    let result = copy_entries(
        op,
        receiver.raw(),
        b.raw(),
        bound,
        |&x, target| {
            record(&log, 7 + x);
            let bits = match target {
                Target::Receiver => left_mask,
                Target::Other => right_mask,
            };
            Ok::<_, std::convert::Infallible>(bits & (1 << x) != 0)
        },
        |&x| {
            record(&log, 4 + x);
            actual.push(x);
        },
    );
    let returned = matches!(result, Ok(Copies::Other));
    assert!(returned == (op == SetOp::Union && left.len == 0));
    let stop = match result {
        Ok(_) => Ok(()),
        Err(CopyError::Growth) => Err(Stop::Growth),
        Err(CopyError::Membership(never)) => match never {},
    };
    let held = if other_prior { &b } else { right };
    expected.check(if returned { held } else { &actual }, log.get(), stop);
    kani::cover!(stop.is_ok() && actual.len == 10);
    kani::cover!(stop == Err(Stop::Growth) && bound == 10);
    kani::cover!(prior && left.len == 12 && actual.len > 0 && stop.is_ok());
}

#[kani::proof]
#[kani::unwind(14)]
fn union_entries() {
    let left = List::any();
    let right = List::any();
    let bound = bound();
    let prior = kani::any();
    let other_prior = kani::any();
    let receiver = snapshot(&left, prior);
    let members = snapshot(&right, true);
    kani::assume(receiver.len + members.len <= N);
    let mut expected = Reference::new();
    if left.len == 0 {
        expected.list = snapshot(&right, other_prior);
    } else {
        let mut i = 0;
        while i < receiver.len {
            if !expected.append(receiver.items[i], bound) {
                break;
            }
            i += 1;
        }
        if expected.stop.is_ok() {
            let first = presence(&left);
            let mut i = 0;
            while i < members.len {
                let x = members.items[i];
                expected.event(7 + x);
                if !first[x as usize] && !expected.append(x, bound) {
                    break;
                }
                i += 1;
            }
        }
    }
    kani::cover!(left.len == 0 && expected.list.len == 11 && bound == 10 && expected.stop.is_ok());
    kani::cover!(left.len == 10 && expected.stop == Err(Stop::Growth));
    combine(
        SetOp::Union,
        &left,
        &right,
        prior,
        other_prior,
        bound,
        expected,
    );
}

fn narrow(op: SetOp) {
    let left = List::any();
    let right = List::any();
    let bound = bound();
    let prior = kani::any();
    let receiver = snapshot(&left, prior);
    let other = presence(&right);
    let mut expected = Reference::new();
    let mut i = 0;
    while i < receiver.len {
        let x = receiver.items[i];
        expected.event(7 + x);
        let present = other[x as usize];
        let keep = if op == SetOp::Difference {
            !present
        } else {
            present
        };
        if keep && !expected.append(x, bound) {
            break;
        }
        i += 1;
    }
    combine(op, &left, &right, prior, false, bound, expected);
}

#[kani::proof]
#[kani::unwind(14)]
fn intersection_entries() {
    narrow(SetOp::Intersect);
}

#[kani::proof]
#[kani::unwind(14)]
fn difference_entries() {
    narrow(SetOp::Difference);
}
