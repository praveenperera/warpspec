use super::{Allocation, ValueVec};

#[kani::proof]
fn append_growth() {
    let capacity: u64 = kani::any();
    let count: u64 = kani::any();
    let bound: u64 = kani::any();
    kani::assume(count <= capacity);
    let allocation = if kani::any() {
        Allocation::Preallocated(capacity)
    } else {
        Allocation::Growing
    };
    let start = allocation.start();
    let initial = match allocation {
        Allocation::Preallocated(_) => capacity,
        Allocation::Growing => 10,
    };
    assert!(start.count == 0 && start.capacity == initial);
    kani::assume(capacity >= initial);
    let current = ValueVec { count, capacity };
    let result = current.append(bound);
    let next = count as u128 + 1;
    let space = capacity as u128;
    let max = bound as u128;
    let fits = next <= space || next <= max;
    assert!(result.is_some() == fits);
    assert!(result.is_some() == (next <= current.limit(bound) as u128));
    assert!(crate::value_vec_limit(bound) as u128 == max.max(10));
    if let Some(after) = result {
        let expected = if next <= space {
            space
        } else {
            (2 * space).min(2_147_483_639).max(next).min(max)
        };
        assert!(after.count() as u128 == next);
        assert!(after.capacity as u128 == expected);
        assert!(after.count <= after.capacity);
        assert!(after.limit(bound) == current.limit(bound));
    }
    kani::cover!(bound == 0 && count < capacity && result.is_some());
    kani::cover!(bound == 1 && capacity == 0 && result.is_some());
    kani::cover!(bound == 10 && capacity == 10 && result.is_none());
    kani::cover!(capacity > bound && count == capacity && result.is_none());
    kani::cover!(count == u64::MAX && bound == u64::MAX && result.is_none());
    kani::cover!(count == u64::MAX - 1 && capacity == count && result.is_some());
}

#[kani::proof]
#[kani::unwind(13)]
fn literal_vs_growing() {
    let mut literal = Some(Allocation::Preallocated(11).start());
    let mut growing = Some(Allocation::Growing.start());
    let mut i = 0;
    while i < 10 {
        i += 1;
        literal = literal.and_then(|v| v.append(10));
        growing = growing.and_then(|v| v.append(10));
    }
    assert!(growing.is_some_and(|v| v.count() == 10));
    let fits = literal
        .and_then(|v| v.append(10))
        .is_some_and(|v| v.count() == 11);
    let stopped = growing.and_then(|v| v.append(10)).is_none();
    assert!(fits && stopped);
    kani::cover!(fits && stopped);
}
