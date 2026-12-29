use super::*;

#[test]
fn growth_charges_only_a_full_vector() {
    for (allocation, bound, accepted) in [
        (Allocation::Growing, 0, 10),
        (Allocation::Growing, 1, 10),
        (Allocation::Growing, 9, 10),
        (Allocation::Growing, 10, 10),
        (Allocation::Growing, 11, 11),
        (Allocation::Preallocated(11), 10, 11),
        (Allocation::Preallocated(0), 1, 1),
    ] {
        let mut v = allocation.start();
        for n in 1..=accepted {
            v = v.append(bound).unwrap();
            assert_eq!(v.count(), n);
        }
        assert_eq!(v.append(bound), None);
    }
}

#[test]
fn growth_clips_doubling_and_never_wraps() {
    let full = |n| ValueVec {
        count: n,
        capacity: n,
    };
    assert_eq!(full(10).append(30).unwrap().capacity, 20);
    assert_eq!(full(10).append(11), Some(full(11)));
    assert_eq!(
        full(1 << 30).append(u64::MAX).unwrap().capacity,
        2_147_483_639
    );
    assert_eq!(full(u64::MAX - 1).append(u64::MAX), Some(full(u64::MAX)));
    assert_eq!(full(u64::MAX).append(u64::MAX), None);
    assert_eq!(full(usize::MAX as u64).append(usize::MAX as u64), None);
}

#[test]
fn body_fault_and_filtered_entries_precede_growth() {
    for (fault, expected) in [(11, "body"), (12, "growth")] {
        let mut effects = Vec::new();
        let mut out = Vec::new();
        let mut vector = Allocation::Growing.start();
        let result = map(
            &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
            |&i| {
                effects.push(i);
                if i == fault { Err("body") } else { Ok(2) }
            },
            |x| {
                vector = vector.append(10).ok_or("growth")?;
                out.push(x);
                Ok(())
            },
        );
        assert_eq!(result, Err(expected));
        assert_eq!(effects, (1..=11).collect::<Vec<_>>());
        assert_eq!(out, [2; 10]);
    }

    let mut vector = Allocation::Growing.start();
    let mut out = Vec::new();
    filter(
        &[2, 0, 2, 1, 1, 0, 1, 1, 2, 1, 2, 2],
        |&x| Ok::<_, &str>(x != 0),
        |&x| {
            vector = vector.append(9).ok_or("growth")?;
            out.push(x);
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(out, [2, 2, 1, 1, 1, 1, 2, 1, 2, 2]);
}
