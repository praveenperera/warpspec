use super::*;

const KEYS: [Top; 7] = [
    Top::Int,
    Top::Str,
    Top::Bool,
    Top::Model(None),
    Top::Model(Some('a')),
    Top::Set,
    Top::Fcn,
];

#[test]
fn one_tuple_key_and_grouped_keys_bind_apart() {
    use Bound::{Names, Pattern};
    let single = Binder::of(&[Names(1)]);
    let pattern = Binder::of(&[Pattern(2)]);
    let grouped = Binder::of(&[Names(2)]);
    assert_eq!(single, Binder::Single);
    assert_eq!(pattern, Binder::Pattern { names: 2 });
    assert_eq!(grouped, Binder::Grouped { keys: 2 });
    // `x \in S, <<y, z>> \in T` has two keys, the second a tuple
    assert_eq!(
        Binder::of(&[Names(1), Pattern(2)]),
        Binder::Grouped { keys: 2 }
    );
    // a pattern of one name is no single key
    assert_eq!(Binder::of(&[Pattern(1)]), Binder::Pattern { names: 1 });

    // f[<<1, 2>>]
    assert_eq!(single.meet(Some(2)), Meeting::Whole);
    assert_eq!(pattern.meet(Some(2)), Meeting::Parts);
    assert_eq!(grouped.meet(Some(2)), Meeting::Parts);
    // f[1]
    assert_eq!(single.meet(None), Meeting::Whole);
    assert_eq!(pattern.meet(None), Meeting::NotTuple);
    assert_eq!(grouped.meet(None), Meeting::NotTuple);
    // f[<<1, 2, 3>>]
    assert_eq!(pattern.meet(Some(3)), Meeting::Outside);
    assert_eq!(grouped.meet(Some(3)), Meeting::Uncertain);
    assert_eq!(grouped.meet(Some(1)), Meeting::Uncertain);

    assert!(single.keeps_domain() && pattern.keeps_domain() && !grouped.keeps_domain());
}

#[test]
fn receivers_reject_a_key_by_kind_before_any_lookup() {
    for key in KEYS {
        let int = key == Top::Int;
        let string = key == Top::Str;
        assert_eq!(
            FcnKind::Tuple.refuses(key),
            (!int).then_some(KeyRefusal::TupleIndex)
        );
        assert_eq!(
            FcnKind::IntervalFcn.refuses(key),
            (!int).then_some(KeyRefusal::IntervalArgument)
        );
        assert_eq!(
            FcnKind::Record.refuses(key),
            (!string).then_some(KeyRefusal::RecordField)
        );
        assert_eq!(FcnKind::DomainFcn.refuses(key), None);
    }
    assert_eq!(Access::Apply.outside(), Outside::Fault);
    assert_eq!(Access::Except.outside(), Outside::Unchanged);
}

/// Each `false` is a pair of specs TLC ran to different ends, such as
/// `[<<0, 0>> EXCEPT ![m] = 1]` (exit 75) and `[[i \in {1, 2} |-> 0] EXCEPT ![m] = 1]` (exit 0)
#[test]
fn equal_graphs_part_on_keys_only_some_classes_refuse() {
    let agree = |domain: GraphDomain| KEYS.map(|key| domain.agree_at(key));
    //                                     Int    Str    Bool   m      a_1    Set    Fcn
    let integers = [true, true, true, false, true, true, true];
    assert_eq!(agree(GraphDomain::Sequence), integers);
    assert_eq!(agree(GraphDomain::Integers), integers);
    assert_eq!(agree(GraphDomain::Fields), integers);
    // with no key to compare, a function on a listed set leaves every key outside it
    let empty = [true, false, false, false, false, false, false];
    assert_eq!(agree(GraphDomain::Empty), empty);
    assert_eq!(agree(GraphDomain::Listed), [true; 7]);
}

#[test]
fn an_empty_function_keeps_its_class() {
    assert_eq!(FcnKind::Record.domain_read(), DomainRead::Copied);
    assert!(FcnKind::Record.converts_to_record());
    let kinds = GraphDomain::Empty.kinds();
    let records: Vec<_> = kinds.iter().map(|k| k.converts_to_record()).collect();
    let reads: Vec<_> = kinds.iter().map(|k| k.domain_read()).collect();
    assert_eq!(
        kinds,
        [FcnKind::Tuple, FcnKind::IntervalFcn, FcnKind::DomainFcn]
    );
    assert_eq!(records, [true, false, true]);
    assert_eq!(
        reads,
        [
            DomainRead::Interval,
            DomainRead::Interval,
            DomainRead::Sorted
        ]
    );
}

/// Integer keys as held, recording what a lookup does with them
struct Trace<'a> {
    keys: &'a [i32],
    arg: i32,
    visits: usize,
    compared: Vec<usize>,
    equaled: Vec<usize>,
}

impl Keys for Trace<'_> {
    type Error = String;

    fn visit(&mut self) -> Result<(), String> {
        self.visits += 1;
        Ok(())
    }

    fn equals(&mut self, i: usize) -> Result<bool, String> {
        self.equaled.push(i);
        match self.keys[i] {
            i32::MIN => Err(format!("key {i} does not compare")),
            k => Ok(k == self.arg),
        }
    }

    fn compare(&mut self, i: usize) -> Result<Ordering, String> {
        self.compared.push(i);
        Ok(self.keys[i].cmp(&self.arg))
    }
}

fn look(
    strategy: LookupStrategy,
    keys: &[i32],
    arg: i32,
) -> (Result<Option<usize>, String>, Trace<'_>) {
    let mut trace = Trace {
        keys,
        arg,
        visits: 0,
        compared: Vec::new(),
        equaled: Vec::new(),
    };
    (strategy.find(keys.len(), &mut trace), trace)
}

#[test]
fn a_normalized_domain_is_searched_from_thirty_two_keys() {
    use DomainOrder::{Failed, Insertion, Normalized, Unchecked};
    let of = LookupStrategy::of;
    for order in [Normalized, Unchecked] {
        assert_eq!(of(31, order), LookupStrategy::Linear);
        assert_eq!(of(32, order), LookupStrategy::Binary);
    }
    for order in [Insertion, Failed] {
        assert_eq!(of(33, order), LookupStrategy::Linear);
    }

    let keys: Vec<i32> = (0..32).collect();
    let (found, trace) = look(LookupStrategy::Binary, &keys, 7);
    assert_eq!(found, Ok(Some(7)));
    // Arrays.binarySearch over 0..=31
    assert_eq!(trace.compared, [15, 7]);
    assert_eq!((trace.equaled, trace.visits), (vec![7], 2));
    let (found, trace) = look(LookupStrategy::Binary, &keys, 99);
    assert_eq!((found, trace.equaled.len()), (Ok(None), 0));
    assert_eq!(trace.compared, [15, 23, 27, 29, 30, 31]);
}

#[test]
fn a_linear_lookup_stops_at_the_first_equal_key_or_fault() {
    let keys = [4, 2, 4, i32::MIN];
    let (found, trace) = look(LookupStrategy::Linear, &keys, 4);
    assert_eq!((found, trace.equaled), (Ok(Some(0)), vec![0]));
    let (found, trace) = look(LookupStrategy::Linear, &keys, 9);
    assert_eq!(found, Err("key 3 does not compare".into()));
    assert_eq!((trace.visits, trace.compared.len()), (4, 0));
    assert_eq!(look(LookupStrategy::Linear, &[], 1).0, Ok(None));
    assert_eq!(look(LookupStrategy::Binary, &[], 1).0, Ok(None));
}

#[test]
fn only_membership_and_operands_leave_a_set_as_written() {
    assert_eq!(
        SetUse::ALL.map(SetUse::sorts),
        [false, false, true, true, true, true]
    );
}
