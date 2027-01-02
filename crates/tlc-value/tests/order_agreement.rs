//! The runtime hash tells apart values that are equal but that TLC would treat differently
use warpspec_tlc_value::{Budget, Dom, Interner, Items, Value};

const B: Budget<'static> = Budget::TLC32_TEST;

#[test]
fn runtime_hash_distinguishes_equal_receivers_and_snapshots() {
    use std::hash::{DefaultHasher, Hasher};
    use warpspec_tlc_value::{DomainOrder, RecordForm};
    fn digest(x: &Value) -> u64 {
        let mut h = DefaultHasher::new();
        x.hash_runtime_identity(&mut h);
        h.finish()
    }
    let apart = |x: &Value, y: &Value| {
        assert_eq!(x, y);
        assert_ne!(digest(x), digest(y));
        assert_ne!(
            digest(&Value::tuple(Items::small(vec![x.clone()]))),
            digest(&Value::tuple(Items::small(vec![y.clone()])))
        );
    };
    let zero = Value::Int(0);
    let fields = Items::small(vec![(Interner::default().atom("a"), zero.clone())]);
    let record = Value::Rec(fields.clone(), RecordForm::Record);
    apart(&record, &Value::Rec(fields, RecordForm::Function));
    let seq = |d| Value::Seq(Items::small(vec![zero.clone(), zero.clone()]), d);
    let tuple = seq(Dom::Tuple);
    apart(&tuple, &seq(Dom::Interval));
    apart(&tuple, &seq(Dom::Listed));
    apart(&seq(Dom::Interval), &seq(Dom::Listed));
    let entries = vec![(record, zero.clone()), (tuple, zero)];
    // no sort has met the keys yet, which TLC cannot compare with the record first
    let good = Value::Fun(Items::small(entries.clone()), Dom::Listed);
    let bad = Value::insertion_function(entries.clone(), B).unwrap();
    assert_eq!(bad.fcn_spec().unwrap().order, DomainOrder::Failed);
    apart(&good, &bad);
    let again = Value::Fun(Items::small(entries), Dom::Listed);
    assert_eq!(digest(&good), digest(&again));
    let snapshot = |keys: [i64; 2]| {
        Value::insertion_function(keys.map(|i| (Value::Int(i), Value::Bool(true))).to_vec(), B)
            .unwrap()
    };
    apart(&snapshot([3, 4]), &snapshot([4, 3]));
}
