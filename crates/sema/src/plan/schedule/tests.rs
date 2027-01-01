use super::*;

/// Startup keeps an operator's value from its own step on, and never for one it skips
#[test]
fn startup_keeps_a_value_from_its_step() {
    let mut order = StartupStorage(vec![None; 2]);
    order.visit(OpId::from_index(0), 3, true);
    let (a, b) = (OpId::from_index(0), OpId::from_index(1));
    assert!(!order.keeps(a, 2));
    assert!(order.keeps(a, 3));
    assert!(!order.keeps(b, 1_000));
    assert!(order.is_eager(a));
    assert!(!order.is_eager(b));
    assert!(!order.is_eager(OpId::from_index(9)));
}
