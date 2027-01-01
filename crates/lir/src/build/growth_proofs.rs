//! The typed constructors and reads below use local slots supplied by the harness

use std::marker::PhantomData;

use super::{TypedLocal, TypedVal};
use crate::ir::{Expr, ExprKind, Local};

#[kani::proof]
#[kani::unwind(4)]
fn select_growth() {
    let steps = 3;
    let mut count = 1;
    for i in 0..steps {
        let prior = TypedLocal::<u64> {
            fn_id: 1,
            local: Local(i),
            name: String::new(),
            shared: false,
            _marker: PhantomData,
        };
        let x = std::mem::ManuallyDrop::new(
            TypedVal::lit(kani::any::<bool>())
                .select(prior.get(), prior.get())
                .into_val(),
        );
        let ExprKind::Select(c, left, right) = &x.as_expr().kind else {
            unreachable!()
        };
        assert!(matches!(c.kind, ExprKind::Bool(_)));
        assert!(matches!(left.kind, ExprKind::Local(Local(j)) if j == i));
        assert!(matches!(right.kind, ExprKind::Local(Local(j)) if j == i));
        count += size(x.as_expr());
    }
    kani::cover!(count == 13);
    assert_eq!(count, 1 + 4 * steps);
}

fn size(e: &Expr) -> u32 {
    match &e.kind {
        ExprKind::Select(c, a, b) => 1 + size(c) + size(a) + size(b),
        ExprKind::Bool(_) | ExprKind::Local(_) => 1,
        _ => unreachable!(),
    }
}
