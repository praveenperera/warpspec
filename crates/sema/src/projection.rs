//! How a VIEW reads the state, for the engines that evaluate it on the least of a state's
//! SYMMETRY images
//!
//! TLC picks that image by comparing the state variables in the order of SANY's symbol table,
//! which no engine follows. [`ViewProjection::order_independent`] says when the VIEW cannot
//! tell which of the orbit's images it was, so every order gives the same partition

use crate::hir::{Expr, ExprKind, OpDef};

/// A derived read takes precedence even if another coordinate retains the variable
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ViewRead {
    Omitted,
    Direct,
    Derived,
}

/// How a VIEW reads each state variable
#[derive(Debug, Default)]
pub struct ViewProjection {
    reads: Vec<ViewRead>,
    uses_ctx: bool,
}

impl ViewProjection {
    /// Whether the VIEW gives an orbit one value whichever of its images it reads, where
    /// `moved` marks the variables some permutation may change
    pub fn order_independent(&self, moved: &[bool]) -> bool {
        // fixed coordinates never break orbit ties. Moving coordinates must either
        // be invisible or identify the entire orbit without observing its minimum
        let mut visible = None;
        for (i, &moves) in moved.iter().enumerate() {
            if moves {
                let read = self.reads[i];
                if read == ViewRead::Derived || visible.is_some_and(|prev| prev != read) {
                    return false;
                }
                visible = Some(read);
            }
        }
        !self.uses_ctx
    }

    /// How `view` reads each of the program's `vars` variables, through its definitions `ops`
    pub fn analyze(view: &Expr, ops: &[OpDef], vars: usize) -> Self {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Position {
            Coordinate,
            Expression,
        }
        fn walk(
            e: &Expr,
            pos: Position,
            ops: &[OpDef],
            visited: &mut [[bool; 2]],
            out: &mut ViewProjection,
        ) {
            use ExprKind::*;
            use Position::Expression;
            let mut children = Expression;
            match &e.kind {
                Var(i) => {
                    let read = &mut out.reads[i.index()];
                    if pos == Expression {
                        *read = ViewRead::Derived;
                    } else if *read == ViewRead::Omitted {
                        *read = ViewRead::Direct;
                    }
                }
                // SANY rejects duplicate record fields before lowering
                Tuple(_) | Record(_) | Label(_) => children = pos,
                Call(id, _) | OpRef(id) => {
                    let op = &ops[id.index()];
                    let role = if matches!(&e.kind, Call(_, args) if args.is_empty())
                        && op.params.is_empty()
                        && !op.recursive
                    {
                        pos
                    } else {
                        Expression
                    };
                    // a shared definition may occur both as a coordinate and inside a test
                    let slot = role as usize;
                    if !visited[id.index()][slot] {
                        visited[id.index()][slot] = true;
                        walk(&op.body, role, ops, visited, out);
                    }
                }
                Primed(_) | Prime(_) | Unchanged(_) | Enabled(_) => out.uses_ctx = true,
                Builtin(bi, _) => out.uses_ctx |= bi.impure(),
                Lit(..) | Const(..) | EvalError(..) | Unsupported(..) | Local(..) | Fresh(..)
                | CallLocal(..) | Lambda(..) | And(..) | Or(..) | Not(..) | Implies(..)
                | Equiv(..) | Eq(..) | Neq(..) | In(..) | NotIn(..) | If(..) | Case(..)
                | Let(..) | Quant(..) | Choose(..) | SetEnum(..) | SetFilter(..) | SetMap(..)
                | FuncCons(..) | FuncSet(..) | RecordSet(..) | Except(..) | App(..) | Field(..)
                | Product(..) | SquareAct(..) | AngleAct(..) | Compose(..) | Temporal(..) => {}
            }
            e.each_child(&mut |child| walk(child, children, ops, visited, out));
        }
        let mut out = Self {
            reads: vec![ViewRead::Omitted; vars],
            ..Self::default()
        };
        walk(
            view,
            Position::Coordinate,
            ops,
            &mut vec![[false; 2]; ops.len()],
            &mut out,
        );
        out
    }
}

#[cfg(any(test, kani))]
mod partitions {
    use super::*;

    pub const ORDERS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    // Subgroups of S3, indexed by the permutations in ORDERS.
    pub const GROUPS: [u8; 6] = [1, 3, 5, 33, 25, 63];
    pub type State = [usize; 3];

    pub fn projection(n: usize, reads: State, moved: &[bool; 3], uses_ctx: bool) -> ViewProjection {
        let reads = reads[..n]
            .iter()
            .map(|r| [ViewRead::Omitted, ViewRead::Direct, ViewRead::Derived][*r])
            .collect();
        let view = ViewProjection { reads, uses_ctx };
        let uniform = [ViewRead::Direct, ViewRead::Omitted]
            .iter()
            .any(|&kind| (0..n).all(|i| !moved[i] || view.reads[i] == kind));
        assert!(view.order_independent(&moved[..n]) == (!uses_ctx && uniform));
        view
    }

    pub fn key(
        view: &ViewProjection,
        moved: &[bool; 3],
        group: u8,
        order: State,
        derived: State,
        s: State,
    ) -> State {
        let rank = |x: State| (x[order[0]], x[order[1]], x[order[2]]);
        let mut least = s;
        for (j, perm) in ORDERS.iter().enumerate().skip(1) {
            if group & (1 << j) != 0 {
                let mut image = s;
                for i in 0..view.reads.len() {
                    if moved[i] {
                        image[i] = perm[s[i]];
                    }
                }
                if rank(image) < rank(least) {
                    least = image;
                }
            }
        }
        let mut result = [0; 3];
        for (i, read) in view.reads.iter().enumerate() {
            result[i] = match read {
                ViewRead::Omitted => 0,
                ViewRead::Direct => least[i],
                ViewRead::Derived => derived[least[i]],
            };
        }
        result
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::partitions::*;

    fn triple() -> State {
        let s: State = kani::any();
        kani::assume(s[0] < 3 && s[1] < 3 && s[2] < 3);
        s
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn view_partition() {
        let n = kani::any::<usize>() % 4;
        let moved = kani::any();
        let view = projection(n, triple(), &moved, kani::any());
        let accepted = view.order_independent(&moved[..n]);
        kani::cover!(!accepted && !view.uses_ctx);
        kani::cover!(!accepted && view.uses_ctx);
        if accepted {
            let group = GROUPS[kani::any::<usize>() % 6];
            let order = ORDERS[kani::any::<usize>() % 6];
            let (a, b) = (triple(), triple());
            let derived = triple();
            let project = |o, s| key(&view, &moved, group, o, derived, s);
            let left = project(order, a);
            let baseline = project(ORDERS[0], a);
            let same = left == project(order, b);
            assert!(same == (baseline == project(ORDERS[0], b)));
            kani::cover!(n == 0);
            kani::cover!(!same && n == 3 && group == 63);
            kani::cover!(same && left != baseline);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::partitions::*;

    fn triple(i: usize) -> State {
        [i % 3, i / 3 % 3, i / 9]
    }

    #[test]
    fn accepted_views_preserve_every_orbit_partition() {
        for n in 0..=3 {
            let count = 3usize.pow(n as u32);
            for mask in 0..1 << n {
                let moved = [mask & 1 != 0, mask & 2 != 0, mask & 4 != 0];
                for reads in (0..count).map(triple) {
                    projection(n, reads, &moved, true);
                    let view = projection(n, reads, &moved, false);
                    if !view.order_independent(&moved[..n]) {
                        continue;
                    }
                    for derived in [[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [0, 1, 2]] {
                        for group in GROUPS {
                            let keys = |order| {
                                (0..count)
                                    .map(|i| key(&view, &moved, group, order, derived, triple(i)))
                                    .collect::<Vec<_>>()
                            };
                            let baseline = keys(ORDERS[0]);
                            for order in ORDERS {
                                let other = keys(order);
                                for i in 0..count {
                                    for j in 0..i {
                                        assert_eq!(
                                            other[i] == other[j],
                                            baseline[i] == baseline[j]
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
