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

    /// Whether variable `i` is itself a part of what the VIEW gives, so fingerprinting the VIEW
    /// fingerprints the variable's value
    pub fn keeps(&self, i: usize) -> bool {
        self.reads[i] == ViewRead::Direct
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

    pub const ORDERS: [State; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    // Subgroups of S3, indexed by the permutations in ORDERS.
    pub const GROUPS: [u8; 6] = [1, 3, 5, 33, 25, 63];
    pub type State = [u8; 3];

    pub fn projection(n: usize, reads: State, moved: &[bool; 3], uses_ctx: bool) -> ViewProjection {
        let reads = reads[..n]
            .iter()
            .map(|r| [ViewRead::Omitted, ViewRead::Direct, ViewRead::Derived][usize::from(*r)])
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
        let at = |x: State, i: u8| x[usize::from(i)];
        let rank = |x| (at(x, order[0]), at(x, order[1]), at(x, order[2]));
        let mut least = s;
        for (j, perm) in ORDERS.iter().enumerate().skip(1) {
            if group & (1 << j) != 0 {
                let mut image = s;
                for i in 0..view.reads.len() {
                    if moved[i] {
                        image[i] = at(*perm, s[i]);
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
                ViewRead::Derived => at(derived, least[i]),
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

    enum Partition {
        Refused {
            uses_ctx: bool,
        },
        Kept {
            same: bool,
            renamed: bool,
            whole_group: bool,
        },
    }

    /// Checks that an accepted VIEW joins the same two states whichever image is least
    fn partition(n: usize) -> Partition {
        let moved = kani::any();
        let view = projection(n, triple(), &moved, kani::any());
        if !view.order_independent(&moved[..n]) {
            return Partition::Refused {
                uses_ctx: view.uses_ctx,
            };
        }
        let group = GROUPS[kani::any::<usize>() % 6];
        let order = ORDERS[kani::any::<usize>() % 6];
        let (a, b) = (triple(), triple());
        let derived = triple();
        let project = |o, s| key(&view, &moved, group, o, derived, s);
        let left = project(order, a);
        let baseline = project(ORDERS[0], a);
        let same = left == project(order, b);
        assert!(same == (baseline == project(ORDERS[0], b)));
        Partition::Kept {
            same,
            renamed: left != baseline,
            whole_group: group == 63,
        }
    }

    // One harness per variable count keeps the vector's length concrete for the solver.
    #[kani::proof]
    #[kani::unwind(7)]
    fn view_partition_without_variables() {
        let result = partition(0);
        kani::cover!(matches!(result, Partition::Refused { uses_ctx: true }));
        kani::cover!(matches!(result, Partition::Kept { same: true, .. }));
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn view_partition_with_one_variable() {
        let result = partition(1);
        kani::cover!(matches!(result, Partition::Refused { uses_ctx: true }));
        kani::cover!(matches!(result, Partition::Refused { uses_ctx: false }));
        kani::cover!(matches!(
            result,
            Partition::Kept {
                same: false,
                whole_group: true,
                ..
            }
        ));
    }

    fn several_variables(n: usize) {
        let result = partition(n);
        kani::cover!(matches!(result, Partition::Refused { uses_ctx: true }));
        kani::cover!(matches!(result, Partition::Refused { uses_ctx: false }));
        kani::cover!(matches!(
            result,
            Partition::Kept {
                same: false,
                whole_group: true,
                ..
            }
        ));
        kani::cover!(matches!(
            result,
            Partition::Kept {
                same: true,
                renamed: true,
                ..
            }
        ));
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn view_partition_with_two_variables() {
        several_variables(2);
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn view_partition_with_three_variables() {
        several_variables(3);
    }
}

#[cfg(test)]
mod tests {
    use super::partitions::*;

    fn triple(i: u8) -> State {
        [i % 3, i / 3 % 3, i / 9]
    }

    fn assert_same_partition(keys: &[State], baseline: &[State]) {
        for i in 0..keys.len() {
            for j in 0..i {
                assert_eq!(
                    keys[i] == keys[j],
                    baseline[i] == baseline[j],
                    "states {i} and {j}"
                );
            }
        }
    }

    #[test]
    fn accepted_views_preserve_every_orbit_partition() {
        for n in 0..=3 {
            let count = 3u8.pow(n as u32);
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
                                assert_same_partition(&keys(order), &baseline);
                            }
                        }
                    }
                }
            }
        }
    }
}
