//! How a VIEW reads the state, for the engines that evaluate it on the least of a state's
//! SYMMETRY images
//!
//! TLC picks that image by comparing the state variables in the order of SANY's symbol table,
//! which no engine follows. [`ViewProjection::order_independent`] says when the VIEW cannot
//! tell which of the orbit's images it was, so every order gives the same partition

use crate::hir::{BuiltinId, Expr, ExprKind, JavaNative, OpDef};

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
    state_level: bool,
}

impl ViewProjection {
    /// Whether the VIEW reads what the search keeps besides the state, so TLC gives it state
    /// level whatever variables it names
    pub fn reads_search_state(&self) -> bool {
        self.state_level
    }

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
        #[derive(Clone, Copy, Default)]
        enum Visit {
            #[default]
            New,
            Active,
            Done,
        }
        fn walk(
            e: &Expr,
            pos: Position,
            ops: &[OpDef],
            visits: &mut [[Visit; 2]],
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
                    match visits[id.index()][slot] {
                        Visit::Active | Visit::Done => {}
                        Visit::New => {
                            visits[id.index()][slot] = Visit::Active;
                            walk(&op.body, role, ops, visits, out);
                            visits[id.index()][slot] = Visit::Done;
                        }
                    }
                }
                Primed(_) | Prime(_) | Unchanged(_) | Enabled(_) => out.uses_ctx = true,
                Builtin(bi, _) => match bi {
                    BuiltinId::TlcGet | BuiltinId::TlcSet | BuiltinId::Java(JavaNative::Trace) => {
                        out.uses_ctx = true;
                        out.state_level = true;
                    }
                    _ if bi.impure() || matches!(bi, BuiltinId::Java(JavaNative::TlcFp)) => {
                        out.uses_ctx = true;
                    }
                    _ => {}
                },
                Lit(..) | Const(..) | EvalError(..) | Unsupported(..) | Local(..) | Fresh(..)
                | CallLocal(..) | Lambda(..) | And(..) | Or(..) | Not(..) | Implies(..)
                | Equiv(..) | Eq(..) | Neq(..) | In(..) | NotIn(..) | If(..) | Case(..)
                | Let(..) | Quant(..) | Choose(..) | SetEnum(..) | SetFilter(..) | SetMap(..)
                | FuncCons(..) | FuncSet(..) | RecordSet(..) | Except(..) | App(..) | Field(..)
                | Product(..) | SquareAct(..) | AngleAct(..) | Compose(..) | Temporal(..) => {}
            }
            e.each_child(&mut |child| walk(child, children, ops, visits, out));
        }
        let mut out = Self {
            reads: vec![ViewRead::Omitted; vars],
            ..Self::default()
        };
        walk(
            view,
            Position::Coordinate,
            ops,
            &mut vec![[Visit::New; 2]; ops.len()],
            &mut out,
        );
        out
    }
}
