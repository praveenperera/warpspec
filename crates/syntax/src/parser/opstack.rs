//! SANY's `OperatorStack`: a stack of stacks of expressions and operator occurrences, reduced
//! by comparing precedence ranges, with SANY's errors where ranges overlap

use std::rc::Rc;

use crate::ast::{Expr, ExprKind, Ident};
use crate::diag::{Phase, Range};
use crate::ops::{self, Operator};

use super::{PResult, ParseError, span};

/// An operator occurrence on the stack
#[derive(Clone, Debug)]
pub struct OpOcc {
    pub op: &'static Operator,
    pub symbol: Ident,
    /// For function application `[`: the bracketed arguments and the closing bracket
    pub fcn_args: Option<(Vec<Expr>, Range)>,
}

#[derive(Clone, Debug)]
pub enum Elem {
    Expr(Expr),
    Op(OpOcc),
}

impl Elem {
    fn op(&self) -> Option<&'static Operator> {
        match self {
            Elem::Op(occ) => Some(occ.op),
            Elem::Expr(_) => None,
        }
    }

    fn range(&self) -> Range {
        match self {
            Elem::Expr(expr) => expr.range,
            Elem::Op(occ) => occ.symbol.range,
        }
    }
}

#[derive(Default)]
pub struct OpStack {
    stacks: Vec<Vec<Elem>>,
}

fn err<T>(range: Range, message: String) -> PResult<T> {
    Err(ParseError {
        range: Some(range),
        message,
        phase: Phase::Parse,
    })
}

fn same(a: &'static Operator, b: &'static Operator) -> bool {
    std::ptr::eq(a, b)
}

impl OpStack {
    pub fn new_stack(&mut self) {
        self.stacks.push(Vec::new());
    }

    pub fn pop_stack(&mut self) {
        self.stacks.pop();
    }

    fn top(&mut self) -> &mut Vec<Elem> {
        self.stacks.last_mut().expect("an open operator stack")
    }

    pub fn size(&self) -> usize {
        self.stacks.last().map_or(0, Vec::len)
    }

    pub fn push(&mut self, elem: Elem) {
        self.top().push(elem);
    }

    /// The top element of the current stack
    pub fn top_elem(&self) -> Option<&Elem> {
        self.stacks.last().and_then(|stack| stack.last())
    }

    pub fn pop_top(&mut self) -> Option<Elem> {
        self.top().pop()
    }

    /// SANY's `preInEmptyTop`: the current stack is empty or ends in a prefix or infix
    /// operator, so a bullet here starts a junction list
    pub fn pre_in_empty_top(&self) -> bool {
        match self.stacks.last() {
            None => true,
            Some(stack) => match stack.last() {
                None => true,
                Some(elem) => elem.op().is_some_and(|op| op.is_prefix() || op.is_infix()),
            },
        }
    }

    fn reduce_infix(&mut self, op: &'static Operator) {
        let top = self.top();
        let n = top.len() - 1;
        if n < 3 {
            return;
        }
        let right = top.remove(n - 1);
        let op_elem = top.remove(n - 2);
        let left = std::mem::replace(&mut top[n - 3], Elem::Expr(placeholder()));
        let (Elem::Expr(left), Elem::Op(occ), Elem::Expr(right)) = (left, op_elem, right) else {
            unreachable!("infix reduction over a malformed stack");
        };
        let range = span(left.range, right.range);
        let kind = if op.is_nfix() {
            match left.kind {
                ExprKind::Times(mut parts) => {
                    parts.push(right);
                    ExprKind::Times(parts)
                }
                other => ExprKind::Times(vec![
                    Expr {
                        kind: other,
                        range: left.range,
                    },
                    right,
                ]),
            }
        } else {
            ExprKind::Infix(occ.symbol, Box::new(left), Box::new(right))
        };
        top[n - 3] = Elem::Expr(Expr { kind, range });
    }

    fn reduce_prefix(&mut self) {
        let top = self.top();
        let n = top.len() - 1;
        if n < 2 {
            return;
        }
        let operand = top.remove(n - 1);
        let op_elem = std::mem::replace(&mut top[n - 2], Elem::Expr(placeholder()));
        let (Elem::Op(occ), Elem::Expr(operand)) = (op_elem, operand) else {
            unreachable!("prefix reduction over a malformed stack");
        };
        let mut symbol = occ.symbol;
        // `-` reduced as a prefix operator is unary minus
        if occ.op.is_infix() {
            symbol.name = Rc::from("-.");
        }
        let range = span(symbol.range, operand.range);
        top[n - 2] = Elem::Expr(Expr {
            kind: ExprKind::Prefix(symbol, Box::new(operand)),
            range,
        });
    }

    fn reduce_postfix(&mut self) {
        let top = self.top();
        let n = top.len() - 1;
        if n < 2 {
            return;
        }
        let op_elem = top.remove(n - 1);
        let operand = std::mem::replace(&mut top[n - 2], Elem::Expr(placeholder()));
        let (Elem::Op(occ), Elem::Expr(operand)) = (op_elem, operand) else {
            unreachable!("postfix reduction over a malformed stack");
        };
        let expr = match occ.fcn_args {
            Some((args, close)) => Expr {
                range: span(operand.range, close),
                kind: ExprKind::FcnAppl(Box::new(operand), args),
            },
            None => Expr {
                range: span(operand.range, occ.symbol.range),
                kind: ExprKind::Postfix(occ.symbol, Box::new(operand)),
            },
        };
        top[n - 2] = Elem::Expr(expr);
    }

    /// SANY's `reduceStack`
    pub fn reduce(&mut self) -> PResult<()> {
        loop {
            let top = self.stacks.last().expect("an open operator stack");
            let n = top.len() - 1;
            let tm0 = &top[n];
            let Some(o_r) = tm0.op() else { break };
            let at = tm0.range();
            if o_r.is_postfix() {
                if n == 0 {
                    return err(
                        at,
                        format!("encountered postfix op {} on empty stack", o_r.name),
                    );
                }
                let tm1 = &top[n - 1];
                if let Some(o_l) = tm1.op() {
                    if o_l.is_infix() || o_l.is_prefix() {
                        return err(
                            at,
                            format!(
                                "encountered postfix op {} following prefix or infix op {}",
                                o_r.name, o_l.name
                            ),
                        );
                    }
                    self.reduce_postfix();
                } else if n > 1 {
                    let tm2 = &top[n - 2];
                    if let Some(o_l) = tm2.op() {
                        if Operator::succ(o_l, o_r) {
                            if o_l.is_infix() {
                                self.reduce_infix(o_l);
                            } else {
                                self.reduce_prefix();
                            }
                        } else if !Operator::prec(o_l, o_r) {
                            return err(
                                at,
                                format!(
                                    "precedence conflict between ops {} and {}",
                                    o_l.name, o_r.name
                                ),
                            );
                        } else {
                            break;
                        }
                    } else {
                        return err(
                            tm1.range(),
                            "two expressions follow each other without any intervening operator"
                                .to_owned(),
                        );
                    }
                } else {
                    break;
                }
            } else if o_r.is_prefix() {
                if n == 0 {
                    break;
                }
                let tm1 = &top[n - 1];
                match tm1.op() {
                    Some(o_l) if o_l.is_postfix() => {
                        return err(
                            at,
                            format!(
                                "encountered prefix op {} following postfix op {}",
                                o_r.name, o_l.name
                            ),
                        );
                    }
                    Some(_) => break,
                    None => {
                        return err(
                            at,
                            format!("encountered prefix op {} following an expression", o_r.name),
                        );
                    }
                }
            } else if n == 0 {
                if ops::mixfix(o_r).is_none() {
                    return err(
                        at,
                        format!("encountered infix op {} on empty stack", o_r.name),
                    );
                }
                break;
            } else {
                let tm1 = &top[n - 1];
                if let Some(o_l) = tm1.op() {
                    if o_l.is_infix() || o_l.is_prefix() {
                        match ops::mixfix(o_r) {
                            None => {
                                let message = if same(o_r, &ops::VOID) {
                                    format!(
                                        "missing expression following prefix or infix op {}",
                                        o_l.name
                                    )
                                } else {
                                    format!(
                                        "encountered infix op {} following prefix or infix op {}",
                                        o_r.name, o_l.name
                                    )
                                };
                                return err(tm1.range(), message);
                            }
                            Some(mix_r) => {
                                if Operator::succ(o_l, mix_r)
                                    || (same(o_l, mix_r) && o_l.assoc_left())
                                {
                                    return err(
                                        tm1.range(),
                                        format!(
                                            "precedence conflict between ops {} and {}",
                                            o_l.name, mix_r.name
                                        ),
                                    );
                                }
                            }
                        }
                    } else {
                        self.reduce_postfix();
                    }
                } else if n > 1 {
                    let tm2 = &top[n - 2];
                    let Some(mut o_l) = tm2.op() else {
                        return err(
                            tm1.range(),
                            "two expressions follow each other without any intervening operator"
                                .to_owned(),
                        );
                    };
                    if let Some(mix_l) = ops::mixfix(o_l)
                        && (n == 2 || top[n - 3].op().is_some())
                    {
                        o_l = mix_l;
                    }
                    if Operator::succ(o_l, o_r) || (same(o_l, o_r) && o_l.assoc_left()) {
                        if o_l.is_infix() {
                            self.reduce_infix(o_l);
                        } else if o_l.is_prefix() {
                            self.reduce_prefix();
                        } else {
                            let message = if same(o_r, &ops::VOID) {
                                "missing operator or separator".to_owned()
                            } else {
                                format!(
                                    "illegal combination of operators {} and {}",
                                    o_l.name, o_r.name
                                )
                            };
                            return err(tm2.range(), message);
                        }
                    } else if !Operator::prec(o_l, o_r) {
                        return err(
                            tm2.range(),
                            format!(
                                "precedence conflict between ops {} and {}",
                                o_l.name, o_r.name
                            ),
                        );
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if n == self.size() - 1 {
                break;
            }
        }
        Ok(())
    }

    /// SANY's `finalReduce`: reduces everything and returns the one expression left
    pub fn final_reduce(&mut self, at: Range) -> PResult<Expr> {
        self.push(Elem::Op(OpOcc {
            op: &ops::VOID,
            symbol: Ident {
                name: Rc::from("$$_void"),
                range: at,
            },
            fcn_args: None,
        }));
        self.reduce()?;
        let top = self.top();
        if top.len() == 2
            && let Elem::Expr(expr) = top.swap_remove(0)
        {
            return Ok(expr);
        }
        let range = top.first().map_or(at, Elem::range);
        err(range, "couldn't properly parse expression".to_owned())
    }

    /// SANY's `reduceRecord`: applies `.field` to the top expression
    pub fn reduce_record(&mut self, dot: Range, field: Ident) -> PResult<()> {
        if self.size() == 0 {
            return err(dot, "`.` has no left hand side".to_owned());
        }
        let index = self.size() - 1;
        let is_op = self.top()[index].op();
        if let Some(op) = is_op {
            let below_is_expr = index > 0 && self.top()[index - 1].op().is_none();
            if op.is_postfix() && below_is_expr {
                // SANY pads the stack so reducePostfix sees the operator one below the top
                self.top().push(Elem::Expr(placeholder()));
                self.reduce_postfix();
                self.top().pop();
            } else {
                return err(dot, "`.` follows an operator".to_owned());
            }
        }
        let index = self.size() - 1;
        let Elem::Expr(left) = std::mem::replace(&mut self.top()[index], Elem::Expr(placeholder()))
        else {
            return err(dot, "`.` follows an operator".to_owned());
        };
        let range = span(left.range, field.range);
        self.top()[index] = Elem::Expr(Expr {
            kind: ExprKind::Select(Box::new(left), field),
            range,
        });
        Ok(())
    }
}

fn placeholder() -> Expr {
    Expr {
        kind: ExprKind::Tuple(Vec::new()),
        range: Range {
            begin_line: 0,
            begin_col: 0,
            end_line: 0,
            end_col: 0,
        },
    }
}
