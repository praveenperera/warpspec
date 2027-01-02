//! Places and expressions as C, each operand written once and in evaluation order

use super::R;
use super::dialect::Dialect;
use super::exits::BlockResult;
use super::function::{FnEmitter, SINK};
use super::guard::{Guard, TRAP};
use crate::analysis::{Bounds, Division, Shift, ShiftDirection};
use crate::ir::{Arg, BinOp, Expr, ExprKind, Int, Intrinsic, Pass, Place, SinkCall, Ty, UnOp};

/// A comparison whose operands must be visited field by field
fn composite(t: &Ty) -> bool {
    matches!(t, Ty::Tuple(_) | Ty::Array(_, 0))
        || t.array()
            .is_some_and(|(e, _)| matches!(e, Ty::Array(..) | Ty::Tuple(_)))
}

/// An operand that can have effects or require statements in its evaluation scope
pub(super) fn staged(e: &Expr) -> bool {
    e.has_call()
        || e.any(&|x| match &x.kind {
            ExprKind::Binary(op, l, _) => op.is_cmp() && composite(&l.ty),
            ExprKind::Index(a, _) => x.ty.array().is_some() && const_rooted(a),
            _ => false,
        })
}

fn staged_arg(a: &Arg) -> bool {
    match a {
        Arg::Value(x) => staged(x),
        Arg::Place(p) => p.any(&staged),
    }
}

/// Whether `e` is a side-effect-free constant expression whose value cannot change across
/// subsequent hoisted statements.
fn is_trivial(e: &Expr) -> bool {
    // an array constant expands into a literal that must be built only once
    matches!(e.kind, ExprKind::Int(_) | ExprKind::Bool(_))
        || matches!(e.kind, ExprKind::Const(_)) && e.ty.array().is_none()
}

impl<'a> FnEmitter<'a> {
    /// Index `i` into an array of `n`, checked unless it is a literal in range, and kept in a
    /// local when `need_temp`
    fn index(&mut self, i: &Expr, n: u64, need_temp: bool) -> R<String> {
        if Bounds(n).proven_by(i) {
            // MSL cannot subscript with its 128-bit struct
            return match i.kind {
                ExprKind::Int(k) if wide(&i.ty) => self.d.lit(Int::U64, k),
                _ => self.expr(i),
            };
        }
        let int = i.ty.int().ok_or("an index that is not an integer")?;
        let c = self.expr(i)?;
        let n = self.d.lit(Int::U64, n.into())?;
        let at = self.guarded(Guard::Index(int), &[&c, &n]);
        if !need_temp {
            return Ok(at);
        }
        let tmp = self.fresh("ws_op");
        self.line(&format!("{} {tmp} = {at};", self.d.int(Int::U64)?));
        Ok(tmp)
    }

    /// Evaluates `e`, materializing it into a local temporary when `need_temp` is true and
    /// `e` is not a compile-time trivial constant, so subsequent hoisted block statements
    /// cannot observe or perturb earlier operands.
    pub(super) fn expr_maybe_temp(&mut self, e: &Expr, need_temp: bool) -> R<String> {
        let val = self.expr(e)?;
        if need_temp && !is_trivial(e) {
            let t = self.e.ty(&e.ty)?;
            let tmp = self.fresh("ws_op");
            self.line(&format!("{t} {tmp} = {val};"));
            Ok(tmp)
        } else {
            Ok(val)
        }
    }

    /// Save earlier values before a call can change a later read or vice versa
    fn expr_list(&mut self, xs: &[Expr]) -> R<Vec<String>> {
        let sequence = xs.iter().any(staged);
        xs.iter()
            .enumerate()
            .map(|(k, x)| self.expr_maybe_temp(x, sequence && k + 1 < xs.len()))
            .collect()
    }

    pub(super) fn place(&mut self, p: &Place) -> R<String> {
        self.place_with(p, false)
    }

    fn place_with(&mut self, p: &Place, materialize_indices: bool) -> R<String> {
        Ok(match p {
            Place::Local(l) => self.name(*l)?.to_string(),
            Place::Index(b, i) => {
                let base = self.place_with(b, materialize_indices || staged(i))?;
                let (_, n) = self
                    .f
                    .place_ty(b)
                    .and_then(Ty::array)
                    .ok_or("an index into a non-array")?;
                let idx = self.index(i, n, materialize_indices || i.has_call())?;
                format!("{base}[{idx}]")
            }
            Place::Field(b, j) => format!("{}.f{j}", self.place_with(b, materialize_indices)?),
        })
    }

    /// `code`, of integer type `i`, cast back to `i` when C++ would have promoted it
    fn narrow(&self, i: Option<Int>, code: String) -> R<String> {
        match i {
            Some(i) if i.bits() < 32 => Ok(self.d.cast(self.d.int(i)?, &code)),
            _ => Ok(code),
        }
    }

    /// `l` shifted by `n`, masked to the width as Rust's release builds do
    fn shift(&mut self, shift: Shift, l: &Expr, n: &Expr) -> R<String> {
        let i = shift.int;
        let lc = self.expr_maybe_temp(l, l.has_call() || staged(n))?;
        // a constant amount in range shifts directly, except a signed value left, whose
        // overflow C++ leaves undefined
        let direct = match shift.direction {
            ShiftDirection::Left if i.signed() => None,
            ShiftDirection::Left => shift.unmasked(n).map(|a| ("<<", a)),
            ShiftDirection::Right => shift.unmasked(n).map(|a| (">>", a)),
        };
        if let Some((op, amount)) = direct {
            return self.narrow(Some(i), format!("({lc} {op} {amount})"));
        }
        let u32_ = self.d.int(Int::U32)?;
        let nc = self.expr(n)?;
        let mut amount = if n.ty == Ty::Int(Int::U32) {
            nc
        } else if self.d == Dialect::Msl && wide(&n.ty) {
            self.wide_cast(&n.ty, &Ty::Int(Int::U32), nc)?
        } else {
            self.d.cast(u32_, &nc)
        };
        if i.bits() < 32 {
            // the helpers take a promoted operand, so mask to the narrow width here
            amount = format!("({amount} & {}u)", shift.mask());
        }
        let h = match shift.direction {
            ShiftDirection::Left => "ws_shl",
            ShiftDirection::Right => "ws_shr",
        };
        self.narrow(Some(i), format!("{h}({lc}, {amount})"))
    }

    pub(super) fn expr(&mut self, e: &Expr) -> R<String> {
        let int = e.ty.int();
        Ok(match &e.kind {
            ExprKind::Int(v) => self
                .d
                .lit(int.ok_or("an integer literal of no integer type")?, *v)?,
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Local(l) => self.name(*l)?.to_string(),
            // an array constant is a C array, so a whole one is copied out element by element
            ExprKind::Const(n) if e.ty.array().is_some() => {
                self.const_array(&format!("m_{n}"), &e.ty)?
            }
            ExprKind::Const(n) => format!("m_{n}"),
            ExprKind::Unary(op, x) => {
                let c = self.expr(x)?;
                match op {
                    UnOp::Not => format!("(!{c})"),
                    UnOp::BitNot => self.narrow(int, format!("(~{c})"))?,
                    UnOp::Neg => {
                        let i = int.ok_or("negation of a non-integer")?;
                        if !i.signed() {
                            let zero = self.d.lit(i, 0)?;
                            self.narrow(int, format!("({zero} - {c})"))?
                        } else if self.d == Dialect::Msl && i.bits() < 64 {
                            // MSL's prelude negates longs only
                            let long = self.d.cast("long", &c);
                            self.d.cast(self.d.int(i)?, &format!("ws_wneg({long})"))
                        } else {
                            // an 8- or 16-bit operand promotes to int, whose negation of
                            // MIN does not wrap back
                            self.narrow(int, format!("ws_wneg({c})"))?
                        }
                    }
                }
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e)?,
            ExprKind::Intrinsic(k, args) => self.intrinsic(*k, args, e)?,
            ExprKind::Cast(x) => {
                let c = self.expr(x)?;
                if x.ty == e.ty {
                    c
                } else if self.d == Dialect::Msl && (wide(&x.ty) || wide(&e.ty)) {
                    self.wide_cast(&x.ty, &e.ty, c)?
                } else {
                    let t = self.e.ty(&e.ty)?;
                    self.d.cast(&t, &c)
                }
            }
            ExprKind::Index(a, i) if e.ty.array().is_some() && const_rooted(a) => {
                // the row copy repeats its indices, so evaluate each once
                let c = self.indexed_with(e, true)?;
                self.const_array(&c, &e.ty)?
            }
            ExprKind::Index(a, i) => {
                let base = self.indexed_with(a, staged(i))?;
                let (_, n) = a.ty.array().ok_or("an index into a non-array")?;
                format!("{base}[{}]", self.index(i, n, false)?)
            }
            ExprKind::Field(b, j) => format!("{}.f{j}", self.expr(b)?),
            ExprKind::Call { func, args, sink } => {
                let sequence = args.iter().any(staged_arg);
                let params = self
                    .m
                    .func(func)
                    .map(|f| f.params.as_slice())
                    .unwrap_or(&[]);
                let mut cs = Vec::new();
                for (k, a) in args.iter().enumerate() {
                    let snapshot = sequence && k + 1 < args.len();
                    let pass = params.get(k).map(|p| p.pass).unwrap_or(Pass::Value);
                    cs.push(match a {
                        // `Arg::Value` passed to `Pass::Ref` (`const T&`) must bind to a snapshot
                        // temporary rather than aliasing any lvalue (including `cond ? x : y`)
                        // if another argument mutates it.
                        Arg::Value(x) if pass == Pass::Ref => {
                            let ty = self.e.ty(&x.ty)?;
                            let val = self.expr_maybe_temp(x, snapshot)?;
                            format!("{ty}({val})")
                        }
                        Arg::Value(x) => self.expr_maybe_temp(x, snapshot)?,
                        Arg::Place(p) if pass == Pass::Value && snapshot => {
                            let place = self.place(p)?;
                            let tmp = self.fresh("ws_arg");
                            self.line(&format!("auto {tmp} = {place};"));
                            tmp
                        }
                        Arg::Place(p) => self.place_with(p, snapshot)?,
                    });
                }
                if *sink {
                    if !self.f.sink {
                        return Err(format!("{func}: a sink call from a function without one"));
                    }
                    cs.push(SINK.into());
                }
                cs.extend(self.d.trap_arg());
                format!("m_{func}({})", cs.join(", "))
            }
            // the generator refuses such a model with an InternedHandle blocker before lowering
            ExprKind::Arena(f, _) => {
                return Err(format!(
                    "gm::{} calls the model's interned-value arena, which only the CPU keeps",
                    f.name()
                ));
            }
            // the generator refuses such a model with a CpuOnlyBuiltin blocker before lowering
            ExprKind::Host(f, _) => {
                return Err(format!(
                    "rt::{} calls the checker's runtime, which only the CPU backends provide",
                    f.name()
                ));
            }
            ExprKind::Sink(s) => {
                if !self.f.sink {
                    return Err("a sink call from a function without one".into());
                }
                match s {
                    SinkCall::Generated
                    | SinkCall::Overflow
                    | SinkCall::Emit(_)
                    | SinkCall::Pruned(_) => return Err("a unit value".into()),
                    SinkCall::Initial(_) => {
                        return Err("Init's walk, which only the CPU runs".into());
                    }
                    // these kernels always check pruned successors
                    SinkCall::ChecksPruned => "true".to_string(),
                    SinkCall::Trace(ev) => {
                        let xs = ev
                            .operands()
                            .into_iter()
                            .map(|x| self.expr(x))
                            .collect::<R<Vec<_>>>()?;
                        let call = format!("{SINK}.{}({})", ev.name(), xs.join(", "));
                        match self.d {
                            Dialect::Msl => format!("({TRAP} == 0u && {call})"),
                            Dialect::Cuda => call,
                        }
                    }
                }
            }
            ExprKind::Select(c, x, y) => {
                if staged(x) || staged(y) {
                    if e.ty == Ty::Unit {
                        return Err("a unit value".into());
                    }
                    let cc = self.expr(c)?;
                    let t = self.e.ty(&e.ty)?;
                    let tmp = self.fresh("ws_sel");
                    self.line(&format!("{t} {tmp};"));
                    self.line(&format!("if ({cc}) {{"));
                    self.ind += 1;
                    let xc = self.expr(x)?;
                    self.line(&format!("{tmp} = {xc};"));
                    self.ind -= 1;
                    self.line("} else {");
                    self.ind += 1;
                    let yc = self.expr(y)?;
                    self.line(&format!("{tmp} = {yc};"));
                    self.ind -= 1;
                    self.line("}");
                    tmp
                } else {
                    format!(
                        "({} ? {} : {})",
                        self.expr(c)?,
                        self.expr(x)?,
                        self.expr(y)?
                    )
                }
            }
            ExprKind::Array(parts) => {
                let t = self.e.ty(&e.ty)?;
                let cs = self.expr_list(parts)?;
                self.d.array_lit(&t, &cs)
            }
            ExprKind::Fill(v) => {
                let (et, n) = e.ty.array().ok_or("a fill of a non-array")?;
                let et = self.e.ty(et)?;
                format!("ws_fill<{et}, {}>({})", n.max(1), self.expr(v)?)
            }
            ExprKind::Tuple(parts) => {
                if parts.is_empty() {
                    return Err("a unit value".into());
                }
                let t = self.e.ty(&e.ty)?;
                let cs = self.expr_list(parts)?;
                format!("{t}{{{}}}", cs.join(", "))
            }
            ExprKind::Block { label, body } => {
                if e.ty == Ty::Unit {
                    return Err("a unit value".into());
                }
                let t = self.e.ty(&e.ty)?;
                let tmp = self.fresh("ws_blk");
                self.line(&format!("{t} {tmp};"));
                self.labeled_block(*label, BlockResult::Value(tmp.clone()), body)?;
                tmp
            }
        })
    }

    /// `c`, an integer or bool of type `from`, cast to the integer type `to`
    fn wide_cast(&self, from: &Ty, to: &Ty, c: String) -> R<String> {
        let to = to.int().ok_or("a cast to a non-integer")?;
        self.d.int_cast(from.int().unwrap_or(Int::U64), to, &c)
    }

    /// `a` as the base of an index: an element of an array constant is read from its C array
    /// in place, checking operand order and materializing inner indices before any later hoisted
    /// block runs.
    fn indexed_with(&mut self, a: &Expr, materialize_indices: bool) -> R<String> {
        match &a.kind {
            ExprKind::Const(n) => Ok(format!("m_{n}")),
            ExprKind::Index(b, i) => {
                let base = self.indexed_with(b, materialize_indices || staged(i))?;
                let (_, n) = b.ty.array().ok_or("an index into a non-array")?;
                let idx = self.index(i, n, materialize_indices || i.has_call())?;
                Ok(format!("{base}[{idx}]"))
            }
            ExprKind::Local(_) => self.expr(a),
            ExprKind::Field(b, j) => Ok(format!(
                "{}.f{j}",
                self.indexed_with(b, materialize_indices)?
            )),
            _ => self.expr_maybe_temp(a, materialize_indices || a.has_call()),
        }
    }

    /// The array value of `c`, an array constant's C array or an element of one, of type `t`
    fn const_array(&mut self, c: &str, t: &Ty) -> R<String> {
        let Some((et, n)) = t.array() else {
            return Ok(c.to_string());
        };
        let parts = (0..n)
            .map(|k| self.const_array(&format!("{c}[{k}]"), et))
            .collect::<R<Vec<_>>>()?;
        let ty = self.e.ty(t)?;
        Ok(self.d.array_lit(&ty, &parts))
    }

    /// The first unequal scalar determines the order, including inside an array of tuples
    fn compare_fields(&mut self, ty: &Ty, a: &str, b: &str, cmp: &str) -> R<()> {
        match ty {
            Ty::Tuple(ts) => {
                for (j, t) in ts.iter().enumerate() {
                    self.compare_fields(t, &format!("{a}.f{j}"), &format!("{b}.f{j}"), cmp)?;
                }
            }
            Ty::Array(_, 0) | Ty::Unit => {}
            Ty::Array(t, n) => {
                let i = self.fresh("ws_i");
                let index = self.d.int(Int::U64)?;
                self.line(&format!(
                    "for ({index} {i} = 0; {cmp} == 0 && {i} < {n}; ++{i}) {{"
                ));
                self.ind += 1;
                self.compare_fields(t, &format!("{a}[{i}]"), &format!("{b}[{i}]"), cmp)?;
                self.ind -= 1;
                self.line("}");
            }
            Ty::Bool | Ty::Int(_) => {
                let differ = self.d.unequal(ty, a, b);
                self.line(&format!(
                    "if ({cmp} == 0 && {differ}) {{ {cmp} = {a} < {b} ? -1 : 1; }}"
                ));
            }
        }
        Ok(())
    }

    fn binary(&mut self, op: BinOp, l: &Expr, r: &Expr, e: &Expr) -> R<String> {
        let int = e.ty.int();
        if matches!(op, BinOp::And | BinOp::Or) && staged(r) {
            let lc = self.expr(l)?;
            let tmp = self.fresh("ws_sc");
            self.line(&format!("bool {tmp} = {lc};"));
            let cond = if op == BinOp::And {
                tmp.clone()
            } else {
                format!("(!{tmp})")
            };
            self.line(&format!("if ({cond}) {{"));
            self.ind += 1;
            let rc = self.expr(r)?;
            self.line(&format!("{tmp} = {rc};"));
            self.ind -= 1;
            self.line("}");
            return Ok(tmp);
        }
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let shift = int
                .and_then(|i| Shift::of_binary(op, i))
                .ok_or("a shift of a non-integer")?;
            return self.shift(shift, l, r);
        }
        let fields = op.is_cmp() && composite(&l.ty);
        let lc = self.expr_maybe_temp(l, fields || l.has_call() || staged(r))?;
        let rc = self.expr_maybe_temp(r, fields)?;
        if fields {
            let cmp = self.fresh("ws_cmp");
            self.line(&format!("int {cmp} = 0;"));
            self.compare_fields(&l.ty, &lc, &rc, &cmp)?;
            let test = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Gt => ">",
                BinOp::Le => "<=",
                BinOp::Ge => ">=",
                _ => unreachable!(),
            };
            return Ok(format!("({cmp} {test} 0)"));
        }
        if op.is_cmp() && l.ty.array().is_some() {
            // arrays compare lexicographically, as Rust's do
            return Ok(match op {
                BinOp::Eq => format!("ws_eq({lc}, {rc})"),
                BinOp::Ne => format!("(!ws_eq({lc}, {rc}))"),
                BinOp::Lt => format!("ws_lt({lc}, {rc})"),
                BinOp::Gt => format!("ws_lt({rc}, {lc})"),
                BinOp::Le => format!("(!ws_lt({rc}, {lc}))"),
                _ => format!("(!ws_lt({lc}, {rc}))"),
            });
        }
        if let Some(division) = int.and_then(|i| Division::of_binary(op, i))
            && !division.proven_by(r)
        {
            return Ok(self.guarded(Guard::Divide(division), &[&lc, &rc]));
        }
        match op {
            BinOp::Eq => return Ok(self.d.equal(&l.ty, &lc, &rc)),
            BinOp::Ne => return Ok(self.d.unequal(&l.ty, &lc, &rc)),
            _ => {}
        }
        let signed = int.is_some_and(Int::signed);
        let sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Eq | BinOp::Ne | BinOp::Shl | BinOp::Shr => unreachable!("handled above"),
        };
        Ok(match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if signed => {
                let h = match op {
                    BinOp::Add => "ws_wadd",
                    BinOp::Sub => "ws_wsub",
                    _ => "ws_wmul",
                };
                self.narrow(int, format!("{h}({lc}, {rc})"))?
            }
            // the operands promote to a signed int, which 0xffff * 0xffff overflows, so the
            // product is taken unsigned
            BinOp::Mul if int.is_some_and(|i| i.bits() < 32) => {
                let u = self.d.int(Int::U32)?;
                let (lu, ru) = (self.d.cast(u, &lc), self.d.cast(u, &rc));
                self.narrow(int, format!("({lu} * {ru})"))?
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor if e.ty == Ty::Bool => {
                self.d.cast("bool", &format!("{lc} {sym} {rc}"))
            }
            _ if op.is_cmp() || matches!(op, BinOp::And | BinOp::Or) => {
                format!("({lc} {sym} {rc})")
            }
            _ => self.narrow(int, format!("({lc} {sym} {rc})"))?,
        })
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &[Expr], e: &Expr) -> R<String> {
        let int = e.ty.int();
        if args.len() != k.arity() {
            return Err(format!("{k:?} with {} arguments", args.len()));
        }
        let arg_int = args[0]
            .ty
            .int()
            .ok_or("an integer method of a non-integer")?;
        if let Some(shift) = Shift::of_intrinsic(k, arg_int) {
            return self.shift(shift, &args[0], &args[1]);
        }
        match k {
            Intrinsic::ReverseBits if arg_int.bits() < 32 => {
                // reverse a narrow value's own bits, zero-extended to 32, which leaves them on top
                let x = self.expr(&args[0])?;
                let unsigned = match arg_int.bits() {
                    8 => Int::U8,
                    _ => Int::U16,
                };
                let wide = self.d.cast(
                    self.d.int(Int::U32)?,
                    &self.d.cast(self.d.int(unsigned)?, &x),
                );
                let bits = arg_int.bits();
                return self.narrow(int, format!("(ws_reverse_bits({wide}) >> {}u)", 32 - bits));
            }
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros
                if arg_int.bits() < 32 =>
            {
                // count a narrow value's own bits, zero-extended to 32
                let x = self.expr(&args[0])?;
                let unsigned = match arg_int.bits() {
                    8 => Int::U8,
                    _ => Int::U16,
                };
                let wide = self.d.cast(
                    self.d.int(Int::U32)?,
                    &self.d.cast(self.d.int(unsigned)?, &x),
                );
                let bits = arg_int.bits();
                return Ok(match k {
                    Intrinsic::CountOnes => format!("ws_count_ones({wide})"),
                    Intrinsic::TrailingZeros => {
                        format!(
                            "{}(ws_trailing_zeros({wide}), {bits}u)",
                            self.d.min_max(false)
                        )
                    }
                    _ => format!("(ws_leading_zeros({wide}) - {}u)", 32 - bits),
                });
            }
            _ => {}
        }
        let cs = self.expr_list(args)?;
        if let Some(division) = Division::of_intrinsic(k, arg_int)
            && !division.proven_by(&args[1])
        {
            return Ok(self.guarded(Guard::Divide(division), &[&cs[0], &cs[1]]));
        }
        let call = |h: &str| format!("{h}({})", cs.join(", "));
        match k {
            Intrinsic::DivEuclid => self.narrow(int, call("ws_div_euclid")),
            Intrinsic::RemEuclid => self.narrow(int, call("ws_rem_euclid")),
            Intrinsic::Min => Ok(call(self.d.min_max(false))),
            Intrinsic::Max => Ok(call(self.d.min_max(true))),
            Intrinsic::Abs => self.narrow(int, call("ws_abs")),
            Intrinsic::CountOnes => Ok(call("ws_count_ones")),
            Intrinsic::TrailingZeros => Ok(call("ws_trailing_zeros")),
            Intrinsic::LeadingZeros => Ok(call("ws_leading_zeros")),
            Intrinsic::ReverseBits => Ok(call("ws_reverse_bits")),
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => unreachable!("handled above"),
        }
    }
}

/// Whether `t` is a 128-bit integer, a struct in MSL
pub(super) fn wide(t: &Ty) -> bool {
    t.int().is_some_and(|i| i.bits() == 128)
}

/// Whether `e` reads a module constant through indices only, which the emitter keeps as a
/// C array
fn const_rooted(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Const(_) => true,
        ExprKind::Index(b, _) => const_rooted(b),
        _ => false,
    }
}
