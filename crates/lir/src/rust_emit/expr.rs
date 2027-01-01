//! Expressions as Rust, each operand written once and in evaluation order

use std::fmt::Write as _;

use super::R;
use super::borrow::check_call_arg_borrows;
use super::function::{FnEmitter, label_used};
use super::literal::{fmt_int_expr, fmt_ty, rust_str_lit};
use super::pruned::visit_kind_ident;
use super::scope::{BindingKind, Scope};
use crate::analysis::Division;
use crate::ir::{Arg, BinOp, Expr, ExprKind, HostFn, Int, Intrinsic, Pass, SinkCall, Ty, UnOp};
use crate::walk::Node;

impl<'a> FnEmitter<'a> {
    /// Formats `e` as an expression, adding parentheses only when `e` is not postfix-tight.
    pub(super) fn expr_atom(&mut self, e: &Expr) -> R<String> {
        let (code, tight) = self.expr_inner(e)?;
        if tight {
            Ok(code)
        } else {
            Ok(format!("({code})"))
        }
    }

    /// Formats `e` at top level (no redundant outer parentheses).
    pub(super) fn expr(&mut self, e: &Expr) -> R<String> {
        Ok(self.expr_inner(e)?.0)
    }

    /// Formats `e` returning `(code, is_tight)` where `is_tight` is true iff `code` can be used
    /// directly as a method receiver, cast operand, or index base without outer parentheses.
    fn expr_inner(&mut self, e: &Expr) -> R<(String, bool)> {
        Ok(match &e.kind {
            ExprKind::Int(v) => {
                let i = e.ty.int().ok_or("integer literal without integer type")?;
                fmt_int_expr(i, *v)?
            }
            ExprKind::Bool(b) => (b.to_string(), true),
            ExprKind::Local(l) => {
                let name = self.local_name(*l)?;
                match self.local_kind(*l)? {
                    BindingKind::Owned | BindingKind::Mutable => (name.to_string(), true),
                    BindingKind::Ref | BindingKind::RefMut => (format!("*{name}"), false),
                }
            }
            ExprKind::Const(n) => {
                if !self.const_names.contains(n.as_str()) {
                    return Err(format!("unknown constant `{n}`"));
                }
                let path = self.scope.const_path(n);
                if n == "W" && self.w_is_usize {
                    (format!("{path} as u64"), false)
                } else {
                    (path, true)
                }
            }
            ExprKind::Unary(op, x) => {
                let code = match op {
                    UnOp::Not => {
                        if e.ty != Ty::Bool {
                            return Err(format!("UnOp::Not on non-bool {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        format!("!{c}")
                    }
                    UnOp::BitNot => {
                        if e.ty.int().is_none() {
                            return Err(format!("UnOp::BitNot on non-integer {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        format!("!{c}")
                    }
                    UnOp::Neg => {
                        if e.ty.int().is_none() {
                            return Err(format!("UnOp::Neg on non-integer {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        return Ok((format!("{c}.wrapping_neg()"), true));
                    }
                };
                (code, false)
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e)?,
            ExprKind::Intrinsic(k, args) => (self.intrinsic(*k, args)?, true),
            ExprKind::Cast(x) => {
                if x.ty == e.ty {
                    self.expr_inner(x)?
                } else {
                    let to = e.ty.int().ok_or("cast to non-integer type")?;
                    let c = self.expr_atom(x)?;
                    (format!("{c} as {}", to.rust_name()), false)
                }
            }
            ExprKind::Index(a, i) => {
                let base = match &a.kind {
                    // Rust auto-derefs `&[T; N]` / `&mut [T; N]` on indexing without copying.
                    ExprKind::Local(l) => self.local_name(*l)?.to_string(),
                    _ => self.expr_atom(a)?,
                };
                let (_, n) = a.ty.array().ok_or("an index into a non-array")?;
                let idx = self.index(i, n)?;
                (format!("{base}[{idx}]"), true)
            }
            ExprKind::Field(base, j) => {
                let b = match &base.kind {
                    ExprKind::Local(l) => self.local_name(*l)?.to_string(),
                    // Nested tuple field access `(t.0).1` must be parenthesized so Rust does
                    // not lex `.0.1` as a floating-point literal.
                    ExprKind::Field(..) => format!("({})", self.expr(base)?),
                    _ => self.expr_atom(base)?,
                };
                (format!("{b}.{j}"), true)
            }
            ExprKind::Call { func, args, sink } => {
                let Some(passes) = self.fn_passes.get(func.as_str()) else {
                    return Err(format!("call of unknown function `{func}`"));
                };
                if args.len() != passes.len() {
                    return Err(format!(
                        "{func}: expected {} argument(s), found {}",
                        passes.len(),
                        args.len()
                    ));
                }
                // Reject overlapping borrows across call arguments that Rust's borrow checker
                // refuses (e.g. `f(&mut a[0], &mut a[1])`, `f(&a[0], &mut a[1])`, or
                // `f(&mut x, &{ x })` where an earlier `&mut` borrow is still live while a later
                // argument reads or borrows `x`), while permitting disjoint tuple fields
                // (`f(&mut t.0, &mut t.1)` and `f(&mut a[i].0, &mut a[j].1)`).
                if let Err((_, detail)) =
                    check_call_arg_borrows(args, passes, self.fn_passes, &self.ref_aliases)
                {
                    return Err(format!("{func}: {detail}"));
                }
                let mut rendered = Vec::with_capacity(args.len() + usize::from(*sink));
                for (k, (arg, &pass)) in args.iter().zip(passes).enumerate() {
                    rendered.push(match (arg, pass) {
                        (Arg::Value(x), Pass::Value) => self.expr(x)?,
                        (Arg::Value(x), Pass::Ref) => {
                            // Evaluate a snapshot copy into a temporary so passing an `Arg::Value`
                            // by `&T` never borrows the original local across later arguments.
                            let c = self.expr(x)?;
                            format!("&{{ {c} }}")
                        }
                        (Arg::Value(_), Pass::RefMut) => {
                            return Err(format!("{func}: value passed to &mut parameter {k}"));
                        }
                        (Arg::Place(p), Pass::Value) => self.place_lhs(p)?,
                        (Arg::Place(p), Pass::Ref) => self.place_ref(p, false)?,
                        (Arg::Place(p), Pass::RefMut) => self.place_ref(p, true)?,
                    });
                }
                if *sink {
                    if !self.f.sink {
                        return Err(format!("{func}: sink call from function without sink"));
                    }
                    rendered.push(self.sink_param.clone());
                }
                if self.scope.is_trace_callee(func) {
                    rendered.push(self.visit_param.clone());
                }
                let path = self.scope.func_path(func);
                (format!("{path}({})", rendered.join(", ")), true)
            }
            ExprKind::Sink(call) => {
                if !self.f.sink {
                    return Err("sink call from function without sink".into());
                }
                let sp = self.sink_param.clone();
                let code = match call {
                    SinkCall::Generated => format!("{sp}.generated()"),
                    SinkCall::Overflow => format!("{sp}.overflow()"),
                    // an associated const, so a sink without the checks compiles them out
                    SinkCall::ChecksPruned => "S::PRUNED".to_string(),
                    SinkCall::Emit(x) => {
                        let c = self.expr(x)?;
                        if x.has_call() {
                            let t = self.fresh_temp("emit")?;
                            let ty = fmt_ty(&x.ty);
                            format!("{{ let {t}: {ty} = {c}; {sp}.emit(&{t}); }}")
                        } else {
                            format!("{sp}.emit(&{{ {c} }})")
                        }
                    }
                    SinkCall::Initial(x) => {
                        let c = self.expr(x)?;
                        let t = self.fresh_temp("initial")?;
                        let ty = fmt_ty(&x.ty);
                        format!("{{ let {t}: {ty} = {c}; {sp}.initial(&{t}) }}")
                    }
                    // the module guards the whole check on `SinkCall::ChecksPruned`, so
                    // this call reports what that check found
                    SinkCall::Pruned(x) => {
                        let c = self.expr(x)?;
                        if x.has_call() {
                            let t = self.fresh_temp("pruned")?;
                            format!("{{ let {t}: u32 = {c}; {sp}.pruned({t}); }}")
                        } else {
                            format!("{sp}.pruned({c})")
                        }
                    }
                    // each operand into a temporary first, in the event's order; arrays go to
                    // the sink by reference
                    SinkCall::Trace(ev) => {
                        let mut lets = String::new();
                        let mut args = Vec::new();
                        for x in ev.operands() {
                            let c = self.expr(x)?;
                            let t = self.fresh_temp("ev")?;
                            write!(lets, "let {t}: {} = {c}; ", fmt_ty(&x.ty)).unwrap();
                            args.push(if x.ty.array().is_some() {
                                format!("&{t}")
                            } else {
                                t
                            });
                        }
                        format!("{{ {lets}{sp}.{}({}) }}", ev.name(), args.join(", "))
                    }
                };
                (code, true)
            }
            ExprKind::Host(f, args) => {
                if f.is_visit() {
                    self.features.visit_fns.insert(*f);
                    if let Scope::TraceSubmod { strings, .. } = self.scope {
                        (self.emit_trace_visit(*f, args, strings)?, true)
                    } else {
                        let Some(vm) = &self.opts.visit_module else {
                            return Err(format!(
                                "visitor call {} has no visit_module configured",
                                f.name()
                            ));
                        };
                        let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                        let path = self.scope.external_mod(vm);
                        (
                            format!("{path}::{}({})", f.name(), rendered.join(", ")),
                            true,
                        )
                    }
                } else {
                    self.features.host_fns.insert(*f);
                    let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                    let path = self.scope.external_mod(&self.opts.host_module);
                    (
                        format!("{path}::{}({})", f.name(), rendered.join(", ")),
                        true,
                    )
                }
            }
            ExprKind::Arena(f, args) => {
                self.features.arena_fns.insert(*f);
                let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                let path = self.scope.external_mod(&self.opts.arena_module);
                (
                    format!("{path}::{}({})", f.name(), rendered.join(", ")),
                    true,
                )
            }
            ExprKind::Select(c, a, b) => {
                let cc = self.expr(c)?;
                let ac = self.expr(a)?;
                let bc = self.expr(b)?;
                (format!("if {cc} {{ {ac} }} else {{ {bc} }}"), false)
            }
            ExprKind::Array(parts) => {
                if parts.is_empty() {
                    let ty = fmt_ty(&e.ty);
                    let tmp = self.fresh_temp("ws_empty")?;
                    // Bind with explicit type so empty array literals never fail type inference.
                    (format!("{{ let {tmp}: {ty} = []; {tmp} }}"), true)
                } else {
                    let cs = parts.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                    (format!("[{}]", cs.join(", ")), true)
                }
            }
            ExprKind::Fill(v) => {
                let (_, n) = e.ty.array().ok_or("array fill of non-array type")?;
                let vc = self.expr(v)?;
                (format!("[{vc}; {n}]"), true)
            }
            ExprKind::Tuple(parts) => {
                let cs = parts.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                let code = match cs.as_slice() {
                    [] => "()".into(),
                    [only] => format!("({only},)"),
                    many => format!("({})", many.join(", ")),
                };
                (code, true)
            }
            ExprKind::Block { label, body } => {
                let saved = std::mem::take(&mut self.out);
                let saved_ind = self.ind;
                self.ind = saved_ind + 1;
                let res = self.block(body);
                self.ind = saved_ind;
                let inner = std::mem::replace(&mut self.out, saved);
                res?;
                let pad = "    ".repeat(saved_ind);
                let prefix = if label_used(*label, Node::Block(body)) {
                    format!("'l{}: ", label.0)
                } else {
                    String::new()
                };
                (format!("{prefix}{{\n{inner}{pad}}}"), false)
            }
        })
    }

    fn binary(&mut self, op: BinOp, l: &Expr, r: &Expr, _e: &Expr) -> R<(String, bool)> {
        // Rust std implements PartialEq/PartialOrd for tuples only up to arity 12.
        if op.is_cmp() && has_wide_tuple(&l.ty) {
            return self.wide_tuple_cmp(op, l, r);
        }
        // the operator would be refused by rustc's lints where it sees that the division always
        // panics, even in code that never runs
        let checked = match op {
            BinOp::Div => Some("Div::div"),
            BinOp::Rem => Some("Rem::rem"),
            _ => None,
        };
        if let Some(f) = checked
            && !l
                .ty
                .int()
                .and_then(|i| Division::of_binary(op, i))
                .is_some_and(|division| division.proven_by(r))
        {
            let lc = self.expr(l)?;
            let rc = self.expr(r)?;
            return Ok((format!("::core::ops::{f}({lc}, {rc})"), true));
        }
        match op {
            BinOp::Add => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_add({rc})"), true))
            }
            BinOp::Sub => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_sub({rc})"), true))
            }
            BinOp::Mul => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_mul({rc})"), true))
            }
            BinOp::Shl => {
                let lc = self.expr_atom(l)?;
                let rc = self.shift_amount_u32(r)?;
                Ok((format!("{lc}.wrapping_shl({rc})"), true))
            }
            BinOp::Shr => {
                let lc = self.expr_atom(l)?;
                let rc = self.shift_amount_u32(r)?;
                Ok((format!("{lc}.wrapping_shr({rc})"), true))
            }
            BinOp::Div
            | BinOp::Rem
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => {
                let sym = match op {
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::And => "&&",
                    BinOp::Or => "||",
                    _ => unreachable!("handled above"),
                };
                // Rust lowers aggregate `==`/`!=`/`<`/etc. to `PartialEq`/`PartialOrd` taking
                // `&lhs`, which holds a shared borrow of `lhs` while evaluating `rhs`. When `rhs`
                // can mutate locals (via a block or call), bind `lhs` by value first so we match
                // LIR's value-snapshot semantics without triggering E0506.
                if op.is_cmp() && !l.ty.is_scalar() && r.has_call() {
                    let tl = self.fresh_temp("cmp_l")?;
                    let tr = self.fresh_temp("cmp_r")?;
                    let ty = fmt_ty(&l.ty);
                    let l_raw = self.expr(l)?;
                    let r_raw = self.expr(r)?;
                    return Ok((
                        format!(
                            "{{ let {tl}: {ty} = {l_raw}; let {tr}: {ty} = {r_raw}; {tl} {sym} {tr} }}"
                        ),
                        true,
                    ));
                }
                let lc = self.expr_atom(l)?;
                let rc = self.expr_atom(r)?;
                Ok((format!("{lc} {sym} {rc}"), false))
            }
        }
    }

    fn shift_amount_u32(&mut self, r: &Expr) -> R<String> {
        if r.ty == Ty::Int(Int::U32) {
            self.expr(r)
        } else {
            let rc = self.expr_atom(r)?;
            Ok(format!("{rc} as u32"))
        }
    }

    fn emit_trace_visit(&mut self, f: HostFn, args: &[Expr], strings: &[String]) -> R<String> {
        let str_arg = |arg: Option<&Expr>| -> R<String> {
            let Some(Expr {
                kind: ExprKind::Int(idx),
                ..
            }) = arg
            else {
                return Err(format!("{}: expected string index literal", f.name()));
            };
            let i = usize::try_from(*idx)
                .map_err(|_| format!("{}: invalid string index {idx}", f.name()))?;
            let s = strings
                .get(i)
                .ok_or_else(|| format!("{}: string index {i} out of range", f.name()))?;
            Ok(rust_str_lit(s))
        };
        let vp = self.visit_param.clone();
        match (f, args) {
            (HostFn::VisitInt, [x]) => Ok(format!("{vp}.int({})", self.expr(x)?)),
            (HostFn::VisitBool, [x]) => Ok(format!("{vp}.boolean({})", self.expr(x)?)),
            // the decoder reserves this index for a slot that did not rebuild a pruned state
            (HostFn::VisitString, [x])
                if x.kind == ExprKind::Int(crate::build::INVALID_VISIT.into()) =>
            {
                Ok("panic!(\"invalid pruned state reconstruction\")".into())
            }
            (HostFn::VisitString, [x]) => Ok(format!("{vp}.string({})", str_arg(Some(x))?)),
            (HostFn::VisitModelValue, [x]) => {
                Ok(format!("{vp}.model_value({})", str_arg(Some(x))?))
            }
            (HostFn::VisitField, [x]) => Ok(format!("{vp}.field({})", str_arg(Some(x))?)),
            (
                HostFn::VisitOpen,
                [
                    Expr {
                        kind: ExprKind::Int(code),
                        ..
                    },
                ],
            ) => {
                let code = u32::try_from(*code)
                    .map_err(|_| format!("visit_open: invalid kind code {code}"))?;
                Ok(format!("{vp}.open(Kind::{})", visit_kind_ident(code)?))
            }
            (HostFn::VisitClose, []) => Ok(format!("{vp}.close()")),
            (HostFn::VisitHandle, [x]) => Ok(format!("{vp}.handle({})", self.expr(x)?)),
            _ => Err(format!("malformed trace visitor call {}", f.name())),
        }
    }

    fn wide_tuple_cmp(&mut self, op: BinOp, l: &Expr, r: &Expr) -> R<(String, bool)> {
        let lc = self.expr(l)?;
        let rc = self.expr(r)?;
        let la = self.fresh_temp("ws_ca")?;
        let lb = self.fresh_temp("ws_cb")?;
        let cmp = self.emit_lex_cmp(&l.ty, &la, &lb, op)?;
        // Evaluate both operands in a tuple before binding `la`/`lb` so neither binding can
        // shadow a local referenced by the other operand.
        Ok((
            format!("{{ let ({la}, {lb}) = ({lc}, {rc}); {cmp} }}"),
            true,
        ))
    }

    /// Generates a lexicographic comparison expression over two bound identifiers `a` and `b`
    /// whose type contains a tuple wider than Rust std's 12-tuple trait limit.
    fn emit_lex_cmp(&mut self, ty: &Ty, a: &str, b: &str, op: BinOp) -> R<String> {
        if !has_wide_tuple(ty) {
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => unreachable!("not a comparison"),
            };
            return Ok(format!("{a} {sym} {b}"));
        }
        match ty {
            Ty::Tuple(ts) => match op {
                BinOp::Eq => {
                    let mut checks = Vec::with_capacity(ts.len());
                    for (i, t) in ts.iter().enumerate() {
                        let c =
                            self.emit_lex_cmp(t, &field_proj(a, i), &field_proj(b, i), BinOp::Eq)?;
                        checks.push(format!("({c})"));
                    }
                    if checks.is_empty() {
                        Ok("true".into())
                    } else {
                        Ok(checks.join(" && "))
                    }
                }
                BinOp::Ne => Ok(format!("!({})", self.emit_lex_cmp(ty, a, b, BinOp::Eq)?)),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let strict = if matches!(op, BinOp::Lt | BinOp::Le) {
                        BinOp::Lt
                    } else {
                        BinOp::Gt
                    };
                    let mut acc = matches!(op, BinOp::Le | BinOp::Ge).to_string();
                    for (i, t) in ts.iter().enumerate().rev() {
                        let ai = field_proj(a, i);
                        let bi = field_proj(b, i);
                        let eq = self.emit_lex_cmp(t, &ai, &bi, BinOp::Eq)?;
                        let st = self.emit_lex_cmp(t, &ai, &bi, strict)?;
                        acc = format!("if {eq} {{ {acc} }} else {{ {st} }}");
                    }
                    Ok(acc)
                }
                _ => unreachable!("not a comparison"),
            },
            Ty::Array(elem, n) => {
                // Every nested array level gets its own fresh loop index and block label so
                // nested arrays over wide tuples (`[[T; M]; N]`) never shadow outer indices.
                let idx_var = self.fresh_temp("ws_i")?;
                let lbl = self.fresh_temp("ws_arr")?;
                let end_val = match op {
                    BinOp::Eq | BinOp::Le | BinOp::Ge => "true",
                    BinOp::Ne | BinOp::Lt | BinOp::Gt => "false",
                    _ => unreachable!("not a comparison"),
                };
                let elem_a = format!("{a}[{idx_var}]");
                let elem_b = format!("{b}[{idx_var}]");
                let ne_val = match op {
                    BinOp::Eq => "false".into(),
                    BinOp::Ne => "true".into(),
                    BinOp::Lt | BinOp::Le => {
                        self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Lt)?
                    }
                    BinOp::Gt | BinOp::Ge => {
                        self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Gt)?
                    }
                    _ => unreachable!("not a comparison"),
                };
                let eq = self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Eq)?;
                let brk_val = if ne_val.starts_with('{') {
                    format!("({ne_val})")
                } else {
                    ne_val
                };
                Ok(format!(
                    "{{ let mut {idx_var}: usize = 0; '{lbl}: {{ while {idx_var} < {n} {{ if !({eq}) {{ break '{lbl} {brk_val}; }} {idx_var} += 1; }} {end_val} }} }}"
                ))
            }
            _ => unreachable!("has_wide_tuple was true"),
        }
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &[Expr]) -> R<String> {
        if args.len() != k.arity() {
            return Err(format!("{k:?} with {} arguments", args.len()));
        }
        let recv = self.expr_atom(&args[0])?;
        Ok(match k {
            Intrinsic::WrappingShl => format!("{recv}.wrapping_shl({})", self.expr(&args[1])?),
            Intrinsic::WrappingShr => format!("{recv}.wrapping_shr({})", self.expr(&args[1])?),
            Intrinsic::DivEuclid => format!("{recv}.div_euclid({})", self.expr(&args[1])?),
            Intrinsic::RemEuclid => format!("{recv}.rem_euclid({})", self.expr(&args[1])?),
            Intrinsic::Min => format!("{recv}.min({})", self.expr(&args[1])?),
            Intrinsic::Max => format!("{recv}.max({})", self.expr(&args[1])?),
            Intrinsic::Abs => format!("{recv}.wrapping_abs()"),
            Intrinsic::CountOnes => format!("{recv}.count_ones()"),
            Intrinsic::TrailingZeros => format!("{recv}.trailing_zeros()"),
            Intrinsic::LeadingZeros => format!("{recv}.leading_zeros()"),
            Intrinsic::ReverseBits => format!("{recv}.reverse_bits()"),
        })
    }
}

fn has_wide_tuple(ty: &Ty) -> bool {
    match ty {
        Ty::Tuple(ts) => ts.len() > 12 || ts.iter().any(has_wide_tuple),
        Ty::Array(e, _) => has_wide_tuple(e),
        Ty::Bool | Ty::Int(_) | Ty::Unit => false,
    }
}

fn field_proj(base: &str, idx: usize) -> String {
    if base.contains('.') {
        format!("({base}).{idx}")
    } else {
        format!("{base}.{idx}")
    }
}
