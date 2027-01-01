//! Functions that index and divide by run-time values, with the calls to make of each and what
//! Rust answers: a value, or `None` where it panics. The host C++, Rust, interpreter, Cranelift
//! and PTX tests all run this one catalog, so a backend that disagrees with the rest fails

#![allow(dead_code)]

use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{BlockBuilder, BuildResult, ModuleBuilder, StagedArg, StagedVal as V};
use warpspec_lir::ir::{Expr, ExprKind, Int, Intrinsic, Module, Pass, Place, Stmt, Ty};

/// One call of a function from two u64s to a u64
#[derive(Clone, Debug)]
pub struct Call {
    pub func: String,
    pub a: u64,
    pub b: u64,
    /// The result, or `None` for a trap
    pub want: Option<u64>,
}

const U64: Ty = Ty::Int(Int::U64);
const LEN: u64 = 3;
const DIVISIONS: [&str; 4] = ["div", "rem", "div_euclid", "rem_euclid"];
const SHIFTS: [&str; 2] = ["shl", "shr"];
const INTS: [Int; 10] = [
    Int::I8,
    Int::I16,
    Int::I32,
    Int::I64,
    Int::I128,
    Int::U8,
    Int::U16,
    Int::U32,
    Int::U64,
    Int::U128,
];

/// The names of the catalog's functions, in the module's order
pub fn names(calls: &[Call]) -> Vec<&str> {
    let mut v: Vec<&str> = calls.iter().map(|c| c.func.as_str()).collect();
    v.dedup();
    v
}

pub fn calls() -> Vec<Call> {
    let mut out = Vec::new();
    for t in INTS {
        indices(t, &mut out);
        divisions(t, &mut out);
        shifts(t, &mut out);
    }
    let mut call = |func: &str, a: u64, b: u64, want: Option<u64>| {
        out.push(Call {
            func: func.into(),
            a,
            b,
            want,
        });
    };
    let neg = |v: i64| v as u64;
    let i8_min = neg(i8::MIN.into());
    for (i, j, want) in [
        (0, 0, Some(212_127)),
        (2, 1, Some(712_121)),
        (0, 2, None),
        (3, 0, None),
        (neg(-1), 0, None),
    ] {
        call("write_nested", i, j, want);
    }
    call("lit_div_one", i8_min, 0, Some(i8_min));
    call("lit_rem_two", i8_min, 0, Some(0));
    call("lit_rem_two", neg(-7), 0, Some(neg(-1)));
    call("lit_div_neg_one", 5, 0, Some(neg(-5)));
    call("lit_div_neg_one", i8_min, 0, None);
    call("lit_read_last", 6, 0, Some(33));
    // a literal amount past the width is masked to it
    call("lit_shl_wide", 3, 0, Some(6));
    call("lit_shr_wide", i8_min, 0, Some(neg(-64)));
    for (a, b, want) in [(6, 2, Some(36)), (6, 0, None), (1, 3, None)] {
        call("two_checks", a, b, want);
    }
    call("both_checks_fail", 3, 0, None);
    // each traps only where its branch is taken
    for f in ["lit_div_zero", "lit_read_past", "lit_write_negative"] {
        call(f, 0, 0, Some(5));
        call(f, 1, 0, None);
    }
    // both operands are literals, so rustc and each optimizer can see the trap in dead code
    for op in DIVISIONS {
        call(&format!("min_{op}_neg_one"), 0, 0, Some(7));
        call(&format!("min_{op}_neg_one"), 1, 0, None);
    }
    call("guarded_div", 7, 0, Some(0));
    call("guarded_div", 7, 2, Some(1));
    call("guarded_read", 1, 0, Some(22));
    call("guarded_read", 3, 0, Some(99));
    call("guarded_read", u64::MAX, 0, Some(99));
    call("unused_div", 7, 2, Some(5));
    call("unused_div", 7, 0, None);
    call("unused_read", 2, 0, Some(5));
    call("unused_read", 3, 0, None);
    call("called_div", 7, 2, Some(4));
    call("called_div", 7, 0, None);
    call("loop_div", 3, 1, Some(90));
    call("loop_div", 3, 0, None);
    // past the trap the counter wraps, so only the trap ends this loop
    call("loop_div", 2, 5, None);
    out
}

fn push(out: &mut Vec<Call>, func: String, a: u64, b: u64, want: Option<u64>) {
    out.push(Call { func, a, b, want });
}

/// The index `operand` makes of `(a, b)`, or `None` out of the array's range
fn position(t: Int, a: u64, b: u64) -> Option<usize> {
    let i = if t.bits() == 128 {
        i128::from(b) << 64 | i128::from(a)
    } else {
        t.wrap(a.into())
    };
    usize::try_from(i).ok().filter(|&i| i < LEN as usize)
}

fn indices(t: Int, out: &mut Vec<Call>) {
    let min = if t.signed() { t.min() as u64 } else { 0 };
    let mut args = vec![(0, 0), (2, 0), (3, 0), (u64::MAX, u64::MAX)];
    match t {
        // 2^64 and 2^64 + 2, in range once truncated to a word
        Int::I128 | Int::U128 => args.extend([(0, 1), (2, 1), (0, 1 << 63)]),
        Int::U64 => args.push((1 << 32, 0)),
        Int::I64 => args.extend([(1 << 32, 0), (min, 0)]),
        t if t.signed() => args.push((min, 0)),
        _ => {}
    }
    for op in ["read", "write"] {
        for &(a, b) in &args {
            let want = position(t, a, b).map(|i| match op {
                "read" => [11, 22, 33][i],
                _ => [329, 391, 921][i],
            });
            push(out, format!("{op}_{}", t.rust_name()), a, b, want);
        }
    }
}

macro_rules! native {
    ($t:ident, $x:expr, $op:expr, $y:expr) => {{
        let (x, y) = ($x as $t, $y as $t);
        match $op {
            "div" => x.checked_div(y),
            "rem" => x.checked_rem(y),
            "div_euclid" => x.checked_div_euclid(y),
            _ => x.checked_rem_euclid(y),
        }
        .map(|v| v as i128)
    }};
}

fn divisions(t: Int, out: &mut Vec<Call>) {
    let neg = |v: i64| v as u64;
    let wide = t.bits() == 128;
    // a 128-bit dividend has `a` for its high word
    let min = match t {
        Int::I128 => 1 << 63,
        t if t.signed() => t.min() as u64,
        _ => 0,
    };
    let mut args = vec![(7, 0), (7, 2), (7, neg(-2)), (neg(-7), 2), (0, 5)];
    args.extend([(neg(-7), neg(-2)), (7, neg(-1)), (7, 1)]);
    if t.signed() {
        args.extend([
            (min, 0),
            (min, neg(-1)),
            (min, 1),
            (min, 2),
            (min + 1, neg(-1)),
        ]);
    }
    for op in DIVISIONS {
        for &(a, b) in &args {
            let x = if wide { i128::from(a) << 64 } else { a.into() };
            let y = b as i64;
            let v = match t {
                Int::I8 => native!(i8, x, op, y),
                Int::I16 => native!(i16, x, op, y),
                Int::I32 => native!(i32, x, op, y),
                Int::I64 => native!(i64, x, op, y),
                Int::I128 => native!(i128, x, op, y),
                Int::U8 => native!(u8, x, op, y),
                Int::U16 => native!(u16, x, op, y),
                Int::U32 => native!(u32, x, op, y),
                Int::U64 => native!(u64, x, op, y),
                Int::U128 => native!(u128, x, op, y),
            };
            let want = v.map(|v| {
                if wide {
                    v as u64 ^ (v >> 64) as u64
                } else {
                    v as u64
                }
            });
            push(out, format!("{op}_{}", t.rust_name()), a, b, want);
        }
    }
    if t.signed() {
        // the absolute value of the minimum wraps to itself
        let name = format!("abs_{}", t.rust_name());
        push(out, name.clone(), min, 0, Some(min));
        push(out, name, neg(-7), 0, Some(7));
    }
}

macro_rules! native_shift {
    ($t:ident, $x:expr, $op:expr, $n:expr) => {{
        let x = $x as $t;
        match $op {
            "shl" => x.wrapping_shl($n),
            _ => x.wrapping_shr($n),
        }
        .into()
    }};
}

/// Shifts by a u64 of any size, of which only the bits below the width count
fn shifts(t: Int, out: &mut Vec<Call>) {
    let wide = t.bits() == 128;
    let width = u64::from(t.bits());
    for op in SHIFTS {
        for a in [0x85u64, (-3i64) as u64] {
            for n in [0, 1, width - 1, width, width + 1, 1 << 32 | 1, u64::MAX] {
                let x = if wide { i128::from(a) << 64 } else { a.into() };
                let by = n as u32;
                let v: i128 = match t {
                    Int::I8 => native_shift!(i8, x, op, by),
                    Int::I16 => native_shift!(i16, x, op, by),
                    Int::I32 => native_shift!(i32, x, op, by),
                    Int::I64 => native_shift!(i64, x, op, by),
                    Int::I128 => native_shift!(i128, x, op, by),
                    Int::U8 => native_shift!(u8, x, op, by),
                    Int::U16 => native_shift!(u16, x, op, by),
                    Int::U32 => native_shift!(u32, x, op, by),
                    Int::U64 => native_shift!(u64, x, op, by),
                    Int::U128 => match op {
                        "shl" => (x as u128).wrapping_shl(by) as i128,
                        _ => (x as u128).wrapping_shr(by) as i128,
                    },
                };
                let want = if wide {
                    v as u64 ^ (v >> 64) as u64
                } else {
                    v as u64
                };
                push(out, format!("{op}_{}", t.rust_name()), a, n, Some(want));
            }
        }
    }
}

fn divide(op: &str, x: V, y: V) -> BuildResult<V> {
    match op {
        "div" => x.div_trunc(y),
        "rem" => x.rem_trunc(y),
        "div_euclid" => V::intrinsic(Intrinsic::DivEuclid, vec![x, y]),
        _ => V::intrinsic(Intrinsic::RemEuclid, vec![x, y]),
    }
}

/// A function of the module, from `a` and `b`
fn function(
    m: &mut ModuleBuilder,
    name: &str,
    body: impl FnOnce(&mut BlockBuilder<'_, '_>, V, V) -> BuildResult<()>,
) {
    m.func(name, U64, false, |f| {
        let a = f.param("a", U64, Pass::Value)?.get();
        let b = f.param("b", U64, Pass::Value)?.get();
        body(&mut f.body(), a, b)
    })
    .unwrap_or_else(|e| panic!("{name}: {e}"));
}

/// The index of type `t` the arguments make, widened for the builder; [`retype`] drops the cast
fn operand(t: Int, a: V, b: V) -> BuildResult<V> {
    let i = if t.bits() == 128 {
        b.cast(t)?.shift_left(V::u32(64))?.bit_or(a.cast(t)?)?
    } else {
        a.cast(t)?
    };
    if t == Int::U64 {
        Ok(i)
    } else {
        i.cast(Int::U64)
    }
}

/// Returns `v`, of type `t`, as a word: a 128-bit one's two words together
fn ret_words(f: &mut BlockBuilder<'_, '_>, t: Int, v: V) -> BuildResult<()> {
    if t.bits() < 128 {
        return f.ret(v.cast(Int::U64)?);
    }
    let v = f.let_val("v", v)?.get();
    let hi = v.clone().shift_right(V::u32(64))?.cast(Int::U64)?;
    f.ret(v.cast(Int::U64)?.bit_xor(hi)?)
}

fn array(
    b: &mut BlockBuilder<'_, '_>,
    elems: [u64; 3],
) -> BuildResult<warpspec_lir::build::StagedLocal> {
    b.let_val("arr", V::array(U64, elems.map(V::u64).to_vec())?)
}

/// `arr[0] + 10 * arr[1] + 100 * arr[2]`
fn digits(arr: &V) -> BuildResult<V> {
    let at = |i| arr.clone().index(V::u64(i));
    at(0)?
        .wrapping_add(at(1)?.wrapping_mul(V::u64(10))?)?
        .wrapping_add(at(2)?.wrapping_mul(V::u64(100))?)
}

/// The catalog's functions, beside the one-word model a GPU module needs
pub fn module() -> Module {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    model(&mut m).expect("the model's functions");
    add(&mut m);
    let mut m = m.finish().expect("a module");
    retype(&mut m);
    m
}

fn model(m: &mut ModuleBuilder) -> BuildResult<()> {
    m.set_init(1, vec![0], 1);
    m.add_u64_const("W", 1)?;
    let state = Ty::Array(Box::new(U64), 1);
    for (name, sink) in [("successors", true), ("invariants_hold", false)] {
        m.func(name, Ty::Int(Int::U32), sink, |f| {
            f.param("s", state.clone(), Pass::Ref)?;
            f.body().ret(V::u32(0))
        })?;
    }
    m.func("fingerprint", U64, false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(s.get().index(V::u64(0))?)
    })
}

fn add(m: &mut ModuleBuilder) {
    for t in INTS {
        let n = t.rust_name();
        function(m, &format!("read_{n}"), |f, a, b| {
            let arr = array(f, [11, 22, 33])?;
            let i = operand(t, a, b)?;
            f.ret(arr.get().index(i)?)
        });
        function(m, &format!("write_{n}"), |f, a, b| {
            let arr = array(f, [1, 2, 3])?;
            let i = operand(t, a, b)?;
            f.assign(arr.place().index(i)?, V::u64(9))?;
            f.ret(digits(&arr.get())?)
        });
        for op in DIVISIONS {
            function(m, &format!("{op}_{n}"), |f, a, b| {
                let wide = t.bits() == 128;
                let mut x = a.cast(t)?;
                if wide {
                    x = x.shift_left(V::u32(64))?;
                }
                let y = b.cast(Int::I64)?.cast(t)?;
                let v = divide(op, x, y)?;
                ret_words(f, t, v)
            });
        }
        if t.signed() {
            function(m, &format!("abs_{n}"), |f, a, _| {
                let mut x = a.cast(t)?;
                if t.bits() == 128 {
                    x = x.shift_left(V::u32(64))?;
                }
                let mut v = V::intrinsic(Intrinsic::Abs, vec![x])?;
                if t.bits() == 128 {
                    v = v.shift_right(V::u32(64))?;
                }
                f.ret(v.cast(Int::U64)?)
            });
        }
        for op in SHIFTS {
            function(m, &format!("{op}_{n}"), |f, a, b| {
                let mut x = a.cast(t)?;
                if t.bits() == 128 {
                    x = x.shift_left(V::u32(64))?;
                }
                let v = match op {
                    "shl" => x.shift_left(b)?,
                    _ => x.shift_right(b)?,
                };
                ret_words(f, t, v)
            });
        }
    }
    let zero = || V::u64(0);
    function(m, "write_nested", |f, a, b| {
        let row = V::array(U64, vec![V::u64(1), V::u64(2)])?;
        let g = f.let_val("g", V::fill(row, LEN))?;
        let i = a.cast(Int::I32)?.cast(Int::U64)?;
        let j = b.cast(Int::U8)?.cast(Int::U64)?;
        f.assign(g.place().index(i)?.index(j)?, V::u64(7))?;
        let mut sum = zero();
        for k in 0..2 * LEN {
            let cell = g.get().index(V::u64(k / 2))?.index(V::u64(k % 2))?;
            let place = 10u64.pow(k as u32);
            sum = sum.wrapping_add(cell.wrapping_mul(V::u64(place))?)?;
        }
        f.ret(sum)
    });
    for (name, op, k) in [
        ("lit_div_one", "div", 1),
        ("lit_rem_two", "rem", 2),
        ("lit_div_neg_one", "div", -1),
    ] {
        function(m, name, |f, a, _| {
            let x = a.cast(Int::I8)?;
            let v = if op == "div" {
                x.div_trunc(V::i8(k))?
            } else {
                x.rem_trunc(V::i8(k))?
            };
            f.ret(v.cast(Int::U64)?)
        });
    }
    function(m, "lit_read_last", |f, _, _| {
        let arr = array(f, [11, 22, 33])?;
        f.ret(arr.get().index(V::u64(2))?)
    });
    // `retype` gives these the literals the builder refuses
    for (name, left) in [("lit_shl_wide", true), ("lit_shr_wide", false)] {
        function(m, name, |f, a, _| {
            let (x, by) = (a.cast(Int::I8)?, V::u32(0));
            let v = if left {
                x.shift_left(by)?
            } else {
                x.shift_right(by)?
            };
            f.ret(v.cast(Int::U64)?)
        });
    }
    // the left operand indexes and the right divides
    for (name, same) in [("two_checks", true), ("both_checks_fail", false)] {
        function(m, name, |f, a, b| {
            let arr = array(f, [11, 22, 33])?;
            let at = if same { b.clone() } else { a.clone() };
            f.ret(arr.get().index(at)?.wrapping_add(a.div_trunc(b)?)?)
        });
    }
    function(m, "lit_div_zero", |f, a, _| {
        f.if_then(a.clone().ne(zero())?, |f| f.ret(a.div_trunc(V::u64(1))?))?;
        f.ret(V::u64(5))
    });
    function(m, "lit_read_past", |f, a, _| {
        let arr = array(f, [11, 22, 33])?;
        f.if_then(a.ne(zero())?, |f| f.ret(arr.get().index(zero())?))?;
        f.ret(V::u64(5))
    });
    function(m, "lit_write_negative", |f, a, _| {
        let arr = array(f, [11, 22, 33])?;
        f.if_then(a.ne(zero())?, |f| {
            f.assign(arr.place().index(zero())?, V::u64(9))
        })?;
        f.ret(V::u64(5))
    });
    for op in DIVISIONS {
        function(m, &format!("min_{op}_neg_one"), |f, a, _| {
            f.if_then(a.ne(zero())?, |f| {
                let v = divide(op, V::i8(i8::MIN), V::i8(-1))?;
                f.ret(v.cast(Int::U64)?)
            })?;
            f.ret(V::u64(7))
        });
    }
    function(m, "guarded_div", |f, a, b| {
        let three = a.div_trunc(b.clone())?.eq(V::u64(3))?;
        f.ret(b.ne(zero())?.and(three)?.cast(Int::U64)?)
    });
    function(m, "guarded_read", |f, a, _| {
        let arr = array(f, [11, 22, 33])?;
        let read = arr.get().index(a.clone())?;
        f.ret(V::select(a.lt(V::u64(LEN))?, read, V::u64(99))?)
    });
    function(m, "unused_div", |f, a, b| {
        f.let_val("q", a.div_trunc(b)?)?;
        f.ret(V::u64(5))
    });
    function(m, "unused_read", |f, a, _| {
        let arr = array(f, [11, 22, 33])?;
        f.let_val("q", arr.get().index(a)?)?;
        f.ret(V::u64(5))
    });
    function(m, "called_div", |f, a, b| {
        let q = f.call("div_u64", vec![StagedArg::value(a), StagedArg::value(b)])?;
        f.ret(q.wrapping_add(V::u64(1))?)
    });
    function(m, "loop_div", |f, a, b| {
        let i = f.let_val("i", a)?;
        let sum = f.let_val("sum", zero())?;
        f.while_loop(i.get().ne(b)?, |f| {
            f.assign(i.place(), i.get().wrapping_sub(V::u64(1))?)?;
            let q = V::u64(60).div_trunc(i.get())?;
            f.assign(sum.place(), sum.get().wrapping_add(q)?)
        })?;
        f.ret(sum.get())
    });
}

/// Gives each index its own type, dropping the cast the builder requires, and gives the
/// `lit_*` functions their literals
fn retype(m: &mut Module) {
    for f in &mut m.funcs {
        if let "lit_shl_wide" | "lit_shr_wide" = f.name.as_str() {
            let Some(Stmt::Return(Some(Expr {
                kind: ExprKind::Cast(shift),
                ..
            }))) = f.body.stmts.last_mut()
            else {
                panic!("an unexpected shift");
            };
            // 1 past a multiple of the 8-bit width
            value_index(shift, Some((Int::U32, 17)));
            continue;
        }
        let past = match f.name.as_str() {
            "lit_div_zero" => Some((Int::U64, 0)),
            "lit_read_last" => Some((Int::U128, 2)),
            "lit_read_past" => Some((Int::I64, 3)),
            "lit_write_negative" => Some((Int::I32, -1)),
            n if n.starts_with("read_") || n.starts_with("write_") => None,
            _ => continue,
        };
        for s in &mut f.body.stmts {
            match s {
                Stmt::Assign { place, .. } => place_indices(place, past),
                Stmt::Return(Some(e)) => value_index(e, past),
                Stmt::If { then, .. } => match &mut then.stmts[0] {
                    Stmt::Assign { place, .. } => place_indices(place, past),
                    Stmt::Return(Some(e)) => value_index(e, past),
                    s => panic!("an unexpected statement {s:?}"),
                },
                _ => {}
            }
        }
    }
}

fn place_indices(p: &mut Place, past: Option<(Int, i128)>) {
    if let Place::Index(base, i) = p {
        index(i, past);
        place_indices(base, past);
    }
}

fn value_index(e: &mut Expr, past: Option<(Int, i128)>) {
    if let ExprKind::Index(_, i) | ExprKind::Binary(_, _, i) = &mut e.kind {
        index(i, past);
    }
}

fn index(i: &mut Expr, past: Option<(Int, i128)>) {
    match (&i.kind, past) {
        (ExprKind::Int(_), Some((t, k))) => {
            *i = Expr {
                ty: Ty::Int(t),
                kind: ExprKind::Int(k),
            };
        }
        (ExprKind::Cast(inner), None) => *i = (**inner).clone(),
        _ => {}
    }
}
