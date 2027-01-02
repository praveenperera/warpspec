//! A test case: one device function in Rust, the argument rows it runs on, and the model
//! around it every backend builds

use warpspec_lir::CheckCoverage;
use warpspec_lir::ir::Int;

pub const INTS: [Int; 10] = [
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

pub fn rust_name(i: Int) -> &'static str {
    match i {
        Int::I8 => "i8",
        Int::I16 => "i16",
        Int::I32 => "i32",
        Int::I64 => "i64",
        Int::I128 => "i128",
        Int::U8 => "u8",
        Int::U16 => "u16",
        Int::U32 => "u32",
        Int::U64 => "u64",
        Int::U128 => "u128",
    }
}

/// A function's result type
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ret {
    Int(Int),
    Bool,
}

/// One device function and its argument rows, each argument wrapped to its parameter's type
/// (a u128 above i128::MAX as its two's-complement twin)
#[derive(Clone, Debug)]
pub struct Case {
    /// The function's name, unique in the batch
    pub name: String,
    /// Independent rustc oracle, with any constants or helpers only it uses
    pub src: String,
    pub program: Program,
    pub params: Vec<Int>,
    pub ret: Ret,
    pub rows: Vec<Vec<i128>>,
}

/// The largest value of `i`, u128's as its twin
pub fn max(i: Int) -> i128 {
    i.max().unwrap_or(-1)
}

/// The edge values of `i`: its extremes and their neighbours, and the values around zero
pub fn boundary(i: Int) -> Vec<i128> {
    let (lo, hi) = (i.min(), max(i));
    let mut v = if i.signed() {
        vec![lo, lo + 1, -2, -1, 0, 1, 2, hi - 1, hi]
    } else {
        // u128's MAX / 2 and the one past it, as twins
        let half = if i == Int::U128 { i128::MAX } else { hi / 2 };
        vec![
            0,
            1,
            2,
            half,
            i.wrap(half.wrapping_add(1)),
            i.wrap(hi.wrapping_sub(1)),
            hi,
        ]
    };
    v.dedup();
    v
}

/// Shift amounts around every width, and the negative and huge ones a mask must tame,
/// wrapped to `i`
pub fn shift_amounts(i: Int) -> Vec<i128> {
    let mut v: Vec<i128> = [
        0,
        1,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        127,
        128,
        -1,
        i128::from(i32::MIN),
        i128::from(u32::MAX),
    ]
    .iter()
    .map(|&a| i.wrap(a))
    .collect();
    let mut seen = std::collections::HashSet::new();
    v.retain(|a| seen.insert(*a));
    v
}

/// Rows over every combination of `lists`, at most `cap` of them, spread evenly
pub fn cross(lists: &[Vec<i128>], cap: usize) -> Vec<Vec<i128>> {
    let total: usize = lists.iter().map(Vec::len).product();
    let step = total.div_ceil(cap.max(1)).max(1);
    let mut rows = Vec::new();
    let mut k = 0;
    while k < total {
        let mut rest = k;
        let row = lists
            .iter()
            .map(|l| {
                let v = l[rest % l.len()];
                rest /= l.len();
                v
            })
            .collect();
        rows.push(row);
        k += step;
    }
    rows
}

/// Standalone rustc oracle prelude
pub const PRELUDE: &str = r#"#![allow(dead_code, unused_parens, unused_variables, unused_labels, unused_mut, unused_assignments, unused_braces, unreachable_code, arithmetic_overflow, overflowing_literals, unconditional_panic, clippy::all)]
"#;

use warpspec_lir::{
    build::{BlockBuilder, BuildResult as R, ModuleBuilder, StagedVal as V},
    ir::{Intrinsic, Module, Pass, Ty},
};

#[derive(Clone, Debug)]
pub enum Program {
    Functions(fn(&mut ModuleBuilder) -> R<()>),
    Recursive { scale: u64, mutual: bool },
    Chain(Vec<Step>),
    Fold(Vec<Step>, Vec<Step>),
    Widen(Step),
    Custom(fn(&mut BlockBuilder<'_, '_>, &[V]) -> R<V>),
}

#[derive(Clone, Copy, Debug)]
pub enum Step {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    DivEuclid,
    RemEuclid,
    Shl,
    Shr,
    And,
    Or,
    Xor,
    Not,
    Neg,
    Reverse,
    Pop,
    Leading,
    Trailing,
    Min,
    Max,
    Cast(Int),
    Select,
    Array,
    Less,
}

impl Step {
    pub fn rust(self, t: Int) -> String {
        use Step::*;
        let ty = rust_name(t);
        match self {
            Add => "x.wrapping_add(b)",
            Sub => "x.wrapping_sub(b)",
            Mul => "x.wrapping_mul(b)",
            Div | Rem | DivEuclid | RemEuclid => {
                let expr = match self {
                    Div => "x / b",
                    Rem => "x % b",
                    DivEuclid => "x.div_euclid(b)",
                    _ => "x.rem_euclid(b)",
                };
                let guard = if t.signed() {
                    format!(" || (x == {ty}::MIN && b == -1)")
                } else {
                    String::new()
                };
                return format!("if b == 0{guard} {{7}} else {{ {expr} }}");
            }
            Shl => "x.wrapping_shl(b as u32)",
            Shr => "x.wrapping_shr(b as u32)",
            And => "x & b",
            Or => "x | b",
            Xor => "x ^ b",
            Not => "!x",
            Neg => "x.wrapping_neg()",
            Reverse => "x.reverse_bits()",
            Pop => return format!("x.count_ones() as {ty}"),
            Leading => return format!("x.leading_zeros() as {ty}"),
            Trailing => return format!("x.trailing_zeros() as {ty}"),
            Min => "x.min(b)",
            Max => "x.max(b)",
            Cast(i) => return format!("x as {} as {ty}", rust_name(i)),
            Select => "if x < b {x.wrapping_mul(b)} else {x ^ b}",
            Array => "[x,b,!x,!b][(x as usize) & 3]",
            Less => return format!("(x < b) as {ty}"),
        }
        .into()
    }

    fn build(self, block: &mut BlockBuilder<'_, '_>, t: Int, x: V, b: V) -> R<V> {
        use Step::*;
        match self {
            Add => x.wrapping_add(b),
            Sub => x.wrapping_sub(b),
            Mul => x.wrapping_mul(b),
            Div | Rem | DivEuclid | RemEuclid => {
                let mut guard = b.clone().eq(V::try_int(t, 0)?)?;
                if t.signed() {
                    guard = guard.or(x
                        .clone()
                        .eq(V::try_int(t, t.min())?)?
                        .and(b.clone().eq(V::try_int(t, -1)?)?)?)?;
                }
                block.if_val(
                    Ty::Int(t),
                    guard,
                    |_| V::try_int(t, 7),
                    |_| match self {
                        Div => x.div_trunc(b),
                        Rem => x.rem_trunc(b),
                        DivEuclid => V::intrinsic(Intrinsic::DivEuclid, vec![x, b]),
                        _ => V::intrinsic(Intrinsic::RemEuclid, vec![x, b]),
                    },
                )
            }
            Shl => x.shift_left(b.cast(Int::U32)?),
            Shr => x.shift_right(b.cast(Int::U32)?),
            And => x.bit_and(b),
            Or => x.bit_or(b),
            Xor => x.bit_xor(b),
            Not => x.bit_not(),
            Neg => x.wrapping_neg(),
            Reverse => V::intrinsic(Intrinsic::ReverseBits, vec![x]),
            Pop | Leading | Trailing => V::intrinsic(
                match self {
                    Pop => Intrinsic::CountOnes,
                    Leading => Intrinsic::LeadingZeros,
                    _ => Intrinsic::TrailingZeros,
                },
                vec![x],
            )?
            .cast(t),
            Min | Max => V::intrinsic(
                if matches!(self, Min) {
                    Intrinsic::Min
                } else {
                    Intrinsic::Max
                },
                vec![x, b],
            ),
            Cast(i) => x.cast(i)?.cast(t),
            Select => block.if_val(
                Ty::Int(t),
                x.clone().lt(b.clone())?,
                |_| x.clone().wrapping_mul(b.clone()),
                |_| x.clone().bit_xor(b.clone()),
            ),
            Array => {
                let a = block.let_val(
                    "array",
                    V::array(
                        Ty::Int(t),
                        vec![x.clone(), b.clone(), x.clone().bit_not()?, b.bit_not()?],
                    )?,
                )?;
                a.get().index(x.cast(Int::U64)?.bit_and(V::u64(3))?)
            }
            Less => x.lt(b)?.cast(t),
        }
    }
}

fn rust_steps(t: Int, steps: &[Step]) -> String {
    let ty = rust_name(t);
    let mut src = String::new();
    for step in steps {
        src.push_str(&format!("let x:{ty}={};\n", step.rust(t)));
    }
    src.push('x');
    src
}

fn build_steps(block: &mut BlockBuilder<'_, '_>, t: Int, steps: &[Step], mut x: V, b: &V) -> R<V> {
    for step in steps {
        let value = step.build(block, t, x, b.clone())?;
        x = block.let_val("value", value)?.get();
    }
    Ok(x)
}

pub fn fold(name: String, t: Int, left: Vec<Step>, right: Vec<Step>, rows: Vec<Vec<i128>>) -> Case {
    let ty = rust_name(t);
    let a = rust_steps(t, &left);
    let b = rust_steps(t, &right);
    let src = format!(
        "fn {name}(x:{ty},b:{ty})->{ty} {{
        let mut cells = [x,b,!x,!b];
        let mut acc = x;
        for i in 0..6 {{
            let j = (acc as usize).wrapping_add(i) % 4;
            let x = cells[j];
            acc = if x < acc {{ {a} }} else {{ {b} }};
            cells[j] = acc.wrapping_add(b);
        }}
        acc ^ cells[0]
    }}"
    );
    Case {
        name,
        src,
        params: vec![t, t],
        ret: Ret::Int(t),
        rows,
        program: Program::Fold(left, right),
    }
}

pub fn chain(name: String, t: Int, steps: Vec<Step>, rows: Vec<Vec<i128>>) -> Case {
    let ty = rust_name(t);
    let body = rust_steps(t, &steps);
    let src = format!("fn {name}(x:{ty},b:{ty})->{ty} {{\n{body}\n}}");
    Case {
        name,
        src,
        params: vec![t, t],
        ret: Ret::Int(t),
        rows,
        program: Program::Chain(steps),
    }
}

pub fn builder(cases: &[Case]) -> ModuleBuilder {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(1, vec![0], 1);
    m.add_u64_const("W", 1).unwrap();
    let rounds = m.add_u64_const("FOLD_ROUNDS", 6).unwrap();
    let mask = m.add_u64_const("FOLD_MASK", 3).unwrap();
    for (name, ret) in [
        ("fingerprint", Int::U64),
        ("invariants_hold", Int::U32),
        ("successors", Int::U32),
    ] {
        m.func(name, Ty::Int(ret), name == "successors", |f| {
            let s = f.param("s", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
            f.body().ret(if ret == Int::U64 {
                s.get().index(V::u64(0))?
            } else {
                V::u32(0)
            })
        })
        .unwrap();
    }
    for c in cases {
        if let Program::Functions(build) = c.program {
            build(&mut m).unwrap();
            continue;
        }
        if let Program::Recursive { scale, mutual } = c.program {
            recursive(&mut m, &c.name, scale, mutual).unwrap();
            continue;
        }
        let ty = match c.ret {
            Ret::Int(i) => Ty::Int(i),
            Ret::Bool => Ty::Bool,
        };
        m.func(&c.name, ty, false, |f| {
            let args = c
                .params
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    f.param(&format!("arg{i}"), Ty::Int(*t), Pass::Value)
                        .map(|x| x.get())
                })
                .collect::<R<Vec<_>>>()?;
            let mut block = f.body();
            let result = match &c.program {
                Program::Chain(steps) => {
                    build_steps(&mut block, c.params[0], steps, args[0].clone(), &args[1])?
                }
                Program::Widen(step) => step
                    .build(&mut block, c.params[0], args[0].clone(), args[1].clone())?
                    .cast(Int::U64)?,
                Program::Fold(left, right) => {
                    let t = c.params[0];
                    let [x, b] = [args[0].clone(), args[1].clone()];
                    let cells = block.let_val(
                        "cells",
                        V::array(
                            Ty::Int(t),
                            vec![
                                x.clone(),
                                b.clone(),
                                x.clone().bit_not()?,
                                b.clone().bit_not()?,
                            ],
                        )?,
                    )?;
                    let acc = block.let_val("acc", x)?;
                    let i = block.let_val("i", V::u64(0))?;
                    block.while_loop(i.get().lt(rounds.val())?, |body| {
                        let j = body.let_val(
                            "j",
                            i.get()
                                .wrapping_add(acc.get().cast(Int::U64)?)?
                                .bit_and(mask.val())?,
                        )?;
                        let x = body.let_val("cell", cells.get().index(j.get())?)?;
                        let next = body.if_val(
                            Ty::Int(t),
                            x.get().lt(acc.get())?,
                            |arm| build_steps(arm, t, left, x.get(), &b),
                            |arm| build_steps(arm, t, right, x.get(), &b),
                        )?;
                        body.assign_local(&acc, next)?;
                        body.assign(
                            cells.place().index(j.get())?,
                            acc.get().wrapping_add(b.clone())?,
                        )?;
                        body.assign_local(&i, i.get().wrapping_add(V::u64(1))?)
                    })?;
                    acc.get().bit_xor(cells.get().index(V::u64(0))?)?
                }
                Program::Custom(build) => build(&mut block, &args)?,
                Program::Functions(_) | Program::Recursive { .. } => unreachable!(),
            };
            block.ret(result)
        })
        .unwrap_or_else(|e| panic!("{}: {e}", c.name));
    }
    m
}

pub fn module(cases: &[Case]) -> Module {
    builder(cases).finish().unwrap()
}

fn recursive(m: &mut ModuleBuilder, name: &str, scale: u64, mutual: bool) -> R<()> {
    use warpspec_lir::build::StagedArg as A;
    let word = Ty::Int(Int::U64);
    let count = Ty::Int(Int::U32);
    let array = Ty::Array(Box::new(word.clone()), 3);
    let pair = Ty::Tuple(vec![word.clone(), Ty::Bool]);
    let step = format!("{name}_step");
    let mix = format!("{name}_mix");
    let wide = format!("{name}_wide");
    let left = format!("{name}_left");
    let right = format!("{name}_right");
    m.func(&step, word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?;
        f.body().ret(x.get().wrapping_mul(V::u64(scale))?)
    })?;
    m.func(&mix, word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?;
        let mut b = f.body();
        let fold = |k| x.get().bit_xor(x.get().shift_right(V::u32(k))?);
        for k in [23, 17, 11, 7, 5] {
            b.assign_local(&x, b.call(&step, vec![A::value(fold(k)?)])?)?;
        }
        b.ret(fold(3)?)
    })?;
    m.func(&wide, Ty::Int(Int::U128), false, |f| {
        let x = f.param("x", Ty::Int(Int::U128), Pass::Value)?;
        let a = f.param("a", array.clone(), Pass::Ref)?;
        let n = f.param("n", count.clone(), Pass::Value)?;
        let mut b = f.body();
        b.if_then(n.get().eq(V::u32(0))?, |b| b.ret(x.get()))?;
        let y = x
            .get()
            .shift_right(V::u32(7))?
            .bit_xor(a.get().index(V::u64(0))?.cast(Int::U128)?)?;
        b.ret(b.call(
            &wide,
            vec![
                A::value(y),
                A::local_ref(&a),
                A::value(n.get().wrapping_sub(V::u32(1))?),
            ],
        )?)
    })?;
    m.declare_func(
        &right,
        vec![
            (Pass::Value, array.clone()),
            (Pass::Value, count.clone()),
            (Pass::Value, Ty::Bool),
        ],
        pair.clone(),
        false,
    )?;
    for side in [&left, &right] {
        m.func(side, pair.clone(), false, |f| {
            let a = f.param("a", array.clone(), Pass::Value)?;
            let n = f.param("n", count.clone(), Pass::Value)?;
            let add = f.param("add", Ty::Bool, Pass::Value)?;
            let mut b = f.body();
            let at = |i| a.get().index(V::u64(i));
            let args = |i, j, k, n| -> R<_> {
                Ok(vec![
                    A::value(V::array(word.clone(), vec![at(i)?, at(j)?, at(k)?])?),
                    A::value(n),
                    A::value(add.get().logical_not()?),
                ])
            };
            if side == &right {
                return b.ret(b.call(&left, args(2, 0, 1, n.get())?)?);
            }
            b.if_then(n.get().eq(V::u32(0))?, |b| {
                b.ret(V::tuple(vec![at(0)?.bit_xor(at(2)?)?, add.get()]))
            })?;
            b.assign(
                a.place().index(V::u64(0))?,
                b.call(&mix, vec![A::value(at(0)?)])?,
            )?;
            let next = if mutual { &right } else { &left };
            let r = b.let_val(
                "r",
                b.call(next, args(1, 2, 0, n.get().wrapping_sub(V::u32(1))?)?)?,
            )?;
            b.ret(V::tuple(vec![
                r.get().field(0)?.wrapping_add(at(0)?)?,
                r.get().field(1)?.logical_not()?,
            ]))
        })?;
    }
    m.func(name, word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?;
        let y = f.param("y", word.clone(), Pass::Value)?;
        let mut b = f.body();
        let z = b.call(&mix, vec![A::value(x.get().bit_xor(y.get())?)])?;
        let a = b.let_val("a", V::array(word, vec![x.get(), y.get(), z])?)?;
        let r = b.let_val(
            "r",
            b.call(
                &right,
                vec![
                    A::value(a.get()),
                    A::value(x.get().rem_trunc(V::u64(4))?.cast(Int::U32)?),
                    A::value(y.get().gt(x.get())?),
                ],
            )?,
        )?;
        let bits = y
            .get()
            .cast(Int::U128)?
            .shift_left(V::u32(64))?
            .bit_or(x.get().cast(Int::U128)?)?;
        let w = b.let_val(
            "w",
            b.call(
                &wide,
                vec![
                    A::value(bits),
                    A::local_ref(&a),
                    A::value(y.get().rem_trunc(V::u64(3))?.cast(Int::U32)?),
                ],
            )?,
        )?;
        b.ret(
            r.get()
                .field(0)?
                .bit_xor(a.get().index(V::u64(0))?)?
                .bit_xor(r.get().field(1)?.cast(Int::U64)?)?
                .bit_xor(w.get().cast(Int::U64)?)?
                .bit_xor(w.get().shift_right(V::u32(64))?.cast(Int::U64)?)?,
        )
    })
}
