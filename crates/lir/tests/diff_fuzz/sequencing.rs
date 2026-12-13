//! Operand order and lexicographic comparisons against independent Rust expressions
use super::{
    case::{Case, Program, Ret, boundary},
    check,
};
use warpspec_lir::{
    build::{BuildResult as R, ModuleBuilder, StagedArg as A, StagedVal as V},
    ir::{ConstVal as C, Int::*, Intrinsic, Pass, Ty},
};
const U: Ty = Ty::Int(U32);

#[test]
fn ordered_operands_and_aggregate_comparisons() {
    let items = "fn bump(x: &mut u32) -> u32 {\n    *x = x.wrapping_mul(10).wrapping_add(1);\n    *x\n}\nfn pair(a: u32, b: u32) -> u32 {\n    a.wrapping_mul(10).wrapping_add(b)\n}\nfn step(i: &mut u64) -> u64 {\n    *i = i.wrapping_mul(3).wrapping_add(1);\n    *i\n}";
    let bodies = [
        "let mut x = a; pair(bump(&mut x), bump(&mut x))",
        "let mut x = a; x.wrapping_add(bump(&mut x))",
        "let mut x = a; bump(&mut x).min(x)",
        "let mut x = a; let mut q = [x; 3]; q[(x % 3) as usize] = bump(&mut x); q[0] ^ q[1] ^ q[2]",
        "let mut x = a; pair(x, { x += 1; x })",
        "let mut x = a; let r = &x; pair(*r, bump(&mut x))",
        "let mut x = a; let r = &mut x; pair(bump(r), x)",
        "let mut x = a; let r = &mut x; pair(*r, bump(&mut x))",
        "let mut x = a; let mut g = [[x; 2]; 2]; g[(x % 2) as usize][(bump(&mut x) % 2) as usize] = 1; g[0][0] ^ g[0][1] << 1 ^ g[1][0] << 2 ^ g[1][1] << 3",
        "let mut x = a; let t: (u32, u32, u32) = (bump(&mut x), x, bump(&mut x)); t.0 ^ t.1 ^ t.2 ^ x",
        "let mut x = a; let y = if x % 2 == 0 && bump(&mut x) > 5 { x } else { bump(&mut x) }; y ^ x",
        "let mut x = a; let mut n = 0u32; while bump(&mut x) % 7 != 0 { n += 1; if n > 20 { break; } if n % 3 == 0 { continue; } n += 1; } n ^ x",
        "let mut i = a as u64; let r = GRID[(step(&mut i) % 2) as usize]; r[0] as u32 ^ i as u32",
        "let mut g = GRID; g[1][2] = a as i16; (GRID == g) as u32 | ((g < GRID) as u32) << 1",
        "let g = [[a, 1], [2, a]]; (g < [[a, 2], [0, 0]]) as u32 | ((g == [[a, 1], [2, a]]) as u32) << 1 | (([g, g] >= [[[a, 1], [2, 0]], g]) as u32) << 2",
        "let t: (u32, i8) = (a, a as u8 as i8); let u: (u32, i8) = (a ^ 1, -1i8); (t < u) as u32 | ((t == t) as u32) << 1 | ((u > t) as u32) << 2 | (([t, u] < [t, t]) as u32) << 3",
        "let e: [u64; 0] = []; let f = NONE; ((e == f) as u32) | ((e < f) as u32) << 1 | ((e <= none()) as u32) << 2 ^ a",
        "let g = [NONE; 3]; let h: [[u64; 0]; 3] = [none(), [], NONE]; ((g == h) as u32) | ((g > h) as u32) << 1 ^ a.wrapping_mul(3)",
        "let t: ([u64; 0], u32) = (none(), a); let u: ([u64; 0], u32) = (NONE, a ^ 1); (t < u) as u32 | ((t == t) as u32) << 1 | (t.1 << 2)",
    ];
    let items = format!(
        "{items}\nconst GRID:[[i16;3];2]=[[-32768,-1,0],[1,255,i16::MAX]]; const NONE:[u64;0]=[]; fn none()->[u64;0]{{[]}}"
    );
    let builders: [fn(&mut ModuleBuilder) -> R<()>; 19] = [
        build::<0>,
        build::<1>,
        build::<2>,
        build::<3>,
        build::<4>,
        build::<5>,
        build::<6>,
        build::<7>,
        build::<8>,
        build::<9>,
        build::<10>,
        build::<11>,
        build::<12>,
        build::<13>,
        build::<14>,
        build::<15>,
        build::<16>,
        build::<17>,
        build::<18>,
    ];
    let cases: Vec<_> = bodies
        .into_iter()
        .enumerate()
        .map(|(i, body)| {
            let name = format!("sequenced{i}");
            let prefix = if i == 0 { items.as_str() } else { "" };
            Case {
                src: format!("{prefix}\nfn {name}(a:u32)->u32 {{ {body} }}"),
                name,
                program: Program::Functions(builders[i]),
                params: vec![U32],
                ret: Ret::Int(U32),
                rows: boundary(U32)
                    .into_iter()
                    .chain(0..20)
                    .map(|v| vec![v])
                    .collect(),
            }
        })
        .collect();
    check(&cases, "sequenced");
}

fn helpers(m: &mut ModuleBuilder) -> R<()> {
    for (name, t, k, one) in [
        ("bump", U, V::u32(10), V::u32(1)),
        ("step", Ty::Int(U64), V::u64(3), V::u64(1)),
    ] {
        m.func(name, t.clone(), false, |f| {
            let x = f.param("x", t, Pass::RefMut)?;
            let mut b = f.body();
            b.assign_local(&x, x.get().wrapping_mul(k)?.wrapping_add(one)?)?;
            b.ret(x.get())
        })?;
    }
    m.func("pair", U, false, |f| {
        let x = f.param("x", U, Pass::Value)?;
        let y = f.param("y", U, Pass::Value)?;
        f.body()
            .ret(x.get().wrapping_mul(V::u32(10))?.wrapping_add(y.get())?)
    })?;
    let empty = Ty::Array(Box::new(Ty::Int(U64)), 0);
    m.add_const("NONE", empty.clone(), C::Array(vec![]))?;
    let row = Ty::Array(Box::new(Ty::Int(I16)), 3);
    let rows = [[-32768, -1, 0], [1, 255, 32767]].map(|r| C::Array(r.map(C::Int).to_vec()));
    m.add_const("GRID", Ty::Array(Box::new(row), 2), C::Array(rows.to_vec()))?;
    m.func("none", empty, false, |f| {
        f.body().ret(V::array(Ty::Int(U64), vec![])?)
    })
}

fn bit(v: V, k: u32) -> R<V> {
    v.cast(U32)?.shift_left(V::u32(k))
}
fn two(a: V, b: V) -> R<V> {
    V::array(a.ty().clone(), vec![a, b])
}
fn build<const K: usize>(m: &mut ModuleBuilder) -> R<()> {
    if K == 0 {
        helpers(m)?;
    }
    m.func(format!("sequenced{K}"), U, false, |f| {
        let a = f.param("a", U, Pass::Value)?;
        let mut b = f.body();
        let x = b.let_val("x", a.get())?;
        let bump = b.call("bump", vec![A::local_ref(&x)])?;
        let pair = |a, b| vec![A::value(a), A::value(b)];
        let value = match K {
            0 => b.call("pair", pair(bump.clone(), bump))?,
            1 => x.get().wrapping_add(bump)?,
            2 => V::intrinsic(Intrinsic::Min, vec![bump, x.get()])?,
            3 => {
                let q = b.let_val("q", V::fill(x.get(), 3))?;
                b.assign(
                    q.place().index(x.get().rem_trunc(V::u32(3))?.cast(U64)?)?,
                    bump,
                )?;
                let at = |i| q.get().index(V::u64(i));
                at(0)?.bit_xor(at(1)?)?.bit_xor(at(2)?)?
            }
            4 => {
                let y = b.block_val(U, |b| {
                    b.assign_local(&x, x.get().wrapping_add(V::u32(1))?)?;
                    Ok(x.get())
                })?;
                b.call("pair", pair(x.get(), y))?
            }
            5..=7 => {
                let r = b.let_ref("r", x.place(), K != 5)?;
                let args = if K == 6 {
                    pair(b.call("bump", vec![A::local_ref(&r)])?, x.get())
                } else {
                    pair(r.get(), bump)
                };
                b.call("pair", args)?
            }
            8 => {
                let g = b.let_val("g", V::fill(V::fill(x.get(), 2), 2))?;
                let idx = |v: V| v.rem_trunc(V::u32(2))?.cast(U64);
                b.assign(
                    g.place().index(idx(x.get())?)?.index(idx(bump)?)?,
                    V::u32(1),
                )?;
                let mut v = V::u32(0);
                for i in 0..4u32 {
                    let cell = g
                        .get()
                        .index(V::u32(i / 2).cast(U64)?)?
                        .index(V::u32(i % 2).cast(U64)?)?;
                    v = v.bit_xor(cell.shift_left(V::u32(i))?)?;
                }
                v
            }
            9 => {
                let t = b.let_val("t", V::tuple(vec![bump.clone(), x.get(), bump]))?;
                t.get()
                    .field(0)?
                    .bit_xor(t.get().field(1)?)?
                    .bit_xor(t.get().field(2)?)?
                    .bit_xor(x.get())?
            }
            10 => {
                let cond = x
                    .get()
                    .rem_trunc(V::u32(2))?
                    .eq(V::u32(0))?
                    .and(bump.clone().gt(V::u32(5))?)?;
                let y = b.let_val("y", V::select(cond, x.get(), bump)?)?;
                y.get().bit_xor(x.get())?
            }
            11 => {
                let n = b.let_val("n", V::u32(0))?;
                b.while_loop(bump.rem_trunc(V::u32(7))?.ne(V::u32(0))?, |b| {
                    b.assign_local(&n, n.get().wrapping_add(V::u32(1))?)?;
                    b.if_then(n.get().gt(V::u32(20))?, |b| b.break_loop())?;
                    b.if_then(n.get().rem_trunc(V::u32(3))?.eq(V::u32(0))?, |b| {
                        b.continue_loop()
                    })?;
                    b.assign_local(&n, n.get().wrapping_add(V::u32(1))?)
                })?;
                n.get().bit_xor(x.get())?
            }
            12 => {
                let i = b.let_val("i", a.get().cast(U64)?)?;
                let idx = b
                    .call("step", vec![A::local_ref(&i)])?
                    .rem_trunc(V::u64(2))?;
                let r = b.let_val("r", b.const_val("GRID")?.index(idx)?)?;
                r.get()
                    .index(V::u64(0))?
                    .cast(U32)?
                    .bit_xor(i.get().cast(U32)?)?
            }
            13 => {
                let grid = b.const_val("GRID")?;
                let g = b.let_val("g", grid.clone())?;
                b.assign(
                    g.place().index(V::u64(1))?.index(V::u64(2))?,
                    a.get().cast(I16)?,
                )?;
                grid.clone()
                    .eq(g.get())?
                    .cast(U32)?
                    .bit_or(bit(g.get().lt(grid)?, 1)?)?
            }
            14 => {
                let matrix = |x, y| two(two(a.get(), V::u32(x))?, two(V::u32(2), y)?);
                let g = b.let_val("g", matrix(1, a.get())?)?;
                let other = two(two(a.get(), V::u32(2))?, V::fill(V::u32(0), 2))?;
                let ge = two(g.get(), g.get())?.ge(two(matrix(1, V::u32(0))?, g.get())?)?;
                g.get()
                    .lt(other)?
                    .cast(U32)?
                    .bit_or(bit(g.get().eq(matrix(1, a.get())?)?, 1)?)?
                    .bit_or(bit(ge, 2)?)?
            }
            15 => {
                let t = b.let_val("t", V::tuple(vec![a.get(), a.get().cast(U8)?.cast(I8)?]))?;
                let u = b.let_val("u", V::tuple(vec![a.get().bit_xor(V::u32(1))?, V::i8(-1)]))?;
                let lt = two(t.get(), u.get())?.lt(two(t.get(), t.get())?)?;
                t.get()
                    .lt(u.get())?
                    .cast(U32)?
                    .bit_or(bit(t.get().eq(t.get())?, 1)?)?
                    .bit_or(bit(u.get().gt(t.get())?, 2)?)?
                    .bit_or(bit(lt, 3)?)?
            }
            16 => {
                let e = b.let_val("e", V::array(Ty::Int(U64), vec![])?)?;
                let f = b.let_val("f", b.const_val("NONE")?)?;
                let le = e.get().le(b.call("none", vec![])?)?;
                e.get()
                    .eq(f.get())?
                    .cast(U32)?
                    .bit_or(bit(e.get().lt(f.get())?, 1)?)?
                    .bit_or(bit(le, 2)?.bit_xor(a.get())?)?
            }
            17 => {
                let none = b.const_val("NONE")?;
                let g = b.let_val("g", V::fill(none.clone(), 3))?;
                let h = b.let_val(
                    "h",
                    V::array(
                        none.ty().clone(),
                        vec![
                            b.call("none", vec![])?,
                            V::array(Ty::Int(U64), vec![])?,
                            none,
                        ],
                    )?,
                )?;
                g.get().eq(h.get())?.cast(U32)?.bit_or(
                    bit(g.get().gt(h.get())?, 1)?.bit_xor(a.get().wrapping_mul(V::u32(3))?)?,
                )?
            }
            18 => {
                let t = b.let_val("t", V::tuple(vec![b.call("none", vec![])?, a.get()]))?;
                let u = b.let_val(
                    "u",
                    V::tuple(vec![b.const_val("NONE")?, a.get().bit_xor(V::u32(1))?]),
                )?;
                t.get()
                    .lt(u.get())?
                    .cast(U32)?
                    .bit_or(bit(t.get().eq(t.get())?, 1)?)?
                    .bit_or(t.get().field(1)?.shift_left(V::u32(2))?)?
            }
            _ => unreachable!(),
        };
        b.ret(value)
    })
}
