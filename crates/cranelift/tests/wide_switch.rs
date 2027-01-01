//! A `match` on a 128-bit integer, which Cranelift lowers as a chain of compares: each probe is
//! compiled by rustc into this test and from its source through the lowering and Cranelift,
//! and on every edge value the two builds and the LIR interpreter must agree bit for bit

use warpspec_cranelift::compile_functions;
use warpspec_lir::CheckCoverage;
use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::{Int, Stmt};

/// Defines each probe as Rust over a value's two halves and keeps its source and names, so the
/// test can compile the same text with Cranelift and run it on the interpreter
macro_rules! probes {
    ($(fn $name:ident($hi:ident: u64, $lo:ident: u64) -> u64 $body:block)*) => {
        $(fn $name($hi: u64, $lo: u64) -> u64 $body)*
        const NAMES: &[&str] = &[$(stringify!($name)),*];
        const FNS: &[fn(u64, u64) -> u64] = &[$($name),*];
    };
}

probes! {
    // an unsigned match with a value block, so its arms exit a labeled block
    fn w_u128(hi: u64, lo: u64) -> u64 {
        let x = (hi as u128) << 64 | lo as u128;
        let r: u64 = match x {
            0 => 1,
            18446744073709551615 => 2,
            18446744073709551616 => 3,
            340282366920938463463374607431768211455 => 4,
            170141183460469231731687303715884105728 => 5,
            1 | 5 | 7 => 6,
            _ => (x >> 64) as u64 ^ x as u64 ^ 0xdead,
        };
        r
    }

    // a signed match in tail position, so its arms return
    fn w_i128(hi: u64, lo: u64) -> u64 {
        let x = ((hi as u128) << 64 | lo as u128) as i128;
        match x {
            0 => 10,
            -1 => 11,
            18446744073709551615 => 12,
            18446744073709551616 => 13,
            -170141183460469231731687303715884105728 => 14,
            170141183460469231731687303715884105727 => 15,
            -18446744073709551616 | 2 | -2 => 16,
            _ => (x >> 64) as u64 ^ x as u64 ^ 0xbeef,
        }
    }

    // arms that write a local before giving their value
    fn w_effects(hi: u64, lo: u64) -> u64 {
        let x = (hi as u128) << 64 | lo as u128;
        let mut acc: u64 = 3;
        let r: u64 = match x {
            18446744073709551616 => {
                acc = acc.wrapping_mul(7);
                acc
            }
            _ => {
                acc = acc.wrapping_add(lo);
                acc ^ 1
            }
        };
        r.wrapping_add(acc)
    }

    // nested matches on both signs, the inner one in an arm of the outer
    fn w_nested(hi: u64, lo: u64) -> u64 {
        let x = (hi as u128) << 64 | lo as u128;
        let y = x as i128;
        match x {
            0 => 100,
            1 | 340282366920938463463374607431768211455 => match y {
                -1 => 101,
                _ => 102,
            },
            _ => match y {
                -170141183460469231731687303715884105728 => 103,
                170141183460469231731687303715884105727 => 104,
                _ => 105,
            },
        }
    }
}

/// The edge values every probe runs on, as halves
fn edges() -> Vec<(u64, u64)> {
    let values: [u128; 14] = [
        0,
        1,
        2,
        5,
        7,
        u128::MAX,
        u64::MAX as u128,
        u64::MAX as u128 + 1,
        i128::MIN as u128,
        i128::MAX as u128,
        (-2i128) as u128,
        (-(1i128 << 64)) as u128,
        1 << 100,
        0x1234_5678_9abc_def0_0fed_cba9_8765_4321,
    ];
    values
        .iter()
        .map(|&v| ((v >> 64) as u64, v as u64))
        .collect()
}

#[test]
fn wide_matches_agree_with_rustc_and_the_interpreter() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Pass, Ty},
    };
    let mut builder = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let u = Ty::Int(Int::U64);
    for &name in NAMES {
        builder
            .func(name, u.clone(), false, |f| {
                let hi = f.param("hi", u.clone(), Pass::Value)?.get();
                let lo = f.param("lo", u.clone(), Pass::Value)?.get();
                let mut b = f.body();
                let x = hi
                    .clone()
                    .cast(Int::U128)?
                    .shift_left(V::u32(64))?
                    .bit_or(lo.clone().cast(Int::U128)?)?;
                let y = x.clone().cast(Int::I128)?;
                let fallback = |k| hi.clone().bit_xor(lo.clone())?.bit_xor(V::u64(k));
                let limb = 1i128 << 64;
                let v = match name {
                    "w_u128" => b.switch_val(u.clone(), x, |sw| {
                        for (n, k) in [0, limb - 1, limb, -1, i128::MIN].into_iter().enumerate() {
                            sw.arm(&[k], |_| Ok(V::u64(n as u64 + 1)))?;
                        }
                        sw.arm(&[1, 5, 7], |_| Ok(V::u64(6)))?;
                        sw.default(|_| fallback(0xdead))
                    })?,
                    "w_i128" => b.switch_val(u.clone(), y, |sw| {
                        for (n, k) in [0, -1, limb - 1, limb, i128::MIN, i128::MAX]
                            .into_iter()
                            .enumerate()
                        {
                            sw.arm(&[k], |_| Ok(V::u64(n as u64 + 10)))?;
                        }
                        sw.arm(&[-limb, 2, -2], |_| Ok(V::u64(16)))?;
                        sw.default(|_| fallback(0xbeef))
                    })?,
                    "w_effects" => {
                        let acc = b.let_val("acc", V::u64(3))?;
                        let r = b.switch_val(u.clone(), x, |sw| {
                            sw.arm(&[limb], |b| {
                                b.assign(acc.place(), acc.get().wrapping_mul(V::u64(7))?)?;
                                Ok(acc.get())
                            })?;
                            sw.default(|b| {
                                b.assign(acc.place(), acc.get().wrapping_add(lo.clone())?)?;
                                acc.get().bit_xor(V::u64(1))
                            })
                        })?;
                        let r = b.let_val("r", r)?;
                        r.get().wrapping_add(acc.get())?
                    }
                    _ => b.switch_val(u.clone(), x, |sw| {
                        sw.arm(&[0], |_| Ok(V::u64(100)))?;
                        sw.arm(&[1, -1], |b| {
                            b.switch_val(u.clone(), y.clone(), |s| {
                                s.arm(&[-1], |_| Ok(V::u64(101)))?;
                                s.default(|_| Ok(V::u64(102)))
                            })
                        })?;
                        sw.default(|b| {
                            b.switch_val(u.clone(), y, |s| {
                                s.arm(&[i128::MIN], |_| Ok(V::u64(103)))?;
                                s.arm(&[i128::MAX], |_| Ok(V::u64(104)))?;
                                s.default(|_| Ok(V::u64(105)))
                            })
                        })
                    })?,
                };
                b.ret(v)
            })
            .unwrap();
    }
    let m = warpspec_lir::verify_probe(builder.finish().unwrap()).expect("a well-formed module");
    // every probe must reach the backend as a switch on a 128-bit integer
    for name in NAMES {
        let f = m.func(name).expect("a probe");
        assert!(
            has_wide_switch(&f.body),
            "{name} lowered to no 128-bit switch"
        );
    }
    let it = Interp::new(&m).expect("the module's constants evaluate");
    let jit = compile_functions(&m, NAMES).unwrap_or_else(|e| panic!("{e}"));
    let mut bad = Vec::new();
    for (name, rust) in NAMES.iter().zip(FNS) {
        // SAFETY: every probe takes two u64s and returns one, and `jit` outlives the calls
        let f = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(
                jit.ptr(name).expect("compiled"),
            )
        };
        for (hi, lo) in edges() {
            let want = rust(hi, lo);
            let interp = it
                .call(
                    name,
                    &mut [
                        Value::int(Int::U64, i128::from(hi)),
                        Value::int(Int::U64, i128::from(lo)),
                    ],
                    None,
                )
                .unwrap_or_else(|e| panic!("{name}: {e}"))
                .bits()
                .expect("a scalar");
            let got = f(hi, lo);
            if u128::from(got) != interp || got != want {
                bad.push(format!(
                    "{name}({hi:#x}, {lo:#x}): rustc {want:#x}, interpreter {interp:#x}, cranelift {got:#x}"
                ));
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn each_arm_of_the_wide_matches_is_taken() {
    // the edge values reach every arm, so no arm's lowering goes untested
    let arms: [(&str, &[u64]); 4] = [
        ("w_u128", &[1, 2, 3, 4, 5, 6]),
        ("w_i128", &[10, 11, 12, 13, 14, 15, 16]),
        ("w_nested", &[100, 101, 102, 103, 104, 105]),
        ("w_effects", &[42]),
    ];
    for (name, want) in arms {
        let f = FNS[NAMES.iter().position(|&n| n == name).expect("a probe")];
        let got: Vec<u64> = edges().into_iter().map(|(hi, lo)| f(hi, lo)).collect();
        for w in want {
            assert!(got.contains(w), "{name} never gives {w}: {got:?}");
        }
    }
}

fn has_wide_switch(b: &warpspec_lir::ir::Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Switch { scrutinee, arms } => {
            scrutinee.ty.int().is_some_and(|i| i.bits() == 128)
                || arms.iter().any(|a| has_wide_switch(&a.body))
        }
        Stmt::Let { init, .. } => has_wide_switch_in(init),
        Stmt::Return(Some(e)) | Stmt::Expr(e) => has_wide_switch_in(e),
        Stmt::Labeled { body, .. } | Stmt::Block(body) => has_wide_switch(body),
        _ => false,
    })
}

fn has_wide_switch_in(e: &warpspec_lir::ir::Expr) -> bool {
    match &e.kind {
        warpspec_lir::ir::ExprKind::Block { body, .. } => has_wide_switch(body),
        _ => false,
    }
}
