//! Compare typed integer probes with native Rust on boundary and random operands
#[path = "support/ir.rs"]
pub mod ir;

use std::panic::{AssertUnwindSafe, catch_unwind};
use warpspec_cranelift::{CompiledFunctions, compile_functions};
use warpspec_lir::CheckCoverage;
use warpspec_lir::{
    build::{ModuleBuilder, StagedArg as A, StagedVal as V},
    ir::{Int::*, Intrinsic, Module, Pass, Ty},
    verify_probe,
};
const U: Ty = Ty::Int(U64);

/// `names` of `m` compiled, or why the verifier or Cranelift refuses them
fn compiled(m: Module, names: &[&str]) -> Result<CompiledFunctions, String> {
    let m = verify_probe(m).map_err(|e| e.to_string())?;
    compile_functions(&m, names).map_err(|e| e.to_string())
}

macro_rules! probes {
    ($($name:ident: $t:ident, $native:ident, $op:ident);*;) => {
        const NAMES:&[&str]=&[$(stringify!($name)),*];
        const FNS:&[fn(u64,u64)->u64]=&[$(|a,b| {
            let x=if $t==I128 {(a as i128)<<64} else {a as i128};
            (x as $native).$op(b as i64 as $native) as u64
        }),*];
        fn probes()->Module {
            let mut m=ModuleBuilder::new(CheckCoverage::UNPRUNED);
            $(m.func(stringify!($name),U,false,|f|{
                let a=f.param("a",U,Pass::Value)?.get().cast($t)?;
                let b=f.param("b",U,Pass::Value)?.get().cast(I64)?.cast($t)?;
                let x=if $t==I128 {a.shift_left(V::u32(64))?} else {a};
                let y=probes!(@build $op x b)?;
                f.body().ret(y.cast(U64)?)
            }).unwrap();)*
            m.finish().unwrap()
        }
    };
    (@build rem $a:ident $b:ident)=>{$a.rem_trunc($b)};
    (@build div $a:ident $b:ident)=>{$a.div_trunc($b)};
    (@build div_euclid $a:ident $b:ident)=>{V::intrinsic(Intrinsic::DivEuclid,vec![$a,$b])};
    (@build rem_euclid $a:ident $b:ident)=>{V::intrinsic(Intrinsic::RemEuclid,vec![$a,$b])};
}
use std::ops::{Div, Rem};
probes! {
p_rem_i8: I8, i8, rem;
p_rem_euclid_i8: I8, i8, rem_euclid;
p_rem_i16: I16, i16, rem;
p_rem_euclid_i16: I16, i16, rem_euclid;
p_rem_i32: I32, i32, rem;
p_rem_euclid_i32: I32, i32, rem_euclid;
p_rem_i64: I64, i64, rem;
p_rem_euclid_i64: I64, i64, rem_euclid;
p_rem_i128_min: I128, i128, rem;
p_rem_euclid_i128: I128, i128, rem_euclid;
p_div_euclid_i16: I16,i16,div_euclid;
p_div_euclid_i64: I64,i64,div_euclid;
p_div_i64: I64,i64,div;
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Boundary values of every width at both signs, then random ones
fn operands() -> Vec<u64> {
    let mut v = vec![0, 1, 2, 3, 5, 7, 8, 9, 63, 64, 65, 127, 128];
    for bits in [8u32, 16, 32, 64] {
        let max = u64::MAX >> (64 - bits);
        let min_signed = 1u64 << (bits - 1);
        v.extend([max, max - 1, min_signed, min_signed - 1, min_signed + 1]);
        // the same values sign-extended, as a narrow negative widened
        v.extend([max, min_signed].map(|x| ((x << (64 - bits)) as i64 >> (64 - bits)) as u64));
    }
    v.extend([-2i64, -3, -7, -100, -1000].map(|x| x as u64));
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    v.extend((0..100).map(|_| rng.next()));
    v.extend((0..20).map(|_| rng.next() % 300));
    v.sort_unstable();
    v.dedup();
    v
}

#[test]
fn probes_match_rustc_bit_for_bit() {
    let jit = compiled(probes(), NAMES).unwrap_or_else(|e| panic!("{e}"));
    let ops = operands();
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut mismatches = Vec::new();
    let (mut checked, mut skipped) = (0u64, 0u64);
    for (&name, &rustc) in NAMES.iter().zip(FNS) {
        let ptr = jit.ptr(name).expect("compiled");
        // SAFETY: every probe takes two u64s and returns one, the signature it was compiled
        // with, and `jit` outlives the calls
        let f = unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(ptr) };
        let before = checked;
        for &a in &ops {
            for &b in &ops {
                // division by zero and overflowing division panic in rustc and trap in the
                // compiled code; plain arithmetic that overflows panics in this debug build
                let Ok(want) = catch_unwind(AssertUnwindSafe(|| rustc(a, b))) else {
                    skipped += 1;
                    continue;
                };
                let got = f(a, b);
                if got != want && mismatches.len() < 20 {
                    mismatches.push(format!(
                        "{name}({a:#x}, {b:#x}): cranelift {got:#x}, rustc {want:#x}"
                    ));
                }
                checked += 1;
            }
        }
        // a probe that panics in rustc on most operands would compare almost nothing
        let calls = (ops.len() * ops.len()) as u64;
        if (checked - before) * 2 < calls {
            mismatches.push(format!(
                "{name}: only {} of {calls} calls compared",
                checked - before
            ));
        }
    }
    std::panic::set_hook(prev);
    eprintln!(
        "{} probes, {checked} calls agree, {skipped} panic in rustc",
        NAMES.len()
    );
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    assert!(checked > 100_000, "{checked}");
}

#[test]
fn errors_name_the_item_and_the_reason() {
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    b.declare_func("down", vec![(Pass::RefMut, U)], U, false)
        .unwrap();
    for name in ["down", "p_rec"] {
        b.func(name, U, false, |f| {
            let x = f.param(
                "x",
                U,
                if name == "down" {
                    Pass::RefMut
                } else {
                    Pass::Value
                },
            )?;
            let mut b = f.body();
            b.ret(b.call("down", vec![A::local_ref(&x)])?)
        })
        .unwrap();
    }
    let m = b.finish().unwrap();
    let e = compiled(m.clone(), &["p_rec"])
        .err()
        .expect("recursion fails");
    assert_eq!(e, "p_rec: down: a recursive reference call of down");

    let e = compiled(m, &["p_missing"]).err().expect("no such function");
    assert_eq!(e, "p_missing: the model has no such function");

    // a model must export its three entry points with the host's signatures
    let mut m = ir::increment().finish().unwrap();
    m.funcs.retain(|f| f.name != "fingerprint");
    let m = verify_probe(m).expect("a well-formed module");
    let e = warpspec_cranelift::CompiledProbe::compile(&m)
        .err()
        .expect("no fingerprint");
    assert_eq!(e.to_string(), "fingerprint: the model has no such function");
}

#[test]
fn malformed_ir_is_refused() {
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    b.meta_mut().words = 2;
    b.func("poke", Ty::Unit, false, |f| {
        let x = f.param("x", U, Pass::RefMut)?;
        let mut b = f.body();
        b.assign_local(&x, V::u64(1))?;
        b.ret_unit()
    })
    .unwrap();
    b.func("peek", Ty::Unit, false, |f| {
        let x = f.param("x", U, Pass::RefMut)?;
        let mut b = f.body();
        b.call_stmt("poke", vec![A::local_ref(&x)])?;
        b.ret_unit()
    })
    .unwrap();
    for name in ["poke", "peek"] {
        b.func(format!("p_{name}"), U, false, |f| {
            let mut b = f.body();
            let x = b.let_val("x", V::u64(0))?;
            b.call_stmt(name, vec![A::local_ref(&x)])?;
            b.ret(x.get())
        })
        .unwrap();
    }
    b.func("p_emit", Ty::Unit, true, |f| {
        let mut b = f.body();
        let w = b.let_val("w", V::fill(V::u64(1), 2))?;
        b.sink_emit(w.get())?;
        b.ret_unit()
    })
    .unwrap();
    let mut m = b.finish().unwrap();
    for name in ["poke", "peek"] {
        let mut invalid = m.clone();
        invalid
            .funcs
            .iter_mut()
            .find(|f| f.name == name)
            .unwrap()
            .params[0]
            .pass = Pass::Ref;
        let e = compiled(invalid, &[&format!("p_{name}")])
            .err()
            .expect("write through shared reference");
        assert_eq!(
            e,
            format!("p_{name}: {name}: a write through the shared reference x")
        );
    }
    m.meta.words = 1;
    let e = compiled(m, &["p_emit"]).err().expect("a wide emit");
    assert_eq!(
        e,
        "p_emit: an emitted state of type Array(Int(U64), 2), not Array(Int(U64), 1)"
    );
}

/// The probe `p_idx` with its `as usize` taken out, so it indexes with a u128
fn wide_index() -> warpspec_cranelift::CompiledFunctions {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.func("p_idx", U, false, |f| {
        let a = f.param("a", U, Pass::Value)?.get();
        let b = f.param("b", U, Pass::Value)?.get();
        let mut body = f.body();
        let arr = body.let_val("arr", V::array(U, vec![a.clone(), b.clone(), V::u64(7)])?)?;
        let idx = a
            .cast(U128)?
            .shift_left(V::u32(64))?
            .bit_or(b.cast(U128)?)?;
        body.ret(arr.get().index(idx.cast(U64)?)?)
    })
    .unwrap();
    use warpspec_lir::ir::{ExprKind, Stmt};
    let mut m = m.finish().unwrap();
    // bypass the builder's index type check to exercise the backend's high-word guard
    let Some(Stmt::Return(Some(e))) = m.funcs[0].body.stmts.last_mut() else {
        unreachable!()
    };
    let ExprKind::Index(_, idx) = &mut e.kind else {
        unreachable!()
    };
    let ExprKind::Cast(inner) = &idx.kind else {
        unreachable!()
    };
    **idx = (**inner).clone();
    compiled(m, &["p_idx"]).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn wide_index_past_u64_traps() {
    let jit = wide_index();
    // SAFETY: p_idx takes two u64s and returns one, and `jit` outlives the calls
    let f = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(
            jit.ptr("p_idx").expect("compiled"),
        )
    };
    assert_eq!(f(0, 2), 7);
    assert_eq!(f(0, 1), 1);
    if std::env::var_os("PROBE_WIDE_INDEX_CHILD").is_some() {
        // the index 1 << 64 truncates to 0, in bounds, unless the high word is checked
        let v = f(1, 0);
        println!("returned {v}");
        std::process::exit(0);
    }
    // the trap ends the process, so it runs in a child
    let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args(["--exact", "wide_index_past_u64_traps", "--nocapture"])
        .env("PROBE_WIDE_INDEX_CHILD", "1")
        .output()
        .expect("run the child");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success() && !stdout.contains("returned"),
        "an index of 1 << 64 did not trap: {:?}, {stdout}",
        out.status
    );
}

/// Calls `probe(a, b)` in a child process and gives whether the call ended the child, as a
/// trap or a panic in a runtime helper does, without returning
fn ends_process(test: &str, probe: &str, a: u64, b: u64) -> bool {
    let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args(["--exact", test, "--nocapture"])
        .env("PROBE_CHILD_CALL", format!("{probe} {a} {b}"))
        .output()
        .expect("run the child");
    let stdout = String::from_utf8_lossy(&out.stdout);
    !out.status.success() && !stdout.contains("returned")
}

/// In a child `ends_process` started, makes its one call and exits
fn child_call() {
    let Ok(call) = std::env::var("PROBE_CHILD_CALL") else {
        return;
    };
    let mut it = call.split(' ');
    let name = it.next().expect("a probe");
    let [a, b] =
        [it.next(), it.next()].map(|x| x.expect("an operand").parse::<u64>().expect("u64"));
    let m = probes();
    let jit = compiled(m, &[name]).unwrap_or_else(|e| panic!("{e}"));
    // SAFETY: every probe takes two u64s and returns one, and `jit` outlives the call
    let f = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(
            jit.ptr(name).expect("compiled"),
        )
    };
    println!("returned {}", f(a, b));
    std::process::exit(0);
}

#[test]
fn overflowing_division_traps() {
    child_call();
    let minus_one = u64::MAX;
    let cases = [
        ("p_rem_i8", 0x80),
        ("p_rem_i16", 0x8000),
        ("p_rem_i32", 0x8000_0000),
        ("p_rem_i64", 1 << 63),
        ("p_rem_euclid_i8", 0x80),
        ("p_rem_euclid_i16", 0x8000),
        ("p_rem_euclid_i32", 0x8000_0000),
        ("p_rem_euclid_i64", 1 << 63),
        ("p_div_euclid_i16", 0x8000),
        ("p_div_euclid_i64", 1 << 63),
        ("p_div_i64", 1 << 63),
        // 128-bit division runs in a Rust helper, whose panic aborts
        ("p_rem_i128_min", 1 << 63),
        ("p_rem_euclid_i128", 1 << 63),
    ];
    let mut wrong = Vec::new();
    for (probe, min) in cases {
        let f = FNS[NAMES.iter().position(|&n| n == probe).expect("a probe")];
        // rustc panics on MIN by -1, so the compiled code must stop too
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let panicked = catch_unwind(|| f(min, minus_one)).is_err();
        std::panic::set_hook(prev);
        assert!(panicked, "{probe}: rustc did not panic");
        if !ends_process("overflowing_division_traps", probe, min, minus_one) {
            wrong.push(probe);
        }
    }
    assert!(wrong.is_empty(), "MIN by -1 did not trap: {wrong:?}");
    // without the overflow the same probe returns
    assert!(!ends_process(
        "overflowing_division_traps",
        "p_rem_i8",
        0x80,
        2
    ));
}

#[test]
fn recursive_calls_keep_large_shared_rows_at_their_offsets() {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let row = Ty::Array(Box::new(U), 600);
    m.func("down", U, false, |f| {
        let a = f.param("a", row.clone(), Pass::Ref)?;
        let n = f.param("n", U, Pass::Value)?;
        let mut b = f.body();
        b.if_then(n.get().eq(V::u64(0))?, |b| {
            b.ret(a.get().index(V::u64(599))?)
        })?;
        let next = n.get().wrapping_sub(V::u64(1))?;
        let r = b.call("down", vec![A::local_ref(&a), A::value(next)])?;
        b.ret(r.wrapping_add(a.get().index(n.get())?)?)
    })
    .unwrap();
    m.func("row_sum", U, false, |f| {
        let a = f.param(
            "a",
            Ty::Array(Box::new(Ty::Array(Box::new(row), 2)), 2),
            Pass::Ref,
        )?;
        let i = f.param("i", U, Pass::Value)?;
        let mut b = f.body();
        let place = a.place().index(i.get())?.index(V::u64(1))?;
        b.ret(b.call("down", vec![A::place(place), A::value(V::u64(3))])?)
    })
    .unwrap();
    let jit = compiled(m.finish().unwrap(), &["row_sum"]).unwrap();
    let ptr = jit.ptr("row_sum").unwrap();
    type Grid = [[[u64; 600]; 2]; 2];
    // safety: the grid and index match the exported signature and the image stays live
    let sum = unsafe { std::mem::transmute::<*const u8, extern "C" fn(&Grid, u64) -> u64>(ptr) };
    let mut grid = [[[0; 600]; 2]; 2];
    grid[0][1][599] = 5;
    grid[1][1][599] = 7;
    grid[1][1][2] = 13;
    assert_eq!((sum(&grid, 0), sum(&grid, 1)), (5, 20));
    let target = warpspec_cranelift::target_id().unwrap();
    assert!(target.contains("enable_probestack = true"));
    assert!(target.contains("probestack_strategy = \"inline\""));
}
