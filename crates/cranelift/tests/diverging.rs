//! A subexpression that never returns leaves the rest of its statement unreachable; the
//! translation must still hand Cranelift terminated blocks, whether the divergence is in an
//! operand, a condition, a select, a `&&` or an emitted state, and whether or not the
//! function's end is reachable

use warpspec_cranelift::{CompiledModel, compile_functions};

use warpspec_lir::{
    VerifiedModule,
    build::{ModuleBuilder, StagedVal as V},
    ir::{Int, Pass, Ty},
    verify,
};

fn model() -> VerifiedModule {
    let mut base = warpspec_gen::fixtures::width(1).into_module();
    let mut m = ModuleBuilder::new();
    m.set_init(1, vec![0], 1);
    let u = Ty::Int(Int::U64);
    m.func("div", u.clone(), false, |f| {
        let mut b = f.body();
        b.infinite_loop(|_| Ok(()))?;
        b.ret(V::u64(0))
    })
    .unwrap();
    for name in NAMES {
        m.func(name, u.clone(), false, |f| {
            let a = f.param("a", u.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let div = b.call("div", vec![])?;
            let cond = div.clone().gt(a.clone())?;
            let q = || a.clone().div_trunc(a.clone().wrapping_sub(V::u64(1))?);
            let result = match name {
                "operand" => div.wrapping_add(a.clone())?,
                "cond_if" => {
                    b.if_then(cond, |b| b.ret(V::u64(1)))?;
                    a.clone()
                }
                "cond_while" => {
                    let n = b.let_val("n", a.clone())?;
                    b.while_loop(div.gt(n.get())?, |b| {
                        b.assign(n.place(), n.get().wrapping_add(V::u64(1))?)
                    })?;
                    n.get()
                }
                "select" => V::select(
                    cond,
                    q()?,
                    a.clone().rem_trunc(a.clone().wrapping_sub(V::u64(2))?)?,
                )?,
                "and" => cond.and(q()?.gt(V::u64(2))?)?.cast(Int::U64)?,
                _ => {
                    b.if_then(a.clone().eq(V::u64(3))?, |b| {
                        b.ret(div.wrapping_add(a.clone())?)
                    })?;
                    a.wrapping_add(V::u64(1))?
                }
            };
            b.ret(result)
        })
        .unwrap();
    }
    m.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f
            .param("s", Ty::Array(Box::new(u), 1), Pass::Ref)?
            .get()
            .index(V::u64(0))?;
        let mut b = f.body();
        b.if_then(s.clone().eq(V::u64(7))?, |b| {
            b.sink_emit(V::fill(b.call("div", vec![])?.wrapping_add(s)?, 1))
        })?;
        b.ret(V::u32(0))
    })
    .unwrap();
    base.funcs.retain(|f| f.name != "successors");
    base.funcs.extend(m.finish().unwrap().funcs);
    verify(base).expect("a well-formed module")
}

const NAMES: [&str; 6] = [
    "operand",
    "cond_if",
    "cond_while",
    "select",
    "and",
    "guarded",
];

#[test]
fn diverging_subexpressions_compile() {
    let m = model();
    let jit = compile_functions(&m, &NAMES).unwrap_or_else(|e| panic!("{e}"));
    let ptr = jit.ptr("guarded").expect("compiled");
    // SAFETY: guarded takes one u64 and returns one, and `jit` outlives the call
    let guarded = unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64) -> u64>(ptr) };
    // the path that avoids div still runs
    assert_eq!(guarded(4), 5);
}

#[test]
fn diverging_emitted_state_compiles() {
    let m = model();
    let model = CompiledModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let mut out = warpspec_cranelift::StateBuf::new(1);
    assert_eq!(model.successors(&[1], &mut out), 0);
}
