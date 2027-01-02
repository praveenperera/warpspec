//! What a trap does to the code around it

use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
use warpspec_lir::ir::{Pass, Ty};

use super::*;

/// `sum(x, y)` checks two indices and a divisor one after the other. `climb(x, _)` adds element
/// `x` of `[0, 1]` to its counter until that is 3, which element 0 never makes it
fn module() -> Module {
    let u64_ty = Ty::Int(Int::U64);
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.func("sum", u64_ty.clone(), false, |f| {
        let x = f.param("x", u64_ty.clone(), Pass::Value)?.get();
        let y = f.param("y", u64_ty.clone(), Pass::Value)?.get();
        let mut b = f.body();
        let a = b.let_val("a", V::array(u64_ty.clone(), vec![V::u64(5), V::u64(7)])?)?;
        let sum = (a.get().index(x.clone())?).wrapping_add(a.get().index(y.clone())?)?;
        b.ret(sum.wrapping_add(x.div_trunc(y)?)?)
    })
    .unwrap();
    m.func("climb", u64_ty.clone(), false, |f| {
        let x = f.param("x", u64_ty.clone(), Pass::Value)?.get();
        f.param("y", u64_ty.clone(), Pass::Value)?;
        let mut b = f.body();
        let a = b.let_val("a", V::array(u64_ty.clone(), vec![V::u64(0), V::u64(1)])?)?;
        let n = b.let_val("n", V::u64(0))?;
        b.while_loop(n.get().lt(V::u64(3))?, |b| {
            b.assign_local(&n, n.get().wrapping_add(a.get().index(x.clone())?)?)?;
            b.if_then(n.get().eq(V::u64(0))?, |b| b.continue_loop())
        })?;
        b.ret(n.get())
    })
    .unwrap();
    m.finish().unwrap()
}

/// A trap ends the loop it is in, also through a `continue`, and its checks add no branch: the
/// one in `sum` skips the values a trap leaves, so threads that run it stay together
#[test]
fn a_trap_ends_its_loops_and_its_checks_do_not_branch() {
    let m = module();
    let cx = ModuleCx::new(&m).expect("a context");
    let mut data = DataSet::default();
    let funcs: Vec<Function> = ["sum", "climb"]
        .iter()
        .map(|&name| {
            let c = case::Case {
                name: name.to_string(),
                src: String::new(),
                program: case::Program::Chain(vec![]),
                params: vec![Int::U64; 2],
                ret: case::Ret::Int(Int::U64),
                rows: Vec::new(),
            };
            case_function(&cx, &mut data, &c).unwrap_or_else(|e| panic!("{name}: {e}"))
        })
        .collect();
    let branches = (funcs[0].body.insts.iter())
        .filter(|i| matches!(i, Inst::Bra { p: Some(_), .. } | Inst::BrxIdx { .. }))
        .count();
    assert_eq!(branches, 1);
    let target = Target::new(89).expect("sm_89");
    let p = Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs,
    };
    let mut mc = Machine::new(&p);
    for (name, args, want) in [
        ("sum", [0, 1], Some(12)),
        ("sum", [1, 1], Some(15)),
        ("sum", [1, 0], None),
        ("sum", [2, 1], None),
        ("sum", [0, 2], None),
        ("climb", [1, 0], Some(3)),
        ("climb", [2, 0], None),
    ] {
        let got = call_case(&mut mc, name, &args);
        assert_eq!(got, Ok(want.map(|v| vec![v])), "{name}{args:?}");
    }
    drop(mc);
    assembles(&p, "trap-flow");
}
