//! Integer operations across every width and cast pair
use super::case::{Case, INTS, Step, boundary, chain, cross, shift_amounts};
pub fn steps() -> Vec<Step> {
    use Step::*;
    let mut steps = vec![
        Add, Sub, Mul, Div, Rem, DivEuclid, RemEuclid, Shl, Shr, And, Or, Xor, Not, Neg, Reverse,
        Pop, Leading, Trailing, Min, Max, Select, Array, Less,
    ];
    steps.extend(INTS.map(Cast));
    steps
}
pub fn all() -> Vec<Case> {
    use super::case::{Program, Ret};
    use warpspec_lir::{build::StagedVal as V, ir::Int::U64};
    let mut out = Vec::new();
    out.push(Case {
        name: "rotate_array".into(),
        src: "fn rotate_array(a:u64,b:u64)->bool {
            let mut x=[a,b]; let mut i=0;
            while i<4 { x[i%2]=x[i%2].wrapping_add(i as u64); i+=1; }
            x[0]<x[1]
        }"
        .into(),
        params: vec![U64, U64],
        ret: Ret::Bool,
        rows: cross(&[boundary(U64), boundary(U64)], 100),
        program: Program::Custom(|b, args| {
            let x = b.let_val(
                "arr",
                V::array(warpspec_lir::ir::Ty::Int(U64), args.to_vec())?,
            )?;
            let i = b.let_val("i", V::u64(0))?;
            b.while_loop(i.get().lt(V::u64(4))?, |b| {
                let idx = i.get().rem_trunc(V::u64(2))?;
                b.assign(
                    x.place().index(idx.clone())?,
                    x.get().index(idx)?.wrapping_add(i.get())?,
                )?;
                b.assign_local(&i, i.get().wrapping_add(V::u64(1))?)
            })?;
            x.get().index(V::u64(0))?.lt(x.get().index(V::u64(1))?)
        }),
    });
    use warpspec_lir::ir::{Int::I128, Ty};
    out.push(Case {
        name: "wide_cases".into(),
        src: "fn wide_cases(a:i128,b:i128)->i128 {
            match a {i128::MIN=>b, -1|0=>1, i128::MAX=>-1, _=>a^b}
        }"
        .into(),
        params: vec![I128, I128],
        ret: Ret::Int(I128),
        rows: cross(&[boundary(I128), boundary(I128)], 100),
        program: Program::Custom(|b, args| {
            b.switch_val(Ty::Int(I128), args[0].clone(), |s| {
                s.arm(&[i128::MIN], |_| Ok(args[1].clone()))?;
                s.arm(&[-1, 0], |_| Ok(V::int_wrapping(I128, 1)))?;
                s.arm(&[i128::MAX], |_| Ok(V::int_wrapping(I128, -1)))?;
                s.default(|_| args[0].clone().bit_xor(args[1].clone()))
            })
        }),
    });
    for t in INTS {
        let a = boundary(t);
        let mut b = a.clone();
        b.extend(shift_amounts(t).into_iter().map(|x| t.wrap(x)));
        let rows = cross(&[a, b], 128);
        // widening before truncation exposes C++ integer promotion of narrow operands
        if t.bits() < 32 {
            let ty = super::case::rust_name(t);
            for step in [
                Step::Mul,
                Step::Not,
                Step::Shl,
                Step::Sub,
                Step::Xor,
                Step::Neg,
            ] {
                let name = format!("promote{}", out.len());
                let expr = step.rust(t);
                out.push(Case {
                    src: format!("fn {name}(x:{ty},b:{ty})->u64 {{ ({expr}) as u64 }}"),
                    name,
                    params: vec![t, t],
                    ret: Ret::Int(U64),
                    rows: rows.clone(),
                    program: Program::Widen(step),
                });
            }
        }
        for step in steps() {
            for program in [vec![step], vec![Step::Mul, step, Step::Add]] {
                out.push(chain(format!("c{}", out.len()), t, program, rows.clone()));
            }
        }
    }
    out
}
