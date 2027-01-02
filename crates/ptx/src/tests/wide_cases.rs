//! Wide aggregates, indexing, control flow and arithmetic for the PTX simulator
use warpspec_lir::{
    build::{BlockBuilder as Block, BuildResult as R, StagedVal as V},
    ir::{Int::*, Intrinsic, Ty},
};

pub(super) type Build = fn(&mut Block<'_, '_>, &[V]) -> R<V>;

pub(super) fn rev(_: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    let reverse =
        |t| V::intrinsic(Intrinsic::ReverseBits, vec![args[0].clone().cast(t)?])?.cast(U128);
    let mut x = reverse(U128)?.bit_xor(reverse(I128)?.shift_right(V::u32(1))?)?;
    for (t, shift) in [(U64, 3), (U32, 70), (U8, 120)] {
        x = x.bit_xor(reverse(t)?.shift_left(V::u32(shift))?)?;
    }
    Ok(x)
}

pub(super) fn table(b: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    let idx = |n| args[0].clone().rem_trunc(V::u64(n));
    let table = b.let_val(
        "wide",
        V::array(
            Ty::Int(U128),
            [0, 1, -1, 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210]
                .map(|n| V::int_wrapping(U128, n))
                .to_vec(),
        )?,
    )?;
    let pairs = [-5, i128::MIN, i128::MAX]
        .into_iter()
        .enumerate()
        .map(|(i, v)| {
            V::tuple(vec![
                V::int_wrapping(U8, i as i128 + 1),
                V::int_wrapping(I128, v),
            ])
        })
        .collect::<Vec<_>>();
    let pair = b
        .let_val("pairs", V::array(pairs[0].ty().clone(), pairs)?)?
        .get()
        .index(idx(3)?)?;
    table
        .get()
        .index(idx(4)?)?
        .bit_xor(pair.clone().field(1)?.cast(U128)?)?
        .bit_xor(pair.field(0)?.cast(U128)?)
}

pub(super) fn local(b: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    let [a, x] = [args[0].clone(), args[1].clone()];
    let u = |n| V::int_wrapping(U128, n);
    let v = b.let_val(
        "arr",
        V::array(
            Ty::Int(U128),
            vec![
                x.clone(),
                x.clone().bit_not()?,
                x.clone().wrapping_mul(u(3))?,
                x.clone().shift_right(V::u32(7))?,
                u(5),
                x.clone().bit_xor(u(255))?,
                x.clone().shift_left(V::u32(100))?,
                u(9),
            ],
        )?,
    )?;
    let idx = |x: V| x.rem_trunc(V::u64(8));
    b.assign(
        v.place().index(idx(a.clone())?)?,
        v.get()
            .index(idx(a.clone().wrapping_add(V::u64(1))?)?)?
            .wrapping_add(x)?,
    )?;
    let s = b.let_val("sum", u(0))?;
    let k = b.let_val("k", V::u64(0))?;
    b.while_loop(k.get().lt(V::u64(8))?, |b| {
        b.assign_local(
            &s,
            s.get()
                .bit_xor(v.get().index(k.get())?.shift_left(k.get())?)?,
        )?;
        b.assign_local(&k, k.get().wrapping_add(V::u64(1))?)
    })?;
    s.get()
        .bit_xor(v.get().index(idx(a.wrapping_mul(V::u64(3))?)?)?)
}

pub(super) fn tuple(b: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    let [a, x] = [args[0].clone(), args[1].clone()];
    let items = vec![
        V::tuple(vec![x.clone(), a.clone()]),
        V::tuple(vec![
            x.clone().wrapping_neg()?,
            a.clone().bit_xor(V::u64(1))?,
        ]),
        V::tuple(vec![x.shift_right(V::u32(3))?, V::u64(7)]),
    ];
    let t = b.let_val("pairs", V::array(items[0].ty().clone(), items)?)?;
    let i = a.clone().rem_trunc(V::u64(3))?;
    let j = a.clone().wrapping_add(V::u64(2))?.rem_trunc(V::u64(3))?;
    b.assign(
        t.place().index(i.clone())?.field(0)?,
        t.get().index(j)?.field(0)?.bit_xor(a.cast(I128)?)?,
    )?;
    let at = |n| t.get().index(V::u64(n))?.field(0);
    at(0)?
        .bit_xor(at(1)?.wrapping_add(at(2)?)?)?
        .bit_xor(t.get().index(i)?.field(1)?.cast(I128)?)
}

pub(super) fn r#match(b: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    b.switch_val(Ty::Int(U32), args[0].clone(), |s| {
        s.arm(&[0], |_| Ok(V::u32(1)))?;
        s.arm(&[1, 2], |_| Ok(V::u32(2)))?;
        s.arm(&[0xffff_ffff_ffff_ffff_ffff], |_| Ok(V::u32(3)))?;
        s.arm(&[-1], |_| Ok(V::u32(4)))?;
        s.default(|_| Ok(V::u32(5)))
    })
}

pub(super) fn cmp(_: &mut Block<'_, '_>, args: &[V]) -> R<V> {
    let pair = |i: usize, j: usize| {
        Ok::<_, warpspec_lir::build::BuildError>(V::tuple(vec![
            args[i].clone(),
            V::array(Ty::Int(I128), vec![args[j].clone(), args[i].clone()])?,
        ]))
    };
    let (x, y) = (pair(0, 1)?, pair(1, 0)?);
    x.clone()
        .lt(y.clone())?
        .cast(U32)?
        .bit_or(x.clone().eq(y.clone())?.cast(U32)?.shift_left(V::u32(1))?)?
        .bit_or(x.clone().ge(y.clone())?.cast(U32)?.shift_left(V::u32(2))?)?
        .bit_or(
            x.field(1)?
                .gt(y.field(1)?)?
                .cast(U32)?
                .shift_left(V::u32(3))?,
        )
}

#[test]
fn wide_arithmetic_matches_both_halves_and_traps() {
    let (cases, rows) = arithmetic();
    assert_eq!(super::run_cases(&cases), (rows, rows, 2));
}

/// Cases of every 128-bit operation, and the rows they have together
pub fn arithmetic() -> (Vec<super::case::Case>, usize) {
    use super::{
        case::{Step, chain},
        wm,
    };
    // force carry, borrow, the sign bit, shifts across a word and a quotient adjustment
    let word = 1i128 << 64;
    let values = [
        i128::MIN,
        i128::MIN + 1,
        -word - 1,
        -word,
        -3,
        -1,
        0,
        1,
        3,
        63,
        64,
        65,
        127,
        128,
        word - 1,
        word,
        word + 1,
        i128::MAX,
    ];
    let rows: Vec<_> = values
        .iter()
        .flat_map(|&a| values.iter().map(move |&b| vec![a, b]))
        .collect();
    let mut cases = Vec::new();
    for t in [I128, U128] {
        for step in [Step::Add, Step::Sub, Step::Mul, Step::Shl, Step::Shr] {
            cases.push(chain(
                format!("wide_{t:?}_{step:?}"),
                t,
                vec![step],
                rows.clone(),
            ));
        }
        // leave zero and MIN / -1 unguarded so a missing trap fails the comparison
        for (name, build) in [
            (
                "div",
                (|_: &mut Block<'_, '_>, a: &[V]| a[0].clone().div_trunc(a[1].clone())) as Build,
            ),
            ("rem", |_, a| a[0].clone().rem_trunc(a[1].clone())),
            ("div_euclid", |_, a| {
                V::intrinsic(Intrinsic::DivEuclid, a.to_vec())
            }),
            ("rem_euclid", |_, a| {
                V::intrinsic(Intrinsic::RemEuclid, a.to_vec())
            }),
        ] {
            cases.push(wm(
                &format!("wide_{t:?}_{name}"),
                build,
                &[t, t],
                t,
                rows.clone(),
            ));
        }
    }
    let expected = values.len() * values.len() * 18;
    (cases, expected)
}
