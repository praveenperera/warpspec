use std::cmp::Ordering;

use crate::gpu::Kind;
use crate::ir::{LocalDecl, Meta, Param};
use crate::{Dialect, verify};

use super::*;

type Word = [u32; 2];

fn pair(v: u64) -> Word {
    [v as u32, (v >> 32) as u32]
}

fn word([lo, hi]: Word) -> u64 {
    u64::from(lo) | (u64::from(hi) << 32)
}

fn add(a: Word, b: Word) -> Word {
    let lo = a[0].wrapping_add(b[0]);
    [
        lo,
        a[1].wrapping_add(b[1]).wrapping_add(u32::from(lo < a[0])),
    ]
}

fn sub(a: Word, b: Word) -> Word {
    [
        a[0].wrapping_sub(b[0]),
        a[1].wrapping_sub(b[1]).wrapping_sub(u32::from(a[0] < b[0])),
    ]
}

fn mul(a: Word, b: Word) -> Word {
    let a0 = a[0] & 65535;
    let a1 = a[0] >> 16;
    let b0 = b[0] & 65535;
    let b1 = b[0] >> 16;
    let p = a0 * b0;
    let m = a1 * b0 + (p >> 16);
    let n = a0 * b1 + (m & 65535);
    let hi = (a1 * b1)
        .wrapping_add(m >> 16)
        .wrapping_add(n >> 16)
        .wrapping_add(a[0].wrapping_mul(b[1]))
        .wrapping_add(a[1].wrapping_mul(b[0]));
    [a[0].wrapping_mul(b[0]), hi]
}

fn shl(a: Word, amount: u32) -> Word {
    let n = amount & 63;
    if n == 0 {
        return a;
    }
    if n >= 32 {
        return [0, a[0] << (n - 32)];
    }
    [a[0] << n, (a[1] << n) | (a[0] >> (32 - n))]
}

fn shr(a: Word, amount: u32) -> Word {
    let n = amount & 63;
    if n == 0 {
        return a;
    }
    if n >= 32 {
        return [a[1] >> (n - 32), 0];
    }
    [(a[0] >> n) | (a[1] << (32 - n)), a[1] >> n]
}

fn sar(a: Word, amount: u32) -> Word {
    let n = amount & 63;
    let hi = a[1] as i32;
    if n == 0 {
        return a;
    }
    if n >= 32 {
        return [(hi >> (n - 32)) as u32, (hi >> 31) as u32];
    }
    [(a[0] >> n) | (a[1] << (32 - n)), (hi >> n) as u32]
}

fn ucmp(a: Word, b: Word) -> i32 {
    if a[1] != b[1] {
        return if a[1] < b[1] { -1 } else { 1 };
    }
    i32::from(a[0] > b[0]) - i32::from(a[0] < b[0])
}

fn icmp(a: Word, b: Word) -> i32 {
    ucmp([a[0], a[1] ^ 0x80000000], [b[0], b[1] ^ 0x80000000])
}

fn udivrem(a: Word, b: Word) -> (Word, Word) {
    let mut q = [0, 0];
    let mut r = [0, 0];
    for i in (1..=64).rev() {
        r = shl(r, 1);
        r[0] |= shr(a, i - 1)[0] & 1;
        q = shl(q, 1);
        if ucmp(r, b) >= 0 {
            r = sub(r, b);
            q[0] |= 1;
        }
    }
    (q, r)
}

fn idivrem(a: Word, b: Word) -> (Word, Word) {
    let an = (a[1] as i32) < 0;
    let bn = (b[1] as i32) < 0;
    let ap = if an { sub([0, 0], a) } else { a };
    let bp = if bn { sub([0, 0], b) } else { b };
    let (q, r) = udivrem(ap, bp);
    (
        if an != bn { sub([0, 0], q) } else { q },
        if an { sub([0, 0], r) } else { r },
    )
}

fn idivrem_euclid(a: Word, b: Word) -> (Word, Word) {
    let (q, r) = idivrem(a, b);
    if (r[1] as i32) >= 0 {
        return (q, r);
    }
    let one = [1, 0];
    if (b[1] as i32) < 0 {
        return (add(q, one), sub(r, b));
    }
    (sub(q, one), add(r, b))
}

#[test]
fn word_algorithms_match_native_wrapping_integers() {
    let mut values = vec![
        0,
        1,
        2,
        3,
        u32::MAX as u64,
        1 << 32,
        (1 << 32) + 1,
        i64::MIN as u64,
        i64::MAX as u64,
        (-2i64) as u64,
        (-1i64) as u64,
    ];
    let mut x = 1u64;
    for _ in 0..64 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        values.push(x);
    }
    for a in values.iter().copied() {
        let aw = pair(a);
        let ai = a as i64;
        for n in [0, 1, 31, 32, 33, 63, 64, 65, u32::MAX] {
            assert_eq!(word(shl(aw, n)), a.wrapping_shl(n));
            assert_eq!(word(shr(aw, n)), a.wrapping_shr(n));
            assert_eq!(word(sar(aw, n)) as i64, ai.wrapping_shr(n));
        }
        let [lo, hi] = aw;
        let zeros_lo = if lo != 0 {
            lo.trailing_zeros()
        } else {
            32 + hi.trailing_zeros()
        };
        let zeros_hi = if hi != 0 {
            hi.leading_zeros()
        } else {
            32 + lo.leading_zeros()
        };
        assert_eq!(zeros_lo, a.trailing_zeros());
        assert_eq!(zeros_hi, a.leading_zeros());
        assert_eq!(lo.count_ones() + hi.count_ones(), a.count_ones());
        assert_eq!(lo, a as u32);
        assert_eq!(lo as i32, ai as i32);
        assert_eq!(word([lo, 0]), u64::from(lo));
        assert_eq!(
            word([lo, ((lo as i32) >> 31) as u32]) as i64,
            i64::from(lo as i32)
        );
        for b in values.iter().copied() {
            let bw = pair(b);
            let bi = b as i64;
            assert_eq!(word(add(aw, bw)), a.wrapping_add(b));
            assert_eq!(word(sub(aw, bw)), a.wrapping_sub(b));
            assert_eq!(word(mul(aw, bw)), a.wrapping_mul(b));
            assert_eq!(ucmp(aw, bw).cmp(&0), a.cmp(&b));
            assert_eq!(icmp(aw, bw).cmp(&0), ai.cmp(&bi));
            if let (Some(div), Some(rem)) = (a.checked_div(b), a.checked_rem(b)) {
                let (q, r) = udivrem(aw, bw);
                assert_eq!((word(q), word(r)), (div, rem), "{a} / {b}");
                let (q, r) = idivrem(aw, bw);
                assert_eq!(
                    (word(q) as i64, word(r) as i64),
                    (ai.wrapping_div(bi), ai.wrapping_rem(bi))
                );
                let (q, r) = idivrem_euclid(aw, bw);
                assert_eq!(
                    (word(q) as i64, word(r) as i64),
                    (ai.wrapping_div_euclid(bi), ai.wrapping_rem_euclid(bi))
                );
            }
        }
    }
    assert_eq!(icmp(pair(i64::MIN as u64), pair(0)).cmp(&0), Ordering::Less);
}

fn func(name: &str, types: &[(Ty, Pass)], ret: Ty, stmts: Vec<Stmt>) -> Func {
    Func {
        name: name.into(),
        sink: name == "successors",
        ret,
        labels: 0,
        params: types
            .iter()
            .enumerate()
            .map(|(i, (_, pass))| Param {
                local: Local(i as u32),
                pass: *pass,
            })
            .collect(),
        locals: types
            .iter()
            .map(|(ty, _)| LocalDecl {
                name: "var 💥".into(),
                ty: ty.clone(),
            })
            .collect(),
        body: Block { stmts },
    }
}

fn lit(i: Int, v: i128) -> Expr {
    Expr {
        ty: Ty::Int(i),
        kind: ExprKind::Int(v),
    }
}

fn ret(e: Expr) -> Stmt {
    Stmt::Return(Some(e))
}

fn get(ty: Ty, i: u32) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Local(Local(i)),
    }
}

fn at(ty: Ty, i: u32) -> Expr {
    Expr {
        ty: Ty::Int(Int::U64),
        kind: ExprKind::Index(Box::new(get(ty, i)), Box::new(lit(Int::U32, 0))),
    }
}

fn sample() -> Module {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let s = [(state.clone(), Pass::Ref)];
    let u32_ = Ty::Int(Int::U32);
    let u64_ = Ty::Int(Int::U64);
    let word0 = |i| Place::Index(Box::new(Place::Local(Local(i))), Box::new(lit(Int::U32, 0)));
    let mut build = func(
        "build",
        &[
            (state.clone(), Pass::Ref),
            (state.clone(), Pass::RefMut),
            (u32_.clone(), Pass::Value),
        ],
        u32_.clone(),
        vec![
            Stmt::LetRef {
                local: Local(3),
                place: word0(1),
                mutable: true,
            },
            Stmt::Expr(Expr {
                ty: Ty::Unit,
                kind: ExprKind::Call {
                    func: "var 🪐".into(),
                    args: vec![
                        Arg::Place(Place::Local(Local(3))),
                        Arg::Value(at(state.clone(), 0)),
                    ],
                    sink: false,
                },
            }),
            ret(lit(Int::U32, 4)),
        ],
    );
    build.locals.push(LocalDecl {
        name: "fn".into(),
        ty: u64_.clone(),
    });
    let update = func(
        "var 🪐",
        &[(u64_.clone(), Pass::RefMut), (u64_.clone(), Pass::Value)],
        Ty::Unit,
        vec![Stmt::Assign {
            place: Place::Local(Local(0)),
            value: Expr {
                ty: u64_.clone(),
                kind: ExprKind::Binary(
                    BinOp::Add,
                    Box::new(get(u64_.clone(), 1)),
                    Box::new(lit(Int::U64, 1)),
                ),
            },
        }],
    );
    let successors = func("successors", &s, u32_.clone(), vec![ret(lit(Int::U32, 1))]);
    let inv = func(
        "invariants_hold",
        &s,
        u32_.clone(),
        vec![Stmt::Switch {
            scrutinee: at(state.clone(), 0),
            arms: vec![
                Arm {
                    cases: vec![0, 1 << 32],
                    default: false,
                    body: Block {
                        stmts: vec![ret(lit(Int::U32, 1))],
                    },
                },
                Arm {
                    cases: vec![],
                    default: true,
                    body: Block {
                        stmts: vec![ret(lit(Int::U32, 0))],
                    },
                },
            ],
        }],
    );
    let fingerprint = func(
        "fingerprint",
        &s,
        u64_.clone(),
        vec![ret(at(state.clone(), 0))],
    );
    let enabled = func(
        "enabled",
        &s,
        state.clone(),
        vec![ret(Expr {
            ty: state,
            kind: ExprKind::Array(vec![lit(Int::U64, 1)]),
        })],
    );
    Module {
        consts: vec![],
        funcs: vec![successors, inv, fingerprint, enabled, build, update],
        meta: Meta {
            words: 1,
            ..Meta::default()
        },
        live: Default::default(),
        pruned_trace: None,
        intern: None,
    }
}

#[test]
fn webgpu_shader_has_packed_kernels_and_pointer_signatures() {
    let module = GpuModule::try_from(verify(sample()).unwrap()).unwrap();
    let shader = crate::emit(&module, Dialect::Wgsl).unwrap();
    assert_eq!(shader.matches("var<storage, read_write>").count(), 7);
    for name in [
        "ws_expand",
        "ws_step",
        "ws_expand_sym",
        "ws_sym_commit",
        "ws_tr_count",
        "ws_tr_emit",
        "ws_tr_eval",
        "ws_tr_ordered",
    ] {
        assert!(shader.contains(&format!("fn {name}(@builtin")), "{name}");
    }
    for pattern in [
        "ptr<function, State>",
        "ptr<function, WsWord>",
        "alias WsCursor = State;",
        "all(",
        "else {",
        "atomicCompareExchangeWeak",
        "atomicOr",
        "workgroupBarrier",
        "fn ws_add(",
        "fn ws_insert_at(",
        "fn ws_contains(",
    ] {
        assert!(shader.contains(pattern), "{pattern}");
    }
    for pattern in [
        "uint64_t",
        "device ",
        "thread ",
        "#include",
        "template<",
        "var 🪐",
        "var 💥",
        "fn ws_mul(",
    ] {
        assert!(!shader.contains(pattern), "{pattern}");
    }
    let subgroups = emit_with(&module, Options { subgroups: true }).unwrap();
    assert!(!shader.contains("enable subgroups;"));
    assert!(subgroups.starts_with("enable subgroups;\n"));
    assert!(subgroups.contains("subgroupAdd"));
    let mut nesting = 0;
    for ch in shader.chars() {
        nesting += match ch {
            '{' => 1,
            '}' => -1,
            _ => 0,
        };
        assert!(nesting >= 0);
    }
    assert_eq!(nesting, 0);
    let lowered = crate::lower_module(verify(sample()).unwrap(), "wgsl", Dialect::Wgsl).unwrap();
    assert!(
        lowered
            .capabilities()
            .entries
            .contains(&EntryPoint::Ordered)
    );
}

#[test]
fn typed_refusals_for_wide_and_recursive_functions() {
    for wide in [Int::U128, Int::I128] {
        let mut m = sample();
        m.funcs
            .push(func("wide", &[], Ty::Int(wide), vec![ret(lit(wide, 0))]));
        let gpu = GpuModule::try_from(verify(m).unwrap()).unwrap();
        assert_eq!(
            crate::emit(&gpu, Dialect::Wgsl).unwrap_err().kind,
            Kind::WideInteger {
                bits: 128,
                limit: 64
            }
        );
    }
    let mut m = sample();
    let ty = Ty::Int(Int::U32);
    let call = Expr {
        ty: ty.clone(),
        kind: ExprKind::Call {
            func: "cycle".into(),
            args: vec![],
            sink: false,
        },
    };
    m.funcs.push(func("cycle", &[], ty, vec![ret(call)]));
    let gpu = GpuModule::try_from(verify(m).unwrap()).unwrap();
    assert_eq!(
        crate::emit(&gpu, Dialect::Wgsl).unwrap_err().kind,
        Kind::UnsupportedConstruct
    );
}

#[test]
fn integer_ops_request_helpers_and_widen_small_types() {
    let mut module = sample();
    let mut stmts = Vec::new();
    for i in [Int::I64, Int::U64, Int::I8, Int::U16] {
        let ty = Ty::Int(i);
        for op in [
            BinOp::Sub,
            BinOp::Mul,
            BinOp::Div,
            BinOp::Rem,
            BinOp::Shl,
            BinOp::Shr,
            BinOp::Lt,
        ] {
            stmts.push(Stmt::Expr(Expr {
                ty: if op.is_cmp() { Ty::Bool } else { ty.clone() },
                kind: ExprKind::Binary(op, Box::new(lit(i, 2)), Box::new(lit(i, 1))),
            }));
        }
        for op in [
            Intrinsic::CountOnes,
            Intrinsic::LeadingZeros,
            Intrinsic::TrailingZeros,
        ] {
            stmts.push(Stmt::Expr(Expr {
                ty: Ty::Int(Int::U32),
                kind: ExprKind::Intrinsic(op, vec![lit(i, 1)]),
            }));
        }
        stmts.push(Stmt::Expr(Expr {
            ty: Ty::Int(Int::U32),
            kind: ExprKind::Cast(Box::new(lit(i, 2))),
        }));
    }
    for (from, to) in [
        (Int::I32, Int::I64),
        (Int::U32, Int::U64),
        (Int::I64, Int::I32),
    ] {
        stmts.push(Stmt::Expr(Expr {
            ty: Ty::Int(to),
            kind: ExprKind::Cast(Box::new(lit(from, 2))),
        }));
    }
    module.funcs.push(func("integer_ops", &[], Ty::Unit, stmts));
    let gpu = GpuModule::try_from(verify(module).unwrap()).unwrap();
    let shader = crate::emit(&gpu, Dialect::Wgsl).unwrap();
    for pattern in [
        "= ws_mul(",
        "= ws_idivrem(",
        "= ws_udivrem(",
        "= ws_sar(",
        "= ws_shr(",
        "= ws_shl(",
        "= ws_icmp(",
        "= ws_clz(",
        "= ws_ctz(",
        "= ws_popcount(",
        "<< 24u) >> 24u",
        "& 65535u)",
        "= ws_to_u32(",
        "= ws_to_i32(",
        "= ws_from_u32(",
        "= ws_from_i32(",
    ] {
        assert!(shader.contains(pattern), "{pattern}");
    }
}
