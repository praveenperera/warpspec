//! What every kernel is built from: parameters, loops over a launch's threads, state words,
//! and the counters added into the stats words

use warpspec_abi::kernel::INV_KEY_TOP;
use warpspec_abi::kernel::cuda::{ST_ADDED, ST_ERR, ST_GEN_ALL, ST_GEN_IN, ST_INV};

use crate::isa::{
    Atom, Body, Class, Cmp, Function, Inst, It, Kind, Mt, Op2, Reg, Space, Src, Sreg,
};

/// PTX kernel parameters are 64-bit words. Nullable pointers stay raw until
/// the kernel has ruled out null, before conversion to a global address.
#[derive(Clone, Copy)]
pub(crate) enum Param<'a> {
    Global(&'a str),
    Raw(&'a str),
}

use Param::{Global, Raw};

impl<'a> Param<'a> {
    pub(crate) fn name(self) -> &'a str {
        match self {
            Global(n) | Raw(n) => n,
        }
    }

    pub(crate) fn load(self, b: &mut Body) -> Reg {
        let d = b.reg(Class::B64);
        b.push(Inst::LdParam {
            d,
            name: self.name().to_string(),
        });
        if let Global(_) = self {
            let g = b.reg(Class::B64);
            b.push(Inst::CvtaGlobal { d: g, a: d });
            g
        } else {
            d
        }
    }
}

// One declaration binds the register and supplies its ABI name, in load order.
macro_rules! kernel_params {
    ($body:ident, $names:ident; $($kind:ident($reg:ident)),+ $(,)?) => {
        let params = [$($crate::kernels::Param::$kind(concat!("p_", stringify!($reg)))),+];
        let $names = params.map($crate::kernels::Param::name);
        let [$($reg),+] = params.map(|param| param.load(&mut $body));
    };
}
pub(crate) use kernel_params;

/// The liveness ABI supplies separate names and pointer flags.
pub(crate) fn params(b: &mut Body, names: &[&str], ptrs: &[bool]) -> Vec<Reg> {
    assert_eq!(names.len(), ptrs.len());
    names
        .iter()
        .zip(ptrs)
        .map(|(&name, &ptr)| {
            let p = if ptr { Global(name) } else { Raw(name) };
            p.load(b)
        })
        .collect()
}

pub(crate) fn entry(name: &str, params: &[&str], body: Body) -> Function {
    Function {
        name: name.to_string(),
        kind: Kind::Entry {
            params: params.iter().map(|p| p.to_string()).collect(),
        },
        body,
    }
}

/// `blockIdx.x * blockDim.x + threadIdx.x`, as a u64
pub(crate) fn tid(b: &mut Body) -> Reg {
    let (c, n, t) = (b.reg(Class::B32), b.reg(Class::B32), b.reg(Class::B32));
    b.push(Inst::Sreg {
        d: c,
        s: Sreg::CtaidX,
    });
    b.push(Inst::Sreg {
        d: n,
        s: Sreg::NtidX,
    });
    b.push(Inst::Sreg {
        d: t,
        s: Sreg::TidX,
    });
    let base = b.reg(Class::B64);
    b.push(Inst::MulWide {
        d: base,
        a: c,
        b: n,
    });
    let t64 = b.cvt(It::U64, It::U32, t);
    b.op2(Op2::Add, It::U64, base, t64)
}

/// `gridDim.x * blockDim.x`, the stride of a grid-stride loop, as a u64
fn nthreads(b: &mut Body) -> Reg {
    let (g, n) = (b.reg(Class::B32), b.reg(Class::B32));
    b.push(Inst::Sreg {
        d: g,
        s: Sreg::NctaidX,
    });
    b.push(Inst::Sreg {
        d: n,
        s: Sreg::NtidX,
    });
    let d = b.reg(Class::B64);
    b.push(Inst::MulWide { d, a: g, b: n });
    d
}

/// A grid-stride loop over `0..n`: the index register, and the labels of its test and its
/// end. The body ends with [`next_index`]
pub(super) fn stride_loop(b: &mut Body, n: Reg) -> (Reg, u32, u32) {
    let t = tid(b);
    let i = b.copy(t);
    let (top, end) = (b.label(), b.label());
    b.place(top);
    let out = b.setp(Cmp::Ge, It::U64, i, n);
    b.branch(out, true, end);
    (i, top, end)
}

/// Goes to `skip` when no lane of this thread's warp has an index below `n`, so that a warp
/// of a narrow or stopped level leaves before the warp reduction and the stats atomics
/// rather than add zeros to them; every lane of a warp shares the base, so all of them leave
pub(super) fn skip_idle_warp(b: &mut Body, n: Reg, skip: u32) {
    let t = tid(b);
    let x = b.reg(Class::B32);
    b.push(Inst::Sreg {
        d: x,
        s: Sreg::TidX,
    });
    let lane = b.op2(Op2::And, It::U32, x, 31);
    let lane = b.cvt(It::U64, It::U32, lane);
    let base = b.op2(Op2::Sub, It::U64, t, lane);
    let idle = b.setp(Cmp::Ge, It::U64, base, n);
    b.branch(idle, true, skip);
}

/// Steps `i` of a [`stride_loop`] by the grid's threads and goes back to its test
pub(super) fn next_index(b: &mut Body, i: Reg, top: u32) {
    let stride = nthreads(b);
    update(b, Op2::Add, It::U64, i, stride);
    b.goto(top);
}

/// The address of entry `i` of `words`-word entries at `base`
pub(crate) fn entry_addr(b: &mut Body, base: Reg, i: Reg, words: u64) -> Reg {
    let off = b.op2(Op2::Mul, It::U64, i, words * 8);
    b.op2(Op2::Add, It::U64, base, off)
}

/// The `w` words at `a`, from memory nothing writes while the kernel runs
pub(crate) fn load_state(b: &mut Body, a: Reg, w: u64) -> Vec<Reg> {
    (0..w)
        .map(|j| b.ld(Space::GlobalNc, Mt::U64, a, 8 * j as i64))
        .collect()
}

pub(crate) fn store_state(b: &mut Body, a: Reg, s: &[Reg]) {
    for (j, &v) in s.iter().enumerate() {
        b.push(Inst::St {
            sp: Space::Global,
            mt: Mt::U64,
            a,
            off: 8 * j as i64,
            v: Src::Reg(v),
        });
    }
}

/// `d = d op v`
pub(crate) fn update(b: &mut Body, op: Op2, t: It, d: Reg, v: impl Into<Src>) {
    b.push(Inst::Op2 {
        op,
        t,
        d,
        a: Src::Reg(d),
        b: v.into(),
    });
}

pub(crate) fn mov(b: &mut Body, d: Reg, v: impl Into<Src>) {
    b.push(Inst::Mov { d, a: v.into() });
}

/// The u64 `a` of the lane whose id is this one's xor `lane`
pub(crate) fn shfl64(b: &mut Body, a: Reg, lane: u32) -> Reg {
    let (lo, hi) = (b.reg(Class::B32), b.reg(Class::B32));
    b.push(Inst::Split { lo, hi, a });
    let (l2, h2) = (b.reg(Class::B32), b.reg(Class::B32));
    b.push(Inst::Shfl { d: l2, a: lo, lane });
    b.push(Inst::Shfl { d: h2, a: hi, lane });
    let d = b.reg(Class::B64);
    b.push(Inst::Join { d, lo: l2, hi: h2 });
    d
}

/// Warp-reduces the four counters and adds them into the stats words from lane 0; every lane of
/// the warp must reach this, so callers guard work with branches around it, never a return
pub(crate) fn flush(b: &mut Body, stats: Reg, counts: [Reg; 4]) {
    let [a, g, c, e] = counts;
    for o in [16, 8, 4, 2, 1] {
        for (r, op) in [(a, Op2::Add), (g, Op2::Add), (c, Op2::Add), (e, Op2::Or)] {
            let x = shfl64(b, r, o);
            update(b, op, It::U64, r, x);
        }
    }
    let t = b.reg(Class::B32);
    b.push(Inst::Sreg {
        d: t,
        s: Sreg::TidX,
    });
    let lane = b.op2(Op2::And, It::U32, t, 31);
    let not0 = b.setp(Cmp::Ne, It::U32, lane, 0);
    let done = b.label();
    b.branch(not0, true, done);
    for (at, r, op) in [
        (ST_GEN_ALL, a, Atom::Add),
        (ST_GEN_IN, g, Atom::Add),
        (ST_ADDED, c, Atom::Add),
        (ST_ERR, e, Atom::Or),
    ] {
        let d = b.reg(Class::B64);
        b.push(Inst::Atom {
            op,
            d,
            a: stats,
            off: at.offset() as i64,
            b: Src::Reg(r),
            c: None,
        });
    }
    b.place(done);
}

/// Adds a thread's lowest failed-invariant code to [`ST_INV`] as `INV_KEY_TOP - inv`, so the most
/// of them is the lowest code and zero means none
pub(crate) fn flush_inv(b: &mut Body, stats: Reg, inv: Reg) {
    let none = b.setp(Cmp::Eq, It::U32, inv, 0);
    let done = b.label();
    b.branch(none, true, done);
    let key = b.op2(Op2::Sub, It::U32, u64::from(INV_KEY_TOP), inv);
    let key = b.cvt(It::U64, It::U32, key);
    let d = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Max,
        d,
        a: stats,
        off: ST_INV.offset() as i64,
        b: Src::Reg(key),
        c: None,
    });
    b.place(done);
}

/// A device function of `params` registers of `classes`, its body empty
pub(crate) fn func(
    name: &str,
    classes: &[Class],
    ret: Option<Class>,
) -> (Function, Vec<Reg>, Option<Reg>) {
    let rets: Vec<Class> = ret.into_iter().collect();
    let (f, params, mut rets) = func_n(name, classes, &rets);
    (f, params, rets.pop())
}

/// [`func`] returning registers of `rets`, which must be 64-bit when there are several
pub(crate) fn func_n(
    name: &str,
    classes: &[Class],
    rets: &[Class],
) -> (Function, Vec<Reg>, Vec<Reg>) {
    let mut body = Body::default();
    let params: Vec<Reg> = classes.iter().map(|&c| body.reg(c)).collect();
    let rets: Vec<Reg> = rets.iter().map(|&c| body.reg(c)).collect();
    let f = Function {
        name: name.to_string(),
        kind: Kind::Func {
            params: params.clone(),
            rets: rets.clone(),
        },
        body,
    };
    (f, params, rets)
}

/// Returns `v` from a function whose return register is `ret`
pub(crate) fn ret_with(b: &mut Body, ret: Reg, v: impl Into<Src>) {
    mov(b, ret, v);
    b.push(Inst::Ret);
}

pub(crate) fn set_to(b: &mut Body, d: Reg, v: u64) {
    mov(b, d, Src::Imm(v));
}
