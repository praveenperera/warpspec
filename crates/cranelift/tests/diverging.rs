//! A subexpression that never returns leaves the rest of its statement unreachable; the
//! translation must still hand Cranelift terminated blocks, whether the divergence is in an
//! operand, a condition, a select, a `&&` or an emitted state, and whether or not the
//! function's end is reachable

use warpspec_cranelift::{CompiledModel, compile_functions};

const SRC: &str = r#"
pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
pub trait Sink {
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {
    if s[0] == 7 {
        sink.emit(&[div() + s[0]]);
    }
    0
}
pub fn invariants_hold(s: &State) -> u32 {
    0
}
pub fn fingerprint(s: &State) -> u64 {
    s[0]
}

fn div() -> u64 {
    loop {}
    return 0;
}

pub fn operand(a: u64) -> u64 {
    let x: u64 = div() + a;
    x
}

pub fn cond_if(a: u64) -> u64 {
    if div() > a {
        return 1;
    }
    a
}

pub fn cond_while(a: u64) -> u64 {
    let mut n = a;
    while div() > n {
        n = n + 1;
    }
    n
}

pub fn select(a: u64) -> u64 {
    let y = if div() > a { a / (a - 1) } else { a % (a - 2) };
    y
}

pub fn and(a: u64) -> u64 {
    let c = div() > a && a / (a - 1) > 2;
    if c { 1 } else { 0 }
}

pub fn guarded(a: u64) -> u64 {
    if a == 3 {
        return div() + a;
    }
    a + 1
}
"#;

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
    let m = warpspec_lir::lower(SRC).expect("lowers");
    let jit = compile_functions(&m, &NAMES).unwrap_or_else(|e| panic!("{e}"));
    let ptr = jit.ptr("guarded").expect("compiled");
    // SAFETY: guarded takes one u64 and returns one, and `jit` outlives the call
    let guarded = unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64) -> u64>(ptr) };
    // the path that avoids div still runs
    assert_eq!(guarded(4), 5);
}

#[test]
fn diverging_emitted_state_compiles() {
    let m = warpspec_lir::lower(SRC).expect("lowers");
    let model = CompiledModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let mut out = warpspec_cranelift::StateBuf::new(1);
    assert_eq!(model.successors(&[1], &mut out), 0);
}
