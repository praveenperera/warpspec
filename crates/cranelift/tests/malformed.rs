//! Malformed IR the lowering never writes is refused with an error rather than compiled into
//! code that reads or writes the wrong memory, or a panic in the compiler: references whose
//! type differs from the parameter or local they bind, a value for a `&mut` parameter, a
//! bare `return` from a function with a value, undeclared parameter locals and slot functions
//! of the wrong signature

use warpspec_cranelift::{CompiledModel, Error, TracedModel, compile_functions};
use warpspec_lir::ir::{Arg, Expr, ExprKind, Func, Int, Local, Module, Stmt, Ty};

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
    0
}
pub fn invariants_hold(s: &State) -> u32 {
    0
}
pub fn fingerprint(s: &State) -> u64 {
    s[0]
}

fn g(a: &[u64; 2]) -> u64 {
    a[0]
}

fn h(a: &mut u64) {
    *a = 1;
}

pub fn call_ref(x: u64) -> u64 {
    let b = [x; 2];
    let mut y = x;
    h(&mut y);
    g(&b) + y
}

pub fn let_ref(x: u64) -> u64 {
    let b = [x; 2];
    let r = &b;
    r[1]
}

pub fn ret(x: u64) -> u64 {
    return x;
}
"#;

const NAMES: [&str; 3] = ["call_ref", "let_ref", "ret"];

fn model() -> Module {
    warpspec_lir::lower(SRC).expect("lowers")
}

fn func_mut<'a>(m: &'a mut Module, name: &str) -> &'a mut Func {
    m.funcs
        .iter_mut()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

fn u64_array(n: u64) -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), n)
}

/// The error compiling `m`'s test functions, which must fail
fn refused(m: &Module) -> Error {
    match compile_functions(m, &NAMES) {
        Ok(_) => panic!("compiled malformed IR"),
        Err(e) => e,
    }
}

#[test]
fn well_formed_functions_compile_and_run() {
    let jit = compile_functions(&model(), &NAMES).unwrap_or_else(|e| panic!("{e}"));
    let call = |name| {
        let ptr = jit.ptr(name).expect("compiled");
        // SAFETY: each takes one u64 and returns one, and `jit` outlives the call
        unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64) -> u64>(ptr) }
    };
    // g(&[5, 5]) + 1, after h sets y to 1
    assert_eq!(call("call_ref")(5), 6);
    assert_eq!(call("let_ref")(9), 9);
    assert_eq!(call("ret")(3), 3);
}

#[test]
fn reference_argument_of_another_type_is_refused() {
    let mut m = model();
    // g reads its parameter as a 4-word array while call_ref passes a 2-word one
    func_mut(&mut m, "g").locals[0].ty = u64_array(4);
    let e = refused(&m);
    assert_eq!(e.item, "call_ref");
    assert!(e.reason.contains("a reference to a"), "{e}");
}

#[test]
fn value_for_a_mut_parameter_is_refused() {
    let mut m = model();
    let f = func_mut(&mut m, "call_ref");
    let Stmt::Expr(Expr {
        kind: ExprKind::Call { func, args, .. },
        ..
    }) = &mut f.body.stmts[2]
    else {
        panic!("call_ref's third statement is the call of h");
    };
    assert_eq!(func, "h");
    args[0] = Arg::Value(Expr {
        kind: ExprKind::Local(Local(2)),
        ty: Ty::Int(Int::U64),
    });
    let e = refused(&m);
    assert_eq!(e.item, "call_ref");
    assert!(e.reason.contains("a value for a &mut parameter"), "{e}");
}

#[test]
fn let_ref_of_another_type_is_refused() {
    let mut m = model();
    let f = func_mut(&mut m, "let_ref");
    assert!(
        f.body
            .stmts
            .iter()
            .any(|s| matches!(s, Stmt::LetRef { .. })),
        "let_ref binds a reference"
    );
    // r names the 2-word b but claims 3 words
    f.locals[2].ty = u64_array(3);
    let e = refused(&m);
    assert_eq!(e.item, "let_ref");
    assert!(e.reason.contains("a reference r"), "{e}");
}

#[test]
fn bare_return_from_a_valued_function_is_refused() {
    let mut m = model();
    let f = func_mut(&mut m, "ret");
    let Some(Stmt::Return(v)) = f.body.stmts.first_mut() else {
        panic!("ret's body is a return");
    };
    *v = None;
    let e = refused(&m);
    assert_eq!(e.item, "ret");
    assert!(e.reason.contains("a return without"), "{e}");
}

#[test]
fn undeclared_entry_point_parameter_is_refused() {
    let mut m = model();
    func_mut(&mut m, "fingerprint").params[0].local = Local(99);
    let e = match CompiledModel::compile(&m) {
        Ok(_) => panic!("compiled malformed IR"),
        Err(e) => e,
    };
    assert_eq!(e.item, "fingerprint");
}

/// The second hash, which a `--fp128` run calls on one state as it calls `fingerprint`, is
/// refused when it reads more than a state, and compiles when it reads one
#[test]
fn second_hash_of_another_state_width_is_refused() {
    let src = format!("{SRC}\npub fn fingerprint_hi(s: &[u64; 2]) -> u64 {{\n    s[1]\n}}\n");
    let wide = warpspec_lir::lower(&src).expect("lowers");
    let e = match CompiledModel::compile(&wide) {
        Ok(_) => panic!("compiled a fingerprint_hi that reads past the state"),
        Err(e) => e,
    };
    assert_eq!(e.item, "fingerprint_hi");
    assert!(e.reason.contains("fn(&State) -> U64"), "{e}");

    let src = format!("{SRC}\npub fn fingerprint_hi(s: &State) -> u64 {{\n    s[0] + 7\n}}\n");
    let jit = CompiledModel::compile(&warpspec_lir::lower(&src).expect("lowers"))
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(jit.fingerprint_hi(&[5]), Some(12));
}

fn traced_model() -> Module {
    let src = std::fs::read_to_string(format!(
        "{}/../../model/gen/trace_hanoi.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    warpspec_lir::lower(&src).expect("lowers")
}

fn traced_refused(m: &Module) -> Error {
    match TracedModel::compile(m) {
        Ok(_) => panic!("compiled malformed IR"),
        Err(e) => e,
    }
}

#[test]
fn enabled_of_another_state_width_is_refused() {
    let m = traced_model();
    TracedModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let mut wide = m.clone();
    let words = wide.meta.words;
    let f = func_mut(&mut wide, "enabled");
    let p = f.params[0].local.0 as usize;
    f.locals[p].ty = u64_array(words + 1);
    let e = traced_refused(&wide);
    assert_eq!(e.item, "enabled");

    let mut sink = m.clone();
    func_mut(&mut sink, "enabled").sink = true;
    assert_eq!(traced_refused(&sink).item, "enabled");

    let mut undeclared = m;
    func_mut(&mut undeclared, "enabled").params[0].local = Local(999);
    assert_eq!(traced_refused(&undeclared).item, "enabled");
}
