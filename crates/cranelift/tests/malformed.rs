//! Malformed IR the lowering never writes is refused with an error rather than compiled into
//! code that reads or writes the wrong memory, or a panic in the compiler: references whose
//! type differs from the parameter or local they bind, a value for a `&mut` parameter, a
//! bare `return` from a function with a value, undeclared parameter locals and slot functions
//! of the wrong signature. The verifier refuses what it can tell is malformed before Cranelift
//! sees it, and Cranelift what it alone knows, such as its entry points' signatures

use std::fmt;

use warpspec_cranelift::{CompiledModel, TracedModel, compile_functions};
use warpspec_lir::ir::{Arg, Expr, ExprKind, Func, Int, Local, Module, Stmt, Ty};
use warpspec_lir::{VerifiedModule, VerifyError, verify, verify_probe};

use warpspec_lir::{
    build::{ModuleBuilder, StagedArg as A, StagedVal as V},
    ir::Pass,
};
fn with_hash(width: u64) -> Module {
    let mut m = warpspec_gen::fixtures::width(1).into_module();
    let mut b = ModuleBuilder::new();
    let u = Ty::Int(Int::U64);
    b.func("fingerprint_hi", u.clone(), false, |f| {
        let s = f.param("s", u64_array(width), Pass::Ref)?;
        f.body()
            .ret(s.get().index(V::u64(width - 1))?.wrapping_add(V::u64(7))?)
    })
    .unwrap();
    b.func("g", u.clone(), false, |f| {
        let a = f.param("a", u64_array(2), Pass::Ref)?;
        f.body().ret(a.get().index(V::u64(0))?)
    })
    .unwrap();
    b.func("h", Ty::Unit, false, |f| {
        let a = f.param("a", u.clone(), Pass::RefMut)?;
        let mut b = f.body();
        b.assign(a.place(), V::u64(1))?;
        b.ret_unit()
    })
    .unwrap();
    for name in NAMES {
        b.func(name, u.clone(), false, |f| {
            let x = f.param("x", u.clone(), Pass::Value)?;
            let mut b = f.body();
            if name == "ret" {
                return b.ret(x.get());
            }
            let a = b.let_val("b", V::fill(x.get(), 2))?;
            if name == "let_ref" {
                let r = b.let_ref("r", a.place(), false)?;
                return b.ret(r.get().index(V::u64(1))?);
            }
            let y = b.let_val("y", x.get())?;
            b.call_stmt("h", vec![A::local_ref(&y)])?;
            b.ret(b.call("g", vec![A::local_ref(&a)])?.wrapping_add(y.get())?)
        })
        .unwrap();
    }
    m.funcs.extend(b.finish().unwrap().funcs);
    m
}
const NAMES: [&str; 3] = ["call_ref", "let_ref", "ret"];

fn model() -> Module {
    with_hash(1)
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

/// Why a malformed module never runs, and which item of it is at fault
#[derive(Debug)]
struct Refusal {
    item: String,
    reason: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.item, self.reason)
    }
}

/// The verifier's refusal of `m`, or, for a module that verifies, Cranelift's of `compile`
fn refusal<T>(
    m: Module,
    compile: impl FnOnce(&VerifiedModule) -> Result<T, warpspec_cranelift::Error>,
) -> Refusal {
    match verify(m) {
        Err(VerifyError::Malformed { item, reason }) => Refusal { item, reason },
        Err(e) => panic!("refused as no malformed module: {e}"),
        Ok(v) => match compile(&v) {
            Ok(_) => panic!("compiled malformed IR"),
            Err(e) => Refusal {
                item: e.item,
                reason: e.reason,
            },
        },
    }
}

/// Why `m`'s test functions never compile
fn refused(m: &Module) -> Refusal {
    refusal(m.clone(), |v| compile_functions(v, &NAMES))
}

#[test]
fn well_formed_functions_compile_and_run() {
    let m = verify_probe(model()).expect("a well-formed module");
    let jit = compile_functions(&m, &NAMES).unwrap_or_else(|e| panic!("{e}"));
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
    // g reads its parameter as a 4-word array while call_ref passes a 2-word one, which the
    // builder never writes, so the 4-word g comes from a builder of its own
    let mut b = ModuleBuilder::new();
    b.func("g", Ty::Int(Int::U64), false, |f| {
        let a = f.param("a", u64_array(4), Pass::Ref)?;
        f.body().ret(a.get().index(V::u64(0))?)
    })
    .unwrap();
    let wide = b.finish().unwrap().funcs.remove(0);
    let mut m = model();
    *func_mut(&mut m, "g") = wide;
    let e = refused(&m);
    assert_eq!(e.item, "call_ref");
    assert!(e.reason.contains("an argument of g"), "{e}");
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
    assert!(e.reason.contains("a reference's place"), "{e}");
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
    assert!(e.reason.contains("a bare return"), "{e}");
}

#[test]
fn undeclared_entry_point_parameter_is_refused() {
    let mut m = model();
    func_mut(&mut m, "fingerprint").params[0].local = Local(99);
    let e = refusal(m, CompiledModel::compile);
    assert_eq!(e.item, "fingerprint");
}

/// The second hash, which a `--fp128` run calls on one state as it calls `fingerprint`, is
/// refused when it reads more than a state, and compiles when it reads one
#[test]
fn second_hash_of_another_state_width_is_refused() {
    let wide = with_hash(2);
    let e = refusal(wide, CompiledModel::compile);
    assert_eq!(e.item, "fingerprint_hi");
    assert!(e.reason.contains("fn(&State) -> U64"), "{e}");

    let one = verify(with_hash(1)).expect("a well-formed module");
    let jit = CompiledModel::compile(&one).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(jit.fingerprint_hi(&[5]), Some(12));
}

fn traced_model() -> Module {
    warpspec_gen::fixtures::module("trace_hanoi").into_module()
}

fn traced_refused(m: &Module) -> Refusal {
    refusal(m.clone(), TracedModel::compile)
}

#[test]
fn enabled_of_another_state_width_is_refused() {
    let m = traced_model();
    TracedModel::compile(&verify(m.clone()).expect("a well-formed module"))
        .unwrap_or_else(|e| panic!("{e}"));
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
