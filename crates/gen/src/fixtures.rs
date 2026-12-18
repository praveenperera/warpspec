//! Shared backend test inputs, staged from their TLA+ specifications
use crate::{catalog::GEN_MODELS, direct_lir};
use std::env;
use warpspec_lir::{Blocker, Dialect, Lowered, ProbeModule, VerifiedModule, verify};

fn stage(name: &str) -> crate::Model {
    stage_report(name).0
}

fn stage_report(name: &str) -> (crate::Model, crate::Report) {
    // the test checkout supplies the specs, not the installed generator package
    let cwd = env::current_dir().expect("read the backend test directory");
    let root = cwd
        .ancestors()
        .find(|dir| dir.join("crates/gen/src/fixtures.rs").is_file())
        .expect("run backend fixtures inside a WarpSpec checkout");
    let mut args = vec!["gen".into()];
    let staged;
    if let Some(g) = GEN_MODELS.iter().find(|g| g.name == name) {
        let dir = root.join("specs").join(g.dir);
        staged = g.stage_sources(&dir).unwrap();
        let dir = staged
            .as_ref()
            .map_or(dir.as_path(), tempfile::TempDir::path);
        args.extend([
            dir.join(g.spec),
            dir.join(g.cfg),
            "out.rs".into(),
            "--inline".into(),
        ]);
        args.extend(g.extra.iter().copied().map(std::path::PathBuf::from));
    } else {
        let stem: String = name
            .split('_')
            .map(|s| s[..1].to_ascii_uppercase() + &s[1..])
            .collect();
        let (dir, spec, cfg) = match name {
            "view_init_error" => ("specs/regress", "ViewEvalError", "ViewEvalErrorInit"),
            "sym_queue_grow" | "variant_msgs" | "view_eval_error" | "view_record" => {
                ("specs/regress", stem.as_str(), stem.as_str())
            }
            "QuantPacked" | "QuantSparse" | "QuantShapes" | "QuantMaps" => {
                ("tests/specs", name, name)
            }
            "view_init_grow" => ("tests/specs", stem.as_str(), stem.as_str()),
            "sum_count" => (
                "crates/ptx/fixtures/count_only",
                stem.as_str(),
                stem.as_str(),
            ),
            _ => ("crates/ptx/fixtures", stem.as_str(), stem.as_str()),
        };
        let dir = root.join(dir);
        args.extend([
            dir.join(format!("{spec}.tla")),
            dir.join(format!("{cfg}.cfg")),
            "out.rs".into(),
        ]);
        if name.starts_with("Quant") {
            args.extend(["--max-temps".into(), "10000".into()]);
        }
        if name == "abi_faults" {
            args.extend(["--int-bits".into(), "4".into()]);
        }
    }
    direct_lir::stage_model(args).unwrap_or_else(|e| panic!("{name}: {e:#}"))
}

fn build<M: Send>(
    name: &str,
    lower: fn(&crate::Model) -> Result<M, direct_lir::DirectLowerUnsupported>,
) -> M {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn_scoped(s, || {
                lower(&stage(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

/// Lower a fixture with the same checks as a verdict run
pub fn module(name: &str) -> VerifiedModule {
    build(name, direct_lir::lower)
}

/// A fixture's generated model file, as `--out` writes it, with its verdict module
pub fn rust_model(name: &str) -> direct_lir::RustModel {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::GEN_STACK)
            .spawn_scoped(s, || {
                let (model, report) = stage_report(name);
                direct_lir::rust_model(&model, &report).unwrap_or_else(|e| panic!("{name}: {e}"))
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

/// Lower a fixture for probes that omit discarded-state checks
pub fn probe(name: &str) -> ProbeModule {
    build(name, direct_lir::lower_skipping_pruned_checks)
}

/// Emit a fixture for a GPU backend
pub fn gpu(name: &str, dialect: Dialect) -> Result<Lowered, Blocker> {
    warpspec_lir::lower_module(module(name), name, dialect)
}

/// Emit a probe without discarded-state checks
pub fn gpu_probe(name: &str, dialect: Dialect) -> Result<Lowered, Blocker> {
    warpspec_lir::lower_module_skipping_pruned_checks(probe(name), name, dialect)
}

/// Exercise an unknown evaluation fault at the failing build of the ABI fixture
pub fn unknown_fault() -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal},
        ir::{Int, Pass, Ty},
    };
    let mut m = module("abi_faults").into_module();
    let mut b = ModuleBuilder::new();
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    b.func("fault", Ty::Int(Int::U32), false, |f| {
        f.param("s", state.clone(), Pass::Ref)?;
        f.param("t", state, Pass::RefMut)?;
        f.param("k", Ty::Int(Int::U32), Pass::Value)?;
        f.body().ret(StagedVal::u32(
            warpspec_abi::FaultKind::UnknownError.to_code(),
        ))
    })
    .unwrap();
    *m.funcs.iter_mut().find(|f| f.name == "fault").unwrap() = b.finish().unwrap().funcs.remove(0);
    verify(m).unwrap()
}

/// Dead writes and short-circuited reads whose indices fold to constants
pub fn traps() -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new();
    let ty = Ty::Int(Int::U64);
    for name in [
        "dead_oob",
        "dead_oob_inner",
        "dead_in_bounds",
        "guarded_oob",
        "tabled_oob",
    ] {
        m.func(name, ty.clone(), false, |f| {
            let x = f.param("x", ty.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let i = x
                .clone()
                .bit_and(V::u64(0))?
                .wrapping_add(V::u64(if name == "dead_oob_inner" { 2 } else { 1 }))?;
            let a = b.let_val("a", V::fill(V::u64(0), 1))?;
            match name {
                "guarded_oob" | "tabled_oob" => {
                    let read = a.get().index(i)?.eq(V::u64(0))?;
                    let cond = if name == "guarded_oob" {
                        x.ne(V::u64(0))?.and(read)?
                    } else {
                        read.and(V::bool(false))?
                    };
                    b.ret(cond.cast(Int::U64)?)
                }
                "dead_oob" => {
                    b.assign(a.place().index(i)?, V::u64(42))?;
                    b.ret(V::u64(7))
                }
                _ => {
                    let g = b.let_val("g", V::fill(V::fill(V::u64(0), 2), 1))?;
                    b.assign(g.place().index(V::u64(0))?.index(i)?, x)?;
                    b.ret(V::u64(7))
                }
            }
        })
        .unwrap();
    }
    verify(m.finish().unwrap()).unwrap()
}

/// Construct a model with a runtime word index for each enabled slot
pub fn width(w: u64) -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal},
        ir::{Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new();
    let u = Ty::Int(Int::U64);
    let state = Ty::Array(Box::new(u.clone()), w);
    let k = Ty::Int(Int::U32);
    m.set_init(w, vec![0; w as usize], 1)
        .set_invariants(vec!["Small".into()], true);
    m.add_abi_model_consts().unwrap();
    for (name, n) in [("W", w), ("SLOTS", w), ("MASK_WORDS", 1)] {
        m.add_u64_const(name, n).unwrap();
    }
    m.func("enabled", Ty::Array(Box::new(u.clone()), 1), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let bits = b.let_val("bits", V::u64(0))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            let v = s
                .get()
                .index(i.clone().into_val())?
                .lt(V::u64(2))?
                .cast(Int::U64)?
                .shift_left(i.into_val())?;
            b.assign(bits.place(), bits.get().bit_or(v)?)
        })?;
        b.ret(V::fill(bits.get(), 1))
    })
    .unwrap();
    m.func("build", k.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        let i = f.param("k", k.clone(), Pass::Value)?.get().cast(Int::U64)?;
        let mut b = f.body();
        b.assign(
            t.place().index(i.clone())?,
            s.get().index(i)?.wrapping_add(V::u64(1))?,
        )?;
        b.ret(V::u32(
            (1 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT,
        ))
    })
    .unwrap();
    m.func("successors", k.clone(), true, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let n = b.let_val("n", V::u32(0))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            let i = i.into_val();
            let x = s.get().index(i.clone())?;
            b.if_then(x.clone().lt(V::u64(2))?, |b| {
                let t = b.let_val("t", s.get())?;
                b.assign(t.place().index(i)?, x.wrapping_add(V::u64(1))?)?;
                b.sink_generated()?;
                b.sink_emit(t.get())?;
                b.assign(n.place(), n.get().wrapping_add(V::u32(1))?)
            })
        })?;
        b.ret(n.get())
    })
    .unwrap();
    m.func("invariants_hold", k, false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(
            s.get()
                .index(V::u64(w - 1))?
                .ge(V::u64(3))?
                .cast(Int::U32)?,
        )
    })
    .unwrap();
    m.func("fingerprint", u, false, |f| {
        let s = f.param("s", state, Pass::Ref)?;
        let mut b = f.body();
        let h = b.let_val("h", V::u64(0xcbf2_9ce4_8422_2325))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            b.assign(
                h.place(),
                h.get()
                    .bit_xor(s.get().index(i.into_val())?)?
                    .wrapping_mul(V::u64(0x0100_0000_01b3))?,
            )
        })?;
        b.ret(h.get().bit_or(V::u64(1))?)
    })
    .unwrap();
    verify(m.finish().unwrap()).unwrap()
}

/// The generated model file and the verdict module of one staged test model
pub fn differential(args: Vec<std::path::PathBuf>, handles: &[&str]) -> (String, VerifiedModule) {
    let (model, report) = direct_lir::stage_with_handles(args, handles).unwrap();
    let out = direct_lir::rust_model(&model, &report).unwrap();
    (out.src, out.module)
}
