//! Each compiled model (recorded startup, typed IR and the directories of verified models
//! `WARPSPEC_PTX_MODELS` lists) and a synthetic model of each width 1..=64 words emits PTX
//! that ptxas assembles for sm_75, sm_80, sm_89 and sm_120, the architectures the CUDA backend
//! meets most: the search's module, its counterexample kernels included, and the
//! simulation's, a model that checks pruned states lowered with those checks. Skipped, saying
//! so, where there is no ptxas: `WARPSPEC_PTXAS` names it, else /usr/local/cuda/bin/ptxas or
//! one on PATH

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_lir::{GpuModule, VerifiedModule, verify};
use warpspec_ptx::{Target, emit, emit_simulation};

mod migrated_packed;

fn ptxas() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("WARPSPEC_PTXAS") {
        return Some(p.into());
    }
    let cuda = PathBuf::from("/usr/local/cuda/bin/ptxas");
    if cuda.is_file() {
        return Some(cuda);
    }
    Command::new("ptxas")
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|_| "ptxas".into())
}

const ARCHS: [&str; 4] = ["sm_75", "sm_80", "sm_89", "sm_120"];

/// The kernels each module must hold
const SEARCH: [&str; 3] = ["ws_tr_eval", "ws_tr_count", "ws_tr_emit"];
const SIMULATION: [&str; 4] = [
    "ws_sim_start",
    "ws_sim_walk",
    "ws_sim_replay",
    "ws_sim_init",
];

/// Assembles the search's and the simulation's modules of the model `src` for every arch in
/// [`ARCHS`], giving ptxas's errors
fn assemble(ptxas: &Path, dir: &Path, name: &str, m: &VerifiedModule) -> Result<(), String> {
    let m = &GpuModule::try_from(m.clone()).map_err(|b| b.to_string())?;
    for arch in ARCHS {
        let target = Target::parse(arch).expect("a known arch");
        let search = emit(m, target).map_err(|b| format!("{arch}: {b}"))?;
        let simulation = emit_simulation(m, target).map_err(|b| format!("{arch}: {b}"))?;
        for (what, ptx, entries) in [
            ("search", &search, &SEARCH[..]),
            ("sim", &simulation, &SIMULATION[..]),
        ] {
            for k in entries {
                if !ptx.contains(&format!(".entry {k}(")) {
                    return Err(format!("{arch}: the {what} module has no {k}"));
                }
            }
            let path = dir.join(format!("{name}_{what}_{arch}.ptx"));
            std::fs::write(&path, ptx).expect("write the PTX");
            let out = Command::new(ptxas)
                .args(["--gpu-name", arch, "-o"])
                .arg(dir.join(format!("{name}_{what}_{arch}.cubin")))
                .arg(&path)
                .output()
                .expect("run ptxas");
            if !out.status.success() {
                return Err(format!(
                    "{arch} {what}: {}",
                    String::from_utf8_lossy(&out.stderr)
                        .lines()
                        .take(8)
                        .collect::<Vec<_>>()
                        .join("\n")
                ));
            }
        }
    }
    Ok(())
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

#[test]
fn every_model_assembles() {
    let Some(ptxas) = ptxas() else {
        eprintln!("skipped: no ptxas");
        return;
    };
    let dir = scratch("ptxas-models");
    let failed: Vec<String> = migrated_packed::corpus()
        .iter()
        .filter_map(|(name, m, _)| {
            assemble(&ptxas, &dir, name, m)
                .err()
                .map(|e| format!("{name}: {e}"))
        })
        .collect();
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
}

/// Construct a model with a runtime word index for each enabled slot
fn wide_model(w: u64) -> VerifiedModule {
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

#[test]
fn every_width_assembles() {
    let Some(ptxas) = ptxas() else {
        eprintln!("skipped: no ptxas");
        return;
    };
    let dir = scratch("ptxas-widths");
    let failed: Vec<String> = (1..=64)
        .filter_map(|w| {
            assemble(&ptxas, &dir, &format!("w{w}"), &wide_model(w))
                .err()
                .map(|e| format!("W={w}: {e}"))
        })
        .collect();
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
}

#[test]
fn width_fixtures_emit_without_an_assembler() {
    let target = Target::new(89).unwrap();
    for words in [1, 12, 18, 64] {
        let m = GpuModule::try_from(wide_model(words)).expect("a GPU module");
        assert_eq!(m.meta.words, words);
        assert!(!emit(&m, target).unwrap().is_empty());
        assert!(!emit_simulation(&m, target).unwrap().is_empty());
    }
}

#[path = "../fixtures/calls/outlined.rs"]
mod outlined;
#[path = "../fixtures/calls/spill.rs"]
mod spill;

#[test]
fn kernels_with_recursive_calls_and_large_locals_assemble() {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg as A, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let Some(ptxas) = ptxas() else { return };
    let dir = scratch("ptxas-calls");
    let mut model = wide_model(1).into_module();
    let mut m = ModuleBuilder::new();
    outlined::build(&mut m).unwrap();
    spill::build(&mut m).unwrap();
    let u = Ty::Int(Int::U64);
    m.func("fingerprint", u.clone(), false, |f| {
        let s = f.param("s", Ty::Array(Box::new(u), 1), Pass::Ref)?;
        let mut b = f.body();
        let h = V::u64(0xcbf2_9ce4_8422_2325)
            .bit_xor(s.get().index(V::u64(0))?)?
            .wrapping_mul(V::u64(0x0100_0000_01b3))?;
        let x = b.call("spill", vec![A::value(h)])?;
        b.ret(b.call("outlined", vec![A::value(x)])?.bit_or(V::u64(1))?)
    })
    .unwrap();
    model.funcs.retain(|f| f.name != "fingerprint");
    model.funcs.extend(m.finish().unwrap().funcs);
    let model = verify(model).expect("a verdict module");
    assemble(&ptxas, &dir, "calls", &model)
        .expect("assemble recursive device calls and local stores");
    std::fs::remove_dir_all(dir).unwrap();
}
