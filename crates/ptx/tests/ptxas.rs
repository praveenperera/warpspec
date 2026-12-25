//! Each compiled model (recorded startup, typed IR and the directories of verified models
//! `WARPSPEC_PTX_MODELS` lists) and a synthetic model of each width 1..=64 words emits PTX
//! that ptxas assembles for sm_75, sm_80, sm_89 and sm_120, the architectures the CUDA backend
//! meets most: the search's module, its counterexample kernels included, and the
//! simulation's, a model that checks pruned states lowered with those checks. Skipped, saying
//! so, where there is no ptxas: `WARPSPEC_PTXAS` names it, else /usr/local/cuda/bin/ptxas or
//! one on PATH

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_abi::walk::StepRule;
use warpspec_lir::{GpuModule, ProbeModule, VerifiedModule, verify};
use warpspec_ptx::{Target, emit, emit_simulation, emit_skipping_pruned_checks};

#[path = "support/packed.rs"]
mod packed;

fn ptxas() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("WARPSPEC_PTXAS") {
        return Some(p.into());
    }
    let cuda = PathBuf::from("/usr/local/cuda/bin/ptxas");
    if cuda.is_file() {
        return Some(cuda);
    }
    match Command::new("ptxas").arg("--version").output() {
        Ok(output) => {
            assert!(
                output.status.success(),
                "ptxas --version failed: {output:?}"
            );
            Some("ptxas".into())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => panic!("cannot run ptxas: {e}"),
    }
}

const ARCHS: [&str; 4] = ["sm_75", "sm_80", "sm_89", "sm_120"];

/// The kernels each module must hold
const SEARCH: [&str; 4] = ["ws_tr_eval", "ws_tr_count", "ws_tr_emit", "ws_tr_ordered"];
const SIMULATION: [&str; 4] = [
    "ws_sim_start",
    "ws_sim_walk",
    "ws_sim_replay",
    "ws_sim_init",
];

/// The rule `--simulate` steps `m` by
fn by_action(m: &GpuModule<warpspec_lir::VerdictReady>) -> StepRule {
    let actions = m.meta.tlc_action_ids.iter().max().map_or(1, |a| a + 1);
    StepRule::Action { actions }
}

/// Assembles the search's and the simulation's modules of the model `src` for every arch in
/// [`ARCHS`], giving ptxas's errors
fn assemble(ptxas: &Path, dir: &Path, name: &str, m: &VerifiedModule) -> Result<(), String> {
    let m = &GpuModule::try_from(m.clone()).map_err(|b| b.to_string())?;
    for arch in ARCHS {
        let target = Target::parse(arch).expect("a known arch");
        let search = emit(m, target).map_err(|b| format!("{arch}: {b}"))?;
        let walks = |rule| emit_simulation(m, rule, target).map_err(|b| format!("{arch}: {b}"));
        let simulate = walks(by_action(m))?;
        let generate = walks(StepRule::Successor)?;
        for (what, ptx, entries) in [
            ("search", &search, &SEARCH[..]),
            ("simulate", &simulate, &SIMULATION[..]),
            ("generate", &generate, &SIMULATION[..]),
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

/// Assembles a probe-only model's search and counterexample kernels for every arch in [`ARCHS`]
fn assemble_probe(ptxas: &Path, dir: &Path, name: &str, m: &ProbeModule) -> Result<(), String> {
    let m = &GpuModule::try_from(m.clone()).map_err(|b| b.to_string())?;
    for arch in ARCHS {
        let target = Target::parse(arch).expect("a known arch");
        let search = emit_skipping_pruned_checks(m, target).map_err(|b| format!("{arch}: {b}"))?;
        for k in SEARCH {
            if !search.contains(&format!(".entry {k}(")) {
                return Err(format!("{arch}: the probe search module has no {k}"));
            }
        }
        let path = dir.join(format!("{name}_probe_{arch}.ptx"));
        std::fs::write(&path, &search).expect("write the PTX");
        let out = Command::new(ptxas)
            .args(["--gpu-name", arch, "-o"])
            .arg(dir.join(format!("{name}_probe_{arch}.cubin")))
            .arg(&path)
            .output()
            .expect("run ptxas");
        if !out.status.success() {
            return Err(format!(
                "{arch} probe: {}",
                String::from_utf8_lossy(&out.stderr)
                    .lines()
                    .take(8)
                    .collect::<Vec<_>>()
                    .join("\n")
            ));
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
    let models = packed::compiled_models();
    let mut failed: Vec<String> = models
        .iter()
        .filter_map(|(name, m, _)| {
            assemble(&ptxas, &dir, name, m)
                .err()
                .map(|e| format!("{name}: {e}"))
        })
        .collect();
    failed.extend(packed::probe_only_models().iter().filter_map(|(name, p)| {
        assemble_probe(&ptxas, &dir, name, p)
            .err()
            .map(|e| format!("{name} (probe): {e}"))
    }));
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
    let required = packed::corpus();
    assert!(required.len() >= 30, "{} models", required.len());
}

#[test]
fn ordered_cut_assembles() {
    let Some(ptxas) = ptxas() else {
        eprintln!("skipped: no ptxas");
        return;
    };
    let (m, _) = packed::recorded("ordered_cut").expect("compile OrderedCut");
    assemble(&ptxas, &scratch("ptxas-ordered-cut"), "ordered_cut", &m)
        .expect("assemble OrderedCut search, trace and simulation kernels");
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
            assemble(
                &ptxas,
                &dir,
                &format!("w{w}"),
                &warpspec_gen::fixtures::width(w),
            )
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
        let m = GpuModule::try_from(warpspec_gen::fixtures::width(words)).expect("a GPU module");
        assert_eq!(m.meta.words, words);
        assert!(!emit(&m, target).unwrap().is_empty());
        for rule in [by_action(&m), StepRule::Successor] {
            assert!(!emit_simulation(&m, rule, target).unwrap().is_empty());
        }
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
    let mut model = warpspec_gen::fixtures::width(1).into_module();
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
