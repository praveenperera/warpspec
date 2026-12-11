//! Every checked-in model (model/gen and ptx/fixtures, and the directories of generated models
//! `WARPSPEC_PTX_MODELS` lists) and a synthetic model of each width 1..=64 words emits PTX
//! that ptxas assembles for sm_75, sm_80, sm_89 and sm_120, the architectures the CUDA backend
//! meets most: the search's module, its counterexample kernels included, and the
//! simulation's, a model that checks pruned states lowered with those checks. Skipped, saying
//! so, where there is no ptxas: `WARPSPEC_PTXAS` names it, else /usr/local/cuda/bin/ptxas or
//! one on PATH

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_ptx::{Target, emit, emit_simulation, lower_model};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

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
fn assemble(ptxas: &Path, dir: &Path, name: &str, src: &str) -> Result<(), String> {
    let m = lower_model(src).map_err(|b| b.to_string())?;
    for arch in ARCHS {
        let target = Target::parse(arch).expect("a known arch");
        let search = emit(&m, target).map_err(|b| format!("{arch}: {b}"))?;
        let simulation = emit_simulation(&m, target).map_err(|b| format!("{arch}: {b}"))?;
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
    let rs_in = |dir: &Path| -> Vec<PathBuf> {
        let mut paths: Vec<PathBuf> = std::fs::read_dir(dir)
            .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
            .filter_map(|e| Some(e.ok()?.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "rs"))
            .collect();
        paths.sort();
        paths
    };
    let mut paths = rs_in(&root().join("model/gen"));
    assert!(paths.len() >= 30, "{paths:?}");
    paths.extend(rs_in(&root().join("crates/ptx/fixtures")));
    if let Some(dirs) = std::env::var_os("WARPSPEC_PTX_MODELS") {
        for d in std::env::split_paths(&dirs) {
            paths.extend(rs_in(&d));
        }
    }
    let failed: Vec<String> = paths
        .iter()
        .filter_map(|path| {
            let name = path.file_stem()?.to_string_lossy().into_owned();
            let src = std::fs::read_to_string(path).expect("read the model");
            assemble(&ptxas, &dir, &name, &src)
                .err()
                .map(|e| format!("{name}: {e}"))
        })
        .collect();
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
}

/// A model of `w` words, in the generator's form, with a slot per word that bumps that word
/// through an index known only at run time, so the state lives in registers and in local
/// memory both
fn wide_model(w: u64, mix: &str) -> String {
    let init = vec!["0x0"; w as usize].join(", ");
    format!(
        r#"
pub const W: usize = {w};
pub const SLOTS: usize = {w};
pub const MASK_WORDS: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const VAR_NAMES: &[&str] = &["x"];
pub const SLOT_NAMES: &[&str] = &["Bump"];
pub type State = [u64; W];
#[derive(Clone, Copy)]
pub struct Params;
pub trait Sink {{
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}}
const BUILT: u32 = 0;
const CONSTRAINED: u32 = 1;
const DISABLED: u32 = 2;
const OVERFLOW: u32 = 3;
pub const INIT: [State; 1] = [[{init}]];
pub const INIT_GENERATED: u64 = 1;

#[inline(always)]
pub fn enabled(s: &State) -> [u64; MASK_WORDS] {{
    let mut m = [0u64; MASK_WORDS];
    let mut i = 0;
    while i < W {{
        m[0] |= ((s[i] < 2) as u64) << i;
        i += 1;
    }}
    m
}}

#[inline(always)]
fn build(s: &State, t: &mut State, k: u32) -> u32 {{
    let i = k as usize;
    t[i] = s[i].wrapping_add(1);
    (1 << 2) | BUILT
}}

#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {{
    let m = enabled(s);
    let mut n = 0u32;
    let mut w = 0;
    while w < MASK_WORDS {{
        let mut b = m[w];
        while b != 0 {{
            let k = (w as u32) * 64 + b.trailing_zeros();
            b &= b - 1;
            let mut t = *s;
            let r = build(s, &mut t, k);
            let c = r & 3;
            if c != DISABLED {{
                let mut j = r >> 2;
                while j > 0 {{
                    j -= 1;
                    n += 1;
                    sink.generated();
                    if c == BUILT {{
                        sink.emit(&t);
                    }} else if c == OVERFLOW {{
                        sink.overflow();
                    }}
                }}
            }}
        }}
        w += 1;
    }}
    n
}}

pub const INVARIANT_NAMES: &[&str] = &["Small"];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;

#[inline(always)]
pub fn invariants_hold(s: &State, p: &Params) -> u32 {{
    if !(s[W - 1] < 3) {{
        return 1;
    }}
    0
}}

#[inline(always)]
pub fn fingerprint(s: &State) -> u64 {{
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < W {{
        h = (h ^ s[i]).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }}
    {mix} | 1
}}
"#
    )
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
            assemble(&ptxas, &dir, &format!("w{w}"), &wide_model(w, "h"))
                .err()
                .map(|e| format!("W={w}: {e}"))
        })
        .collect();
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
}

#[test]
fn kernels_with_recursive_calls_and_large_locals_assemble() {
    let Some(ptxas) = ptxas() else { return };
    let dir = scratch("ptxas-calls");
    let src = format!(
        "{}\n{}\n{}",
        wide_model(1, "outlined(spill(h))"),
        include_str!("../fixtures/calls/outlined.rs"),
        include_str!("../fixtures/calls/spill.rs")
    );
    assemble(&ptxas, &dir, "calls", &src)
        .expect("assemble recursive device calls and local stores");
    std::fs::remove_dir_all(dir).unwrap();
}
