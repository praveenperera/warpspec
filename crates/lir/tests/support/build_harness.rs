//! Shared helpers for the direct-builder tests: scratch directories, compiling and running
//! `rust_emit` output with rustc, and running C-family output through a host C++ compiler

#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_lir::ir::Module;
use warpspec_lir::{Dialect, GpuModule, Probe, ProbeModule, emit, verify_probe};

/// `m` verified as a probe, which every emitter takes
pub fn probe(m: &Module) -> ProbeModule {
    verify_probe(m.clone()).expect("a well-typed module")
}

/// `m` verified for the C-family emitters
pub fn gpu(m: &Module) -> GpuModule<Probe> {
    GpuModule::try_from(probe(m)).expect("a module the GPU runs")
}

pub fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("build-api-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

pub fn rustc_bin() -> String {
    std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into())
}

pub fn compile_and_run_rust(src_path: &Path, exe_path: &Path) -> String {
    let out = Command::new(rustc_bin())
        .args([
            "--edition",
            "2024",
            "-C",
            "opt-level=1",
            "-C",
            "overflow-checks=on",
            "-D",
            "warnings",
            "-o",
        ])
        .arg(exe_path)
        .arg(src_path)
        .output()
        .expect("spawn rustc");
    assert!(
        out.status.success(),
        "rustc failed on {}:\n{}",
        src_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(exe_path).output().expect("run binary");
    assert!(
        run.status.success(),
        "binary {} failed ({}):\n{}",
        exe_path.display(),
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8(run.stdout).expect("utf-8 stdout")
}

#[cfg(unix)]
/// Emits a model with the host definitions for its target dialect
pub fn host_source(m: &Module, d: Dialect) -> String {
    let code = emit(&gpu(m), d).expect("emit C-family");
    let lir_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let host_dir = lir_dir.join("tests/host");
    let head = match d {
        Dialect::Wgsl => unreachable!("C-family oracle"),
        Dialect::Msl => {
            let prelude: String =
                std::fs::read_to_string(lir_dir.join("../metal/msl/prelude.metal"))
                    .expect("MSL prelude")
                    .lines()
                    .filter(|l| {
                        !l.starts_with("#include <metal_stdlib>")
                            && !l.starts_with("using namespace")
                    })
                    .map(|l| format!("{l}\n"))
                    .collect();
            format!(
                "#include <cstdio>\n#include \"{}\"\n#define WS_W {}\n{prelude}\n",
                host_dir.join("msl_shim.h").display(),
                m.meta.words
            )
        }
        Dialect::Cuda => format!(
            "#include <cstdio>\n#define WS_W {}\n#include \"{}\"\n",
            m.meta.words,
            host_dir.join("cuda_prelude.h").display()
        ),
    };
    format!("{head}{code}")
}

#[cfg(unix)]
pub fn run_c_host_bfs(m: &warpspec_lir::ir::Module, d: Dialect, dir: &Path, tag: &str) -> String {
    let head = host_source(m, d);
    let host_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
    let init: Vec<String> = m.meta.init.iter().map(|w| format!("{w}ull")).collect();
    let tu = format!(
        "{head}\n#define WS_NINIT {}ull\n#define WS_INIT_GENERATED {}ull\nstatic const unsigned long long ws_init_words[] = {{{}}};\n#include \"{}\"\n",
        m.meta.init.len() as u64 / m.meta.words,
        m.meta.init_generated,
        init.join(", "),
        host_dir.join("bfs.h").display()
    );
    let src = dir.join(format!("{tag}.cpp"));
    let exe = dir.join(tag);
    std::fs::write(&src, tu).unwrap();
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let out = Command::new(&cxx)
        .args(["-std=c++17", "-O1", "-w", "-fsigned-char", "-o"])
        .arg(&exe)
        .arg(&src)
        .output()
        .expect("run C++ compiler");
    assert!(
        out.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(&exe).output().expect("run host C++");
    assert!(run.status.success(), "{tag}: execution failed");
    String::from_utf8(run.stdout).unwrap().trim().to_string()
}

/// Compiles `src` as C++17 with the host compiler and runs it, returning its stdout lines
#[cfg(unix)]
pub fn compile_and_run_cpp(dir: &Path, tag: &str, src: &str) -> Vec<String> {
    let cpp_path = dir.join(format!("{tag}.cpp"));
    let exe = dir.join(format!("{tag}-cpp"));
    std::fs::write(&cpp_path, src).unwrap();
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let out = Command::new(&cxx)
        .args(["-std=c++17", "-O1", "-w", "-fsigned-char", "-o"])
        .arg(&exe)
        .arg(&cpp_path)
        .output()
        .expect("run c++");
    assert!(
        out.status.success(),
        "{tag}: c++ failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(&exe).output().expect("run compiled C++");
    assert!(run.status.success(), "{tag}: C++ execution failed");
    String::from_utf8(run.stdout)
        .unwrap()
        .lines()
        .map(|l| l.trim().to_string())
        .collect()
}
