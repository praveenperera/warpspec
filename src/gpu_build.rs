//! Compiling one generated model's kernels to PTX with cuda-oxide, for `--gpu` runs only: a
//! CPU run never reaches this module, and the GPU build compiles nothing but the model
//!
//! The kernels crate builds without its `builtin-models` feature, so the hand-written
//! EWD998/LamportMutex kernels, the benchmark kernels and model/gen stay out, and the model's
//! `gen_kernels!` entry names no `expand_inline` ablation kernel, which `warpspec` never runs

use std::path::Path;
use std::process::Command;

use crate::backend::{GpuToolchain, OXIDE_TOOLCHAIN, Oxide};
use crate::outcome::{Stop, StopKind};
use crate::runner::{BuildError, BuildPlan, MODEL_NAME, run_build};
use crate::runtime::{self, Tree};

/// A copy of the runtime tree for one GPU model, with kernels/ listing only that model and
/// its PTX at the path host/ embeds. Only what cuda-oxide does or makes is
/// [`BuildError::Kernels`]; writing the tree, a toolchain to set up and the cache's files are
/// [`BuildError::Other`], which the CPU would hit too
pub fn tree(plan: &BuildPlan, tc: &GpuToolchain, model: &Path) -> Result<Tree, BuildError> {
    let io =
        |what: &str, e: color_eyre::Report| Stop::new(StopKind::Build, format!("{what}: {e:#}"));
    let model_cache = plan.cache.dir_for(plan.model_dir);
    model_cache
        .verify_dir()
        .map_err(|e| io("verify the model directory", e.into()))?;
    let dir = plan.model_dir.join("gpu-src");
    if let Ok(meta) = std::fs::symlink_metadata(&dir) {
        if !meta.is_dir() || !runtime::is_owned_gpu_src_tree(&dir, true) {
            return Err(BuildError::Other(Stop::new(
                StopKind::Build,
                format!("refusing to overwrite foreign directory {}", dir.display()),
            )));
        }
        std::fs::remove_dir_all(&dir).map_err(|e| io("clean the GPU sources", e.into()))?;
    }
    let tree = runtime::write_into(&dir).map_err(|e| io("write the GPU sources", e))?;
    std::fs::write(tree.kernels_dir().join("src/models.rs"), models_rs(model)?)
        .map_err(|e| io("write kernels/src/models.rs", e.into()))?;
    runtime::write_gpu_src_manifest(&dir).map_err(|e| io("stamp the GPU sources", e))?;

    if plan.progress {
        eprintln!(
            "warpspec: building {} PTX for {} with cuda-oxide (minutes for a large model)",
            tc.arch, tc.device
        );
    }
    let ptx_tmp = plan.model_dir.join("ptx-out");
    if std::fs::symlink_metadata(&ptx_tmp).is_ok() {
        if !crate::cache::is_oxide_ptx_dir(&ptx_tmp) {
            return Err(BuildError::Other(Stop::new(
                StopKind::Build,
                format!(
                    "refusing to overwrite foreign directory {}",
                    ptx_tmp.display()
                ),
            )));
        }
        std::fs::remove_dir_all(&ptx_tmp).map_err(|e| io("clean the PTX directory", e.into()))?;
    }
    std::fs::create_dir_all(&ptx_tmp).map_err(|e| io("create the PTX directory", e.into()))?;
    let target = plan
        .cache
        .prepare_oxide_target_dir(&tc.arch)
        .map_err(|e| io("prepare the oxide build directory", e))?;
    let oxide = tc.oxide().ok_or_else(|| {
        Stop::new(
            StopKind::Build,
            "the per-spec GPU runner builds only with WARPSPEC_CUDA_BACKEND=oxide",
        )
    })?;
    let cmd = oxide_build(&tc.arch, oxide, &tree.kernels_dir(), &target, &ptx_tmp)?;
    run_build(cmd, "building the GPU kernels").map_err(BuildError::Kernels)?;

    let ptx = std::fs::read_dir(&ptx_tmp)
        .ok()
        .and_then(|rd| {
            rd.filter_map(Result::ok)
                .map(|e| e.path())
                .find(|p| p.extension().is_some_and(|x| x == "ptx"))
        })
        .ok_or_else(|| {
            BuildError::Kernels(Stop::new(StopKind::Build, "cargo-oxide wrote no PTX"))
        })?;
    let text = std::fs::read_to_string(&ptx).map_err(|e| io("read the PTX", e.into()))?;
    // cargo xtask build ptx refuses PTX with a call: the kernels are built to inline everything
    if text.lines().any(|l| l.trim_start().starts_with("call")) {
        return Err(BuildError::Kernels(Stop::new(
            StopKind::Build,
            "the model's PTX contains a call, which the kernels do not support",
        )));
    }
    // host/ embeds kernels/ptx/tla_gpu.sm_120.ptx; PTX for another arch goes in its place
    let dest = tree.kernels_dir().join("ptx/tla_gpu.sm_120.ptx");
    std::fs::create_dir_all(dest.parent().expect("ptx/ has a parent"))
        .map_err(|e| io("create kernels/ptx", e.into()))?;
    std::fs::write(&dest, text).map_err(|e| io("write the PTX", e.into()))?;
    runtime::write_gpu_src_manifest(&dir).map_err(|e| io("update GPU source manifest", e))?;
    let _ = std::fs::remove_dir_all(&ptx_tmp);
    Ok(tree)
}

/// `cargo oxide build` of the kernels crate at `kernels_dir`, without `builtin-models`, writing
/// its PTX to `ptx_dir`
fn oxide_build(
    arch: &str,
    tc: &Oxide,
    kernels_dir: &Path,
    target: &Path,
    ptx_dir: &Path,
) -> Result<Command, Stop> {
    let mut cmd = Command::new("cargo");
    let mut path = vec![tc.cuda_home.join("bin")];
    if let Some(home) = &tc.cargo_home {
        cmd.env("CARGO_HOME", home);
        path.push(home.join("bin"));
    }
    path.extend(
        std::env::var_os("PATH")
            .map(|p| std::env::split_paths(&p).collect::<Vec<_>>())
            .unwrap_or_default(),
    );
    let llvm = |tool: &str| tc.llc.with_file_name(tool);
    cmd.arg(format!("+{OXIDE_TOOLCHAIN}"))
        .args(["oxide", "build", "--arch", arch])
        .current_dir(kernels_dir)
        .env(
            "PATH",
            std::env::join_paths(path)
                .map_err(|e| Stop::new(StopKind::Build, format!("PATH: {e}")))?,
        )
        // every model's kernels share one target and build dir per arch, so cuda-oxide's device
        // crates build once; a build-dir in cargo's config keyed on the workspace path would
        // otherwise rebuild them for each model's fresh gpu-src
        .env("CARGO_TARGET_DIR", target)
        .env("CARGO_BUILD_BUILD_DIR", target)
        // a rustc wrapper such as sccache answers a rebuild of the same model from its cache,
        // skipping the cuda-oxide backend, so no PTX is written; empty values override the
        // wrapper (or workspace-member wrapper) a cargo config names
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER", "")
        .env("CUDA_OXIDE_PTX_DIR", ptx_dir)
        .env("CUDA_OXIDE_LLC", &tc.llc)
        .env("CUDA_OXIDE_OPT", llvm("opt"))
        .env("CUDA_OXIDE_LLVM_LINK", llvm("llvm-link"))
        .env(
            "CUDA_OXIDE_LIBDEVICE",
            tc.cuda_home.join("nvvm/libdevice/libdevice.10.bc"),
        )
        .env("CUDA_HOME", &tc.cuda_home);
    for var in ["RUSTUP_TOOLCHAIN", "CARGO", "RUSTC"] {
        cmd.env_remove(var);
    }
    if std::env::var_os("LIBCLANG_PATH").is_none() {
        cmd.env("LIBCLANG_PATH", "/usr/lib/llvm-21/lib");
    }
    Ok(cmd)
}

/// kernels/src/models.rs listing the one model at `model`, with the kernels the GPU driver
/// loads (seed, expand, filter, vinsert)
fn models_rs(model: &Path) -> Result<String, Stop> {
    let path = model
        .to_str()
        .ok_or_else(|| Stop::new(StopKind::Build, "the model path is not UTF-8"))?;
    let m = MODEL_NAME;
    Ok(format!(
        "// written by warpspec check\ngen_kernels! {{\n    {m} => {path:?}: {m}_seed, {m}_expand, {m}_filter, {m}_vinsert;\n}}\n"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oxide_build_bypasses_rustc_wrappers_and_shares_one_build_dir() {
        let tc = Oxide {
            cargo_home: None,
            llc: "/t/bin/llc".into(),
            cuda_home: "/cuda".into(),
        };
        let cmd = oxide_build(
            "sm_120",
            &tc,
            Path::new("/m/gpu-src/kernels"),
            Path::new("/c/target-oxide/sm_120"),
            Path::new("/m/ptx-out"),
        )
        .expect("a command");
        let args: Vec<_> = cmd.get_args().map(|a| a.to_string_lossy()).collect();
        // no --features: the crate's builtin-models stay out
        assert_eq!(args, ["+1.99.1", "oxide", "build", "--arch", "sm_120"]);
        let env = |name: &str| {
            cmd.get_envs()
                .find(|(k, _)| *k == name)
                .and_then(|(_, v)| v.map(|v| v.to_string_lossy().into_owned()))
        };
        for wrapper in [
            "RUSTC_WRAPPER",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
        ] {
            assert_eq!(env(wrapper).as_deref(), Some(""), "{wrapper}");
        }
        for dir in ["CARGO_TARGET_DIR", "CARGO_BUILD_BUILD_DIR"] {
            assert_eq!(env(dir).as_deref(), Some("/c/target-oxide/sm_120"), "{dir}");
        }
        assert_eq!(env("CUDA_OXIDE_PTX_DIR").as_deref(), Some("/m/ptx-out"));
        // opt sits beside llc, joined with the platform's separator
        let opt = Path::new("/t/bin/llc").with_file_name("opt");
        assert_eq!(env("CUDA_OXIDE_OPT").as_deref(), opt.to_str());
    }

    #[test]
    fn models_list_names_only_the_model_and_no_ablation_kernel() {
        assert_eq!(
            models_rs(Path::new("/c/models/k/model.rs")).expect("a UTF-8 path"),
            "// written by warpspec check\ngen_kernels! {\n    user_spec => \"/c/models/k/model.rs\": user_spec_seed, user_spec_expand, user_spec_filter, user_spec_vinsert;\n}\n"
        );
    }

    #[test]
    fn embedded_kernels_crate_includes_the_models_list_and_gates_the_rest() {
        let file = |rel: &str| {
            runtime::FILES
                .iter()
                .find(|(p, _)| *p == rel)
                .map(|(_, c)| *c)
                .unwrap_or_else(|| panic!("build.rs embeds {rel}"))
        };
        let lib = file("kernels/src/lib.rs");
        assert!(lib.trim_end().ends_with("include!(\"models.rs\");"));
        // what models.rs replaces holds no models of its own
        assert!(
            !file("kernels/src/models.rs")
                .lines()
                .any(|l| l.starts_with("gen_kernels!"))
        );
        // the hand-written models and model/gen compile only with builtin-models, which this
        // build never passes
        for gated in [
            "mod ewd998;",
            "mod lamport;",
            "pub unsafe fn fp_insert_random(",
            "gen_kernels! {\n    ewd998_n3 =>",
        ] {
            let at = lib
                .find(gated)
                .unwrap_or_else(|| panic!("lib.rs has {gated}"));
            let before = &lib[..at];
            let item_start = before
                .rfind("\n\n")
                .expect("an item boundary before each gated item");
            assert!(
                before[item_start..].contains("#[cfg(feature = \"builtin-models\")]"),
                "{gated} is not behind builtin-models"
            );
        }
        assert!(
            file("kernels/Cargo.toml").contains("\nbuiltin-models = []\n")
                && !file("kernels/Cargo.toml").contains("default =")
        );
    }
}
