//! What the audit's warm run proves: that the default check answers from the image the JIT's
//! run cached. Without that, a check that compiled again or fell back to the interpreter would
//! stand in for the warm path and hide a wrong answer only the warm path gives

use std::fs;

use serde_json::Value;

use crate::harness::{SelectCpu, counts, json, tier0};
use crate::support::{JitImage, Run, RunCache, arg, write_spec};

/// Counts 0 to 3, which TLC passes with 4 distinct states of 5 generated, 4 deep
const COUNTER: &str = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                       Next == x' = (x + 1) % 4\nInv == x < 4\n====\n";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// The report of a default check of the counter with `env` set, on `cache` after its JIT run
fn warm(cache: &RunCache, spec: &std::path::Path, env: &[(&str, &str)]) -> Value {
    let mut cmd = tier0(&["check", arg(spec), "--cpu", "--json"]);
    cmd.cpu_backend_arg("auto").envs(env.iter().copied());
    let out = cache
        .select(&mut cmd, Run::AutoWarm)
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (4, 5, 4), "{v}");
    v
}

#[test]
fn only_the_cached_image_proves_a_warm_check() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, _) = write_spec(dir.path(), "M", COUNTER, CFG);
    let cache = RunCache::new();
    let mut cmd = tier0(&["check", arg(&spec), "--cpu", "--json"]);
    cmd.cpu_backend_arg("jit");
    let cold = json(&cache.select(&mut cmd, Run::Jit).output().expect("run"));
    assert_eq!(counts(&cold), (4, 5, 4), "{cold}");
    assert_eq!(
        cold["cache"]["hit"], false,
        "a private cache is empty: {cold}"
    );
    let image = JitImage::of(&cold);
    let JitImage::Held(key) = &image else {
        panic!("the JIT cached no image: {cold}");
    };
    assert_eq!(image.proves_warm(&warm(&cache, &spec, &[])), Ok(()));

    // each of these passes with TLC's counts, so only the proof tells it from the warm check
    let withheld = warm(&cache, &spec, &[("WARPSPEC_CODE_CACHE_MAX", "0")]);
    assert!(withheld["cache"].is_null(), "{withheld}");
    assert!(image.proves_warm(&withheld).is_err(), "{withheld}");

    fs::remove_file(cache.image_path(key)).expect("remove the cached image");
    let removed = warm(&cache, &spec, &[]);
    assert_ne!(removed["cache"]["hit"], true, "{removed}");
    assert!(image.proves_warm(&removed).is_err(), "{removed}");

    // nor does a check that used compiled code pass for one the JIT left nothing for
    assert!(JitImage::Absent.proves_warm(&withheld).is_ok());
    assert!(JitImage::Absent.proves_warm(&cold).is_err());

    // and a check of the same model never passes for one that drew another
    for same in [&cold, &withheld, &removed] {
        assert!(image.proves_redrawn(same).is_err(), "{same}");
    }
}
