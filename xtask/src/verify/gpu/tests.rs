use super::*;

#[test]
fn summaries_decide_a_clean_run() {
    for text in [
        "{}\n========= ERROR SUMMARY: 0 errors\n",
        "========= RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings)\n",
    ] {
        assert_eq!(Summary::of(text), Summary::Clean, "{text}");
    }
    for (text, line) in [
        (
            "========= ERROR SUMMARY: 1 error\n",
            "========= ERROR SUMMARY: 1 error",
        ),
        (
            "========= RACECHECK SUMMARY: 1 hazard displayed (1 error, 0 warnings)\n",
            "========= RACECHECK SUMMARY: 1 hazard displayed (1 error, 0 warnings)",
        ),
        (
            "========= RACECHECK SUMMARY: 2 hazards displayed (0 errors, 2 warnings)\n",
            "========= RACECHECK SUMMARY: 2 hazards displayed (0 errors, 2 warnings)",
        ),
        (
            "========= LEAK SUMMARY: 1024 bytes leaked in 1 allocations\n========= ERROR SUMMARY: 0 errors\n",
            "========= LEAK SUMMARY: 1024 bytes leaked in 1 allocations",
        ),
    ] {
        assert_eq!(Summary::of(text), Summary::Finding(line.into()), "{text}");
    }
    // a run the tool never summarized, or one that only names a summary in passing
    for text in [
        "{}\n",
        "the ERROR SUMMARY: 0 errors\n",
        "========= LEAK SUMMARY: 0 bytes leaked in 0 allocations\n",
        "========= Error: Target application terminated before first instrumented API call\n",
    ] {
        assert_eq!(Summary::of(text), Summary::Missing, "{text}");
    }
}

#[test]
fn only_the_queues_job_holds_the_gpu() {
    let job = |id: &str, devices: &str| {
        GpuJob::of(|name| match name {
            "HOMEBASED_JOB_ID" => Some(id.to_owned()),
            "CUDA_VISIBLE_DEVICES" => Some(devices.to_owned()),
            _ => None,
        })
    };
    assert!(job("7", "0").is_ok());
    // compute-sanitizer starts its target without an empty value, so the GPU is not hidden
    assert!(job("7", "").is_err());
    assert!(job("7", "0,1").is_err());
    assert!(job("", "0").is_err());
    assert!(GpuJob::of(|_| None).is_err());
}

#[test]
fn the_cases_cover_every_family_with_both_compilers_and_every_tool() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let cases = Cases::load(root).unwrap();
    let opts = GpuArgs {
        bin: "warpspec".into(),
        out: "out".into(),
        toolkit: "bin".into(),
        timeout_secs: 1,
    };
    let runs = Run::plan(root, &opts, &cases, Path::new("xtask"));
    for family in [
        Family::Search,
        Family::Symmetry,
        Family::Trace,
        Family::Simulation,
        Family::Liveness,
    ] {
        let name = format!("-{family:?}-").to_lowercase();
        for compiler in Compiler::ALL {
            for tool in Tool::ALL {
                let ending = format!("-{}-{}", compiler.name(), tool.name());
                assert!(
                    runs.iter()
                        .any(|r| r.name.contains(&name) && r.name.ends_with(&ending)),
                    "{name}{ending}"
                );
            }
        }
    }
    let names: std::collections::BTreeSet<_> = runs.iter().map(|r| &r.name).collect();
    assert_eq!(names.len(), runs.len());
}
