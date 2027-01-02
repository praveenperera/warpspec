//! The binary archive pipeline cache: a program compiled with a cache directory writes its
//! pipelines there on the first run and loads every one on the next, and an archive that is
//! corrupt or that cannot be written only costs the reuse, while one from another OS build or
//! GPU is left for that machine
#![cfg(target_os = "macos")]

use std::path::{Path, PathBuf};

use warpspec_lir::admission::Admitted;
use warpspec_metal::bfs::{self, Options};
use warpspec_metal::runtime::{ArchiveUse, Gpu, archive_path};

/// The BFS program's kernels, as `bfs::run` builds them
const KERNELS: [&str; 6] = [
    "ws_seed",
    "ws_seed_ordered",
    "ws_expand",
    "ws_step",
    "ws_zero",
    "ws_rehash",
];

#[path = "support/model.rs"]
mod model;
use model::lowered;
#[path = "support/nested.rs"]
mod nested;

fn archive_source(limit: u64) -> String {
    let (module, _) = nested::nested_blocks(limit)
        .finish_with_meta("archive")
        .unwrap();
    let runnable = warpspec_lir::lower_module(module, "archive", warpspec_lir::Dialect::Msl)
        .unwrap()
        .into_runnable();
    warpspec_metal::Model::from_runnable(&runnable)
        .unwrap()
        .source()
}

/// An empty directory of its own under the test target dir
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("archive-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create the scratch dir");
    dir
}

/// Compiles `source` with the cache `dir` and builds every BFS kernel, giving how the archive
/// served them once the library has written it back
fn build(gpu: &Gpu, source: &str, dir: &Path) -> ArchiveUse {
    let cache = warpspec_metal::CacheDir::root(dir);
    let lib = gpu
        .compile_cached(source, Some(&cache))
        .expect("the program compiles");
    for k in KERNELS {
        let kernel = gpu.kernel(&lib, k).expect("the pipeline builds");
        assert!(kernel.max_threads().get() > 0, "{k}");
    }
    lib.finish()
}

fn archives(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .expect("the cache dir")
        .filter_map(|e| Some(e.ok()?.file_name().to_str()?.to_string()))
        .collect();
    names.sort();
    names
}

#[test]
fn a_second_build_loads_every_pipeline_from_the_archive() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = scratch("warm");
    let src = archive_source(6);

    let cold = build(&gpu, &src, &dir);
    assert_eq!(
        cold,
        ArchiveUse::On {
            loaded: false,
            hits: 0,
            misses: KERNELS.len() as u32,
            stored: true,
        }
    );
    assert_eq!(cold.as_str(), "cold");
    let path = archive_path(&gpu.device, &dir, &src);
    assert!(path.is_file(), "{}", path.display());
    // only the archive, no temporary file left behind
    assert_eq!(
        archives(&dir),
        vec![path.file_name().unwrap().to_str().unwrap().to_string()]
    );
    let written = std::fs::metadata(&path).unwrap().modified().unwrap();

    let warm = build(&gpu, &src, &dir);
    assert_eq!(
        warm,
        ArchiveUse::On {
            loaded: true,
            hits: KERNELS.len() as u32,
            misses: 0,
            stored: true,
        }
    );
    assert_eq!(warm.as_str(), "warm");
    // a warm run reads the archive and leaves it as it was
    assert_eq!(
        std::fs::metadata(&path).unwrap().modified().unwrap(),
        written
    );

    // another program gets an archive of its own beside it
    let other = archive_source(7);
    assert_ne!(archive_path(&gpu.device, &dir, &other), path);
    assert_eq!(build(&gpu, &other, &dir).as_str(), "cold");
    assert_eq!(archives(&dir).len(), 2);
    assert_eq!(build(&gpu, &src, &dir).as_str(), "warm");
}

#[test]
fn a_corrupt_archive_is_compiled_past_and_replaced() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = scratch("corrupt");
    let src = archive_source(7);
    let path = archive_path(&gpu.device, &dir, &src);
    std::fs::write(&path, b"not a metal binary archive").unwrap();

    let first = build(&gpu, &src, &dir);
    assert!(
        matches!(
            first,
            ArchiveUse::On {
                loaded: false,
                hits: 0,
                stored: true,
                ..
            }
        ),
        "{first:?}"
    );
    assert_eq!(build(&gpu, &src, &dir).as_str(), "warm");
}

/// A model's cache dir can be shared by machines, or outlive an OS update; the cache's own
/// cleanup removes what is stale, not one machine's run
#[test]
fn archives_of_another_os_build_or_gpu_and_other_files_are_kept() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = scratch("stale");
    let other = dir.join("0123456789abcdef-000000000000000000000000.metalarchive");
    let unrelated = dir.join("model.rs");
    std::fs::write(&other, b"an archive another OS build wrote").unwrap();
    std::fs::write(&unrelated, b"fn main() {}").unwrap();

    let src = archive_source(7);
    assert_eq!(build(&gpu, &src, &dir).as_str(), "cold");
    assert!(other.exists(), "the other machine's archive stays");
    assert!(unrelated.exists(), "the model's other files stay");
    assert!(archive_path(&gpu.device, &dir, &src).is_file());
    assert_eq!(archives(&dir).len(), 3);
}

/// Two libraries of one program, here in one process as two runs would be, write their
/// archives through files of their own, and the one that built fewer pipelines leaves the
/// fuller archive in place
#[test]
fn a_library_that_built_fewer_pipelines_keeps_the_fuller_archive() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = scratch("fuller");
    let src = archive_source(6);
    let path = archive_path(&gpu.device, &dir, &src);

    // opened before the other library writes anything, so it starts empty
    let cache = warpspec_metal::CacheDir::root(&dir);
    let few = gpu.compile_cached(&src, Some(&cache)).expect("compiles");
    assert_eq!(build(&gpu, &src, &dir).as_str(), "cold");
    let full = std::fs::read(&path).expect("the full archive");

    gpu.kernel(&few, KERNELS[0]).expect("the pipeline builds");
    assert_eq!(
        few.finish(),
        ArchiveUse::On {
            loaded: false,
            hits: 0,
            misses: 1,
            stored: true,
        }
    );
    assert_eq!(std::fs::read(&path).expect("the archive"), full);
    assert_eq!(archives(&dir).len(), 1, "no temporary file is left");
    assert_eq!(build(&gpu, &src, &dir).as_str(), "warm");
}

#[test]
fn an_unwritable_cache_still_builds_every_pipeline() {
    let gpu = Gpu::new().expect("a Metal device");
    let dir = scratch("unwritable");
    // a file where the directory should be
    let blocked = dir.join("models");
    std::fs::write(&blocked, b"").unwrap();
    let src = archive_source(7);
    let use_ = build(&gpu, &src, &blocked.join("key"));
    assert!(
        matches!(
            use_,
            ArchiveUse::On {
                loaded: false,
                hits: 0,
                stored: false,
                ..
            }
        ),
        "{use_:?}"
    );
    assert!(blocked.is_file(), "the file in the way is left as it was");
}

/// A search with the model's pipeline cache set fills it, and the next one, warm, gives the
/// same counts (TLC's for EWD998 N = 3)
#[test]
fn a_search_keeps_its_pipelines_in_the_models_cache() {
    let dir = scratch("search");
    let mut model = lowered("ewd998_n3");
    model.set_pipeline_cache(Some(warpspec_metal::CacheDir::root(&dir)));
    let opts = Options::fixed(22, 1 << 20);
    let cold = bfs::run(Admitted::check(&model).unwrap(), &opts).expect("search");
    let written = archives(&dir);
    assert_eq!(written.len(), 1, "{written:?}");
    let warm = bfs::run(Admitted::check(&model).unwrap(), &opts).expect("search");
    assert_eq!(archives(&dir), written);
    for out in [&cold, &warm] {
        assert_eq!(out.stop, None);
        assert_eq!(
            (out.totals.distinct, out.totals.gen_all, out.totals.depth),
            (1_520_618, 11_238_019, 59)
        );
    }
}
