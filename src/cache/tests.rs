use super::{
    eviction::Removal,
    image::CacheOutcome,
    kernel::kernel_dir,
    lease::{ExclusiveLayout, SharedLayout},
    meta::JitMeta,
    *,
};
use crate::{
    device::{Backend, CudaCompiler, toolchain::KernelCache},
    request::{CacheLimit, CachePolicy},
};
use std::{
    fs::{self, File},
    time::SystemTime,
};
use warpspec_cachefile::Replace;
use warpspec_cranelift::wscode;
use warpspec_gen::pipeline::{CompileOptions, CompilePlan, SuccessorSink};
use warpspec_interp::PackedModel;
use warpspec_lir::meta::Pruned;

fn trim(root: &Path, max_bytes: u64) -> eviction::Trimmed {
    let layout = ExclusiveLayout::try_hold(root).unwrap().unwrap();
    let entries = eviction::scan(root).unwrap();
    let limit = eviction::Limit::Bytes(max_bytes);
    eviction::trim(entries, limit, Removal::Under(&layout))
}

#[test]
fn the_default_root_is_the_platforms_own() {
    let root = |windows, vars: &[(&str, &str)], home: Option<&str>| {
        let var = |key: &str| {
            let found = vars.iter().find(|(name, _)| *name == key);
            found.map(|(_, value)| value.into())
        };
        os_root(windows, &var, home.map(PathBuf::from))
    };
    let local = ("LOCALAPPDATA", "local");
    let at = |parent: &str| Some(Path::new(parent).join("warpspec"));
    assert_eq!(root(true, &[local], Some("home")), at("local"));
    assert_eq!(root(false, &[local], Some("home")), at("home/.cache"));
    for windows in [true, false] {
        let set = [local, ("XDG_CACHE_HOME", "xdg")];
        assert_eq!(root(windows, &set, Some("home")), at("xdg"));
        let empty = [local, ("XDG_CACHE_HOME", "")];
        assert_ne!(root(windows, &empty, Some("home")), at(""));
        assert_eq!(root(windows, &[], None), None);
    }
}

/// On Windows the last spelling mixes separators
#[test]
fn every_spelling_of_a_cache_directory_gives_an_entry_one_path() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("cache");
    let key = Key::parse(&"a".repeat(64)).unwrap();
    let encoded = EntryFile::Code
        .encoded(&key, [&wscode::MAGIC[..], b"image"].concat())
        .unwrap();
    let layout = SharedLayout::hold(&root).unwrap();
    let staged = layout.publish_permit().unwrap().stage(&encoded).unwrap();
    staged.publish().unwrap();

    let typed = root.to_str().unwrap();
    for spelling in [
        typed.to_owned(),
        format!("{typed}/"),
        format!("{typed}/."),
        format!("{}//cache", dir.path().display()),
        format!("{}/./cache", dir.path().display()),
        typed.replace(std::path::MAIN_SEPARATOR, "/"),
    ] {
        let resolved = super::root(Some(spelling.clone().into())).unwrap();
        // `Path` equality would hide a difference in spelling
        assert_eq!(resolved.as_os_str(), root.as_os_str(), "{spelling}");
        let entries = eviction::scan(&resolved).unwrap();
        let [entry] = entries.as_slice() else {
            panic!("{spelling}: {} entries", entries.len());
        };
        let listed = std::fs::canonicalize(root.join("v1").join("code")).unwrap();
        let listed = std::fs::read_dir(listed).unwrap().next().unwrap().unwrap();
        assert_eq!(entry.path.file_name().unwrap(), listed.file_name());
        assert_eq!(
            entry.path.as_os_str(),
            root.join("v1").join("code").join(listed.file_name()),
            "{spelling}"
        );
        assert_eq!(entry.key.as_ref(), Some(&key));
    }
}

#[test]
fn a_cache_file_names_a_key_in_one_spelling_only() {
    let key = "0123456789abcdef".repeat(4);
    let named = |name: &str| EntryFile::Code.key_of(name).map(|k| k.to_string());
    assert_eq!(named(&format!("{key}.wscode")), Some(key.clone()));
    assert_eq!(named(&format!("{}.wscode", key.to_uppercase())), None);
    assert_eq!(named(&format!("{key}.wsmeta")), None);
    assert_eq!(named(&format!("{}.wscode", &key[1..])), None);
}

/// Writes what a release before 0.5.0 kept for its rustc runners: a runner, a build directory of
/// `bytes`, and 0.4.0's runtime sources
fn retired(root: &std::path::Path, bytes: u64) -> [std::path::PathBuf; 3] {
    use entry::EntryTree::{Runner, Runtime, Target};
    use sha2::{Digest, Sha256};
    [
        (Runner, "a".repeat(20), "runner", 100),
        (
            Target,
            "b".repeat(16),
            "target/release/deps/libserde-1a2b.rlib",
            bytes,
        ),
        (Runtime, "b".repeat(16), "lib.rs", 100),
    ]
    .map(|(tree, name, held, bytes)| {
        let own = tree.entry(root, &name);
        own.dir.create_dir().unwrap();
        let dir = own.dir.path();
        let mut marker = own.marker.text.clone();
        if tree == Runtime {
            let digest = Sha256::digest(vec![0; bytes as usize]);
            marker += &format!("{digest:x} {bytes} {held}\n");
        }
        std::fs::write(dir.join(own.marker.file), marker).unwrap();
        let held = dir.join(held);
        std::fs::create_dir_all(held.parent().unwrap()).unwrap();
        std::fs::File::create(held).unwrap().set_len(bytes).unwrap();
        dir
    })
}

fn code_image(root: &std::path::Path, key: char) -> std::path::PathBuf {
    let dir = EntryFile::Code.dir(root);
    dir.ensure_dir().unwrap();
    let path = dir
        .path()
        .join(format!("{}.wscode", key.to_string().repeat(64)));
    std::fs::write(&path, [&wscode::MAGIC[..], &[0; 100]].concat()).unwrap();
    path
}

#[test]
fn the_default_limit_removes_what_old_releases_built_before_any_image() {
    let trim = |bytes| {
        let dir = tempfile::tempdir().unwrap();
        let image = code_image(dir.path(), 'c');
        let old = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        let file = std::fs::File::options().write(true).open(&image).unwrap();
        file.set_modified(old).unwrap();
        // the old release wrote last, so age alone would remove the image first
        let retired = retired(dir.path(), bytes);
        let layout = SharedLayout::hold(dir.path()).unwrap();
        Limits::new(None, None).trim(layout.release());
        assert!(image.exists());
        retired.map(|dir| dir.exists())
    };
    // runners and build directories stay within the limit, runtime sources go at any
    assert_eq!(trim(1 << 20), [true, true, false]);
    assert!(!trim(128 << 20)[1]);
}

#[test]
fn cleaning_removes_what_old_releases_built_except_a_runner_in_use() {
    use eviction::{Limit, Removal};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let retired = retired(root, 1000);
    // the lock a 0.5.0 preview's check holds on the runner it runs
    let lease = warpspec_cachefile::CacheDir::root(&retired[0])
        .lock_shared(".warpspec-lease")
        .unwrap();
    let clean = |removal: Removal<'_>| {
        let trimmed = eviction::trim(eviction::scan(root).unwrap(), Limit::Clean, removal);
        (trimmed.removed.len(), trimmed.leased)
    };
    assert_eq!(clean(Removal::DryRun), (2, 1));
    let alone = || ExclusiveLayout::try_hold(root).unwrap().unwrap();
    assert_eq!(clean(Removal::Under(&alone())), (2, 1));
    assert_eq!(
        retired.each_ref().map(|dir| dir.exists()),
        [true, false, false]
    );
    drop(lease);
    assert_eq!(clean(Removal::Under(&alone())), (1, 0));
    assert!(!retired[0].exists());

    // a directory without the marker is not warpspec's, whatever its name
    let foreign = root.join("v1/models").join("a".repeat(20));
    std::fs::create_dir_all(&foreign).unwrap();
    assert_eq!(clean(Removal::Under(&alone())), (0, 0));
    assert!(foreign.exists());
}

#[test]
fn probing_kernel_caches_creates_no_directories() {
    let dir = tempfile::tempdir().unwrap();
    for (backend, area) in [
        (Backend::Cuda(CudaCompiler::DirectPtx), "v1/ptx"),
        (Backend::Cuda(CudaCompiler::Nvrtc), "v1/cuda"),
        (Backend::Metal, "v1/metal"),
    ] {
        let cache = kernel_dir(dir.path(), backend);
        assert_eq!(cache.path(), dir.path().join(area));
        assert_eq!(
            cache.open_regular("missing.cubin").unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
    }
    assert!(!dir.path().join("v1").exists());
}

#[test]
fn default_limit_evicts_an_oversized_kernel() {
    use std::{fs::File, io::Write};
    let dir = tempfile::tempdir().unwrap();
    let cache = kernel_dir(dir.path(), Backend::Cuda(CudaCompiler::DirectPtx));
    cache.ensure_dir().unwrap();
    let path = cache.path().join(format!("{}.cubin", "c".repeat(64)));
    let mut file = File::create(&path).unwrap();
    file.write_all(b"WSCUBIN1\x7fELF").unwrap();
    file.set_len((128 << 20) + 1).unwrap();
    drop(file);
    let limits = Limits::new(None, None);
    let hold = || SharedLayout::hold(dir.path()).unwrap();
    let other = hold();
    limits.trim(hold().release());
    assert!(path.exists());
    limits.trim(other.release());
    assert!(!path.exists());
}

/// A Metal archive is known by its name, the hashes of its machine and its program, and a
/// half-written one goes at the next trim whatever the limit
#[test]
fn metal_archives_are_trimmed_with_the_kernels() {
    let dir = tempfile::tempdir().unwrap();
    let cache = kernel_dir(dir.path(), Backend::Metal);
    cache.ensure_dir().unwrap();
    let archive = format!("{}-{}.metalarchive", "a".repeat(16), "b".repeat(24));
    let partial = format!("{archive}.partial-7-0");
    let foreign = ["notes.metalarchive", "aaaa-bbbb.metalarchive"];
    for name in [&archive[..], &partial].into_iter().chain(foreign) {
        std::fs::write(cache.path().join(name), "pipelines").unwrap();
    }
    let left = || {
        let mut names: Vec<String> = std::fs::read_dir(cache.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    };
    let trim = |limit| {
        let hold = SharedLayout::hold(dir.path()).unwrap();
        Limits::new(limit, None).trim(hold.release());
    };
    trim(Some(CacheLimit::Bytes(64)));
    assert_eq!(left(), [foreign[1], &archive, foreign[0]]);
    trim(Some(CacheLimit::Bytes(1)));
    assert_eq!(left(), [foreign[1], foreign[0]]);
}

#[test]
fn cuda_writes_release_the_layout_before_trimming_both_compilers() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let mut store = Store {
        root: root.to_owned(),
        spec: PathBuf::new(),
        cfg: PathBuf::new(),
        options: Default::default(),
        limits: Limits::new(Some(CacheLimit::Bytes(0)), None),
    };
    assert!(
        store
            .kernel_session(Backend::Cuda(CudaCompiler::DirectPtx))
            .is_none()
    );
    assert!(!root.join("v1").exists());
    store.limits = Limits::new(None, Some(CacheLimit::Bytes(0)));
    for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        let session = store.kernel_session(Backend::Cuda(compiler)).unwrap();
        assert!(ExclusiveLayout::try_hold(root).unwrap().is_none());
        let dir = session.directory();
        dir.ensure_dir().unwrap();
        let name = format!("{}.cubin", "a".repeat(64));
        dir.write_atomic(name, b"WSCUBIN1\x7fELF", Replace::Any)
            .unwrap();
        session.written();
    }
    let entries = eviction::scan(root).unwrap();
    assert_eq!(entries.len(), 2);
    assert!(entries.iter().all(|e| e.key.is_none() && !e.old));

    store.limits = Limits::new(Some(CacheLimit::Bytes(1)), None);
    let session = store
        .kernel_session(Backend::Cuda(CudaCompiler::Nvrtc))
        .unwrap();
    drop(session);
    assert_eq!(eviction::scan(root).unwrap().len(), 2);
    let session = store
        .kernel_session(Backend::Cuda(CudaCompiler::Nvrtc))
        .unwrap();
    session
        .directory()
        .write_atomic(
            format!("{}.ptx", "b".repeat(64)),
            b"// warpspec-ptx-v1\n.version 8.0\n",
            Replace::Any,
        )
        .unwrap();
    session.written();
    assert!(eviction::scan(root).unwrap().is_empty());
}

#[test]
fn cache_keys_name_the_sources_startup_loaded_whatever_the_files_hold_later() {
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    let original = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 2) % 10\nInv == x # 5\n====\n";
    let edited = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 5) % 10\nInv == x # 5\n====\n";
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    let cache = crate::request::Cache {
        policy: CachePolicy::Directory {
            dir: root.join("cache"),
            dir_origin: crate::request::CacheOrigin::Flag,
            limit: None,
        },
        code_limit: None,
    };
    // the key of a run that loads `loads`, computed once the file holds `later`
    let key = |loads: &str, later: &str| {
        std::fs::write(&tla, loads).unwrap();
        let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled");
        let config = RunConfig::recorded(Options::default(), Default::default());
        startup(&tla, &cfg, config, |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            std::fs::write(&tla, later).unwrap();
            let sources = ready.source_deps();
            let snap = ready.snapshot().unwrap().clone();
            let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
            let input = snap.compiler_input(request).unwrap();
            let plan = CompilePlan::default();
            let streaming = CompilePlan {
                successor_sink: SuccessorSink::Streaming,
                ..Default::default()
            };
            let package = plan.compile(&input).unwrap();
            let streamed = streaming.compile(&input).unwrap();
            assert!(store.keyed(sources, &input, plan, &package).is_some());
            assert!(store.keyed(sources, &input, streaming, &package).is_none());
            assert!(store.keyed(sources, &input, streaming, &streamed).is_some());
            assert!(store.keyed(sources, &input, plan, &streamed).is_none());
            let key = store.input_key(sources, &input, plan).unwrap();
            Ok(key.key().to_string())
        })
        .unwrap()
    };
    let first = key(original, original);
    assert_eq!(key(original, edited), first);
    // a run that loaded the edited text never gets the original's key, even once the file
    // holds the original again
    let other = key(edited, original);
    assert_ne!(other, first);
    assert_eq!(key(edited, edited), other);
}

#[test]
fn has_cached_image_requires_a_valid_native_wscode_artifact() {
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    std::fs::write(
        &tla,
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

    let cache = crate::request::Cache {
        policy: CachePolicy::Directory {
            dir: root.join("cache"),
            dir_origin: crate::request::CacheOrigin::Flag,
            limit: None,
        },
        code_limit: None,
    };
    let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
        .unwrap()
        .expect("cache enabled");
    let effects = crate::dispatch::CheckEffects::new().unwrap();
    startup(
        &tla,
        &cfg,
        RunConfig {
            grant: effects.grant(),
            limits: Default::default(),
            options: Options::default(),
        },
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let plan = crate::dispatch::cpu_plan(CompileOptions::default());
            let package = plan.compile(&input).unwrap();
            let key = store.input_key(ready.source_deps(), &input, plan).unwrap();
            assert!(!key.has_cached_image(CompileOptions::default()));

            // a corrupt or truncated .wscode file must not report as a valid warm image
            let code_dir = root.join("cache/v1/code");
            std::fs::create_dir_all(&code_dir).unwrap();
            let path = code_dir.join(format!("{}.wscode", key.key()));
            std::fs::write(&path, [&wscode::MAGIC[..], b"truncated"].concat()).unwrap();
            assert!(!key.has_cached_image(CompileOptions::default()));

            // writing a real image makes has_cached_image() return true
            let keyed = key.bind(&input, &package).unwrap();
            let (_, used) = keyed.image().unwrap();
            assert!(!used.hit);
            let key2 = store.input_key(ready.source_deps(), &input, plan).unwrap();
            assert!(key2.has_cached_image(CompileOptions::default()));

            // a file without the header is not warpspec's: the image is compiled and used, and
            // the file stays as it was
            std::fs::write(&path, b"my own notes").unwrap();
            let keyed = key2.bind(&input, &package).unwrap();
            let (_, used) = keyed.image().unwrap();
            assert!(!used.hit);
            assert_eq!(std::fs::read(&path).unwrap(), b"my own notes");
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn has_cached_image_requires_valid_wsmeta_when_max_temps_is_set() {
    use std::num::NonZeroU64;
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, types::GenerationLimit};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    std::fs::write(
        &tla,
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

    let cache = crate::request::Cache {
        policy: CachePolicy::Directory {
            dir: root.join("cache"),
            dir_origin: crate::request::CacheOrigin::Flag,
            limit: None,
        },
        code_limit: None,
    };
    let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
        .unwrap()
        .expect("cache enabled");
    let effects = crate::dispatch::CheckEffects::new().unwrap();
    startup(
        &tla,
        &cfg,
        RunConfig {
            grant: effects.grant(),
            limits: Default::default(),
            options: Options::default(),
        },
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let plan = crate::dispatch::cpu_plan(CompileOptions::default());
            let package = plan.compile(&input).unwrap();
            let key = store.input_key(ready.source_deps(), &input, plan).unwrap();
            let key_hex = key.key().to_string();
            let keyed = key.bind(&input, &package).unwrap();
            let (_, used) = keyed.image().unwrap();
            assert!(!used.hit);

            let meta_path = root.join(format!("cache/v1/meta/{key_hex}.wsmeta"));
            let good_meta = std::fs::read(&meta_path).unwrap();
            let ceiling = NonZeroU64::new((package.temps() as u64).max(1)).unwrap();
            let within_auto = CompileOptions {
                max_temps: Some(GenerationLimit::Automatic(ceiling)),
                ..CompileOptions::default()
            };
            let within_requested = CompileOptions {
                max_temps: Some(GenerationLimit::Requested(ceiling)),
                ..CompileOptions::default()
            };
            let unbounded = CompileOptions {
                max_temps: None,
                ..CompileOptions::default()
            };

            let key2 = store.input_key(ready.source_deps(), &input, plan).unwrap();

            // valid .wscode + valid .wsmeta within budget returns true
            assert!(key2.has_cached_image(within_auto));
            assert!(key2.has_cached_image(within_requested));
            assert!(key2.has_cached_image(unbounded));

            // missing .wsmeta with max_temps = Some(_) returns false (keeps tier 0 alive),
            // while max_temps = None still returns true
            std::fs::remove_file(&meta_path).unwrap();
            assert!(!key2.has_cached_image(within_auto));
            assert!(!key2.has_cached_image(within_requested));
            assert!(key2.has_cached_image(unbounded));

            // corrupt .wsmeta with max_temps = Some(_) also returns false, while
            // max_temps = None still returns true
            std::fs::write(&meta_path, b"corrupt wsmeta").unwrap();
            assert!(!key2.has_cached_image(within_auto));
            assert!(!key2.has_cached_image(within_requested));
            assert!(key2.has_cached_image(unbounded));

            // restoring valid .wsmeta restores the within-budget hit
            std::fs::write(&meta_path, &good_meta).unwrap();
            assert!(key2.has_cached_image(within_auto));
            assert!(key2.has_cached_image(within_requested));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn warm_jit_validates_metadata_checksum_and_wscode_hash() {
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    std::fs::write(
        &tla,
        r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == (x = 0) \/ (x = 1) \/ (x = 2) \/ (x = 1 \div 0)
Next == x' = (x + 1) % 4
Keep == x % 2 = 0
Inv == x # 1
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
    )
    .unwrap();

    let cache = crate::request::Cache {
        policy: CachePolicy::Directory {
            dir: root.join("cache"),
            dir_origin: crate::request::CacheOrigin::Flag,
            limit: None,
        },
        code_limit: None,
    };
    let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
        .unwrap()
        .expect("cache enabled");
    let effects = crate::dispatch::CheckEffects::new().unwrap();
    startup(
        &tla,
        &cfg,
        RunConfig {
            grant: effects.grant(),
            limits: Default::default(),
            options: Options::default(),
        },
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let plan = crate::dispatch::cpu_plan(CompileOptions::default());
            let package = plan.compile(&input).unwrap();
            let key = store.input_key(ready.source_deps(), &input, plan).unwrap();
            let key_hex = key.key().to_string();
            assert!(matches!(
                key.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Miss
            ));

            // writing the JIT image also writes its paired validated metadata
            let keyed = key.bind(&input, &package).unwrap();
            let (_, used) = keyed.image().unwrap();
            assert!(!used.hit);
            let meta_path = root.join(format!("cache/v1/meta/{key_hex}.wsmeta"));
            let code_path = root.join(format!("cache/v1/code/{key_hex}.wscode"));
            assert!(meta_path.is_file());
            assert!(code_path.is_file());

            let key2 = store.input_key(ready.source_deps(), &input, plan).unwrap();
            let WarmLookup::Hit(warm) = key2.warm_jit(&input, CompileOptions::default()) else {
                panic!("expected warm JIT cache hit");
            };
            assert!(warm.code.hit);
            assert_eq!(warm.model.words(), package.words());
            assert_eq!(warm.model.artifact_id(), package.artifact_id());

            // a tighter --max-temps limit than the cached model's temporaries refuses the warm hit
            // and keeps `has_cached_image` false so tier 0 is not cancelled on automatic paths
            if package.temps() > 1 {
                let tighter = CompileOptions {
                    max_temps: Some(warpspec_gen::pipeline::types::GenerationLimit::Automatic(
                        std::num::NonZeroU64::new(1).unwrap(),
                    )),
                    ..CompileOptions::default()
                };
                assert!(matches!(
                    key2.warm_jit(&input, tighter),
                    WarmLookup::BudgetExceeded
                ));
                assert!(
                    !key2.has_cached_image(tighter),
                    "tighter max_temps must not treat cached image as a warm hit"
                );
                assert!(key2.has_cached_image(CompileOptions::default()));
            }

            let good_meta = std::fs::read(&meta_path).unwrap();
            // a valid checksum does not prove the two files describe the same Init
            let mut altered = JitMeta::decode(key2.key(), &good_meta).unwrap();
            let Pruned::Checked(codes) = &mut altered.meta.pruned else {
                panic!("missing pruned checks");
            };
            assert_eq!(codes.init, [1]);
            codes.init.clear();
            std::fs::write(&meta_path, altered.encode(key2.key()).unwrap().bytes()).unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Miss
            ));

            // corrupting the metadata bytes makes warm_jit return Miss
            let mut bad_meta = good_meta.clone();
            let last = bad_meta.len() - 1;
            bad_meta[last] ^= 0xff;
            std::fs::write(&meta_path, &bad_meta).unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Miss
            ));

            // removing metadata makes warm_jit return Miss; restoring it restores the hit
            std::fs::remove_file(&meta_path).unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Miss
            ));
            std::fs::write(&meta_path, &good_meta).unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Hit(_)
            ));

            // corrupting .wscode breaks the wscode_sha256 binding
            let good_code = std::fs::read(&code_path).unwrap();
            std::fs::write(&code_path, b"corrupt").unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Miss
            ));
            std::fs::write(&code_path, &good_code).unwrap();
            assert!(matches!(
                key2.warm_jit(&input, CompileOptions::default()),
                WarmLookup::Hit(_)
            ));

            // eviction::scan tracks v1/meta/*.wsmeta under Area::Code as metadata, with key = None
            // so doctor skips it while clean/prune/trim manage it
            let entries = eviction::scan(&root.join("cache")).unwrap();
            let meta_entry = entries
                .iter()
                .find(|e| e.path == meta_path)
                .expect("meta file scanned");
            assert_eq!(meta_entry.area, eviction::Area::Code);
            assert!(matches!(meta_entry.role, eviction::Role::MetaOf(_)));
            assert!(meta_entry.key.is_none());

            // orphaned .wsmeta is evicted before live pairs, and evicting a .wscode also
            // evicts its paired .wsmeta
            let orphan_key = "a".repeat(64);
            let orphan_path = root.join(format!("cache/v1/meta/{orphan_key}.wsmeta"));
            std::fs::write(&orphan_path, &good_meta).unwrap();
            let entries = eviction::scan(&root.join("cache")).unwrap();
            let live_size: u64 = entries
                .iter()
                .filter(|e| e.path != orphan_path)
                .map(|e| e.size)
                .sum();
            let trimmed = trim(&root.join("cache"), live_size);
            assert_eq!(trimmed.removed.len(), 1);
            assert!(
                !orphan_path.exists(),
                "orphan .wsmeta must be evicted first"
            );
            assert!(code_path.is_file() && meta_path.is_file());

            // a budget strictly between S (.wscode size) and S + M (.wscode + .wsmeta size)
            // drops optional .wsmeta and preserves the live .wscode image
            let entries = eviction::scan(&root.join("cache")).unwrap();
            let code_size = entries
                .iter()
                .find(|e| e.path == code_path)
                .expect("code file scanned")
                .size;
            let trimmed = trim(&root.join("cache"), code_size);
            assert_eq!(trimmed.removed.len(), 1);
            assert!(
                !meta_path.exists(),
                "optional .wsmeta must be evicted first when budget fits .wscode alone"
            );
            assert!(
                code_path.is_file(),
                ".wscode image must survive when dropping .wsmeta brings total within budget"
            );

            // restore .wsmeta and verify cap 0 evicts both files
            std::fs::write(&meta_path, &good_meta).unwrap();
            let trimmed = trim(&root.join("cache"), 0);
            assert_eq!(trimmed.removed.len(), 2);
            assert!(!code_path.exists() && !meta_path.exists());
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn persist_traced_upgrades_cache_atomically_and_respects_budget_and_edits() {
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    let body = "\
---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
    \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"num\", v |-> 0])
====
";
    std::fs::write(&tla, body).unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();

    let make_store = |code_limit: Option<CacheLimit>| {
        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit,
        };
        test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled")
    };

    let store = make_store(None);
    let effects = crate::dispatch::CheckEffects::new().unwrap();
    startup(
        &tla,
        &cfg,
        RunConfig {
            grant: effects.grant(),
            limits: Default::default(),
            options: Options::default(),
        },
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let plan = crate::dispatch::cpu_plan(CompileOptions::default());
            let package = plan.compile(&input).unwrap();
            let module = package.lir().expect("verdict LIR");
            let input_key = store.input_key(ready.source_deps(), &input, plan).unwrap();
            let key = input_key.key().clone();
            let keyed = input_key.bind(&input, &package).unwrap();
            let (bare, used) = keyed.image().unwrap();
            assert!(!used.hit);
            assert!(!bare.model.has_traced());

            let code_path = root.join(format!("cache/v1/code/{key}.wscode"));
            let meta_path = root.join(format!("cache/v1/meta/{key}.wsmeta"));
            let bare_bytes = std::fs::read(&code_path).unwrap();
            let bare_meta_bytes = std::fs::read(&meta_path).unwrap();
            let traced =
                warpspec_cranelift::TracedImage::compile(module, module.meta.runtime).unwrap();

            // compute the exact upgraded image + metadata pair size (metadata encodes the new
            // SHA-256 as JSON integers, so its byte length can differ from bare_meta_bytes)
            let upgraded_probe = bare.model.with_traced(traced.clone()).unwrap();
            let upgraded_probe_bytes = Artifact {
                model: upgraded_probe,
                live: bare.live,
            }
            .encode(key.bytes())
            .unwrap();
            let upgraded_probe_len = upgraded_probe_bytes.len();
            let upgraded_meta_probe_len = JitMeta::of(&package, &upgraded_probe_bytes)
                .and_then(|meta| meta.encode(&key))
                .expect("upgraded metadata")
                .bytes()
                .len();
            let exact_pair_bytes = (upgraded_probe_len + upgraded_meta_probe_len) as u64;

            // both an image-only budget and a budget 1 byte short of the combined upgraded
            // pair must refuse the upgrade without touching the usable original pair
            for limit in [upgraded_probe_len as u64, exact_pair_bytes - 1] {
                let tight = make_store(Some(CacheLimit::Bytes(limit)));
                assert!(!tight.persist_traced(&key, traced.clone(), Some(&package)));
                assert_eq!(std::fs::read(&code_path).unwrap(), bare_bytes);
                assert_eq!(std::fs::read(&meta_path).unwrap(), bare_meta_bytes);
                assert!(matches!(
                    tight
                        .input_key(ready.source_deps(), &input, plan)
                        .unwrap()
                        .warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Hit(_)
                ));
            }

            // corrupting .wscode makes persist_traced fail cleanly without panicking
            std::fs::write(&code_path, b"truncated").unwrap();
            assert!(!store.persist_traced(&key, traced.clone(), Some(&package)));
            std::fs::write(&code_path, &bare_bytes).unwrap();

            // a budget equal to the exact combined upgraded pair (image + upgraded metadata)
            // succeeds and keeps both files after trim
            let exact_pair_store = make_store(Some(CacheLimit::Bytes(exact_pair_bytes)));
            assert!(exact_pair_store.persist_traced(&key, traced.clone(), Some(&package)));
            let upgraded_bytes = std::fs::read(&code_path).unwrap();
            let upgraded_meta_bytes = std::fs::read(&meta_path).unwrap();
            assert!(upgraded_bytes.len() > bare_bytes.len());
            let WarmLookup::Hit(warm) = store
                .input_key(ready.source_deps(), &input, plan)
                .unwrap()
                .warm_jit(&input, CompileOptions::default())
            else {
                panic!("expected warm_jit hit after persist_traced");
            };
            assert!(warm.artifact.model.has_traced());

            // a stale non-traced publish (such as a concurrent --build-only that missed before
            // the upgrade finished) must neither downgrade the traced .wscode nor replace
            // .wsmeta with the earlier checksum
            let entry = ImageEntry {
                root: &store.root,
                key: &key,
                verdict: VerdictPackage::of(&package).unwrap(),
                limits: store.limits,
            };
            let stale_bare = entry.compile(TraceCode::Lazy).unwrap();
            let (published, outcome) = entry.publish(stale_bare, TraceCode::Lazy).unwrap();
            assert_eq!(outcome, CacheOutcome::LostRace);
            assert!(published.model.has_traced());
            assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);
            assert_eq!(std::fs::read(&meta_path).unwrap(), upgraded_meta_bytes);

            // if .wsmeta was missing, a concurrent non-traced publish repairs .wsmeta against
            // the current traced .wscode rather than the stale bare bytes
            std::fs::remove_file(&meta_path).unwrap();
            let stale_bare_2 = entry.compile(TraceCode::Lazy).unwrap();
            let (published_2, _) = entry.publish(stale_bare_2, TraceCode::Lazy).unwrap();
            assert!(published_2.model.has_traced());
            assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);
            assert_eq!(std::fs::read(&meta_path).unwrap(), upgraded_meta_bytes);

            // calling persist_traced again when already upgraded is a no-op returning true
            assert!(store.persist_traced(&key, traced.clone(), None));
            assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);

            // when .wsmeta is missing on an already-upgraded .wscode, persist_traced without a
            // package reports false (cannot verify/rebuild meta), while passing package repairs
            // .wsmeta without rewriting .wscode
            std::fs::remove_file(&meta_path).unwrap();
            assert!(!store.persist_traced(&key, traced.clone(), None));
            assert!(store.persist_traced(&key, traced.clone(), Some(&package)));
            assert!(meta_path.is_file());
            assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);

            assert_eq!(
                entry.cached_or_compiled(TraceCode::Lazy).unwrap().1,
                CacheOutcome::Hit
            );
            let empty = root.join("empty");
            let miss = |limits| {
                let entry = ImageEntry {
                    root: &empty,
                    limits,
                    ..entry
                };
                entry.cached_or_compiled(TraceCode::Lazy).unwrap().1
            };
            let off = Limits::new(None, Some(CacheLimit::Bytes(0)));
            assert_eq!(miss(off), CacheOutcome::Disabled);
            assert!(!empty.exists());
            assert_eq!(miss(store.limits), CacheOutcome::Published);
            assert_eq!(miss(store.limits), CacheOutcome::Hit);

            // the key names the text startup loaded, so a later edit changes neither
            std::fs::write(&tla, format!("{body}\n(* edited *)\n")).unwrap();
            let after = store.input_key(ready.source_deps(), &input, plan).unwrap();
            assert_eq!(after.key().to_string(), key.to_string());
            assert!(store.persist_traced(&key, traced, Some(&package)));
            Ok(())
        },
    )
    .unwrap();
}

/// An older release may write an entry between the scan that found it expired and the trim that
/// takes that release's locks. The entry is in use then, whatever the scan saw
#[test]
fn an_old_entry_written_after_the_scan_is_kept() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("ptx")).unwrap();
    let kernel = |digit: &str| {
        let path = root.join("ptx").join(format!("{}.ptx", digit.repeat(20)));
        fs::write(&path, "// warpspec-ptx-v1\n.version 8.0\n").unwrap();
        let file = File::options().write(true).open(&path).unwrap();
        file.set_modified(SystemTime::now() - 2 * eviction::OLD_GRACE)
            .unwrap();
        path
    };
    for limit in [
        eviction::Limit::Age(eviction::OLD_GRACE),
        eviction::Limit::Bytes(0),
        eviction::Limit::Clean,
    ] {
        let (unused, rebuilt) = (kernel("a"), kernel("b"));
        let layout = ExclusiveLayout::try_hold(root).unwrap().unwrap();
        let entries = eviction::scan_for(root, eviction::Scan::Old).unwrap();
        assert_eq!(entries.len(), 2);
        let file = File::options().write(true).open(&rebuilt).unwrap();
        file.set_modified(SystemTime::now()).unwrap();
        let trimmed = eviction::trim(entries, limit, Removal::Under(&layout));
        assert_eq!(trimmed.older_busy, 1);
        assert!(trimmed.failed.is_empty());
        assert!(!unused.exists() && rebuilt.exists());
    }
}
