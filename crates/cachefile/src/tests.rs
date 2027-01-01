use crate::{CacheDir, ExistingDir, Replace, lock::ExistingLock, partial_of, touch_if_stale};
use std::{
    io::Read,
    path::Path,
    time::{Duration, SystemTime},
};

fn age(path: &Path, ago: Duration) -> SystemTime {
    let when = SystemTime::now() - ago;
    std::fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(when)
        .unwrap();
    std::fs::metadata(path).unwrap().modified().unwrap()
}

#[test]
fn a_stale_regular_file_is_read_and_refreshed_through_its_handle() {
    let t = tempfile::tempdir().unwrap();
    let sub = CacheDir::under(t.path(), Path::new("models").join("0123456789abcdef0123"));
    sub.ensure_dir().unwrap();
    let path = sub.path().join("entry");
    std::fs::write(&path, "cached").unwrap();
    let old = age(&path, Duration::from_secs(2 * 86_400));
    let mut file = sub.open_regular("entry").unwrap();
    let mut text = String::new();
    file.read_to_string(&mut text).unwrap();
    assert_eq!(text, "cached");
    touch_if_stale(&file);
    assert!(std::fs::metadata(&path).unwrap().modified().unwrap() > old);

    // a recent file keeps its time
    let recent = age(&path, Duration::from_secs(60));
    touch_if_stale(&sub.open_regular("entry").unwrap());
    assert_eq!(
        std::fs::metadata(&path).unwrap().modified().unwrap(),
        recent
    );
}

#[test]
fn traversal_escapes_and_empty_relative_paths_are_refused() {
    let t = tempfile::tempdir().unwrap();
    let outside = t.path().join("outside");
    std::fs::write(&outside, "secret").unwrap();
    let cache = t.path().join("cache");
    std::fs::create_dir_all(&cache).unwrap();

    assert!(CacheDir::root(&cache).open_regular(Path::new("")).is_err());
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("../outside"))
            .is_err()
    );
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("a/../outside"))
            .is_err()
    );
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("./entry"))
            .is_err()
    );
    assert!(CacheDir::root(&cache).open_regular(&outside).is_err());
    assert!(
        CacheDir::under(&cache, Path::new("../escape"))
            .ensure_dir()
            .is_err()
    );
}

#[cfg(unix)]
#[test]
fn symlinks_at_the_leaf_parent_or_intermediate_ancestor_are_refused_and_left_untouched() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let external = t.path().join("external");
    let key = "0123456789abcdefabcd";
    let filename = "0123456789abcdef-0123456789abcdef01234567.metalarchive";
    std::fs::create_dir_all(external.join(key)).unwrap();
    let actual = external.join(key).join(filename);
    std::fs::write(&actual, "outside the cache").unwrap();
    let old = age(&actual, Duration::from_secs(2 * 86_400));

    let cache = t.path().join("cache");
    std::fs::create_dir_all(&cache).unwrap();

    // intermediate directory symlink: cache/models -> external
    symlink(&external, cache.join("models")).unwrap();
    let rel = Path::new("models").join(key).join(filename);
    assert!(CacheDir::root(&cache).open_regular(&rel).is_err());
    assert!(CacheDir::root(&cache).remove_regular(&rel).is_err());
    assert!(
        CacheDir::under(&cache, Path::new("models").join(key))
            .verify_dir()
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("models").join(key))
            .ensure_dir()
            .is_err()
    );
    let dir = CacheDir::under(&cache, Path::new("models").join(key));
    assert!(dir.open_regular(filename).is_err());
    assert!(dir.remove_regular(filename).is_err());
    assert!(dir.ensure_dir().is_err());

    // leaf symlink inside a real directory
    std::fs::create_dir_all(cache.join("inputs")).unwrap();
    symlink(&actual, cache.join("inputs").join("leaf.json")).unwrap();
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("inputs/leaf.json"))
            .is_err()
    );
    assert!(
        CacheDir::root(&cache)
            .remove_regular(Path::new("inputs/leaf.json"))
            .is_err()
    );
    assert!(matches!(
        CacheDir::root(&cache).open_existing_lock(Path::new("inputs/leaf.json")),
        Ok(ExistingLock::Foreign)
    ));

    // direct parent symlink: cache/ptx -> external/key
    symlink(external.join(key), cache.join("ptx")).unwrap();
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("ptx").join(filename))
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("ptx"))
            .ensure_dir()
            .is_err()
    );

    // FIFO planted inside a real directory
    let fifo = cache.join("inputs").join("fifo");
    let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
    assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
    assert!(
        CacheDir::root(&cache)
            .open_regular(Path::new("inputs/fifo"))
            .is_err()
    );

    // external file must still exist with its original mtime
    assert_eq!(
        std::fs::read_to_string(&actual).unwrap(),
        "outside the cache"
    );
    assert_eq!(std::fs::metadata(&actual).unwrap().modified().unwrap(), old);
}

#[test]
fn an_existing_lock_is_absent_opened_or_foreign() {
    let t = tempfile::tempdir().unwrap();
    let probe = |rel: &str| {
        CacheDir::root(t.path())
            .open_existing_lock(Path::new(rel))
            .unwrap()
    };
    assert!(matches!(probe("build.lock"), ExistingLock::Absent));
    assert!(matches!(probe("code/write.lock"), ExistingLock::Absent));
    std::fs::write(t.path().join("build.lock"), b"").unwrap();
    assert!(matches!(probe("build.lock"), ExistingLock::Opened(_)));
    std::fs::create_dir(t.path().join("code")).unwrap();
    assert!(matches!(probe("code/write.lock"), ExistingLock::Absent));

    // a directory where the lock should be, or a file where its parent should be
    std::fs::create_dir(t.path().join("code/write.lock")).unwrap();
    assert!(matches!(probe("code/write.lock"), ExistingLock::Foreign));
    std::fs::write(t.path().join("models"), b"not a directory").unwrap();
    assert!(matches!(probe("models/write.lock"), ExistingLock::Foreign));

    // a missing root has no lock
    let missing = t.path().join("missing");
    assert!(matches!(
        CacheDir::root(&missing)
            .open_existing_lock(Path::new("build.lock"))
            .unwrap(),
        ExistingLock::Absent
    ));
}

/// A symlinked area directory, a symlinked lock and a FIFO lock are foreign, never an I/O
/// error, and nothing behind them is opened or changed
#[cfg(unix)]
#[test]
fn a_symlinked_or_special_lock_path_is_foreign_and_untouched() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let external = t.path().join("external");
    std::fs::create_dir(&external).unwrap();
    std::fs::write(external.join("write.lock"), b"theirs").unwrap();
    let old = age(&external.join("write.lock"), Duration::from_secs(86_400));
    let cache = t.path().join("cache");
    std::fs::create_dir(&cache).unwrap();
    let probe = |rel: &str| {
        CacheDir::root(&cache)
            .open_existing_lock(Path::new(rel))
            .unwrap()
    };

    // `code/` itself a symlink to a directory, with or without a lock behind it
    symlink(&external, cache.join("code")).unwrap();
    assert!(matches!(probe("code/write.lock"), ExistingLock::Foreign));
    assert!(matches!(probe("code/missing.lock"), ExistingLock::Foreign));
    // a dangling symlinked area
    symlink(t.path().join("nowhere"), cache.join("ptx")).unwrap();
    assert!(matches!(probe("ptx/write.lock"), ExistingLock::Foreign));
    // the lock a symlink to a regular file
    symlink(external.join("write.lock"), cache.join("build.lock")).unwrap();
    assert!(matches!(probe("build.lock"), ExistingLock::Foreign));
    // the lock a FIFO
    let fifo = cache.join("runtime-0123456789abcdef.lock");
    let c = std::ffi::CString::new(fifo.as_os_str().as_encoded_bytes()).unwrap();
    assert_eq!(unsafe { libc::mkfifo(c.as_ptr(), 0o600) }, 0);
    assert!(matches!(
        probe("runtime-0123456789abcdef.lock"),
        ExistingLock::Foreign
    ));

    assert_eq!(
        std::fs::read(external.join("write.lock")).unwrap(),
        b"theirs"
    );
    assert_eq!(
        std::fs::metadata(external.join("write.lock"))
            .unwrap()
            .modified()
            .unwrap(),
        old
    );
}

/// Threads that all open one new lock at once each get it, as the threads of a check
/// repairing a cache do, under a cache root reached through a symlinked parent as macOS's
/// `/var -> /private/var` is, and every handle is to the one regular file
#[test]
fn threads_creating_one_lock_at_once_all_open_it() {
    let t = tempfile::tempdir().unwrap();
    #[cfg(unix)]
    let base = {
        std::fs::create_dir(t.path().join("private")).unwrap();
        std::os::unix::fs::symlink(t.path().join("private"), t.path().join("var")).unwrap();
        t.path().join("var")
    };
    #[cfg(not(unix))]
    let base = t.path().to_path_buf();
    for round in 0..64 {
        let root = base.join(format!("cache-{round}"));
        let barrier = std::sync::Barrier::new(8);
        let files: Vec<std::fs::File> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8)
                .map(|_| {
                    s.spawn(|| {
                        barrier.wait();
                        CacheDir::root(&root)
                            .open_or_create_lock(Path::new("runtime-0.lock"))
                            .expect("every thread opens the lock")
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(files.len(), 8);
        assert!(files.iter().all(|f| f.metadata().unwrap().is_file()));
        assert!(root.join("runtime-0.lock").is_file());
    }
}

#[test]
fn write_stage_lock_and_create_dir_work_for_real_paths() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let dir = CacheDir::under(&cache, Path::new("models").join("0123456789abcdef0123"));
    assert!(dir.create_dir().unwrap());
    assert!(!dir.create_dir().unwrap());

    dir.write_atomic("source.txt", b"first\n", Replace::Any)
        .unwrap();
    assert_eq!(
        std::fs::read_to_string(dir.path().join("source.txt")).unwrap(),
        "first\n"
    );
    dir.write_atomic("source.txt", b"second\n", Replace::Any)
        .unwrap();
    assert_eq!(
        std::fs::read_to_string(dir.path().join("source.txt")).unwrap(),
        "second\n"
    );

    let src = t.path().join("src.bin");
    std::fs::write(&src, b"payload").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&src, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let built = std::fs::metadata(&src).unwrap();
    let staged = dir.stage_like("runner", b"payload", &built).unwrap();
    assert!(!dir.path().join("runner").exists());
    staged.publish(Replace::Any).unwrap();
    assert_eq!(
        std::fs::read(dir.path().join("runner")).unwrap(),
        b"payload"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(dir.path().join("runner"))
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o111, 0o111);
    }

    let lock = CacheDir::root(&cache)
        .open_or_create_lock(Path::new("cache.lock"))
        .unwrap();
    assert!(lock.metadata().unwrap().is_file());
}

#[cfg(unix)]
#[test]
fn write_stage_lock_and_create_dir_refuse_symlinks_without_touching_targets() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let outside = t.path().join("outside");
    std::fs::create_dir(&outside).unwrap();
    let secret = outside.join("secret.txt");
    std::fs::write(&secret, "keep me\n").unwrap();
    let old = age(&secret, Duration::from_secs(86_400));

    let cache = t.path().join("cache");
    let dir = CacheDir::under(&cache, Path::new("models").join("0123456789abcdef0123"));
    dir.ensure_dir().unwrap();

    // leaf symlink at destination
    symlink(&secret, dir.path().join("source.txt")).unwrap();
    assert!(
        dir.write_atomic("source.txt", b"clobbered\n", Replace::Any)
            .is_err()
    );
    let staged = dir.stage("source.txt", b"clobbered\n").unwrap();
    assert!(staged.publish(Replace::Any).is_err());
    assert!(dir.path().join("source.txt").is_symlink());

    // leaf symlink at lock
    symlink(&secret, cache.join("cache.lock")).unwrap();
    assert!(
        CacheDir::root(&cache)
            .open_or_create_lock(Path::new("cache.lock"))
            .is_err()
    );
    assert!(cache.join("cache.lock").is_symlink());

    // intermediate directory symlink
    symlink(&outside, cache.join("inputs")).unwrap();
    assert!(
        CacheDir::root(&cache)
            .write_atomic(Path::new("inputs/a.json"), b"{}", Replace::Any)
            .is_err()
    );
    assert!(
        CacheDir::root(&cache)
            .stage("inputs/b.json", b"{}")
            .is_err()
    );
    assert!(
        CacheDir::root(&cache)
            .open_or_create_lock(Path::new("inputs/w.lock"))
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("inputs/sub"))
            .create_dir()
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("inputs"))
            .create_dir()
            .is_err()
    );

    // external file untouched
    assert_eq!(std::fs::read_to_string(&secret).unwrap(), "keep me\n");
    assert_eq!(std::fs::metadata(&secret).unwrap().modified().unwrap(), old);
    assert!(!outside.join("a.json").exists());
    assert!(!outside.join("b.json").exists());
    assert!(!outside.join("w.lock").exists());
    assert!(!outside.join("sub").exists());
}

/// Starts with `{`, as a JSON record a writer of these tests owns does
fn owns_json(file: &mut std::fs::File) -> bool {
    let mut head = [0u8; 1];
    file.read_exact(&mut head).is_ok() && head == *b"{"
}

#[test]
fn an_owned_write_replaces_only_a_file_its_rule_admits() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let rel = Path::new("inputs").join("k.json");
    let owned = Replace::Owned(&owns_json);

    // a missing destination is written
    CacheDir::root(&cache)
        .write_atomic(&rel, b"{\"a\":1}", owned)
        .unwrap();
    assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":1}");
    // a destination the rule owns is replaced
    CacheDir::root(&cache)
        .write_atomic(&rel, b"{\"a\":2}", owned)
        .unwrap();
    assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":2}");

    // a foreign file at the exact destination is refused and kept byte for byte, and the
    // refused write leaves no partial file beside it
    std::fs::write(cache.join(&rel), b"My own notes\n").unwrap();
    let err = CacheDir::root(&cache)
        .write_atomic(&rel, b"{\"a\":3}", owned)
        .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
    let dir = CacheDir::under(&cache, "inputs");
    let staged = dir.stage("k.json", b"{\"a\":4}").unwrap();
    let err = staged.publish(owned).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
    assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"My own notes\n");
    let names: Vec<_> = std::fs::read_dir(cache.join("inputs"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert_eq!(names, ["k.json"]);

    // a file whose ownership the destination's directory proves is replaced by name
    dir.write_atomic("k.json", b"{\"a\":5}", Replace::Any)
        .unwrap();
    assert_eq!(std::fs::read(cache.join(&rel)).unwrap(), b"{\"a\":5}");
}

#[test]
fn probe_real_dir_distinguishes_absent_real_foreign_and_permission_denied() {
    let t = tempfile::tempdir().unwrap();
    let root = t.path().join("cache");
    assert_eq!(
        CacheDir::under(&root, Path::new("v1")).probe().unwrap(),
        ExistingDir::Absent
    );
    std::fs::create_dir(&root).unwrap();
    assert_eq!(
        CacheDir::under(&root, Path::new("v1")).probe().unwrap(),
        ExistingDir::Absent
    );
    let v1 = root.join("v1");
    std::fs::write(&v1, b"not a dir").unwrap();
    assert_eq!(
        CacheDir::under(&root, Path::new("v1")).probe().unwrap(),
        ExistingDir::Foreign
    );
    std::fs::remove_file(&v1).unwrap();
    std::fs::create_dir(&v1).unwrap();
    assert_eq!(
        CacheDir::under(&root, Path::new("v1")).probe().unwrap(),
        ExistingDir::Real
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let outside = t.path().join("outside");
        std::fs::create_dir(&outside).unwrap();
        let linked = root.join("linked");
        symlink(&outside, &linked).unwrap();
        assert_eq!(
            CacheDir::under(&root, Path::new("linked")).probe().unwrap(),
            ExistingDir::Foreign
        );

        // unreadable real directory must surface PermissionDenied instead of Absent/Foreign
        std::fs::set_permissions(&v1, std::fs::Permissions::from_mode(0o000)).unwrap();
        let res = CacheDir::under(&root, Path::new("v1")).probe();
        let can_read = std::fs::read_dir(&v1).is_ok();
        std::fs::set_permissions(&v1, std::fs::Permissions::from_mode(0o700)).unwrap();
        if !can_read {
            assert_eq!(
                res.unwrap_err().kind(),
                std::io::ErrorKind::PermissionDenied
            );
        }
    }
}

/// A junction, which any Windows user can make, at an area directory or the destination's
/// parent is never followed by a write, a copy, a lock or a read
#[cfg(windows)]
#[test]
fn junctions_are_refused_without_touching_their_targets() {
    let t = tempfile::tempdir().unwrap();
    let outside = t.path().join("outside");
    std::fs::create_dir(&outside).unwrap();
    std::fs::write(outside.join("a.json"), b"keep me\n").unwrap();
    let cache = t.path().join("cache");
    std::fs::create_dir(&cache).unwrap();
    let junction = cache.join("inputs");
    let made = std::process::Command::new("cmd")
        .args(["/C", "mklink", "/J"])
        .arg(&junction)
        .arg(&outside)
        .output()
        .unwrap();
    assert!(made.status.success(), "{made:?}");

    let rel = Path::new("inputs").join("a.json");
    assert!(
        CacheDir::root(&cache)
            .write_atomic(&rel, b"{}", Replace::Any)
            .is_err()
    );
    assert!(CacheDir::root(&cache).stage(&rel, b"{}").is_err());
    assert!(CacheDir::root(&cache).open_regular(&rel).is_err());
    assert!(
        CacheDir::root(&cache)
            .open_or_create_lock(Path::new("inputs/w.lock"))
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("inputs/sub"))
            .create_dir()
            .is_err()
    );
    assert!(
        CacheDir::under(&cache, Path::new("inputs"))
            .verify_dir()
            .is_err()
    );
    assert!(matches!(
        CacheDir::root(&cache)
            .open_existing_lock(Path::new("inputs/w.lock"))
            .unwrap(),
        ExistingLock::Foreign
    ));

    assert_eq!(std::fs::read(outside.join("a.json")).unwrap(), b"keep me\n");
    let names: Vec<_> = std::fs::read_dir(&outside)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert_eq!(names, ["a.json"]);
}

fn names_in(dir: &Path) -> Vec<String> {
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

#[test]
fn a_staged_file_is_invisible_until_published_and_gone_when_dropped() {
    let t = tempfile::tempdir().unwrap();
    let dir = CacheDir::under(t.path(), "code");

    let staged = dir.stage("entry", b"image").unwrap();
    let names = names_in(&dir.path());
    assert_eq!(names.len(), 1);
    assert_eq!(partial_of(&names[0]), Some("entry"));
    assert_eq!(
        dir.open_regular("entry").unwrap_err().kind(),
        std::io::ErrorKind::NotFound
    );
    drop(staged);
    assert_eq!(names_in(&dir.path()), [""; 0]);

    dir.stage("entry", b"image")
        .unwrap()
        .publish(Replace::Any)
        .unwrap();
    assert_eq!(names_in(&dir.path()), ["entry"]);
    assert_eq!(std::fs::read(dir.path().join("entry")).unwrap(), b"image");
}

#[test]
fn losing_ownership_before_the_rename_removes_the_partial() {
    let t = tempfile::tempdir().unwrap();
    let dir = CacheDir::under(t.path(), "inputs");
    dir.write_atomic("k.json", b"{\"a\":1}", Replace::Any)
        .unwrap();
    let staged = dir.stage("k.json", b"{\"a\":2}").unwrap();
    std::fs::write(dir.path().join("k.json"), b"My own notes\n").unwrap();

    let err = staged.publish(Replace::Owned(&owns_json)).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::AlreadyExists);
    assert_eq!(names_in(&dir.path()), ["k.json"]);
    assert_eq!(
        std::fs::read(dir.path().join("k.json")).unwrap(),
        b"My own notes\n"
    );
}

#[test]
fn only_a_staged_name_gives_its_destination() {
    assert_eq!(partial_of("a.wscode.partial-12-0"), Some("a.wscode"));
    assert_eq!(
        partial_of("a.partial-1-2.partial-3-4"),
        Some("a.partial-1-2")
    );
    for foreign in [
        "a.wscode",
        "a.ptx.partial",
        ".partial-1-2",
        "a.partial-1",
        "a.partial-1-",
        "a.partial--2",
        "a.partial-1-2x",
        "a.partial-1-2-3",
    ] {
        assert_eq!(partial_of(foreign), None, "{foreign}");
    }
}

#[test]
fn a_lock_is_held_only_while_its_guard_lives_and_probing_creates_nothing() {
    let t = tempfile::tempdir().unwrap();
    let dir = CacheDir::under(t.path(), "models");
    assert!(!dir.is_locked("lease").unwrap());
    assert!(!dir.path().exists());

    let first = dir.lock_shared("lease").unwrap();
    let second = dir.lock_shared("lease").unwrap();
    assert!(dir.is_locked("lease").unwrap());
    drop(first);
    assert!(dir.is_locked("lease").unwrap());
    drop(second);
    assert!(!dir.is_locked("lease").unwrap());

    let exclusive = dir.lock_exclusive("lease").unwrap();
    assert!(dir.is_locked("lease").unwrap());
    drop(exclusive);
    assert!(!dir.is_locked("lease").unwrap());
}
