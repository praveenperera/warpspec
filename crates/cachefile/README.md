# warpspec-cachefile

Filesystem primitives for the caches warpspec owns. The crate knows paths, files, locks and
renames. It knows nothing of cache keys, entry formats or eviction, which belong to `src/cache.rs`
and its modules in the `warpspec` package.

## Where to start

Every operation is a method of `CacheDir`, a directory beneath a cache root.

| Rule | Owner | Tests |
|---|---|---|
| No component beneath the root is followed through a symlink or reparse point | `crates/cachefile/src/platform/unix.rs`, `crates/cachefile/src/platform/windows.rs` | `crates/cachefile/src/tests.rs` |
| Names are plain relative components, never `..` or absolute | `crates/cachefile/src/dir.rs` | `crates/cachefile/src/tests.rs` |
| A file is written in full under a partial name, and appears only when `StagedFile::publish` renames it | `crates/cachefile/src/staged.rs` | `crates/cachefile/src/tests.rs` |
| A write replaces only a file its `Replace` rule admits | `crates/cachefile/src/replace.rs` | `crates/cachefile/src/tests.rs` |
| A lock lasts exactly as long as its guard | `crates/cachefile/src/lock.rs` | `crates/cachefile/src/lock.rs`, `crates/cachefile/src/tests.rs` |

`crates/cachefile/src/platform.rs` lists what the crate asks of an operating system, and
`crates/cachefile/src/platform/unix.rs` and `crates/cachefile/src/platform/windows.rs` each define
it. The rest of the crate has no other OS-specific code.

## Callers

- `src/cache.rs` and `src/cache/` in the `warpspec` package, for compiled code, runners and kernels
- `crates/cuda/src/` and `crates/metal/src/`, for the device artifacts they write

Run `cargo test -p warpspec-cachefile` for this crate. `tests/cache_eviction.rs`,
`tests/cache_doctor.rs` and `tests/code_cache.rs` in the `warpspec` package test the caches built
on it.
