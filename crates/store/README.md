# Search storage

Start with `crates/store/src/lib.rs`. The store has no model or verdict logic.

- `crates/store/src/memory.rs` measures available memory, including Linux cgroup ancestors. A measured zero differs from an unknown limit. `crates/host/src/storage.rs` admits the selected CPU runner and divides one automatic budget between the index, states, lineage and liveness. A growing table uses half the available memory by default. One quarter of that budget holds state and lineage pages. The index and graph split the remainder equally. Fixed tables retain their requested limits.
- `crates/host/src/search/bitmap.rs` bounds the parallel frontier within the state share. On pressure, ordered search resets the bitmap and replays from the preserved frontier. Explicit spill uses the ordered path. `WARPSPEC_LIVE_SPILL_RAM` overrides the automatic graph share.
- `crates/store/src/dense.rs` and `crates/store/src/cset.rs` define bitmap keys and compact geometry, and `crates/store/src/fp.rs` re-exports the fingerprint keys of `crates/abi/src/fp.rs`. The CPU, CUDA and Metal backends share the compact spill loop in `crates/store/src/spill.rs`.
- `crates/store/src/spill/discoveries.rs` merges indexed runs. `crates/store/src/spill/pages.rs` files old state and lineage pages only after successful writes. `Pages::release_before` frees the pages a search is done with: they leave memory unwritten, and reading one is an error. `SpillDir` owns scratch directories and unlinks open files. `crates/store/src/spill/live_dirs.rs` registers directories for signal cleanup. Checkpoints live outside these temporary directories.

The storage modules test budget boundaries and failed writes. `tests/live_spill.rs` compares disk and memory outcomes, including liveness witnesses. `tests/check.rs` covers signal cleanup and checkpoint recovery.
