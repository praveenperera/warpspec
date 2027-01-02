# Releasing

Pushing a `v*` tag starts the [release workflow](../.github/workflows/release.yml). It checks the package versions and tests the generator, then creates a draft using the tag’s entry in `CHANGELOG.md`. It uploads five archives, their checksums and both install scripts. After the soundness audit, the checks that every answer and test of the previous release is kept, and the release record pass, it uploads `SHA256SUMS.txt`, publishes the GitHub release, then publishes to [npm](../npm/README.md) and crates.io.

The Linux x86-64 build runs with read access. A GitHub runner checks the SHA-256
checksum and attaches the archive to the draft before release verification.
In `praveenperera/warpspec`, set `CLOUDLEASE_RELEASE_CI` to `true` to use a GCP Spot
runner for this build on version tag pushes. Both the original actor and the
person who starts a rerun must be `praveenperera`. On manual registry runs,
`use_cloudlease` adds a read-only build of the checked tag. It does not replace
the published files. The release audit always uses GitHub runners.

## Verify the candidate

Start from a clean checkout with full history and release tags. Set `tag` to the version you intend to publish, including the leading `v`. Use a fresh input directory for each candidate. The collector refuses to overwrite a capture.

```bash
set -e
: "${tag:?Set tag to the release tag, including the leading v}"
sha=$(git rev-parse HEAD)
previous=$(git describe --tags --abbrev=0 --match 'v[0-9]*' --exclude '*-*' "$sha^")
previous_sha=$(git rev-parse "$previous^{commit}")
inputs="_scratch/release-$sha"
mkdir -p "$inputs/fuzz"
node npm/scripts/npm.mjs check-versions "$tag"
cargo fetch-corpus
cargo test --locked -p warpspec-gen --lib
```

Confirm that `previous` is the preceding published stable release. Repeat the full generator test if the commit changes or the run is skipped, cancelled or incomplete. The workflow repeats it on the release source, including on manual registry runs.

Run CI, Soundness audit and FuzzTLA stock matrix on the exact release commit.
Each CI audit shard runs two tests at a time by default to limit concurrent
compiler memory use. Pass `-- --test-threads=N` to `scripts/ci_tests.py run`
to override this limit.
Use [Release records](../xtask/README.md#release-records) for the metadata, TLC suite, fuzz campaigns, cross-product tests and queued hardware checks. Collect the audit and corpus results below before assembling the record. Record the GitHub workflow runs in `$inputs/metadata.json`.

The collector compares the candidate with the previous stable release in four modes. It runs with no backend flags, `--cpu-backend jit`, `--cpu` and `--cpu --cpu-backend jit`. Each run records the requested and actual backends. Schema 4 requires complete suite inventories and the engines that each audit shard and the cross-product ran. The verifier rejects known-wrong TLC answers in the TLC suite and any disagreement with a recorded TLC success in the corpus, even if the previous release gave the same answer.

Only a baseline from before 0.5 can report both a GPU and a CPU engine or stop at exit 1 with `usage` or `runner` without a reason. The record keeps the old version and any CPU engine that the GPU report echoed. These stops supply no verified evidence. The text stop `init_encoding` corresponds to JSON kind `generation` with reason `init_encoding`.

A runner fault fails verification on either side, regardless of version. For a corrected TLC violation, the suite record must include the concrete counterexample. The release check compares the failure and the full path with the independently established witness, not only the exit code and counts.

### Collect the audit results

Capture one file per shard on a single platform (Linux or macOS). Use the same candidate commit on every machine. Both commands below set `WARPSPEC_TEST_RUSTC=1` for the tests they run, so the shards cover the interpreter, the JIT and the rustc runner, and record those engines. A shard that does not name all three is refused, so collect again with this version if yours has no `engines`. `--run cross-product` sets and records the same, and a `cross-product.json` without `engines` is refused too. An audit run another way covers rustc only if you export `WARPSPEC_TEST_RUSTC=1` yourself.

Leave `WARPSPEC_PREBUILT_MANIFEST` unset, unless it names binaries of this commit. The collector refuses a manifest with no `commit_sha` or with another commit’s.

```bash
for k in {1..18}; do
  cargo xtask release-evidence "$inputs" --run "audit-$k"
done
```

Alternatively, use the [audit runner](../xtask/README.md#run-soundness-audit-shards) to split the work across machines. For example, run all shards on one host with the following command.

```bash
cargo xtask audit-shards --all --workers 60 --json-out "$inputs/audit.json"
```

Check that `checkout.commit_sha` matches the candidate, `checkout.dirty` and `prebuilt` are false, and all reports agree on `total_tests` and `test_list_sha256`. Save each object in `soundness_audit.shards` as `$inputs/audit-<index>.json`, using indices 1 through 18 exactly once. The collector reads those individual files.

The verifier checks each shard against the platform’s list in `results/release-inventory.json`. After adding, renaming or removing a test, [refresh the list](../xtask/README.md#release-records) before collecting results.

### Run the Metal tests on a Mac

No workflow runs a Metal test. The GPU of a hosted Mac is not one the Metal backend accepts, so `macos (metal-build)` in CI only builds the tests. Run them on a Mac with Apple silicon and macOS 15 or later, from a clean checkout of the candidate. Send them through the GPU queue where the Mac has one. Nothing else should use the GPU.

```bash
set -eo pipefail
unset WARPSPEC_NO_GPU WARPSPEC_ARCH WARPSPEC_CACHE_MAX
mkdir -p "$inputs"
{
  git rev-parse HEAD
  git status --porcelain
  sw_vers
  system_profiler SPDisplaysDataType
  cargo test --locked --no-fail-fast -p warpspec-metal --tests -- --include-ignored --test-threads=1
  cargo test --locked --no-fail-fast -p warpspec --test metal_matrix --test metal_package --test backend_contract -- --include-ignored --test-threads=1
  cargo test --locked --no-fail-fast -p warpspec --test check -- --test-threads=2 metal view_shared_by_a_violating_state frontier_states_with_a_shared_view one_worker_under_a_view_checks view_specs_match_tlc a_model_past_64_words gpu_refuses_by_name
  cargo test --locked --no-fail-fast -p warpspec --test alias -- metal
  cargo test --locked --no-fail-fast -p warpspec --test device_walks -- --include-ignored --test-threads=1
  cargo test --locked --no-fail-fast -p warpspec --test symmetry_generated -- --include-ignored c2c_gpu
} 2>&1 | tee "$inputs/metal.log"
```

The run counts as evidence only if all of these are true:

- The first line of the log is the candidate commit, and `git status` printed nothing after it.
- The log names an Apple GPU as the chipset model.
- The block ended with exit code 0.
- 17 test binaries passed, and none of them ignored a test or ran none:

```bash
test "$(head -n 1 "$inputs/metal.log")" = "$(git rev-parse HEAD)"
test "$(grep -c '^test result: ok' "$inputs/metal.log")" -eq 17
test "$(grep -Ec '[1-9][0-9]* ignored|^running 0 tests|^test result: FAILED' "$inputs/metal.log")" -eq 0
```

Tests that a filter leaves out show as `filtered out`. Those need no GPU, and CI runs them on Linux. A missing or refused GPU fails a test rather than skipping it.

### Run the CUDA tests on an NVIDIA machine

No workflow runs a test that needs the CUDA driver, NVRTC or `ptxas`. Those tests are ignored, and each fails where what it needs is missing. Run them on Linux with an NVIDIA GPU of the Volta generation or later and the CUDA toolkit, from a clean checkout of the candidate.

The first block needs the toolkit and 10 GB of free memory but no GPU. It also builds the tests of the second block.

```bash
set -eo pipefail
unset WARPSPEC_NVRTC
mkdir -p "$inputs"
{
  git rev-parse HEAD
  git status --porcelain
  "${WARPSPEC_PTXAS:-/usr/local/cuda/bin/ptxas}" --version
  cargo test --locked --profile ci-test --no-fail-fast -p warpspec-cuda --test nvrtc --test nvrtc_discovery -- --ignored
  cargo test --locked --profile ci-test --no-fail-fast -p warpspec-ptx --lib --test ptxas -- --ignored
} 2>&1 | tee "$inputs/cuda-toolkit.log"
cargo test --locked --profile ci-test --no-run -p warpspec-cuda --lib --test live --test sim
cargo test --locked --profile ci-test --no-run -p warpspec --test cuda_matrix --test cuda_package --test backend_contract --test check --test symmetry_generated --test device_walks
```

Send the second block through the GPU queue. Nothing else should use the GPU.

```bash
set -eo pipefail
unset WARPSPEC_NO_GPU WARPSPEC_ARCH WARPSPEC_CACHE_MAX WARPSPEC_CUDA_BACKEND WARPSPEC_LIBCUDA WARPSPEC_NVRTC
{
  git rev-parse HEAD
  git status --porcelain
  nvidia-smi --query-gpu=name,driver_version --format=csv,noheader
  cargo test --locked --profile ci-test --no-fail-fast -p warpspec-cuda --lib --test live --test sim -- --ignored --test-threads=1
  cargo test --locked --profile ci-test --no-fail-fast -p warpspec --test cuda_matrix --test cuda_package --test backend_contract --test check --test symmetry_generated -- --ignored --test-threads=1
  WARPSPEC_CUDA_BACKEND=ptx cargo test --locked --profile ci-test --no-fail-fast -p warpspec --test device_walks -- --ignored --test-threads=1
  WARPSPEC_CUDA_BACKEND=nvrtc cargo test --locked --profile ci-test --no-fail-fast -p warpspec --test device_walks -- --ignored --test-threads=1
} 2>&1 | tee "$inputs/cuda.log"
```

The run counts as evidence only if all of these are true:

- The first line of each log is the candidate commit, and `git status` printed nothing after it.
- The first log has the version of `ptxas`, and the second names the GPU and its driver.
- Both blocks ended with exit code 0.
- 4 test binaries passed in the first log and 10 in the second, and none of them ignored a test or ran none:

```bash
for log in cuda-toolkit cuda; do
  test "$(head -n 1 "$inputs/$log.log")" = "$(git rev-parse HEAD)"
  test "$(grep -Ec '[1-9][0-9]* ignored|^running 0 tests|^test result: FAILED' "$inputs/$log.log")" -eq 0
done
test "$(grep -c '^test result: ok' "$inputs/cuda-toolkit.log")" -eq 4
test "$(grep -c '^test result: ok' "$inputs/cuda.log")" -eq 10
```

Tests that need no GPU show as `filtered out`. CI runs them on Linux.

### Check the CUDA kernels under compute-sanitizer

No workflow has an NVIDIA GPU. Once for each candidate, and again after any change to `crates/ptx`, `crates/cuda`, `crates/gpu` or `crates/lir`, run the release binary under compute-sanitizer's three tools. Build `xtask` and get the binary first, then send only the last command through the GPU queue, where it takes a few minutes and can be stopped and started again:

```bash
cargo build --locked --manifest-path xtask/Cargo.toml
xtask/target/debug/xtask verify gpu --bin "$candidate" --out "$inputs/gpu"
```

Keep `$inputs/gpu/gpu.json`. It counts as evidence only if `passed` is true and `binary_sha256` is the candidate's. Report a run marked `not_applicable` as that, not as clean, and what `not_covered` lists as unchecked. `xtask/README.md` says what it covers.

### Compare with earlier releases

Capture the corpus comparison on the clean release commit before tagging. The collector writes `corpus.json` only if every run passes.
The collector uses the same local tag lookup as the command above. If your checkout contains unpublished version tags, use a fresh clone.

```bash
cargo xtask release-evidence "$inputs" --run corpus
```

One run at a time, this takes hours, mostly on models that reach the 120 s limit. The same
comparison can run in parts. Run the previous release's half before the freeze. It stays valid
until the release, the Examples revision, the models, a run's settings or the toolchain change:

```bash
cargo xtask release-evidence "$inputs" --run corpus-binary-baseline
for k in $(seq 12); do
  cargo xtask release-evidence "$inputs" --run "corpus-baseline-$k-of-12"
done
```

A part writes each run when it ends. Repeat an interrupted command to continue it. Each run may
hold 9 GiB, so start another part beside it only if the machine has that much free as well.

These parts may also be made in any GitHub Actions run of this repository, with the Rust version
of the machine that will assemble the record. Upload each part with its binary and build record,
and take them with `--run corpus-import-RUN_ID` before the artifacts expire.

The half can be used now. On the machine that will assemble the record, try its timeouts once
more, so that a slow moment cannot hide an answer the candidate lost:

```bash
for k in $(seq 12); do
  cargo xtask release-evidence "$inputs" --run "corpus-baseline-again-$k-of-12"
done
```

After the freeze, run the candidate's half on GitHub. A push starts it, so the release commit need
not be on the default branch. Push the commit itself, to a branch named after the local Rust
version:

```bash
branch="corpus-shards/$(rustc --version | cut -d' ' -f2)"
git push origin "$sha:refs/heads/$branch"
gh run list --workflow corpus-shards.yml --commit "$sha"
```

When the run has passed, take its parts on the release commit, join them and delete the branch:

```bash
cargo xtask release-evidence "$inputs" --run "corpus-import-$run_id"
cargo xtask release-evidence "$inputs" --run corpus-join
git push origin --delete "$branch"
```

The collector refuses a run on any other commit. To run the shards locally instead, use
`corpus-binary-candidate` and `corpus-candidate-K-of-N`. Joining saves the same `corpus.json`.
It makes the second tries that are still missing and could matter, and tries a candidate timeout
once more if the previous release answered.

The join fails where the candidate stops and the previous release only reached the time or
memory limit, since more room might have given an answer. Check that model by hand on the previous
release with more time and memory. If nothing is lost, or the loss is acceptable, list the stop
with its reason in `results/corpus-accepted-stops.toml`.

Keep `corpus.json` unchanged. The collector saves its checksum in the shared Git directory.
To reuse the capture during assembly, use the same Git
repository and host with the same candidate and previous release commits, Examples
revision, models, run settings, `rustc -vV` output, `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`.
Otherwise the collector refuses it. Capture it again, or leave out `--reuse-corpus` to
run the comparison during assembly.

Time the release build against v0.4.0 on idle, fixed hardware, and against the previous
release as well so that small losses cannot add up. Keep the reports with the other
release inputs. [Benchmarks](benchmarks.md#the-cli-against-v040) describes the cases and limits.
The examples use the pinned x86-64 Linux v0.4.0 binary. Put the preceding release’s executable at `previous/warpspec` and set `previous_sha256` to the SHA-256 of that executable.

```bash
cargo build --locked --release --bin warpspec
cargo xtask bench cli --baseline v0.4.0/warpspec --json-out "$inputs/bench-v0.4.0.json"
cargo xtask bench cli --baseline previous/warpspec --baseline-tag "$previous" \
  --baseline-sha256 "$previous_sha256" --json-out "$inputs/bench-previous.json"
cargo xtask bench cli --suite release --baseline v0.4.0/warpspec \
  --json-out "$inputs/bench-release-v0.4.0.json"
cargo xtask bench cli --suite release --baseline previous/warpspec --baseline-tag "$previous" \
  --baseline-sha256 "$previous_sha256" --json-out "$inputs/bench-release-previous.json"
cargo xtask bench cli --suite interp --baseline v0.4.0/warpspec \
  --json-out "$inputs/bench-interp-v0.4.0.json"
cargo xtask bench cli --suite interp --baseline previous/warpspec --baseline-tag "$previous" \
  --baseline-sha256 "$previous_sha256" --json-out "$inputs/bench-interp-previous.json"
cargo xtask bench jit-coverage --baseline v0.4.0/warpspec
```

The default suite times the JIT on the standard cases. The
[release suite](benchmarks.md#release-comparisons) benchmarks the Examples corpus cases
with the JIT or automatic CPU selection. `--suite interp` forces the interpreter on
both binaries for `MCInnerSerial`, `SchedulingAllocator` and `MCKVsnap` to measure
interpreter CPU time and memory directly. The release and interpreter suites require
an idle host and enforce the release limits automatically. Both baselines must pass
for each suite. The default suite and JIT coverage report results unless you add `--gate`.
Check the reports by hand because the release record does not read them.

The local build and release archives use `[profile.release]` in the root `Cargo.toml`, which strips symbols. The workflow also disables incremental compilation and sets `RUSTFLAGS="-D warnings"`. Build with `--profile profiling` when you need them.

### Verify the draft

Push the version tag for the tested commit. Wait for the draft to contain all five archives and their checksum files. From the same checkout with the tag fetched, download them into an empty directory and assemble the checksum list as the workflow does.

```bash
test "$(git rev-parse "refs/tags/$tag^{commit}")" = "$sha"
test "$(git rev-parse HEAD)" = "$sha"
dist=$(mktemp -d "$inputs/dist.XXXXXX")
gh release download "$tag" -p 'warpspec-*' -D "$dist"
cat "$dist"/warpspec-*.sha256 > "$dist/SHA256SUMS.txt"
```

Smoke-test one downloaded archive on a machine without Cargo. Record its
SHA-256 and queue job ID in `$inputs/cargo_less_smoke.json`. Assemble the
evidence on the clean candidate checkout with the other queued results.

```bash
cargo xtask release-evidence "$inputs" --reuse-corpus "$inputs/corpus.json" > "$inputs/evidence.json"
cargo xtask verify release-record generate --version "${tag#v}" --commit "$sha" \
  --previous-commit "$previous_sha" --evidence "$inputs/evidence.json" \
  --archives-dir "$dist" --out "$inputs/release-record.json"
cargo xtask verify release-record verify "$inputs/release-record.json" --version "${tag#v}" \
  --commit "$sha" --previous-commit "$previous_sha" --archives-dir "$dist"
gh release upload "$tag" "$inputs/release-record.json"
```

Upload the record only after both commands succeed. If the audit passed and
verification stopped because the draft lacked the record, use **Re-run failed jobs**
after upload.

If an audit shard fails on a tag release, use **Re-run all jobs**. The audit
summary reads shard receipts from the current attempt only. **Re-run failed jobs**
cannot supply receipts for shards that passed earlier. A full rerun replaces the
draft. Regenerate and upload `release-record.json` for the new archive bytes.

The workflow checks the tag commit, version, archive sizes and SHA-256 hashes,
workflow paths, and the latest attempt of each recorded GitHub run. All 18 audit
shard jobs must succeed in that same attempt. Nightly soundness also requires
`windows-tlc` and all fuzz jobs to pass. An audit-only retry does not qualify.
For a registry retry, run **Release** manually with `tag` set to an already published release. The workflow skips draft creation and the tag audit. It uses the current verifier with reference data from the tag and checks the published archives, `SHA256SUMS.txt` and record. An earlier schema, missing record, changed archive, skipped shard or stale run stops publication. The npm and crates.io jobs skip versions already published.

## What goes to crates.io

`cargo install warpspec` builds the root `warpspec` crate from crates.io, so every crate it depends on is published too, at the same version. `cargo xtask publish-order` lists them in the order they go up, each after the crates it depends on, which it derives from the manifests:

```bash
cargo xtask publish-order
```

That includes `warpspec-host` (`crates/host/`), which stays outside the workspace but is published like the rest: `warpspec` runs each compiled model through its search drivers. `xtask` and `warpspec-reference` (`crates/reference/`), which only tests use, aren't published.

Internal dependencies are pinned to the exact version (`=X.Y.Z`) through `[workspace.dependencies]` in the root `Cargo.toml`, and `node npm/scripts/npm.mjs version X.Y.Z` updates the versions, pins and npm packages and refreshes the Cargo lockfiles for the workspace, `crates/host` and `xtask`.

Two xtasks check this before a tag:

- `cargo xtask package-check` (run by CI) checks that each published crate has a description, license and repository, pins its internal dependencies exactly, packages under crates.io's 10 MiB limit, and reads no file outside itself.
- `cargo xtask package-smoke` (run by the release workflow on pull requests) packages every crate, installs `warpspec` from the packages in a directory outside the checkout as `cargo install` would, and checks a spec with it on the JIT, comparing the verdict and counts with TLC's.

## Publishing

The `crates-publish` job runs `cargo xtask publish`. It publishes every crate whose version crates.io doesn't have yet, in publish order, and skips the rest, so rerunning a failed job finishes a partial publish. It authenticates with trusted publishing: crates.io trusts this workflow through GitHub's OIDC token, so the repository stores no crates.io token.

## One-time setup

Trusted publishing can only add versions to a crate that already exists, so each crate's first version is published by hand. Until then the job's "Check every crate exists on crates.io" step fails and names the crates crates.io doesn't have.

1. Create a crates.io API token with the `publish-new` scope.
2. Use a clean commit that includes the new crate **before the version bump**.
   Use the last published workspace version for the new crate and all internal pins. Set `CARGO_REGISTRY_TOKEN` in your environment for the publish command.

   ```bash
   cargo test --locked -p warpspec-gen --lib
   cargo xtask publish --allow-new
   ```

   Outside CI, `--allow-new` registers only new crates. If any existing crate lacks the workspace version, the command stops before it publishes anything. It runs `cargo publish --locked` for each crate in `cargo xtask publish-order`'s order, which waits until crates.io serves each one before publishing the next. If crates.io rate-limits new crates partway, run the same command again later. It skips what is already up.
3. For each crate (`cargo xtask publish-order` lists them), open its settings on crates.io (`https://crates.io/crates/<name>/settings`) and add a GitHub trusted publisher:
   - Repository owner: `praveenperera`
   - Repository name: `warpspec`
   - Workflow filename: `release.yml`
   - Environment: `crates-io`
4. In this repository's settings, create a `crates-io` environment, the one the `crates-publish` job runs in. Add protection rules there if publishing should wait for an approval.
5. Revoke the token from step 1.

After registration, bump the versions and pins together. The tag workflow publishes updates through trusted publishing. A new crate added to the workspace later goes through steps 1 to 3 on its own before the first tag that needs it, or the "Check every crate exists" step fails.
