# Releasing

A version tag runs `.github/workflows/release.yml`. It builds the release archives, publishes the GitHub release, then npm (npm/README.md), then crates.io. Both tag pushes and manual registry runs require a verified release record.

The Linux x86-64 build runs with read access. A GitHub runner checks the SHA-256
checksum and attaches the archive to the draft before release verification.
In `praveenperera/warpspec`, set `CLOUDLEASE_RELEASE_CI` to `true` to use a GCP Spot
runner for this build on version tag pushes. Both the original actor and the
person who starts a rerun must be `praveenperera`. On manual registry runs,
`use_cloudlease` adds a read-only build of the checked tag. It does not replace
the published files. The release audit always uses GitHub runners.

## Verify the candidate

Run CI, Soundness audit and FuzzTLA stock matrix on the exact release commit.
Each CI audit shard runs two tests at a time by default to limit concurrent
compiler memory use. Pass `-- --test-threads=N` to `scripts/ci_tests.py run`
to override this limit.
Follow [Release records](../xtask/README.md#release-records) to collect the suite
outputs and separate direct PTX, NVRTC and Metal measurements. Compare the corpus with the previous stable release under the default backend, `--cpu-backend jit`, `--cpu` and `--cpu --cpu-backend jit`; each run records the backend it requested and the one it answered on. In the TLC suite, a known-wrong TLC answer for a documented TLC soundness bug fails the record; in the corpus, a candidate that disagrees with TLC's recorded success fails it even where the previous release gave the same answer. Schema 3 requires the complete suite inventories.

Only a baseline from before 0.5 can report both a GPU and a CPU engine or stop at exit 1 with `usage` or `runner` without a reason. The record keeps the old version and any CPU engine that the GPU report echoed. These stops supply no verified evidence. The text stop `init_encoding` corresponds to JSON kind `generation` with reason `init_encoding`.

A runner fault fails verification on either side, regardless of version. For a corrected TLC violation, the suite record must include the concrete counterexample. The release check compares the failure and the full path with the independently established witness, not only the exit code and counts.

On a fresh checkout, fetch the pinned test inputs. Then use the
[audit runner](../xtask/README.md#run-soundness-audit-shards) locally or in the cloud:

```bash
cargo fetch-corpus
cargo xtask audit-shards 1/18 2/18 --workers 4 --json-out local.json
cargo xtask audit-shards --all --workers 60 --test-timeout-secs 900 --json-out audit.json
```

Use reports from clean checkouts of the release commit. Check that
`checkout.commit_sha` matches the candidate, `checkout.dirty` and `prebuilt`
are false, and all machines report the same `total_tests` and `test_list_sha256`.
For the test counts, copy `soundness_audit` from a complete run or combine
the `soundness_audit.shards` arrays from separate machines with `total_shards`
set to 18. Take all 18 shards from the same platform: Linux and macOS list
different tests, so the verifier rejects a record that mixes them. It compares each
shard with that platform's list in `results/release-inventory.json`. After adding,
renaming or removing an audit test, [refresh the list](../xtask/README.md#release-records)
on each affected platform before collecting the shards. Record the required GitHub
workflow runs separately.

Before tagging, capture the corpus comparison on the clean release commit, so a
regression shows before the tag exists. It writes `corpus.json` only if every run passes.
The collector takes the nearest version tag before the candidate as the previous release, and
`git describe` below does the same. Both read local tags. If your checkout has a version tag that
was never published, collect the evidence from a fresh clone.

```bash
cargo xtask release-evidence "$inputs" --run corpus
```

Reuse the capture when you assemble the evidence. It must come from the same Git
repository and host, with the same candidate and previous release commits, Examples
revision, models, `rustc -vV` output, `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`.
Otherwise the collector refuses it. Capture it again, or leave out `--reuse-corpus` to
run the comparison during assembly.

Time the release build against v0.4.0 on idle, fixed hardware, and against the previous
release as well so that small losses cannot add up. Keep the reports with the other
release inputs. [Benchmarks](benchmarks.md#the-cli-against-v040) describes the cases and limits.
Set `previous` to the preceding release tag and `previous_sha256` to the SHA-256 of its binary.

```bash
cargo build --release --bin warpspec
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

The release workflow builds with `[profile.release]` in the root `Cargo.toml` and sets no
profile overrides, so this local build has the same settings as the archives. It has no
symbols or debug info. Build with `--profile profiling` when you need them.

Push the version tag. Wait for all five archives and their checksum files on the
draft. From a clean checkout with the tag fetched, use an empty directory for the assets.
Check that `previous` names the latest published release.

```bash
tag=v0.5.0
sha=$(git rev-parse "refs/tags/$tag^{commit}")
previous=$(git describe --tags --abbrev=0 --match 'v[0-9]*' --exclude '*-*' "$sha^")
previous_sha=$(git rev-parse "$previous^{commit}")
mkdir dist
gh release download "$tag" -p 'warpspec-*' -D dist
```

Smoke-test one downloaded archive on a machine without Cargo. Record its
SHA-256 and queue job ID in `$inputs/cargo_less_smoke.json`. Assemble the
evidence on the clean candidate checkout with the other queued results.

```bash
cargo xtask release-evidence "$inputs" --reuse-corpus "$inputs/corpus.json" > evidence.json
cargo xtask verify release-record generate --version "${tag#v}" --commit "$sha" \
  --previous-commit "$previous_sha" --evidence evidence.json --archives-dir dist --out release-record.json
cargo xtask verify release-record verify release-record.json --version "${tag#v}" \
  --commit "$sha" --previous-commit "$previous_sha" --archives-dir dist
gh release upload "$tag" release-record.json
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
A manual release run
uses the published tag and its assets, including the record and `SHA256SUMS.txt`.
Manual publication reads reference data from the tag and uses the current verifier.
The verifier refuses earlier schemas. A missing record, changed archive, skipped
shard or stale run stops publication.

Before tagging or publishing by hand, run `cargo test --locked -p warpspec-gen --lib` on the final commit. Proceed only after the full suite passes. Repeat the check if the commit changes or the run is skipped, cancelled or incomplete. The workflow repeats the test on the release source, including for manual runs that publish an existing tag.

## What goes to crates.io

`cargo install warpspec` builds the root `warpspec` crate from crates.io, so every crate it depends on is published too, at the same version. `cargo xtask publish-order` lists them in the order they go up, each after the crates it depends on, which it derives from the manifests:

```bash
cargo xtask publish-order
```

That includes `warpspec-host` (`crates/host/`), which stays outside the workspace but is published like the rest: `warpspec` embeds its sources and builds each model's runner from them. `xtask` isn't published.

Internal dependencies are pinned to the exact version (`=X.Y.Z`) through `[workspace.dependencies]` in the root `Cargo.toml`, and `node npm/scripts/npm.mjs version X.Y.Z` rewrites every pin together with the versions, both lockfiles and the npm packages.

Two xtasks check this before a tag:

- `cargo xtask package-check` (run by CI) checks that each published crate has a description, license and repository, pins its internal dependencies exactly, packages under crates.io's 10 MiB limit, and reads no file outside itself.
- `cargo xtask package-smoke` (run by the release workflow on pull requests) packages every crate, installs `warpspec` from the packages in a directory outside the checkout as `cargo install` would, and checks a spec with the rustc runner that install builds, comparing the verdict and counts with TLC's.

## Publishing

The `crates-publish` job runs `cargo xtask publish`. It publishes every crate whose version crates.io doesn't have yet, in publish order, and skips the rest, so rerunning a failed job finishes a partial publish. It authenticates with trusted publishing: crates.io trusts this workflow through GitHub's OIDC token, so the repository stores no crates.io token.

Running the workflow by hand with an existing published tag publishes npm and crates.io again from that tag. Versions already published are skipped.

## One-time setup

Trusted publishing can only add versions to a crate that already exists, so each crate's first version is published by hand. Until then the job's "Check every crate exists on crates.io" step fails and names the crates crates.io doesn't have.

1. Create a crates.io API token with the `publish-new` scope.
2. Use a clean commit that includes the new crate **before the version bump**.
   Use the last published workspace version for the new crate and all internal pins.

   ```bash
   cargo test --locked -p warpspec-gen --lib
   CARGO_REGISTRY_TOKEN=<token> cargo xtask publish --allow-new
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
