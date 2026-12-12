# Releasing

A version tag runs `.github/workflows/release.yml`. It builds the release archives, publishes the GitHub release, then npm (npm/README.md), then crates.io. This page covers crates.io.

Before tagging or publishing by hand, run `cargo test --locked -p warpspec-gen --lib` on the final commit. Proceed only after the full suite passes. Repeat the check if the commit changes or the run is skipped, cancelled or incomplete. The workflow repeats the test on the release source, including for manual runs that publish an existing tag.

## What goes to crates.io

`cargo install warpspec` builds the root `warpspec` crate from crates.io, so every crate it depends on is published too, at the same version. `cargo xtask publish-order` lists them in the order they go up, each after the crates it depends on, which it derives from the manifests:

```bash
cargo xtask publish-order
```

That includes `warpspec-host` (`crates/host/`), which stays outside the workspace but is published like the rest: `warpspec` embeds its sources and builds each model's runner from them. `xtask` and the cuda-oxide `crates/kernels/` crate aren't published, so a `warpspec` built from crates.io can't use `WARPSPEC_CUDA_BACKEND=oxide` (`warpspec doctor` says so).

Internal dependencies are pinned to the exact version (`=X.Y.Z`) through `[workspace.dependencies]` in the root `Cargo.toml`, and `node npm/scripts/npm.mjs version X.Y.Z` rewrites every pin together with the versions, both lockfiles and the npm packages.

Two xtasks check this before a tag:

- `cargo xtask package-check` (run by CI) checks that each published crate has a description, license and repository, pins its internal dependencies exactly, packages under crates.io's 10 MiB limit, and reads no file outside itself.
- `cargo xtask package-smoke` (run by the release workflow on pull requests) packages every crate, installs `warpspec` from the packages in a directory outside the checkout as `cargo install` would, and checks a spec with the rustc runner that install builds, comparing the verdict and counts with TLC's.

## Publishing

The `crates-publish` job runs `cargo xtask publish`. It publishes every crate whose version crates.io doesn't have yet, in publish order, and skips the rest, so rerunning a failed job finishes a partial publish. It authenticates with trusted publishing: crates.io trusts this workflow through GitHub's OIDC token, so the repository stores no crates.io token.

Running the workflow by hand with an existing published tag publishes npm and crates.io again from that tag. Versions already published are skipped.

## One-time setup

Trusted publishing can only add versions to a crate that already exists, so each crate's first version is published by hand. Until then the job's "Check every crate exists on crates.io" step fails and names the crates crates.io doesn't have.

1. Create a crates.io API token with the `publish-new` and `publish-update` scopes.
2. From a clean checkout of the release tag, publish every crate in order:

   ```bash
   git checkout vX.Y.Z
   cargo test --locked -p warpspec-gen --lib
   CARGO_REGISTRY_TOKEN=<token> cargo xtask publish --allow-new
   ```

   `--allow-new` lets it create crates. It runs `cargo publish --locked` for each crate in `cargo xtask publish-order`'s order, which waits until crates.io serves each one before publishing the next. If crates.io rate-limits new crates partway, run the same command again later. It skips what is already up.
3. For each crate (`cargo xtask publish-order` lists them), open its settings on crates.io (`https://crates.io/crates/<name>/settings`) and add a GitHub trusted publisher:
   - Repository owner: `praveenperera`
   - Repository name: `warpspec`
   - Workflow filename: `release.yml`
   - Environment: `crates-io`
4. In this repository's settings, create a `crates-io` environment, the one the `crates-publish` job runs in. Add protection rules there if publishing should wait for an approval.
5. Revoke the token from step 1.

After that, tags publish to crates.io without a token. A new crate added to the workspace later goes through steps 1 to 3 on its own before the first tag that needs it, or the "Check every crate exists" step fails.
