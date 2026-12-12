# npm packages

`npx warpspec` and `npm install -g warpspec` install these packages:

| Package | Holds |
|---|---|
| `warpspec` | `bin/warpspec`, a Node shim with no dependencies, and `optionalDependencies` on the five below |
| `@warpspec/linux-x64-gnu` | The `x86_64-unknown-linux-gnu` release's `warpspec` |
| `@warpspec/linux-arm64-gnu` | The `aarch64-unknown-linux-gnu` release's `warpspec` |
| `@warpspec/darwin-arm64` | The `aarch64-apple-darwin` release's `warpspec` |
| `@warpspec/darwin-x64` | The `x86_64-apple-darwin` release's `warpspec` |
| `@warpspec/win32-x64-msvc` | The `x86_64-pc-windows-msvc` release's `warpspec.exe` |

The platform packages sit under the `@warpspec` scope, because npm's spam check refused some of their unscoped names; `warpspec` itself stays unscoped. npm installs only the platform package whose `os`, `cpu` and `libc` match. The shim runs that package's `warpspec` in place and passes on its arguments, stdio, signals and exit status. On Windows the console delivers Ctrl-C to `warpspec.exe` itself, so the shim forwards no signals there and only waits for it to exit. There is no install script, so `--ignore-scripts`, `npx`, `pnpm dlx` and `bunx` work alike. On musl, Windows on Arm or a missing platform package, the shim exits 1 and names the fix. Every package carries `LICENSE` and `THIRD_PARTY_LICENSES.md`.

## `npm/scripts/npm.mjs`

Needs Node 18 or newer, npm, cargo and tar (and `unzip` for `prepare`, which unpacks the Windows zip), and no npm dependencies. On Windows it runs npm and npx through `cmd.exe`, as their `.cmd` scripts need.

```bash
node npm/scripts/npm.mjs version 0.3.0               # the workspace crates, Cargo.lock and every package
node npm/scripts/npm.mjs check-versions [v0.3.0]     # all agree (and match the tag)
cargo build --release -p warpspec
node npm/scripts/npm.mjs stage x86_64-unknown-linux-gnu target/release   # x86_64-pc-windows-msvc on Windows
node npm/scripts/npm.mjs smoke                       # pack, install, run Lock.tla and Jugs.tla
```

`smoke` packs `warpspec` and this machine's platform package, installs them into a temporary project and a temporary global prefix with `--ignore-scripts`, and runs the skill's `Lock.tla` (exit 0, 20 distinct states) and `tests/specs/Jugs.tla` (exit 12, `NotSolved`) through `npx`, the shim and the global `warpspec`. It also checks that the shim explains a missing platform package. `--cache-dir DIR` reuses a warpspec cache, so the runner's dependencies don't recompile. The release workflow runs `stage` and `smoke` on every target, for pull requests too.

## Releasing

Before tagging or publishing by hand, run `cargo test --locked -p warpspec-gen --lib` on the final commit. Proceed only after the full suite passes on that commit.

`.github/workflows/release.yml` publishes npm after the GitHub release is published: `prepare vX.Y.Z` downloads each archive, checks its SHA-256 and the host binary's version, and stages it; `publish` sends the platform packages and then `warpspec`, skipping versions npm already has, with a prerelease such as `0.2.0-rc.1` on the `rc` dist-tag (`next` for a numeric one such as `0.2.0-1`). Publishing a stable version older than npm's `latest` needs `npm publish --tag <name>` by hand. Running the workflow by hand with an existing published tag publishes only npm and crates.io.

npm trusts the workflow through OIDC, so no token is stored. Before the first release:

1. Create an `npm` environment in the GitHub repository's settings.
2. Publish each of the six packages once by hand (`prepare`, then `npm publish --access public` in each package directory, platform packages first; add `--tag <dist-tag>`, such as `--tag rc`, for a prerelease), because a trusted publisher can only be added to a package that exists.
3. On npmjs.com, add a trusted publisher to each package: this repository, workflow `release.yml`, environment `npm`, and under Allowed actions, direct publishing with `npm publish` (new trusted publishers allow only `npm stage publish`, which the workflow doesn't use).

The five platform packages moved to the `@warpspec` scope in 0.2.1, so each is new to npm and gets steps 2 and 3 after the first release that ships it (`prepare` needs a published release holding the archives). Publishing a scoped package needs the `warpspec` organization on npmjs.com. That release's npm job fails on the first platform package npm lacks, before `warpspec`. Then:

1. Run `node npm/scripts/npm.mjs prepare vX.Y.Z` from the repository root, then `npm publish --access public` in each `npm/packages/<platform>` directory (add `--tag <dist-tag>`, such as `--tag rc` for `0.2.1-rc.1`, when publishing a prerelease).
2. Add their trusted publishers as in step 3.
3. Run the release workflow by hand with tag `vX.Y.Z`. It skips the packages npm already has and publishes `warpspec`.
