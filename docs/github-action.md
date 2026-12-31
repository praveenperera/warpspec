# GitHub Action

The [composite action](../action.yml) installs a release of `warpspec` on `PATH`. It verifies the archive against the release’s SHA-256 file and caches the binary. Leave both `args` and `spec` empty to install only.

The examples pin the action to `v0.4.0`. Use paths from your own checkout.

On Linux x64, check the release assets before pinning a version. The action looks for `warpspec-<tag>-x86_64-unknown-linux-gnu.sha256`. The current [release workflow](../.github/workflows/release.yml) uploads `.tar.gz.sha256` for that target. If only the latter exists, a fresh install with an explicit tag fails. Use a release with the expected checksum file or a different supported runner.

```yaml
jobs:
  check:
    runs-on: macos-latest
    steps:
      - uses: actions/checkout@v6
      - uses: praveenperera/warpspec@v0.4.0
        with:
          args: |
            pcal --check specs/Lock.tla
            check specs/Lock.tla --cpu
            check specs/Queue.tla specs/Queue_small.cfg --cpu --threads 4
```

For a single check, set `spec`. Use `config` to select a different configuration and `check-args` for extra flags. The action passes each path as a single argument, so paths can contain spaces. These inputs require action v0.4.0 or later.

```yaml
      - uses: praveenperera/warpspec@v0.4.0
        with:
          spec: specs/Queue.tla
          config: specs/Queue_small.cfg
          check-args: --cpu --threads 4
```

This runs `warpspec check specs/Queue.tla specs/Queue_small.cfg --cpu --threads 4` after any commands in `args`. `config` and `check-args` without `spec` fail the step before anything is downloaded.

Each nonblank line of `args` runs one command. All lines of `check-args` supply flags for one check. Both split on whitespace without shell quoting. The first nonzero exit stops the step with that code, including invariant violations (12), deadlocks (11) and stale PlusCal translations (1).

For shell quoting or redirection, install first and run your own steps.

```yaml
      - id: warpspec
        uses: praveenperera/warpspec@v0.4.0
      - run: warpspec check Spec.tla --cpu --json > result.json
      - run: echo "installed ${{ steps.warpspec.outputs.version }}"
```

The action runs in Bash on Linux x64 and arm64, macOS on Apple silicon and Intel, and Windows x64.

The cache lives under `warpspec/<tag>/` in `RUNNER_TOOL_CACHE`, falling back to `RUNNER_TEMP`. Jobs sharing the cache can reuse a verified install for the same tag and target. The action publishes a cache entry only after it unpacks the archive and runs `warpspec --version`.

Use `--cpu` for a CPU check. To [report GPU eligibility](cli.md#can-it-run-on-the-gpu) without running a check or needing a GPU, run `check specs/Lock.tla --gpu-report` on its own line in `args`, or set `check-args: --gpu-report` with `spec`. This requires WarpSpec v0.4.0 or later and conflicts with `--cpu`, `--cpu-backend` and `--gpu`.

## Inputs

| Input | Default | Meaning |
|---|---|---|
| `version` | empty | Install the workspace version in the action’s `Cargo.toml`. To override it, set a tag (`v0.4.0` or `0.4.0`, minimum `v0.3.0`) or `latest` |
| `args` | empty | Run one command per nonblank line before the optional `spec` check |
| `spec` | empty | A root module to check after the `args` runs, as `warpspec check <spec> [<config>] <check-args>` |
| `config` | empty | Configuration for `spec`. If omitted, WarpSpec uses the adjacent `.cfg` |
| `check-args` | empty | Extra flags for the `spec` check, such as `--cpu --threads 4` |
| `working-directory` | `.` | Working directory for both `args` and the `spec` check |

Only an empty `version` allows fallback. If GitHub returns 404 for the uncached version’s target checksum, the action warns and tries the latest release. Other lookup errors fail the step.

## Outputs

| Output | Meaning |
|---|---|
| `version` | The installed release tag, such as `v0.4.0` |
| `path` | Absolute path of the `warpspec` binary (with forward slashes on Windows) |
