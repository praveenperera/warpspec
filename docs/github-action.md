# GitHub Action

The repository root is a composite action. It downloads a `warpspec` release archive for the runner, checks it against the SHA-256 file published with the release, puts `warpspec` on `PATH`, and can run `warpspec` once or several times.

```yaml
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v6
      - uses: praveenperera/warpspec@v0.3.1
        with:
          args: |
            pcal --check specs/Lock.tla
            check specs/Lock.tla --cpu
            check specs/Queue.tla specs/Queue_small.cfg --cpu --threads 4
```

Each non-empty line of `args` is one run, split on whitespace (no shell quoting). The step fails on the first run that exits nonzero, with warpspec's exit code, so a violated invariant (exit 12), a deadlock (exit 11) or a PlusCal translation that is out of date (`pcal --check`, exit 1) fails the job. For anything more involved, install only and call `warpspec` from your own steps:

```yaml
      - id: warpspec
        uses: praveenperera/warpspec@v0.3.1
      - run: warpspec check Spec.tla --cpu --json > result.json
      - run: echo "installed ${{ steps.warpspec.outputs.version }}"
```

Runners: Linux x64 and arm64, macOS on Apple silicon and Intel, and Windows x64. Every step runs in bash, which Windows runners also have.

GitHub-hosted runners have no NVIDIA GPU, and their macOS virtual GPU may not be one the Metal backend accepts, so pass `--cpu` to keep a check on the CPU, as the examples do. Without it, warpspec still checks on the CPU when no GPU is usable, with a note saying why.

## Inputs

| Input | Default | Meaning |
|---|---|---|
| `version` | the action's version | The release to install: a tag such as `v0.3.0` (or `0.3.0`), or `latest`. By default it is the version of the commit the action runs from, so `@v0.3.1` installs v0.3.1; a ref whose version is not released yet (GitHub answers 404), such as a commit on master, installs the latest release with a warning, and any other failed lookup fails the step |
| `args` | empty | warpspec arguments, one run per line, such as `check Spec.tla --cpu`. Empty only installs |
| `working-directory` | `.` | The directory the runs start in |

## Outputs

| Output | Meaning |
|---|---|
| `version` | The installed release tag, such as `v0.3.0` |
| `path` | Absolute path of the `warpspec` binary (with forward slashes on Windows) |
