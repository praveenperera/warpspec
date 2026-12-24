# GitHub Action

The repository root is a composite action. It downloads a `warpspec` release archive for the runner, checks it against the SHA-256 file published with the release, keeps it in the runner's tool cache, puts `warpspec` on `PATH`, and can run `warpspec` once or several times.

```yaml
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v6
      - uses: praveenperera/warpspec@v0.5.0
        with:
          args: |
            pcal --check specs/Lock.tla
            check specs/Lock.tla --cpu
            check specs/Queue.tla specs/Queue_small.cfg --cpu --threads 4
```

To check one spec, name it with `spec`, and optionally its cfg with `config` and more flags with `check-args`. These inputs require v0.4.0 or later. With an older action, use `args` to run the check.

```yaml
      - uses: praveenperera/warpspec@v0.5.0
        with:
          spec: specs/Queue.tla
          config: specs/Queue_small.cfg
          check-args: --cpu --threads 4
```

That runs `warpspec check specs/Queue.tla specs/Queue_small.cfg --cpu --threads 4` and fails the step with its exit code. It runs after any `args` runs, so the two can be combined. `config` and `check-args` without `spec` fail the step before anything is downloaded.

Each non-empty line of `args` is one run, split on whitespace (no shell quoting). The step fails on the first run that exits nonzero, with warpspec's exit code, so a violated invariant (exit 12), a deadlock (exit 11) or a PlusCal translation that is out of date (`pcal --check`, exit 1) fails the job. For anything more involved, install only and call `warpspec` from your own steps:

```yaml
      - id: warpspec
        uses: praveenperera/warpspec@v0.5.0
      - run: warpspec check Spec.tla --cpu --json > result.json
      - run: echo "installed ${{ steps.warpspec.outputs.version }}"
```

Runners: Linux x64 and arm64, macOS on Apple silicon and Intel, and Windows x64. Every step runs in bash, which Windows runners also have.

The install goes into the runner's tool cache (`RUNNER_TOOL_CACHE`, or `RUNNER_TEMP` where that is unset) under `warpspec/<tag>/`, so a later use of the action in the same job, or in a later job on a self-hosted runner, finds it there and downloads nothing. An install counts only once it has been checked and unpacked in full; one cut short is done again from the start. Each install unpacks into a directory of its own and is published by renaming its marker into place, so jobs sharing a tool cache never see a partial install and never remove one another is running from.

To check whether a spec can run on a GPU without one on the runner, add `--gpu-report` to `check-args` or to a line of `args` ([cli.md](cli.md#can-it-run-on-the-gpu)). `--gpu-report` requires warpspec v0.4.0 or later.

GitHub-hosted runners have no NVIDIA GPU, and their macOS virtual GPU may not be one the Metal backend accepts, so pass `--cpu` to keep a check on the CPU, as the examples do. Without it, warpspec still checks on the CPU when no GPU is usable, with a note saying why.

## Inputs

| Input | Default | Meaning |
|---|---|---|
| `version` | the action's version | The release to install: a tag such as `v0.5.0` (or `0.5.0`), no older than `v0.3.0`, or `latest`. By default it is the version of the commit the action runs from, so `@v0.5.0` installs v0.5.0; a ref whose version is not released yet (GitHub answers 404), such as a commit on master, installs the latest release with a warning, and any other failed lookup fails the step |
| `args` | empty | warpspec arguments, one run per line, such as `check Spec.tla --cpu`. Empty only installs |
| `spec` | empty | A root module to check after the `args` runs, as `warpspec check <spec> [<config>] <check-args>` |
| `config` | the `.cfg` beside the spec | The cfg for `spec`; needs `spec` |
| `check-args` | empty | More `warpspec check` flags for `spec`, such as `--cpu --threads 4`, split on whitespace (no shell quoting); needs `spec` |
| `working-directory` | `.` | The directory the runs start in |

## Outputs

| Output | Meaning |
|---|---|
| `version` | The installed release tag, such as `v0.5.0` |
| `path` | Absolute path of the `warpspec` binary (with forward slashes on Windows) |
