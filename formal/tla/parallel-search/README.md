# Parallel search protocols

- **Ordered CPU search** checks eight cases with one to three workers and two levels of work. Workers can finish rows in any permitted order. Visiting rows in parent order preserves the first failure, the owner of each duplicate, the frontier and the sequence of generated states.
- **Fingerprint publication** checks three inserts into two slots. All keys share a low word and two keys are equal. A worker must wait for the high word before it compares keys. Each new key enters the queue once, and publication must finish before the workers join.
- **GPU breadth-first search** checks seven capacity settings on a graph of up to 24 states. A pause must preserve the active frontier. A table refill must keep pending failures. A lost frontier entry requires a restart or a stop. Capacity errors take priority until the level is complete.

The models bound the number of steps to check termination. They cover selected interleavings of abstract operations. They do not check hardware memory ordering, fingerprint collisions between different states, or arbitrary graphs.

## Run the models

Run from this directory. Each command should exit with code 0.

```sh
warpspec check CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
warpspec check CpuFingerprintPublish.tla --cpu --cpu-backend interp --json
warpspec check GpuBfsPauseRefill.tla --cpu --cpu-backend interp --json
```

Each command below injects one fault and should exit with code 12.

```sh
warpspec check CpuParallelOrderedSearch.tla UnorderedFirstFailBefore.cfg --cpu --cpu-backend interp --json
warpspec check CpuParallelOrderedSearch.tla UnorderedDuplicate.cfg --cpu --cpu-backend interp --json
warpspec check CpuFingerprintPublish.tla SkipPublicationWait.cfg --cpu --cpu-backend interp --json
warpspec check GpuBfsPauseRefill.tla ClearFailureOnRefill.cfg --cpu --cpu-backend interp --json
warpspec check GpuBfsPauseRefill.tla AcceptLostFrontier.cfg --cpu --cpu-backend interp --json
```

| Fault | First invariant violated |
| --- | --- |
| Visit a later row before the first failure | `FirstFailureExactness` |
| Let the first worker to finish own a duplicate | `ThreadCountIndependence` |
| Read a key before publication completes | `UniqueDiscovery` |
| Clear a failure during refill | `FailureNotMaskedByPauseOrOverflow` |
| Accept a level after losing a frontier entry | `NoSilentDropOnOverflow` |
