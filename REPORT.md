WORKING
Mode:  1 "permissionMode":"auto" 

# The work between the simplified modules

Second session, continuing `0082eb865`..`c9d3f3b6` (the first session's work; its handover is `8b180744` on this branch).

## Setup
Clone, push, Rust 1.100.1, TLC (built from `faafd1753`, Ant 1.10.15, Java 21), CommunityModules and the v0.4.0 binary all work. 60 GB free on the disk.
`cargo check --locked -p warpspec --tests` took 55.5 s cold in the first session.

## State
- The code of `c9d3f3b6` builds since `59676d47d`. All seven named cases give v0.4.0's kind and name.
- In the working tree: `cloud/default-losses-b` up to `91f62232` merged, because its `5e91914d` already restores v0.4.0's rule that a proven bound keeps its
  room under `--no-auto-widen`. The first session's plan of a `fixed` flag (its decision 5) is dropped.
- `internal_failures_cannot_enter_the_retry_policy`: cause confirmed. Its stop carried number 1 while `UNLISTED` lists no sites. Fixed in the test, with a new assertion.
