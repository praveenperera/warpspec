WORKING
Mode:  1  auto  

# When it matters whether TLC has built a value yet

Second session, continuing from `e6a432aa`. No row is fixed yet; the branch head still holds only the temporary debug prints, which the next push reverts.

- Clone, fetch and push work. rustc 1.100.1. TLC built from tlaplus `faafd1753ce5`, the pinned CommunityModules jar, the v0.4.0 release binary: all present and running
- 60 GB of disk free
- Debug build of the binary from an empty target: 47 s. `cargo check --tests` was measured by the first session (89 s) and not repeated
- Measured again: all 33 rows still stop on forced `jit` at the base; TLC's exits and counts are the brief's
- Now: the set rows first, then `EXCEPT`, unbuilt entries, lazy domains, startup values
