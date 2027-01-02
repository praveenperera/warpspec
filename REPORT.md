WORKING

# Output safety, `doctor`, `cache status` and cache ownership

## Machine and references
- Clone: works. Base is `7e32ce302792ae7a87953215552dada455f66dd8` (`cloud/cli-reports`). Nothing of an earlier run had been pushed, so the work starts there.
- Push: works (this file).
- Toolchain: rustc and cargo 1.100.1 stable, preinstalled.
- TLC: `tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and Ant 1.10.15 (checksum matches the workflow). CommunityModules 202612012002 (checksum matches).
- WarpSpec v0.4.0 x86_64 Linux binary: downloaded, checksum matches the release's `.sha256`, runs (`warpspec 0.4.0`).
- Free disk: 60 GB.
- `cargo check --locked -p warpspec --tests` from an empty target: 52.4 s.
