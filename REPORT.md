WORKING

# A storage option must not take away an answer

Step 1 (design, no product code) is in progress. `DESIGN.md` will be in this folder.

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/storage-options` at `7e32ce302` |
| Push | works (this file) |
| Toolchain | rustc 1.100.1 stable, preinstalled |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21; CommunityModules 202612012002, checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, SHA-256 matches |
| Free disk | 59 GB |
| `cargo check --locked -p warpspec --tests` | 0m52.294s from an empty target |
