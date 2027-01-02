WORKING

# Setup

| Item | State |
| --- | --- |
| Clone, branch `cloud/default-losses` at `7e32ce302` | works |
| Push | works (this file) |
| Toolchain | rustc 1.100.1 preinstalled, new enough |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21 |
| CommunityModules | 202612012002, SHA-256 matches the workflow pin |
| WarpSpec v0.4.0 binary | runs, SHA-256 matches the release asset |
| Free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | 62 s wall, 148 s CPU (4 jobs, cold) |
