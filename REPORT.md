WORKING

# Walk large known sets

## Setup
| Item | Result |
| --- | --- |
| Clone and fetch | works |
| Push | works (this report) |
| Toolchain | rustc 1.100.1 stable, as preinstalled |
| TLC | built from tlaplus `faafd1753ce5` with Java 21.0.13; CommunityModules 202612012002 checksum matches |
| WarpSpec v0.4.0 | release tarball, checksum matches |
| Free disk | 60 GB shown by `df` at the start |
| `cargo check --locked -p warpspec --tests` | 44 s from an empty target directory |

## Done so far
Nothing yet. Next: compare the unfinished filter commit `c4b16d45` with TLC and v0.4.0.
