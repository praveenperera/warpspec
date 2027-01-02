WORKING

# CLI losses: report

## Environment

- Clone: works. `cloud/cli-losses` was at `7e32ce302` with no earlier work of this session, and there was no report branch.
- Push: works (this file).
- Toolchain: stable Rust 1.100.1, OpenJDK 21.0.13.
- TLC: built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Apache Ant 1.10.15 (checksum verified), and CommunityModules 202612012002 (checksum verified).
- WarpSpec v0.4.0: release binary runs (archive matches its published checksum).
- Disk: 60 GB free as `df` shows it.
- `cargo check --locked -p warpspec --tests`: still running when this was first pushed.
