set +e
cargo clippy --locked --message-format short --all-targets -p warpspec-ptx -p warpspec-cuda -- -D warnings > lane-out/clippy.txt 2>&1
echo "clippy $?" >> lane-out/summary.txt
cargo test --locked --no-fail-fast -p warpspec-ptx -p warpspec-cuda > lane-out/tests.txt 2>&1
echo "tests $?" >> lane-out/summary.txt
cargo test --locked --no-fail-fast -p warpspec-lir --test trap_parity --test navigation > lane-out/lir.txt 2>&1
echo "lir $?" >> lane-out/summary.txt
cargo test --locked --manifest-path xtask/Cargo.toml arch > lane-out/arch.txt 2>&1
echo "arch tests $?" >> lane-out/summary.txt
cargo xtask check-arch > lane-out/check-arch.txt 2>&1
echo "check-arch $?" >> lane-out/summary.txt
cat lane-out/summary.txt
