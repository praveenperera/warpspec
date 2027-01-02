cargo clippy --locked --workspace --exclude warpspec-cuda --exclude warpspec-gpu --all-targets -- -D warnings && c=0 || c=1
cargo test --locked -p warpspec-value -p warpspec-tlc-value -p warpspec-sema -p warpspec-interp --no-fail-fast && a=0 || a=1
cargo xtask check-arch && b=0 || b=1
cargo xtask check-internal-ids && d=0 || d=1
echo "clippy $c value, sema, interp $a arch $b ids $d"; [ $c$a$b$d = 0000 ]
