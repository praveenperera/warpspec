cargo test --locked -p warpspec-gen --no-fail-fast && b=0 || b=1
cargo test --locked --test compiled_admission --no-fail-fast && a=0 || a=1
echo "gen $b admission $a"; [ $a$b = 00 ]
