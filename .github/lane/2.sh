export RUST_BACKTRACE=0
mkdir -p lane-out
rc=0
run() {
  local name=$1; shift
  echo "== $name" | tee -a lane-out/out.txt
  timeout 2400 cargo test --locked --no-fail-fast "$@" >> lane-out/out.txt 2>&1 || { rc=1; echo "FAILED $name"; }
}
run crates -p warpspec-abi -p warpspec-lir -p warpspec-cranelift -p warpspec-ptx -p warpspec-value -p warpspec-tlc-value -p warpspec-sema -p warpspec-interp
run xtask --manifest-path xtask/Cargo.toml
run bin --bin warpspec
grep -h "^test .*FAILED\|^test result: FAILED\|^error" lane-out/*.txt | head -n 80
exit $rc
