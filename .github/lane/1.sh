export RUST_BACKTRACE=0
mkdir -p lane-out
rc=0
run() {
  local name=$1; shift
  echo "== $name" | tee -a lane-out/out.txt
  timeout 2400 cargo test --locked --no-fail-fast "$@" >> lane-out/out.txt 2>&1 || { rc=1; echo "FAILED $name"; }
}
run gen -p warpspec-gen
grep -h "^test .*FAILED\|^test result: FAILED\|^error" lane-out/*.txt | head -n 80
exit $rc
