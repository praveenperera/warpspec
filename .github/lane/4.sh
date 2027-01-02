export RUST_BACKTRACE=0
mkdir -p lane-out
rc=0
run() {
  local name=$1; shift
  echo "== $name" | tee -a lane-out/out.txt
  timeout 2400 cargo test --locked --no-fail-fast "$@" >> lane-out/out.txt 2>&1 || { rc=1; echo "FAILED $name"; }
}
run root --test tlc --test tier0 --test tier0_io --test progress --test schema --test runner_wire --test live_spill --test code_cache --test forced_backends --test effect_grants
grep -h "^test .*FAILED\|^test result: FAILED\|^error" lane-out/*.txt | head -n 80
exit $rc
