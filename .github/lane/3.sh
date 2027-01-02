export RUST_BACKTRACE=0
mkdir -p lane-out
rc=0
run() {
  local name=$1; shift
  echo "== $name" | tee -a lane-out/out.txt
  timeout 2400 cargo test --locked --no-fail-fast "$@" >> lane-out/out.txt 2>&1 || { rc=1; echo "FAILED $name"; }
}
run root --test check --test dfid --test display_matrix --test eval_errors --test dispatch_soundness --test cli_surface --test conform --test everystate_cli_parity --test print_order --test generate_mode
grep -h "^test .*FAILED\|^test result: FAILED\|^error" lane-out/*.txt | head -n 80
exit $rc
