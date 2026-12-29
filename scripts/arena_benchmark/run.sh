#!/usr/bin/env bash
set -euo pipefail
unset CARGO_TARGET_DIR
(cd binary && sha256sum -c SHA256 && chmod +x warpspec)
mkdir -p output/results
cp binary/{VERSION,SHA256} output/
cd arena
git rev-parse HEAD > ../output/arena-revision
ln -s ../output/results results
uv sync --frozen --no-dev
mvn --version
test "$(git rev-parse HEAD:fuzztla)" = 76d933b9a4255219806912091c48db5494673d59
make fuzztla
target=.obj/fuzztla/target
test "$(git -C .obj/fuzztla rev-parse HEAD)" = "$(git rev-parse HEAD:fuzztla)"
echo "a98382595d9ed128e6e49e43fa9ec2165f961636409e4e0a4e242e991ab50edd  $target/tla2tools.jar" | sha256sum -c -
unzip -p "$target/tla2tools.jar" META-INF/MANIFEST.MF | grep '^X-Git-ShortRevision: cc8aa01'
mkdir -p "$target/checkers/warpspec"
cp ../binary/{warpspec,VERSION} "$target/checkers/warpspec/"
case "$GITHUB_JOB" in
  conformance-pbt|conformance-gbt)
    .venv/bin/python ../scripts/arena_benchmark/campaign.py "${GITHUB_JOB#conformance-}"
    ;;
  examples-and-coverage)
    make examples multiworker coverage BUILD= CHECKER=warpspec MAX_RUNTIME=00:01:00 TIMEOUT=300 WORKERS=4
    for track in examples multiworker; do
      jq -e '(.runs | length) == 157 and (.unrun | length) == 0' "results/$track/warpspec.json"
    done
    jq -e '(.runs | length) == 46' results/coverage/warpspec.json
    ;;
  side-by-side-timing-and-engines)
    make checker CHECKER=manyan
    make -f Makefile -f - benchmark-libraries <<'MAKE'
benchmark-libraries: libraries $(EXAMPLES) $(TLAPM)
MAKE
    .venv/bin/python -u ../scripts/arena_benchmark/measure.py
    ;;
  *) exit 1 ;;
esac
