#!/usr/bin/env bash
# Run every model with TLC and compare each result with receipts.tsv
set -euo pipefail
cd "$(dirname "$0")"
command -v java >/dev/null || { echo "java is not on PATH" >&2; exit 1; }
export JAR=${TLA2TOOLS:-$PWD/../tools/tla2tools.jar}
[[ -f $JAR ]] || { echo "set TLA2TOOLS to a TLC jar, $JAR is missing" >&2; exit 1; }
rows=$(tail -n +2 receipts.tsv | awk 'NF { n++ } END { print n + 0 }')
(( rows > 0 )) || { echo "receipts.tsv lists no models" >&2; exit 1; }
export TMP_RUN
TMP_RUN=$(mktemp -d)
trap 'rm -rf "$TMP_RUN"' EXIT

run() {
    local model=$1 config=$2 out=$TMP_RUN/${2//\//.} code=0
    (cd "$(dirname "$model")" && java -Xmx2g -XX:+UseSerialGC -jar "$JAR" -workers 1 \
        -noGenerateSpecTE -metadir "$out.states" -config "$(basename "$config")" \
        "$(basename "$model")") >"$out" 2>&1 || code=$?
    awk -v m="$model" -v c="$config" -v code="$code" -v OFS='\t' '
        /^Error: Invariant .* is violated/ { broken = $3 }
        /^Error: Deadlock reached/ { broken = "Deadlock" }
        /^Error: Temporal properties were violated/ { broken = "Temporal" }
        /states generated, .* distinct states found/ { generated = $1; distinct = $4 }
        /^The depth of the complete state graph search is/ { sub(/\.$/, "", $NF); depth = $NF }
        END { print m, c, code, (broken == "" ? "-" : broken), generated, distinct, depth }' "$out"
}
export -f run

actual=$TMP_RUN/receipts
head -1 receipts.tsv >"$actual"
tail -n +2 receipts.tsv | cut -f1,2 | tr '\t' '\n' |
    xargs -P "${JOBS:-4}" -n 2 bash -c 'run "$@"' _ | LC_ALL=C sort >>"$actual"
find . -name '*.cfg' -printf '%P\n' | sort >"$TMP_RUN/configs"
tail -n +2 receipts.tsv | cut -f2 | sort | diff "$TMP_RUN/configs" - || {
    echo "receipts.tsv does not list every config" >&2
    exit 1
}
if [[ ${1:-} == --record ]]; then cp "$actual" receipts.tsv; fi
awk -F'\t' 'NR > 1 { all[$1]; if ($3 == 0) good[$1]; if ($3 == 12) bad[$1] }
    END { for (m in all) if (!(m in good && m in bad)) { print m " needs a passing and a failing config"; e = 1 }; exit e }' receipts.tsv
count=$(($(wc -l <"$actual") - 1))
(( count > 0 )) || { echo "no TLC runs completed" >&2; exit 1; }
diff receipts.tsv "$actual" && echo "$count TLC runs match receipts.tsv"
