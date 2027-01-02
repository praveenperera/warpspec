. /tmp/claude-0/s/506028366276/scratchpad/env.sh
for d in iv iv3 sq sw nr bs ini tb; do cd $S/$d; f=tlc.txt; [ -f $f ] || continue; echo "== $d ${1:-jit}"; T=40 M=150 python3 -I $S/vs.py $f ${1:-jit} $(awk '{print $1".tla"}' $f); done
