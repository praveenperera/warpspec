while pgrep -f m/tlc.py >/dev/null; do sleep 1; done; echo TLCDONE $(date +%T) >> log/next.log
rm -f m/tf.?.jsonl m/wide.*.jsonl
for k in 0 1 2 3; do PART=$k/4 python3 m/tlcform.py m/decl.tsv m/tf.$k.jsonl > log/tf.$k.log 2>&1 & done; wait; echo TFDONE $(date +%T) >> log/next.log
sort m/all.tsv > m/a.s; sort m/decl.tsv > m/d.s; comm -23 m/a.s m/d.s > m/rest.tsv
for b in new v4; do for k in 0 1 2 3; do J=1 TMO=10 PART=$k/4 python3 m/sweep.py m/rest.tsv m/wide.$b.$k.jsonl $b:plain $b:compact $b:cspill $b:slots $b:pause > log/wide.$b.$k.log 2>&1 & done; wait; echo WIDE $b $(date +%T) >> log/next.log; done; echo ALLDONE >> log/next.log
