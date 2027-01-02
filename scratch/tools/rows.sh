. /tmp/claude-0/s/506028366276/scratchpad/env.sh; cd /home/user/warpspec
mapfile -t R < $S/rows.txt
T=100 M=90 python3 -I $S/matrix.py old,dev jit,interp,auto,compact,spill "${R[@]}" "$S/near/Near512.tla||" > $S/rows.out 2>&1; echo finished >> $S/rows.out
