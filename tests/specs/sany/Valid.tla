---- MODULE Valid ----
\* SANY accepts it: `warpspec sany` exits 0
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<>>
Next == x' = Append(x, Len(x) + 1)
====
