---- MODULE SparseUnionNewBitset ----
\* msgs may hold any of 10,000 "a" records or 300 "r" records, more than a bitset holds, so it
\* is a sparse set. Rep's records may take only the 303 "r" records its `v` reaches, so it is
\* a bitset over them. msgs \cup Rep holds msgs' "a" record, for which Rep's bitset has no
\* bit: the union is a sparse set of both operands' members, not a bitset over Rep's
\* universe, which would stop the run as an overflow on that record
EXTENDS Naturals

VARIABLES msgs, n

TypeOK == /\ n \in 0..3
          /\ msgs \subseteq ([kind : {"a"}, x : 0..99, y : 0..99] \cup [kind : {"r"}, v : 0..299])

Rep == {[kind |-> "r", v |-> n * 100 + g] : g \in {k \in 0..2 : k <= n}}

Init == msgs = {[kind |-> "a", x |-> 1, y |-> 2]} /\ n = 0

Next == n < 3 /\ n' = n + 1 /\ msgs' = msgs \cup Rep

Kept == [kind |-> "a", x |-> 1, y |-> 2] \in msgs
====
