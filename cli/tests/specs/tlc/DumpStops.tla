---- MODULE DumpStops ----
\* a two-state counterexample for -dumpTrace, whose failed dump stops what follows it
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
====
