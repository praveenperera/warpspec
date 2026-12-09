---- MODULE AliasTraceLen ----
\* An ALIAS that reads TLCExt's Trace, the behavior up to each state of the counterexample
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Small == x < 2
Alias == [x |-> x, len |-> Len(Trace), first |-> Head(Trace).x]
====
