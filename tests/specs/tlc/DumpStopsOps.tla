---- MODULE DumpStopsOps ----
EXTENDS TLC, TLCExt, FiniteSets, Naturals
Later == Cardinality(CounterExample.state) > 0 /\ PrintT("LATER POSTCONDITION")
====
