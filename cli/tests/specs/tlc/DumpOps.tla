---- MODULE DumpOps ----
EXTENDS Json, TLC
ReadDump == PrintT(JsonDeserialize("trace.json").vars)
Pre == PrintT("BEFORE TRACE")
Post == PrintT("AFTER TRACE")
====
