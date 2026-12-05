---- MODULE SnapshotOps ----
EXTENDS Json, TLC, Naturals
Snapshot == JsonDeserialize("value.json")
P == TLCGet("generated") > 0 /\ Snapshot[1]
====
