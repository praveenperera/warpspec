---- MODULE PostFresh ----
\* the POSTCONDITION reads value.json as the ASSUME left it on disk, not as the startup read it
EXTENDS TLC, Json, Naturals
VARIABLE x
ASSUME JsonSerialize("value.json", <<FALSE>>)
Init == x = 0
Next == UNCHANGED x
Check == TLCGet("generated") > 0 /\ JsonDeserialize("value.json")[1]
====
