---- MODULE PossibleSnapshot ----
EXTENDS Json
VARIABLE x
Snapshot == JsonDeserialize("value.json")
ASSUME JsonSerialize("value.json", <<TRUE>>)
Init == x = 0
Next == UNCHANGED x
P == x = 0 /\ Snapshot[1]
====
