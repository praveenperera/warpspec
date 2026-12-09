---- MODULE ViewSnapshot ----
EXTENDS TLC, Json, Naturals
VARIABLE x
Snapshot == JsonDeserialize("value.json")
ASSUME JsonSerialize("value.json", <<10>>)
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 2
V == x + Snapshot[1]
====
