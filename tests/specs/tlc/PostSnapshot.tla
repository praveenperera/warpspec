---- MODULE PostSnapshot ----
EXTENDS Json
VARIABLE x
ASSUME JsonSerialize("value.json", <<TRUE>>)
Init == x = 0
Next == UNCHANGED x
====
