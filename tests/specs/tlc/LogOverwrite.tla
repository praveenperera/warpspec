---- MODULE LogOverwrite ----
EXTENDS Naturals, TLC, Json
VARIABLE x
ASSUME JsonSerialize("user.json", <<1>>)
ASSUME PrintT(2)
Init == x = 0
Next == UNCHANGED x
====
