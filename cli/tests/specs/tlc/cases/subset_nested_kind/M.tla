---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == {<<1>>} \subseteq {<<TRUE>>}
====
