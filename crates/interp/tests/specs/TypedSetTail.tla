---- MODULE TypedSetTail ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \notin {1, TRUE}
====
