---- MODULE M ----

VARIABLE x
Init == x = {1}
Next == UNCHANGED x
Inv == ~(x \subseteq {} \X {0})
====
