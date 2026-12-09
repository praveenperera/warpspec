---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = 1
I == INSTANCE Mid
Right == 1
Inv == x = 0 \/ I!Foo = 0
====
