---- MODULE M ----
EXTENDS Integers
S == Nat
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == <<S>> \notin {<<{1}>>}
====
