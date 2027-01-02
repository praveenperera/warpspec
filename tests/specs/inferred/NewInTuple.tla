---- MODULE NewInTuple ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES p, n
New == {[a |-> n, b |-> 1]}
Init == p = <<{}, 0>> /\ n = 0
Next == n < 20 /\ n' = n + 1 /\ p' = <<p[1] \cup New, n>>
Inv == p[1] \cap New = {} /\ <<p[1] \cup New, n>> # p
====
