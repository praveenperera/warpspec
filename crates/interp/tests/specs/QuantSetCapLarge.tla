---- MODULE QuantSetCapLarge ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = 0
Next == UNCHANGED x
Inv == (x = 0) /\ \E f \in [1..20 -> BOOLEAN]: TRUE
====
