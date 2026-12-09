---- MODULE EnabledSubset ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = 0
Next == UNCHANGED x
Inv == ENABLED (x' \subseteq {1,2})
====
