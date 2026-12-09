---- MODULE InitSubset ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x \subseteq {1,2}
Next == UNCHANGED x
====
