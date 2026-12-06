---- MODULE NextSubset ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = {}
Next == x' \subseteq {1,2}
====
