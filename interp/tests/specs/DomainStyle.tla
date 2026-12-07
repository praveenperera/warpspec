---- MODULE DomainStyle ----
\* the domain of a function built on {1, 2} prints as TLC lists it
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
Init == x = [i \in {1, 2} |-> 0]
Next == UNCHANGED x
Inv == ToString(DOMAIN x) = "{1, 2}"
====
