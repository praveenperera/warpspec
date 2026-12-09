---- MODULE DomainFalsePass ----
\* TLC prints the domain of a function built on the listed set {1, 2} as {1, 2}, though the
\* function equals <<0, 0>>, whose domain prints as 1..2
EXTENDS TLC
VARIABLE x
Init == x = [i \in {1, 2} |-> 0]
Next == UNCHANGED x
Inv == ToString(DOMAIN x) = "1..2"
====
