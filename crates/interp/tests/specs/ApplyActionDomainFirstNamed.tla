---- MODULE ApplyActionDomainFirstNamed ----
EXTENDS Naturals, TLC
VARIABLE x
G == [i \in IF x = 0 THEN {Assert(FALSE, "domain first")} ELSE {0} |-> x' = i]
Init == x = 0
Next == G[1 \div x]
====
