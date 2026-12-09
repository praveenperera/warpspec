---- MODULE ApplyNextDomainFirstNamed ----
EXTENDS Naturals, TLC
VARIABLE x
F == [i \in IF x = 0 THEN {Assert(FALSE, "domain first")} ELSE {0} |-> i]
Init == x = 0
Next == x' = F[1 \div x]
====
