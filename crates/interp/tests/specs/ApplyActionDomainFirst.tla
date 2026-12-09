---- MODULE ApplyActionDomainFirst ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
\* applied as an action, TLC still builds the domain before it divides by zero
Next == ([i \in IF x = 0 THEN {Assert(FALSE, "domain first")} ELSE {0} |-> x' = i])[1 \div x]
====
