---- MODULE ApplyNextDomainFirst ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
\* TLC builds the constructor's domain, raising its Assert, before it divides by zero
Next == x' = ([i \in IF x = 0 THEN {Assert(FALSE, "domain first")} ELSE {0} |-> i])[1 \div x]
====
