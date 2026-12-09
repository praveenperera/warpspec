---- MODULE ScopeClash ----
EXTENDS Naturals, FiniteSets, ScopeClashHelper
VARIABLE x
Sum(a, b) == a * b
Twice(n) == n + 1
SetToSeqs(s, F(_)) == {F(s)}
Init == x = 1
Next == x < 3 /\ x' = x + 1
Inv == /\ Total(<<x, 2>>) = x + 2
       /\ Sum(x, 3) = 3 * x
       /\ Quad(x) = 4 * x
       /\ Twice(x) = x + 1
       /\ Cardinality(Perms(1..x)) = IF x = 3 THEN 6 ELSE x
       /\ SetToSeqs(x, LAMBDA n : n + 1) = {x + 1}
====
