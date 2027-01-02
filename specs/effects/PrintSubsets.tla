---- MODULE PrintSubsets ----
\* Prints of the members of a powerset TLC walks at run time, each a listed set though the base
\* may be an interval
EXTENDS Naturals, TLC
VARIABLES s, x
Init == s = 1..4 /\ x = 0
Pairs(n) == \A a \in SUBSET s : \A b \in SUBSET a : PrintT(<<n, a, b>>)
Next ==
    \/ x = 0 /\ \A a \in SUBSET s : PrintT(<<"interval", a>>) /\ s' = s /\ x' = 1
    \/ x = 1 /\ s' = s \ {2} /\ x' = 2
    \/ x = 2 /\ \A a \in {t \in SUBSET s : 1 \in t} : PrintT([held |-> a]) /\ s' = s /\ x' = 3
    \/ x = 3 /\ \A n \in s : Pairs(n) /\ s' = s /\ x' = 4
    \/ x = 4 /\ \E a \in SUBSET (s \cap 1..3) : PrintT(ToString(a)) /\ s' = a /\ x' = 5
    \/ x = 5 /\ \A a \in SUBSET s : PrintT(a \cup {7}) /\ s' = s /\ x' = 6
Inv == x = 5 => \A a \in SUBSET s : PrintT(<<"inv", a>>)
====
