---- MODULE SwapKeys ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES f, n
Keys == {"a", "c"}
Vals == 0..2
Init == /\ f = ("a" :> 0)
        /\ n = 0
A1 == /\ f' = f @@ (("c" :> 2) @@ ("a" :> 0))
      /\ n' = (n + 1) % 3
A2 == /\ \E a, b \in DOMAIN f : f' = (a :> f[b]) @@ (b :> f[a]) @@ f
      /\ UNCHANGED n
Next == A1 \/ A2
TypeOK == /\ DOMAIN f \subseteq Keys
          /\ \A k \in DOMAIN f : f[k] \in Vals
          /\ n \in 0..2
F[i \in BOOLEAN] == IF i THEN Assert(n < 2, "limit") ELSE F[~i]
BagCheck == n >= 0 /\ F = [i \in BOOLEAN |-> TRUE]
Inv1 == (DOMAIN f = {"a", "c"}) => (f = [a |-> f["a"], c |-> f["c"]])
Inv2 == \A k \in Keys, x \in Vals : ((k :> x) @@ f = f @@ (k :> x)) = (k \notin DOMAIN f \/ f[k] = x)
Inv3 == Cardinality(DOMAIN f) <= 1
====
