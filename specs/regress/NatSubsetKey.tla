---- MODULE NatSubsetKey ----
\* TypeOK bounds each value of v by `v[k] \subseteq Nat`, a SUBSET infinite in its integers:
\* the value keeps the type Init's values and Next's stores give it, a bitset over 0..40,
\* rather than a sparse set of 5-bit integers that would stop the run past 31
EXTENDS Naturals
VARIABLE v
TypeOK == /\ v[1] \subseteq Nat
          /\ v[2] \subseteq Nat
Init == v = [i \in {1, 2} |-> {}]
Next == \E i \in {1, 2}, x \in 0..40 : v' = [v EXCEPT ![i] = {x}]
====
