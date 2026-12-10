---- MODULE InternActionEarlyInv ----
\* A family loop over an interned set where the first member in TLC's order (<<1, 10>>)
\* builds a successor violating Inv, while the second member (<<2, 0>>) raises an index
\* error in a guard: TLC checks the first successor immediately and reports Inv violated
\* rather than scanning the domain and hitting the second member's error first
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt, x
Init == /\ msgs = {<<1, 10>>, <<2, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
        /\ x = 0
Step == /\ \E m \in msgs :
             /\ m[m[1] + 1] > 0
             /\ x' = m[1]
             /\ UNCHANGED <<msgs, cnt>>
Grow == /\ x = 1
        /\ \E m \in msgs :
             /\ Len(m) < 5
             /\ cnt' = [cnt EXCEPT ![1] = (@ + 1) % 3, ![2] = (@ + 1) % 3]
             /\ msgs' = (msgs \ {m}) \cup {Append(m, cnt[1] + cnt[2])}
             /\ UNCHANGED x
Next == Step \/ Grow
Inv == x = 0
====
