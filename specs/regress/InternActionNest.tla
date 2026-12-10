---- MODULE InternActionNest ----
\* An action's \E over a set of interned values beside a second bound, and inside a second
\* \E: the interned bound is a loop level of the slot and the other unrolls, the first
\* bound varying fastest as TLC enumerates them
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
Send(m, k) == /\ cnt' = [cnt EXCEPT ![k] = IF m[2] THEN (@ + m[1]) % 3 ELSE @]
              /\ msgs' = (msgs \ {m}) \cup
                    (IF Len(m) < 5 THEN {Append(m, cnt[1] + cnt[2])} ELSE {})
Next == \/ \E m \in msgs, k \in 1..2 : Send(m, k)
        \/ \E k \in 1..2 : \E m \in msgs : m[1] = k /\ Send(m, 3 - k)
TypeOK == \A m \in msgs : Len(m) <= 5
====
