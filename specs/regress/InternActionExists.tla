---- MODULE InternActionExists ----
\* An action's \E over a set of interned values that assigns inside: one slot walks the
\* members as a loop level, a successor per member, while a member's parts read from the
\* arena index a packed function's EXCEPT and decide an IF
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
Next == \E m \in msgs :
          /\ cnt' = [cnt EXCEPT ![m[1]] = IF m[2] THEN (@ + 1) % 3 ELSE @]
          /\ msgs' = (msgs \ {m}) \cup
                (IF Len(m) < 5 THEN {Append(m, cnt[1] + cnt[2])} ELSE {})
TypeOK == \A m \in msgs : Len(m) <= 5
====
