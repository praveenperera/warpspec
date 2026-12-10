---- MODULE InternActionFork ----
\* An action's \E over a set of interned values whose body forks at a member, an IF that
\* assigns in both arms: each arm's loop would walk every member before the next arm's,
\* where TLC tries both arms at a member before the next member, and the set, which only the
\* arena lists, cannot unroll, so generation stops rather than visit successors out of
\* TLC's order. TLC: 49 distinct states, 80 generated, depth 8
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
Next == \E m \in msgs :
          /\ IF m[2] THEN cnt' = [cnt EXCEPT ![m[1]] = (@ + 1) % 3]
                     ELSE cnt' = cnt
          /\ msgs' = (msgs \ {m}) \cup
                (IF Len(m) < 5 THEN {Append(m, cnt[1] + cnt[2])} ELSE {})
TypeOK == \A m \in msgs : Len(m) <= 5
====
