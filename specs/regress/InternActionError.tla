---- MODULE InternActionError ----
\* An action's \E over a set of interned values whose body raises TLC's error: at run time
\* for a member TLC reaches, here a sequence read past its length once one grows to four,
\* or on every member, here a CHOOSE that nothing satisfies, where the guards before it hold
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
Grow == \E m \in msgs :
          /\ Len(m) < 5
          /\ cnt' = [cnt EXCEPT ![m[1]] = (@ + 1) % 3]
          /\ msgs' = (msgs \ {m}) \cup {Append(m, cnt[1] + cnt[2])}
Past == \E m \in msgs :
          /\ Len(m) = 4
          /\ cnt' = [cnt EXCEPT ![m[1]] = m[5]]
          /\ msgs' = msgs
None == \E m \in msgs :
          /\ Len(m) = 4
          /\ cnt' = [cnt EXCEPT ![m[1]] = CHOOSE x \in {} : TRUE]
          /\ msgs' = msgs
NextPast == Grow \/ Past
NextNone == Grow \/ None
====
