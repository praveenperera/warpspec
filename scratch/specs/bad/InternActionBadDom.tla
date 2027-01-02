---- MODULE InternActionBadDom ----
\* Multi-bound \E over an interned prefix where an earlier bound is not an enumerable set
\* (an arena integer or a tuple holding an arena set) and a later bound is empty: TLC rejects
\* the non-set domain before enumerating any bound
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
Grow == \E m \in msgs :
          /\ Len(m) < 5
          /\ cnt' = [cnt EXCEPT ![m[1]] = (@ + 1) % 3]
          /\ msgs' = (msgs \ {m}) \cup {Append(m, cnt[1] + cnt[2])}
BadInt == /\ cnt[1] = 1
          /\ \E m \in msgs :
               \E q \in m[1], k \in (msgs \ msgs) :
                 /\ cnt' = cnt
                 /\ msgs' = msgs
BadTup == /\ cnt[1] = 1
          /\ \E m \in msgs, n \in <<msgs>>, z \in {} :
               /\ cnt' = cnt
               /\ msgs' = msgs
NextInt == Grow \/ BadInt
NextTup == Grow \/ BadTup
====
