---- MODULE SparseGuardedCup ----
\* A sparse set of messages meets IF c THEN {[...]} ELSE {}, whose record takes too many
\* values to list, so the IF is a guarded set: joined by \cup and by UNION of such images,
\* picked against the sparse set by an IF, and less the sparse set. Resending a message
\* already held adds nothing, and the set stays within Cardinality(msgs) <= 3
EXTENDS Naturals, FiniteSets
VARIABLES msgs, n
TypeOK == /\ msgs \subseteq [from : 0..99, to : 0..99]
          /\ Cardinality(msgs) <= 3
          /\ n \in 0..6
Send(f, t) == IF f = 0 THEN {} ELSE {[from |-> f, to |-> t]}
Init == /\ msgs = {}
        /\ n = 0
Step == /\ n < 6
        /\ n' = n + 1
        /\ msgs' = IF Cardinality(msgs) < 3 THEN msgs \cup Send(n % 3, (7 * n) % 100) ELSE msgs
Echo == \E m \in msgs :
          /\ Cardinality(msgs) < 3
          /\ msgs' = Send(m.to % 2, m.from) \cup msgs
          /\ UNCHANGED n
Resend == \E m \in msgs :
            /\ msgs' = msgs \cup Send(m.from, m.to)
            /\ UNCHANGED n
Fan == \E m \in msgs :
         /\ Cardinality(msgs) = 1 /\ m.from = 1
         /\ msgs' = msgs \cup (UNION {Send((m.from * k) % 100, m.to) :
                                      k \in {j \in 1..3 : j # m.to}})
         /\ UNCHANGED n
Swap == \E m \in msgs :
          /\ n = 6 /\ Cardinality(msgs) = 3
          /\ msgs' = IF m.from = 1 THEN msgs ELSE Send(m.to, m.from)
          /\ UNCHANGED n
Next == Step \/ Echo \/ Resend \/ Fan \/ Swap
Inv == /\ \A m \in msgs : m.from # 0
       /\ \A m \in msgs : \A x \in Send(m.from, m.to) \ msgs : FALSE
====
