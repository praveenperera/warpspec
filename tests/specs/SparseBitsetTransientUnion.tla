---- MODULE SparseBitsetTransientUnion ----
\* msgs is a wide bitset over [a : 0..300, b : 1..1], currently empty. New is a sparse set
\* holding a singleton outside msgs's universe. Neither an invariant union nor a union whose
\* out-of-universe member is removed by `\` before storing may falsely overflow against msgs
EXTENDS Naturals, FiniteSets
VARIABLES msgs, n, sub
TypeOK == /\ n \in 0..300
          /\ sub \subseteq 1..14
          /\ msgs \subseteq [a : 0..300, b : 1..1]
New == {[a |-> n, b |-> c] : c \in sub}
Init == msgs = {} /\ n = 0 /\ sub = {2}
Next == /\ msgs' = (msgs \cup New) \ {[a |-> 0, b |-> 2]}
        /\ UNCHANGED <<n, sub>>
Inv == Cardinality(msgs \cup New) = 1
====
