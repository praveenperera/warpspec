---- MODULE SparseTupleTransientUnion ----
\* msgs is a wide bitset over (0..300) \X (1..1), currently empty. New is a sparse set
\* holding a singleton outside msgs's universe. Neither an invariant union nor a union whose
\* out-of-universe member is removed by `\` before storing may falsely overflow against msgs
EXTENDS Naturals, FiniteSets
VARIABLES msgs, n, sub
TypeOK == /\ n \in 0..300
          /\ sub \subseteq 1..14
          /\ msgs \subseteq ((0..300) \X (1..1))
New == {<<n, c>> : c \in sub}
Init == msgs = {} /\ n = 0 /\ sub = {2}
Next == /\ msgs' = (msgs \cup New) \ {<<0, 2>>}
        /\ UNCHANGED <<n, sub>>
Inv == Cardinality(msgs \cup New) = 1
====
