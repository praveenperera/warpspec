---- MODULE SparseStoreWide ----
\* Unions whose records take values the variable's type does not list, such as a target
\* that may be the sentinel -1, stored into a sparse set of messages: the operands are keyed
\* into the variable's type, its own slots as they are, and the union's wider build goes
\* unused. The same union compared in an invariant keeps its wider type
EXTENDS Integers, FiniteSets
VARIABLES msgs, hop, sent
TypeOK == /\ msgs \subseteq [to : 0..99, val : 0..99]
          /\ Cardinality(msgs) <= 5
          /\ hop \in [0..1 -> -1..99]
          /\ sent \in 0..3
Target(i) == IF hop[i] # -1 THEN hop[i] ELSE 0
Init == /\ msgs = {}
        /\ hop = [i \in 0..1 |-> -1]
        /\ sent = 0
Pin(i) == /\ hop[i] = -1
          /\ hop' = [hop EXCEPT ![i] = (i * 31 + sent) % 100]
          /\ UNCHANGED <<msgs, sent>>
Send(i) == /\ sent < 3 /\ Cardinality(msgs) < 5
           /\ msgs' = msgs \cup {[to |-> Target(i), val |-> sent * 7]}
           /\ sent' = sent + 1
           /\ UNCHANGED hop
Fan(i) == /\ sent < 3 /\ Cardinality(msgs) < 4
          /\ msgs' = (msgs \cup {[to |-> Target(i), val |-> sent]})
                     \cup {[to |-> Target(1 - i), val |-> sent]}
          /\ sent' = sent + 1
          /\ UNCHANGED hop
Recv == \E m \in msgs : m.val > 2 /\ msgs' = msgs \ {m} /\ UNCHANGED <<hop, sent>>
Next == (\E i \in 0..1 : Pin(i) \/ Send(i) \/ Fan(i)) \/ Recv
Inv == Cardinality(msgs \cup {[to |-> Target(0), val |-> 0]}) <= 6
====
