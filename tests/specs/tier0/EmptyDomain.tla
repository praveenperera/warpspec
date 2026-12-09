---- MODULE EmptyDomain ----
\* A record is in no empty domain, however TLC built it: an empty bag, BagRemove's, <<>>
\* and 1..0, as EWD998PCal's pending tests each node's bag of messages
EXTENDS Naturals, Sequences, Bags, BagsExt
R == [type |-> "pl"]
VARIABLE b
Init == b = EmptyBag
Next == b' = IF R \in DOMAIN b THEN BagRemove(b, R) ELSE BagAdd(b, R)
Inv == /\ R \notin DOMAIN <<>>
       /\ R \notin 1 .. 0
       /\ R \notin DOMAIN Tail(<<1>>)
       /\ (R \in DOMAIN b) = (b # EmptyBag)
       \* an empty function on a listed or unbuilt set is the empty record to TLC
       /\ [y \in {} |-> 0] \notin [type : {"pl"}]
       /\ [y \in {z \in 1 .. 3 : z > 5} |-> 0] \notin [type : {"pl"}]
       /\ Len([y \in {z \in 1 .. 3 : z > 5} |-> 0]) = 0
====
