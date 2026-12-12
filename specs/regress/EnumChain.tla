---- MODULE EnumChain ----
\* the concatenation selects among an ordering for each of the 128 values a may hold and one
\* for each of b's: the generator gathers the run of results into one universe rather than
\* rebuilding the union at each member, which grew with the square of the members
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES a, b
RECURSIVE OrderSet(_)
OrderSet(S) == IF S = {} THEN <<>> ELSE
    LET e == CHOOSE e \in S : TRUE IN Append(OrderSet(S \ {e}), e)
Init == a = {} /\ b = {}
Next == \/ \E x \in 1..7 : x \notin a /\ a' = a \cup {x} /\ UNCHANGED b
        \/ \E x \in 1..7 : x \notin b /\ b' = b \cup {x} /\ UNCHANGED a
Inv == Len(OrderSet(a) \o OrderSet(b)) = Cardinality(a) + Cardinality(b)
====
