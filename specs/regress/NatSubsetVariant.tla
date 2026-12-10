---- MODULE NatSubsetVariant ----
\* TypeOK's union of record sets has a field `s : SUBSET Nat`, a SUBSET infinite in its
\* integers inside a variant record: v keeps the type Init's values and Next's stores give
\* it, packed, rather than a variant record with a sparse field held as interned handles
EXTENDS Naturals
VARIABLE v
TypeOK == v \in [k : {"a"}, s : SUBSET Nat] \cup [k : {"b"}]
Init == v = [k |-> "b"]
Next == \/ v.k = "b" /\ v' = [k |-> "a", s |-> {1, 2}]
        \/ v.k = "a" /\ v' = [k |-> "a", s |-> v.s \cup {3}]
        \/ v.k = "a" /\ v' = [k |-> "b"]
====
