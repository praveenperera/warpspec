---- MODULE CardinalityFault ----
EXTENDS Integers, FiniteSets, Bags, TLC, Sequences
VARIABLE x
Init == x \in 0..19
Next == (x = 0 /\ x' = Cardinality(Nat))
     \/ (x = 1 /\ x' = Cardinality(SUBSET Nat))
     \/ (x = 2 /\ x' = Cardinality(UNION {Nat}))
     \/ (x = 3 /\ x' = Cardinality(Nat \cup Nat))
     \/ (x = 4 /\ x' = Cardinality(IF x = 4 THEN {0, TRUE} ELSE SUBSET {1}))
     \/ (x = 5 /\ x' = BagUnion({(1 :> FALSE), (1 :> TRUE)}))
     \/ (x = 6 /\ x' = Cardinality(IF x = 6 THEN {{x}, {TRUE}} ELSE {{1}}))
     \/ (x = 7 /\ x' = BagCardinality(UNION {Nat}))
     \/ (x = 8 /\ x' = IF (1 :> (x - 8)) \sqsubseteq EmptyBag THEN Cardinality(Nat) ELSE 0)
     \/ (x = 9 /\ x' = BagCardinality(IF x = 9 THEN UNION {Nat} ELSE (1 :> 1)))
     \/ (x = 10 /\ x' = CopiesIn(1, <<FALSE, UNION {Nat}>>))
     \/ (x = 11 /\ x' = BagCardinality(IF x = 11 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>))
     \/ (x = 12 /\ {0} \in (IF x = 12 THEN {{x, TRUE}} ELSE {{1}}) /\ x' = 0)
     \/ (x = 13 /\ x' = IF IsFiniteSet(Permutations({1, TRUE})) THEN 1 ELSE 0)
     \/ (x = 14 /\ x' = SubSeq(<<UNION {Nat}>>, 2, 2))
     \/ (x = 15 /\ x' = Len({x, TRUE}))
     \/ (x = 16 /\ x' = IF IsFiniteSet(Permutations(SUBSET {1, TRUE})) THEN 1 ELSE 0)
     \/ (x = 17 /\ x' = Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 1}))
     \/ (x = 18 /\ x' = Len((SUBSET {1}) \cup {TRUE}))
     \/ (x = 19 /\ x' = Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 19}))
====
