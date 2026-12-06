---------------------------- MODULE MapStop ----------------------------
\* A lazy union's parts are tested in the order they are written, so a part that holds the
\* function decides it before one TLC stops on (Union), and one TLC stops on written first
\* stops it (UnionStop). Where TLC's result turns on something the run cannot follow, the
\* run stops: whether an empty function is the tuple <<>>, which TLC stops on
\* for a string EXCEPT key where it leaves a function built empty as it is. So does the
\* order of a record set's fields, which the run keeps sorted, where one field decides
\* membership and testing another stops TLC. An untyped model value among keys, which TLC
\* orders first, ends a comparison of domains before keys it cannot compare, which the run
\* follows
EXTENDS Integers
CONSTANTS m, n
VARIABLE f
Init == f \in {<<>>, [i \in {0} |-> 4], [i \in {1} |-> 5]}
Next == UNCHANGED f
Union == LET u == ([{0} -> Nat] \cup Nat) IN DOMAIN f = {0} => f \in u
UnionStop == LET u == (Nat \cup [{0} -> Nat]) IN DOMAIN f = {0} => f \in u
ExceptEmpty == DOMAIN f = {} => [f EXCEPT !["a"] = 1] = f
FieldOrder == LET d == IF DOMAIN f = {0} THEN {"a", "b"} ELSE {"a"}
              IN [i \in d |-> IF i = "a" THEN -1 ELSE [j \in {0} |-> 3]] \notin [a: Nat, b: Nat]
KeyOrder == [i \in IF DOMAIN f = {0} THEN {m, 0} ELSE {} |-> 4] /= [i \in {n, "a"} |-> 4]
=============================================================================
