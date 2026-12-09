---- MODULE DomainForms ----
\* A function keeps the form of the domain it was built on, which only DOMAIN shows: TLC
\* prints an interval as a..b and listed keys as {a, ..., b}, though the functions are equal
EXTENDS Integers, Sequences, TLC
VARIABLE x, y, n
L == [i \in {1, 2} |-> 0]
I == [i \in 1..2 |-> 0]
D(f) == ToString(DOMAIN f)
f[i \in 1..3] == IF i = 1 THEN 1 ELSE f[i - 1] + 1
g[i \in {1, 2, 3}] == IF i = 1 THEN 1 ELSE g[i - 1] + 1
ASSUME L = I /\ L = <<0, 0>>
ASSUME D(<<0, 0>>) = "1..2" /\ D(L) = "{1, 2}" /\ D(I) = "1..2"
ASSUME D([i \in 2..3 |-> 0]) = "2..3" /\ D([i \in {2, 3} |-> 0]) = "{2, 3}"
ASSUME D([i \in 0..1 |-> 0]) = "0..1" /\ D([i \in -1..0 |-> 0]) = "-1..0"
ASSUME D([i \in {1} |-> 0]) = "{1}" /\ D(1 :> 0) = "{1}"
\* EXCEPT keeps the form
ASSUME D([L EXCEPT ![1] = 5]) = "{1, 2}" /\ D([I EXCEPT ![1] = 5]) = "1..2"
ASSUME D([[i \in 2..3 |-> 0] EXCEPT ![2] = 1]) = "2..3"
ASSUME D([L EXCEPT ![1] = 5, ![2] = 6]) = "{1, 2}" /\ D([L EXCEPT ![3] = 5]) = "{1, 2}"
\* the sequence operators build tuples
ASSUME D(Append(L, 1)) = "1..3" /\ D(Tail(L)) = "1..1" /\ D(L \o <<1>>) = "1..3"
ASSUME D(SubSeq(L, 1, 2)) = "1..2" /\ D(SelectSeq(L, LAMBDA e : TRUE)) = "1..2"
ASSUME D(SortSeq(L, <)) = "1..2" /\ D(<<>> \o L) = "1..2"
\* :> and @@ list their keys
ASSUME D(1 :> 0 @@ 2 :> 0) = "{1, 2}" /\ D(I @@ [i \in 3..4 |-> 0]) = "{1, 2, 3, 4}"
ASSUME D([i \in {1} |-> 0] @@ 2 :> 0) = "{1, 2}"
\* empty domains print as the empty set
ASSUME D([i \in {} |-> 0]) = "{}" /\ D(<<>>) = "{}" /\ D([i \in 1..0 |-> 0]) = "{}"
\* a set of functions builds each on its domain as written
ASSUME D(CHOOSE h \in [{1, 2} -> {0}] : TRUE) = "{1, 2}"
ASSUME D(CHOOSE h \in [1..2 -> {0}] : TRUE) = "1..2"
ASSUME D(CHOOSE h \in [2..3 -> {0}] : TRUE) = "2..3"
ASSUME D(CHOOSE h \in [{1, 2} -> {0}] \cup {} : TRUE) = "{1, 2}"
ASSUME D(CHOOSE h \in Permutations(1..2) : TRUE) = "{1, 2}"
ASSUME D(CHOOSE h \in {1} \X {2} : TRUE) = "1..2"
\* a domain is the set as it evaluates, listed unless an interval
ASSUME D([i \in DOMAIN L |-> 0]) = "{1, 2}" /\ D([i \in DOMAIN I |-> 0]) = "1..2"
ASSUME D(LET S == 1..2 IN [i \in S |-> 0]) = "1..2"
ASSUME D([i \in (1..2) \cup {} |-> 0]) = "{1, 2}" /\ D([i \in {z \in 1..3 : z < 3} |-> 0]) = "{1, 2}"
ASSUME D(f) = "1..3" /\ D(g) = "{1, 2, 3}"
\* a value keeps its form inside others, and a set keeps the first of two equal members
ASSUME D(<<L>>[1]) = "{1, 2}" /\ D([a |-> L].a) = "{1, 2}" /\ D(Head(<<L>>)) = "{1, 2}"
ASSUME D(CHOOSE h \in {I, L} : TRUE) = "1..2" /\ D(CHOOSE h \in {L, I} : TRUE) = "{1, 2}"
ASSUME D(CHOOSE h \in {L} \cup {I} : TRUE) = "{1, 2}" /\ D(CHOOSE h \in {I} \cup {L} : TRUE) = "1..2"
ASSUME D(CHOOSE h \in DOMAIN (I :> 1 @@ L :> 2) : TRUE) = "1..2"
ASSUME D(IF L = I THEN L ELSE I) = "{1, 2}"
\* the printed functions are equal, whatever their domains
ASSUME ToString(L) = "<<0, 0>>" /\ ToString([i \in 2..3 |-> 0]) = "(2 :> 0 @@ 3 :> 0)"

\* a state keeps the form across steps, and EXCEPT and Append on it act as above
Init == x = L /\ y = [i \in 2..3 |-> 0] /\ n = 0
Next == \/ /\ n < 3
           /\ n' = n + 1
           /\ \/ n = 0 /\ x' = x /\ y' = y
              \/ n = 1 /\ x' = [x EXCEPT ![1] = 1] /\ y' = [y EXCEPT ![2] = 1]
              \/ n = 2 /\ x' = Append(x, 0) /\ y' = <<>>
        \/ n = 3 /\ UNCHANGED <<x, y, n>>
Inv == /\ D(x) = IF n < 3 THEN "{1, 2}" ELSE "1..3"
       /\ D(y) = IF n < 3 THEN "2..3" ELSE "{}"
====
