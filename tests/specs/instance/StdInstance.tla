---- MODULE StdInstance ----
\* Named INSTANCEs of the standard modules, whose operators the generator computes natively
EXTENDS Naturals
VARIABLE s
Q == INSTANCE Sequences
R == INSTANCE Naturals
I == INSTANCE Integers
T == INSTANCE TLC
F == INSTANCE FiniteSets
LOCAL L == INSTANCE Sequences

ASSUME Q!Len(<<1, 2>>) = 2 /\ Q!\o(<<1>>, <<2>>) = <<1, 2>> /\ <<1>> \in Q!Seq({1})
ASSUME R!+(1, 2) = 3 /\ R!-(3, 2) = 1 /\ R!..(1, 2) = {1, 2} /\ 5 \in R!Nat
ASSUME I!-.(3) + 5 = 2 /\ I!-(0, 2) = I!-.(2)
ASSUME T!:>(1, 2)[1] = 2 /\ T!@@(T!:>(1, 2), T!:>(3, 4))[3] = 4
ASSUME F!Cardinality({1, 2, 3}) = 3
ASSUME L!Append(<<>>, 5) = <<5>>

Init == s = <<>>
Next == s' = IF Q!Len(s) < 3 THEN L!Append(s, R!+(Q!Len(s), 1)) ELSE Q!Tail(s)
Inv == s \in Q!Seq(R!Nat) /\ Q!Len(s) <= 3 /\ F!Cardinality(DOMAIN s) = Q!Len(s)
====
