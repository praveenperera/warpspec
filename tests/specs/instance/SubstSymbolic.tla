---- MODULE SubstSymbolic ----
\* WITH substitutes infix, prefix and postfix operator constants by an operator symbol, a
\* LAMBDA and a defined operator's name
EXTENDS Naturals
VARIABLE z
Plus(a, b) == a + b
Twice(a) == 2 * a
A == INSTANCE SymConst WITH ** <- *, -. <- LAMBDA a : 50 - a, ^# <- Twice
B == INSTANCE SymConst WITH ** <- Plus, -. <- Twice, ^# <- LAMBDA a : a + 1
ASSUME A!Sq(3) = 9 /\ A!Neg(5) = 45 /\ A!Hash(4) = 8
ASSUME B!Sq(3) = 6 /\ B!Neg(5) = 10 /\ B!Hash(4) = 5
Init == z = 0
Next == z' = A!Sq(z + 1) % 4
Inv == z \in 0..3 /\ B!Sq(z) = 2 * z
====
