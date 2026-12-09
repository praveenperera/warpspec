---- MODULE GroupLocal ----
\* LOCAL definitions and LOCAL INSTANCEs whose names, symbols among them, other modules of the
\* spec and of an instance's group define again: each module reads its own
EXTENDS Naturals, GroupL, GroupA
VARIABLE x
I == INSTANCE GroupM
J == INSTANCE GroupL
INSTANCE GroupM
a %% b == a + b + 100
ASSUME I!FromM(2) = 20 + 4 + 3 + 4 /\ I!FromA(1) = 4 /\ I!**(2, 5) = 10
ASSUME FromM(2) = 31 /\ FromA(2) = 7 /\ H(1) = 10 /\ 3 ** 3 = 9
ASSUME UseL(5) = 14 /\ J!UseL(5) = 14 /\ 1 %% 1 = 102
Init == x = 0
Next == x' = (x + 1) % 3
Inv == I!FromM(x) = FromM(x) /\ UseL(x) + 1 = x + x * 2 /\ x %% x = 2 * x + 100
====
