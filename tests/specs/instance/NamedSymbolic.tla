---- MODULE NamedSymbolic ----
\* Named, parameterized and nested INSTANCEs of a module that defines infix, prefix and
\* postfix operators, called as M!op and P(k)!op and through the instance's own definitions
EXTENDS Naturals
VARIABLES x, y
M == INSTANCE SymOps WITH K <- 1, v <- x
P(k) == INSTANCE SymOps WITH K <- k, v <- x
N == INSTANCE SymMid WITH C <- 2, w <- y

ASSUME M!++(1, 2) = 4
ASSUME M!-.(4) = 6
ASSUME M!^+(3) = 6
ASSUME M!Uses(3) = 18
ASSUME P(5)!++(1, 2) = 8
ASSUME P(5)!Uses(1) = 18
ASSUME N!Sum(0, 0) = 3
ASSUME N!O!++(1, 1) = 5
ASSUME N!O!-.(1) = 9
\* M extends Naturals, so its operators are M's too
ASSUME M!+(1, 2) = 3 /\ M!..(1, 3) = {1, 2, 3}

Init == x = 0 /\ y = 0
Next == \/ M!Bump /\ UNCHANGED y
        \/ P(2)!Bump /\ N!Step
        \/ M!Keep /\ y' = N!Sum(y, 1) % 5
Inv == x \in 0..6 /\ y \in 0..6
====
