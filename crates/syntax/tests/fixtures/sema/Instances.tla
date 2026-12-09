---- MODULE Instances ----
EXTENDS Naturals
---- MODULE Inner ----
CONSTANT N, Op(_)
VARIABLE v
Init == v = N
Next == v' = Op(v)
THEOREM T == N = N
====
VARIABLE v
I(n) == INSTANCE Inner WITH N <- n, Op <- LAMBDA x : x + 1
A == I(1)!Init
B == I(2)!Next
C == I(3)!T
N == 3
Op(x) == x * 2
J == INSTANCE Inner
D == J!Init
INSTANCE Inner WITH N <- 7, Op <- LAMBDA x : x
E == Init
====
