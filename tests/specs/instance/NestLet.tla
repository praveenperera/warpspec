---- MODULE NestLet ----
EXTENDS NestBase
Replacement(a) == a + 4
Init == x = 0
Next == x' = (x + 1) % 2
Inner == LET J == INSTANCE NestWrap IN J!H(1) = x + 2
Outer ==
    LET J == INSTANCE NestBase WITH x <- 2
    IN  J!F(1) = 3 /\ (LET K == INSTANCE NestBase IN K!F(1) = x + 1)
Inv == F(1) = 5 /\ Inner /\ Outer
====
