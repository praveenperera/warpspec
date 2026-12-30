---- MODULE NestFair ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Inner == LET J == INSTANCE NestWrap IN J!Live
Outer == LET J == INSTANCE NestBase IN LET K == INSTANCE NestWrap IN K!H(1) > 0 /\ J!Fair
====
