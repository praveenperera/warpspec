---- MODULE NestWrap ----
EXTENDS Naturals
VARIABLE x
H(a) == LET K == INSTANCE NestBase IN K!F(a) + 1
Live == LET K == INSTANCE NestBase IN K!Fair
====
