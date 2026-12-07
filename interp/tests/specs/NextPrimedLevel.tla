---- MODULE NextPrimedLevel ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
Next == x' = (TLCGet("level")') - 1
Inv == x # 1
====
