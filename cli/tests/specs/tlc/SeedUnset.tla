---- MODULE SeedUnset ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0

P == x = 0 /\ TLCGet("config").seed = "0"
====
