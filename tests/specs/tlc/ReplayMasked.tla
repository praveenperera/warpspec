---- MODULE ReplayMasked ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0
P == x = 0 \/ TLCGet("config").fingerprint = "not a polynomial" \/ Assert(FALSE, "possible failed first")
====
