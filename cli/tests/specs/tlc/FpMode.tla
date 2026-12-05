---- MODULE FpMode ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").mode
Next == UNCHANGED x
Inv == x = "bfs"
====
