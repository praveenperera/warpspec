---- MODULE ModeSim ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").mode
Next == x' = x
Inv == x = "bfs"
\* Init reads the run's mode as the model is generated, "simulate" under -simulate
====
