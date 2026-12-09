---- MODULE PostMode ----
EXTENDS TLC
VARIABLE x
ASSUME TLCSet("s:mode", TLCGet("config").mode)
Init == x = 0
Next == x' = x
After == TLCGet("all:named")["s:mode"] = <<"bfs">>
\* the ASSUME reads the run's mode at startup, "simulate" under -simulate
====
