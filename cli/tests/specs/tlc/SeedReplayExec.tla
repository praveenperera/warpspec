---- MODULE SeedReplayExec ----
EXTENDS TLC, IOUtils
VARIABLE x
ASSUME TLCSet("s:run", IOExec(<<"echo", TLCGet("config").seed>>).exitValue)
Init == x = 0
Next == UNCHANGED x
Post == PrintT(TLCGet("all:named"))
====
