---- MODULE NamedWorkerRange ----
EXTENDS TLC
VARIABLE x
ASSUME TLCSet("s:x", 0)
Init == x = 0
Next == UNCHANGED x
Post == TLCGet("all:named") = <<>>
\* TLC rejects -workers past a Java int as it reads its options, and runs out of memory
\* building that many workers below it
====
