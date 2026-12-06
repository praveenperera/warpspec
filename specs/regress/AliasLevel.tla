---- MODULE AliasLevel ----
\* an ALIAS reading TLCGet("level"), each trace state's place in its behavior
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 3
Alias == [x |-> x, level |-> TLCGet("level")]
\* the primed level is the next state's, and the last state of a trace is its own next
AliasNext == [x |-> x, after |-> TLCGet("level")', nextX |-> x']
====
