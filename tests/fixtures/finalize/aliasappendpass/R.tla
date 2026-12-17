---- MODULE R ----
EXTENDS Naturals, TLC, IOUtils
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2 \/ TRUE
Log == Serialize(ToString(<<x, TLCGet("level")>>), "log.txt", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"CREATE", "APPEND">>])
Alias == [x |-> x, ok |-> Log.exitValue]
====
