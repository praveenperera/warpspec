---- MODULE DotAlias ----
\* ALIASes that TLC labels the nodes of a DOT state graph with: tests/dot_alias.rs
EXTENDS Integers, Sequences, TLC, TLCExt
VARIABLES x, y

Init == x \in 0..1 /\ y = "a\"b"
Inc == x < 4 /\ x' = x + 1 /\ UNCHANGED y
Jump == x < 3 /\ x' = x + 2 /\ UNCHANGED y
Next == Inc \/ Jump

\* Init's own steps in the order the rest of the check must keep
CountedInit == TLCSet(7, 0) /\ PrintT(<<"init", 0>>) /\ Init

NotFour == x # 4
Below == x < 3
NoOne == IF x = 1 THEN Head(<<>>) = 1 ELSE TRUE
Shown == PrintT(<<"invariant", x, TLCGet(7)>>)

Plain == [x |-> x, next |-> x + 1, set |-> {3, 1, x}, name |-> y]
Single == [x |-> -x]
Pair == <<x, y>>
Level == [level |-> TLCGet("level"), x |-> x]
Format == [_format |-> "%1$s is %2$s\n", x |-> x, y |-> y]
Fails == [x |-> x, bad |-> IF x = 2 THEN Head(<<>>) ELSE 1]
Casts == [x |-> x, bad |-> IF x = 2 THEN x + y ELSE 1]
Prints == [p |-> PrintT(<<"alias", x>>), x |-> x]
Counts == [n |-> TLCGet(7), s |-> TLCSet(7, TLCGet(7) + 1), x |-> x]
Running == [d |-> TLCGet("distinct"), g |-> TLCGet("generated"), q |-> TLCGet("queue"),
            m |-> TLCGet("diameter"), x |-> x]
Unnamed == [name |-> TLCGet("action").name, x |-> x]
BadFormat == [_format |-> "%d\n", x |-> x, y |-> y]
Behavior == [n |-> Len(Trace), x |-> x]
====
