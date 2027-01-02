---- MODULE AliasThrows ----
\* Counterexamples whose ALIAS has a _format that Java throws on, on the first state or on a
\* later one, or that TLC casts to a string, and ones whose ALIAS never returns
EXTENDS Naturals, TLC

VARIABLE x

Init == x = 0

Next == x' = x + 1

Loop == x' = (x + 1) % 2

Fair == Init /\ [][Loop]_x /\ WF_x(Loop)

Stop == x < 2 /\ x' = x + 1

Small == x < 2

Start == x # 0

Raises == IF x = 2 THEN Assert(FALSE, "raised") ELSE TRUE

Far == <>(x = 99)

Later == [_format |-> IF x = 1 THEN "%0s" ELSE "%s=%s%n", x |-> x]

Number == [_format |-> IF x = 1 THEN 5 ELSE "%s=%s%n", x |-> x]

Printing == [_format |-> "%d", x |-> x, p |-> PrintT(<<"alias", x>>)]

Wide == [_format |-> "%2000000s%n", x |-> x]

RECURSIVE Down(_), Loud(_)

Down(n) == IF n < 0 THEN 0 ELSE Down(n + 1)

Loud(n) == IF PrintT(n) THEN Loud(n + 1) ELSE 0

Endless == [x |-> IF x = 1 THEN Down(x) ELSE x]

Announced == [x |-> IF PrintT(<<"alias", x>>) THEN Down(x) ELSE x]

Shouting == [x |-> Loud(x)]

Post == PrintT("post")

PostFalse == TLCGet("distinct") = 0
====
