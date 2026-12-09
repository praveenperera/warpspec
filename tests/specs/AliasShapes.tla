---- MODULE AliasShapes ----
\* Counterexamples printed through ALIAS operators whose records TLC orders, chooses or
\* rejects in ways a flat record constructor does not show
EXTENDS Naturals, TLC

CONSTANT MV

VARIABLES x, mv

Init == x = 0 /\ mv = MV

Next == x' = x + 1 /\ mv' = mv

Small == x < 2

Cond == IF x = 1 THEN [z |-> x, a |-> "one"] ELSE [a |-> x, z |-> "other"]

Cased == CASE x = 0 -> [y |-> 0, b |-> x] [] OTHER -> [b |-> x, y |-> 1]

Let == LET r == [z |-> x, a |-> mv] IN r

Nested == [outer |-> [z |-> x, a |-> 1], seq |-> <<[q |-> x, b |-> 2]>>, value |-> mv]

Mk(v) == [z |-> v, a |-> v + 1]

Called == Mk(x)

EmptyFun == [i \in {} |-> x]

EmptyTup == IF x < 0 THEN <<x>> ELSE <<>>

OneLine == [_format |-> "%s=%s", x |-> x, mv |-> mv]

ZeroWidth == [_format |-> "%0s", x |-> x]

Original == [before |-> x]

Replacement == [after |-> x]

Missing == [x |-> x, m |-> IF x = 1 THEN [a |-> 1].missing ELSE 0]

Broken == x = 1 /\ x' = 6 \div (1 - x) /\ UNCHANGED mv

EnabledErr == [x |-> x, e |-> ENABLED Broken]

GuardedFormat == [_format |-> IF x = 0 /\ x' = 0 THEN "%0s" ELSE "%s=%s%n", x |-> x]

Relative == [_format |-> "%1$s=%2$s (%<s)%n", x |-> x]

HugeWidth == [_format |-> "%18446744073709551615s", x |-> x]

Asserted == [x |-> x, ok |-> Assert(x # 1, "x is one")]

Asserting == x = 1 /\ Assert(FALSE, "never") /\ x' = x /\ mv' = mv

EnabledAssert == [x |-> x, e |-> ENABLED Asserting]

NoArm == [x |-> x, c |-> CASE x = 0 -> "zero" [] x = 2 -> "two"]

SeqFun == [i \in 1..0 |-> x]

Picked == [r |-> [z |-> x, a |-> 0]].r

FunOfRecs == [i \in {"k"} |-> [z |-> x, a |-> 0]]

LaterRefused == IF x = 0 THEN [a |-> x] ELSE [a |-> TLCGet("distinct")]
====
