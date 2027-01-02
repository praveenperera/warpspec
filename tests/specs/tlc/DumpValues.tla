---- MODULE DumpValues ----
\* Values whose place in a trace dump's JSON needs more than TLC's printed text
EXTENDS Integers, TLC
CONSTANTS M, four
VARIABLES x, v

Values ==
    [neg |-> -3, quote |-> "x\"y", mv |-> M, set |-> {}, seq |-> <<>>,
     nested |-> {{}, 1..3}, pair |-> [p |-> 1, q |-> <<TRUE, "a">>],
     ints |-> (1 :> 1 @@ 3 :> 3), tuples |-> (<<1, 2>> :> -1),
     mixed |-> ("a" :> 1 @@ "b" :> 2), models |-> (M :> 2), named |-> {four, M}]

Init == x = 0 /\ v = Values
Next == x < 1 /\ x' = x + 1 /\ v' = v
Small == x < 1
====
