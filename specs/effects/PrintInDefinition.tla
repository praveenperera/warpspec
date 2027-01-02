------------------------ MODULE PrintInDefinition ------------------------
\* TLC keeps the value a definition's first use computes, except where it walks the LET as part of
\* an action: there each use evaluates the definition again
EXTENDS Integers, TLC

VARIABLE x

Init == LET first == PrintT("init")
        IN  first /\ first /\ x = 0

Next ==
    /\ x < 3
    /\ LET walked == PrintT(<<"walked", x>>)
       IN  walked /\ walked
    /\ x' = LET kept == Print(<<"kept", x>>, x)
                unused == Print(<<"unused", x>>, x)
            IN  kept - kept + kept + 1

Inv == LET kept == Print(<<"inv", x>>, x)
           level == TLCGet("level")
       IN  /\ kept = level - 1
           /\ kept >= 0 \/ level > 9
           /\ IF x = 1 THEN kept = 1 ELSE kept # 1

Small == LET kept == PrintT(<<"constraint", x>>)
         IN  kept /\ kept /\ x < 2
==========================================================================
