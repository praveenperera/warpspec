------------------------- MODULE LevelInCallback -------------------------
\* Init is at level 0, but TLC's Java for SelectSeq evaluates the operator it is given at the level
\* of the state, which is 1
EXTENDS Integers, Sequences, TLC

VARIABLE x

Level == TLCGet("level")
Here(e) == PrintT(<<"call", e, Level>>) /\ e <= Level

Init == /\ PrintT(<<"before", Level>>)
        /\ x = Len(SelectSeq(<<1, 2>>, Here)) + 10 * Level
        /\ PrintT(<<"after", Level>>)

Next == x < 3 /\ x' = x + Len(SelectSeq(<<1>>, Here))

Inv == x = Level
==========================================================================
