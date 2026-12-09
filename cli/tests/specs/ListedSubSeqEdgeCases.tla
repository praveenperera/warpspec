------------------------ MODULE ListedSubSeqEdgeCases ------------------------
(* Edge cases of SubSeq on a listed sequence: m > k out of bounds (both below 1
   and past Len(log)) yields << >>, an unreached branch where every combination
   is out of range does not stop or panic, and wide integer ranges work. *)
EXTENDS Integers, Sequences

VARIABLES log, flag, wide

Vals == 0..1
Logs == {l \in UNION {[1..n -> Vals] : n \in 0..2} :
             \A i, j \in 1..Len(l) : i # j => l[i] # l[j]}

Init == log = << >> /\ flag = FALSE /\ wide = 0

Grow(v) ==
    /\ \A i \in 1..Len(log) : log[i] # v
    /\ log' = Append(log, v)
    /\ UNCHANGED <<flag, wide>>

\* m > k both past Len(log) and below 1: TLC returns << >> in both cases
EmptyPastEnd ==
    /\ log' = SubSeq(log, 5, 3)
    /\ UNCHANGED <<flag, wide>>

EmptyBelowOne ==
    /\ log' = SubSeq(log, 0, -1)
    /\ UNCHANGED <<flag, wide>>

\* Unreached branch where every (log, lo, hi) is out of range (empty valid outs)
DeadOutOfRange ==
    /\ log' = IF flag THEN SubSeq(log, 1, 5) ELSE log
    /\ UNCHANGED <<flag, wide>>

\* Extreme integer range on bounds: m > k with large magnitude yields << >>
WideBounds ==
    /\ wide = 0
    /\ wide' = 1000000
    /\ log' = SubSeq(log, wide' + 1, wide' - 1)
    /\ flag' = flag

Next ==
    \/ (\E v \in Vals : Grow(v))
    \/ EmptyPastEnd
    \/ EmptyBelowOne
    \/ DeadOutOfRange
    \/ WideBounds

Spec == Init /\ [][Next]_<<log, flag, wide>>

TypeOK == log \in Logs /\ flag \in BOOLEAN /\ wide \in {0, 1000000}
==============================================================================
