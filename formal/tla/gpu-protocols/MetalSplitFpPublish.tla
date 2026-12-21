---- MODULE MetalSplitFpPublish ----
EXTENDS Naturals
CONSTANT Fault
VARIABLES high, low, pc, slot, oracle, moved, ticks
State == <<high, low, pc, slot, oracle, moved, ticks>>
Keys == <<1,1,3,5>>
Workers == 1..4
\* all keys start at slot 1 with a two-slot probe window
Hi(k,i) == 3-i + 4*(k % 2)
Lo(k) == 1 + k \div 2
Decode(i) ==
    LET distance == 2 - (high[i] % 4)
        home == i - distance
        bit == IF Fault = "DropLowBitOnRehash" THEN 0 ELSE high[i] \div 4
    IN 8*(home-1) + 2*(low[i]-1) + bit
Done(w) == pc[w] \in {"added","present","full"}
Init ==
    /\ high = <<0,0,0>> /\ low = <<0,0,0>>
    /\ pc = <<"high","high","high","high">> /\ slot = <<1,1,1,1>>
    /\ oracle = {} /\ moved = <<>> /\ ticks = 0

ClaimHigh(w,i,k) ==
    /\ pc[w] = "high"
    /\ high' = [high EXCEPT ![i] = IF @ = 0 THEN Hi(k,i) ELSE @]
    /\ pc' = [pc EXCEPT ![w] =
          IF high'[i] # Hi(k,i) THEN "advance"
          ELSE IF high[i] # 0 /\ Fault = "MatchHighWordOnly" THEN "present"
          ELSE IF high[i] # 0 /\ low[i] = 0 /\ Fault = "AdvancePastUnpublishedLow"
               THEN "advance" ELSE "low"]
    /\ UNCHANGED <<low, slot, oracle>>
ClaimLow(w,i,k) ==
    /\ pc[w] = "low"
    /\ low' = [low EXCEPT ![i] = IF @ = 0 THEN Lo(k) ELSE @]
    /\ pc' = [pc EXCEPT ![w] = IF low[i] = 0 THEN "added" ELSE "compare"]
    \* a successful low CAS is the linearization point for a whole-key insert
    /\ oracle' = IF low[i] = 0 THEN oracle \cup {k} ELSE oracle
    /\ UNCHANGED <<high, slot>>
Compare(w,i,k) ==
    /\ pc[w] = "compare"
    /\ pc' = [pc EXCEPT ![w] = IF low[i] = Lo(k) THEN "present" ELSE "advance"]
    /\ UNCHANGED <<high, low, slot, oracle>>
Advance(w,i) ==
    /\ pc[w] = "advance"
    /\ pc' = [pc EXCEPT ![w] = IF i = 2 THEN "full" ELSE "high"]
    /\ slot' = [slot EXCEPT ![w] = IF i = 2 THEN i ELSE i+1]
    /\ UNCHANGED <<high, low, oracle>>

\* the last probe tests full publication after the concurrent insertions
Turn == IF Fault = "MatchHighWordOnly" THEN (IF ticks < 2 THEN 1 ELSE 3)
        ELSE IF ticks = 0 THEN 1 ELSE IF ticks < 5 THEN 2 ELSE 1
Step ==
    /\ \E w \in Workers :
        /\ (w # 4 \/ (\A v \in 1..3 : Done(v)))
        /\ (Fault \notin {"MatchHighWordOnly","AdvancePastUnpublishedLow"} \/ w = Turn)
        /\ LET i == slot[w]
               k == Keys[w]
           IN ClaimHigh(w,i,k) \/ ClaimLow(w,i,k) \/ Compare(w,i,k) \/ Advance(w,i)
    /\ ticks' = ticks+1 /\ UNCHANGED moved
Rehash ==
    /\ \A w \in Workers : Done(w)
    /\ moved = <<>>
    /\ moved' = <<Decode(1),Decode(2)>>
    /\ UNCHANGED <<high, low, pc, slot, oracle, ticks>>
Next == Step \/ Rehash \/ (moved # <<>> /\ UNCHANGED State)

NoFalseDuplicate == \A w \in Workers : pc[w] = "present" => Keys[w] \in oracle
UniqueWinner ==
    /\ ~(pc[1] = "added" /\ pc[2] = "added")
    /\ ((\A w \in Workers : Done(w)) =>
         oracle = {1,3} /\ pc[4] = "full" /\ pc[3] = "added"
         /\ (pc[1] = "added" \/ pc[2] = "added"))
Preserved == moved # <<>> => {moved[1],moved[2]} = oracle
Progress == ticks <= 32 /\ (\A i \in 1..3 : high[i] # 0 /\ low[i] = 0 =>
              \E w \in Workers : slot[w] = i /\ pc[w] = "low")
=============================================================================
