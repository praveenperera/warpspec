---------------------- MODULE UnionRecordsBadField ----------------------
(* Two sets of records of the same size where a shared field holds
   incomparable values (integer vs string), while an earlier-sorted field
   differs. TLC stops comparing the shared field when it comes first in
   written order. *)
EXTENDS Naturals
VARIABLES s, step

Init == s = {[b |-> 2, a |-> 1]} /\ step = 0

Step ==
    /\ step = 0
    /\ step' = 1
    /\ s' = s \cup {[b |-> "bad", a |-> 3]}

Next == Step
=========================================================================
