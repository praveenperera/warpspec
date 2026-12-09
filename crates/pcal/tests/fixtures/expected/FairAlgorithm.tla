---------------------------- MODULE FairAlgorithm ----------------------------
EXTENDS Naturals
(* --fair algorithm FairAlgorithm
variables x = 0;
begin
  L: while x < 3 do x := x + 1 end while
end algorithm *)
\* BEGIN TRANSLATION (chksum(pcal) \in STRING /\ chksum(tla) \in STRING)
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = 0
        /\ pc = "L"

L == /\ pc = "L"
     /\ IF x < 3
           THEN /\ x' = x + 1
                /\ pc' = "L"
           ELSE /\ pc' = "Done"
                /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == L
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Next)

Termination == <>(pc = "Done")

\* END TRANSLATION
=============================================================================
