----------------------------- MODULE AddedLabels -----------------------------
EXTENDS Naturals
PlusCal options (-label, -labelRoot Step)
(* --algorithm AddedLabels
variables x = 0;
procedure Inc() begin
  x := x + 1;
  return;
end procedure;
begin
  call Inc();
  while x < 2 do
    call Inc();
  end while;
end algorithm *)
\* BEGIN TRANSLATION (chksum(pcal) = "f2ed7af" /\ chksum(tla) = "31028549")
VARIABLES pc, x, stack

vars == << pc, x, stack >>

Init == (* Global variables *)
        /\ x = 0
        /\ stack = << >>
        /\ pc = "Step2"

Step1 == /\ pc = "Step1"
         /\ x' = x + 1
         /\ pc' = Head(stack).pc
         /\ stack' = Tail(stack)

Inc == Step1

Step2 == /\ pc = "Step2"
         /\ stack' = << [ procedure |->  "Inc",
                          pc        |->  "Step3" ] >>
                      \o stack
         /\ pc' = "Step1"
         /\ x' = x

Step3 == /\ pc = "Step3"
         /\ IF x < 2
               THEN /\ stack' = << [ procedure |->  "Inc",
                                     pc        |->  "Step3" ] >>
                                 \o stack
                    /\ pc' = "Step1"
               ELSE /\ pc' = "Done"
                    /\ stack' = stack
         /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Inc \/ Step2 \/ Step3
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
=============================================================================
