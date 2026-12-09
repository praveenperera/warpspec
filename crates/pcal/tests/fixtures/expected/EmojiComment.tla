---- MODULE EmojiComment ----
EXTENDS Naturals
(* --algorithm EmojiComment
variables x = 0;
begin
A: await (* 🦀 *) \/ x = 0
                  \/ x = 1;
B: x := (* 🦀🦀 *) IF x = 0
                   THEN 1
                   ELSE 2;
end algorithm *)
\* BEGIN TRANSLATION
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ \/ x = 0
        \/ x = 1
     /\ pc' = "B"
     /\ x' = x

B == /\ pc = "B"
     /\ x' = (IF x = 0
              THEN 1
              ELSE 2)
     /\ pc' = "Done"

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION
====
