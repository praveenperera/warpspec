---------------------------- MODULE OptionsInFile ----------------------------
EXTENDS Naturals
PlusCal options (-termination, sf)

(***************************************************************************
--algorithm OptionsInFile
  variable n = 0;
  process P \in 1..2
  begin
    a: n := n + 1;
    b: n := n - 1;
  end process;
end algorithm
***************************************************************************)
\* BEGIN TRANSLATION (chksum(pcal) = "1c3a0893" /\ chksum(tla) = "417b258f")
VARIABLES pc, n

vars == << pc, n >>

ProcSet == (1..2)

Init == (* Global variables *)
        /\ n = 0
        /\ pc = [self \in ProcSet |-> "a"]

a(self) == /\ pc[self] = "a"
           /\ n' = n + 1
           /\ pc' = [pc EXCEPT ![self] = "b"]

b(self) == /\ pc[self] = "b"
           /\ n' = n - 1
           /\ pc' = [pc EXCEPT ![self] = "Done"]

P(self) == a(self) \/ b(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in 1..2: P(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in 1..2 : SF_vars(P(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

=============================================================================
