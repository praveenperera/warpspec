------------------------------- MODULE Renamed -------------------------------
EXTENDS Naturals
(* --algorithm Renamed
variables total = 0;
procedure A(n) variable t = 0; begin a1: t := n; a2: total := total + t; return; end procedure;
procedure B(n) variable t = 1; begin b1: t := n * 2; b2: total := total + t; return; end procedure;
process Q \in 1..2
variable t = 5;
begin
  q1: call A(t);
  q2: call B(t);
end process;
end algorithm *)
\* BEGIN TRANSLATION (chksum(pcal) = "114ca34d" /\ chksum(tla) = "8aa2d2e4")
\* Process variable t of process Q at line 8 col 10 changed to t_
\* Procedure variable t of procedure A at line 5 col 25 changed to t_A
\* Parameter n of procedure A at line 5 col 13 changed to n_
CONSTANT defaultInitValue
VARIABLES pc, total, stack, n_, t_A, n, t, t_

vars == << pc, total, stack, n_, t_A, n, t, t_ >>

ProcSet == (1..2)

Init == (* Global variables *)
        /\ total = 0
        (* Procedure A *)
        /\ n_ = [ self \in ProcSet |-> defaultInitValue]
        /\ t_A = [ self \in ProcSet |-> 0]
        (* Procedure B *)
        /\ n = [ self \in ProcSet |-> defaultInitValue]
        /\ t = [ self \in ProcSet |-> 1]
        (* Process Q *)
        /\ t_ = [self \in 1..2 |-> 5]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> "q1"]

a1(self) == /\ pc[self] = "a1"
            /\ t_A' = [t_A EXCEPT ![self] = n_[self]]
            /\ pc' = [pc EXCEPT ![self] = "a2"]
            /\ UNCHANGED << total, stack, n_, n, t, t_ >>

a2(self) == /\ pc[self] = "a2"
            /\ total' = total + t_A[self]
            /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
            /\ t_A' = [t_A EXCEPT ![self] = Head(stack[self]).t_A]
            /\ n_' = [n_ EXCEPT ![self] = Head(stack[self]).n_]
            /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
            /\ UNCHANGED << n, t, t_ >>

A(self) == a1(self) \/ a2(self)

b1(self) == /\ pc[self] = "b1"
            /\ t' = [t EXCEPT ![self] = n[self] * 2]
            /\ pc' = [pc EXCEPT ![self] = "b2"]
            /\ UNCHANGED << total, stack, n_, t_A, n, t_ >>

b2(self) == /\ pc[self] = "b2"
            /\ total' = total + t[self]
            /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
            /\ t' = [t EXCEPT ![self] = Head(stack[self]).t]
            /\ n' = [n EXCEPT ![self] = Head(stack[self]).n]
            /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
            /\ UNCHANGED << n_, t_A, t_ >>

B(self) == b1(self) \/ b2(self)

q1(self) == /\ pc[self] = "q1"
            /\ /\ n_' = [n_ EXCEPT ![self] = t_[self]]
               /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "A",
                                                        pc        |->  "q2",
                                                        t_A       |->  t_A[self],
                                                        n_        |->  n_[self] ] >>
                                                    \o stack[self]]
            /\ t_A' = [t_A EXCEPT ![self] = 0]
            /\ pc' = [pc EXCEPT ![self] = "a1"]
            /\ UNCHANGED << total, n, t, t_ >>

q2(self) == /\ pc[self] = "q2"
            /\ /\ n' = [n EXCEPT ![self] = t_[self]]
               /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "B",
                                                        pc        |->  "Done",
                                                        t         |->  t[self],
                                                        n         |->  n[self] ] >>
                                                    \o stack[self]]
            /\ t' = [t EXCEPT ![self] = 1]
            /\ pc' = [pc EXCEPT ![self] = "b1"]
            /\ UNCHANGED << total, n_, t_A, t_ >>

Q(self) == q1(self) \/ q2(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in ProcSet: A(self) \/ B(self))
           \/ (\E self \in 1..2: Q(self))
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 
=============================================================================
