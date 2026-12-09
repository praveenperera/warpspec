------------------------------ MODULE UniFeatures ------------------------------
EXTENDS Naturals, Sequences, TLC

CONSTANT N

(* --algorithm UniFeatures
variables x = 0, y \in 1..N, f = [i \in 1..N |-> 0], r = [a |-> 1, b |-> <<>>],
          q;

define
  Sum(s) == IF s = <<>> THEN 0 ELSE Head(s)
  Inv == x \in Nat
end define;

begin
  Start:
    while x < N do
      if x = 0 then
        f[1] := y;
      elsif x = 1 then
        r.b := Append(r.b, x) || x := x + 1;
        goto Done;
      else
        skip;
      end if;
  Step:
      x := x + 1;
      print <<x, y>>;
      assert x <= N;
    end while;
  Finish:
    with i \in 1..N, j = i + 1 do
      f[i] := j;
    end with;
    either q := 1 or q := 2 end either;
end algorithm *)
\* BEGIN TRANSLATION (chksum(pcal) = "6b74a5eb" /\ chksum(tla) = "6416b4fd")
CONSTANT defaultInitValue
VARIABLES pc, x, y, f, r, q

(* define statement *)
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s)
Inv == x \in Nat


vars == << pc, x, y, f, r, q >>

Init == (* Global variables *)
        /\ x = 0
        /\ y \in 1..N
        /\ f = [i \in 1..N |-> 0]
        /\ r = [a |-> 1, b |-> <<>>]
        /\ q = defaultInitValue
        /\ pc = "Start"

Start == /\ pc = "Start"
         /\ IF x < N
               THEN /\ IF x = 0
                          THEN /\ f' = [f EXCEPT ![1] = y]
                               /\ pc' = "Step"
                               /\ UNCHANGED << x, r >>
                          ELSE /\ IF x = 1
                                     THEN /\ /\ r' = [r EXCEPT !.b = Append(r.b, x)]
                                             /\ x' = x + 1
                                          /\ pc' = "Done"
                                     ELSE /\ TRUE
                                          /\ pc' = "Step"
                                          /\ UNCHANGED << x, r >>
                               /\ f' = f
               ELSE /\ pc' = "Finish"
                    /\ UNCHANGED << x, f, r >>
         /\ UNCHANGED << y, q >>

Step == /\ pc = "Step"
        /\ x' = x + 1
        /\ PrintT(<<x', y>>)
        /\ Assert(x' <= N, "Failure of assertion at line 29, column 7.")
        /\ pc' = "Start"
        /\ UNCHANGED << y, f, r, q >>

Finish == /\ pc = "Finish"
          /\ \E i \in 1..N:
               LET j == i + 1 IN
                 f' = [f EXCEPT ![i] = j]
          /\ \/ /\ q' = 1
             \/ /\ q' = 2
          /\ pc' = "Done"
          /\ UNCHANGED << x, y, r >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Start \/ Step \/ Finish
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 

=============================================================================
