---- MODULE GuardCut ----
\* s is full at the cap Bound sets, so Append(s, 1) is cut short. TLC
\* reads Append(s, 1)[13] = 1, takes the step to x = 1, prunes it and
\* reports TypeOK; a guard over the cut-short value must not disable the
\* step instead and pass, so the cut stops the run as an overflow until
\* wider integer elements give the sequence room for the 13th
EXTENDS Integers, Sequences
VARIABLES s, x, y
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\ x = 0 /\ y = 13
Direct == Append(s, 1)[y] = 1 /\ UNCHANGED <<s, y>> /\ x' = 1
\* the cut is raised by the assignment and the guard reads the memoized value
Memo == LET t == Append(s, 1) IN x' = t[1] + 1 /\ t[y] = 1 /\ UNCHANGED <<s, y>>
\* a guard that does not read the cut-short value still disables the step
Unread == s' = Append(s, 1) /\ x' = 1 /\ y > 99 /\ UNCHANGED y
Bound == Len(s) <= 12 /\ x <= 0
TypeOK == s \in Seq(Int) /\ y \in 1..13 /\ x = 0
====
