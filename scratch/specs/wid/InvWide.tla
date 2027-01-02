---- MODULE InvWide ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = <<1>> /\ n = 0
Next == n < 30 /\ n' = n + 1 /\ s' = Append(s, n)
Inv == Len(s \o s \o s) = 3 * Len(s)
====
