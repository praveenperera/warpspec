---- MODULE Copies ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = <<1, 2>>
Next == Len(x) < 3 /\ x' = Append(x, 99000000)
Six(s) == s \o s \o s \o s \o s \o s
Inv == Len(Six(x) \o Six(x) \o Six(x) \o Six(x)) = 24 * Len(x)
====
