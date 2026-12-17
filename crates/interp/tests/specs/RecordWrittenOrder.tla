---- MODULE RecordWrittenOrder ----
\* A record literal prints in its written field order until TLC normalizes it: TLC's
\* output (tla2tools 2026.11.28) line for line, through comparisons, sets, EXCEPT and @@
EXTENDS Integers, Sequences, TLC
VARIABLE x
ASSUME PrintT(ToString({[b |-> 1, a |-> 2], [b |-> 2, a |-> 1]}))
ASSUME LET r == [b |-> 1, a |-> 2] IN PrintT(r = [a |-> 2, b |-> 1]) /\ PrintT(ToString(r))
ASSUME LET r == [b |-> 1, a |-> 2] IN PrintT(ToString(r)) /\ PrintT(r \in {r}) /\ PrintT(ToString(r))
ASSUME LET f == [i \in {1,2} |-> [b |-> i, a |-> 2]] IN PrintT(f[1] = f[2]) /\ PrintT(ToString(f))
ASSUME LET s == <<[b |-> 1, a |-> 2]>> IN PrintT(s[1].a) /\ PrintT(ToString(s)) /\ PrintT(ToString(s[1]))
ASSUME LET r == [b |-> 1, a |-> 2] IN PrintT(ToString([r EXCEPT !.a = 5])) /\ PrintT(ToString(r @@ [c |-> 3]))
ASSUME PrintT(ToString(CHOOSE r \in {[b |-> 1, a |-> 2]} : TRUE))
ASSUME PrintT(ToString([[b |-> 1, a |-> 2] EXCEPT !.a = 5].b))
Init == x = [b |-> 1, a |-> 2]
Next == x' = [x EXCEPT !.b = 7]
Inv == PrintT(ToString(x)) /\ PrintT(ToString([b |-> x.b, a |-> 0]))
====
