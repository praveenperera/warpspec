---- MODULE InternActionRecKey ----
\* A packed record updated by EXCEPT with an arena-held key: a valid string key updates the
\* field on both JIT and rustc, while an untyped model value key stops with TLC's exit 75
EXTENDS Naturals, Sequences
CONSTANT mv
VARIABLES msgs, r
InitBad == /\ msgs = {<<mv, 1>>, <<mv, 2, 3>>}
           /\ r = [a |-> 0, b |-> 0]
InitGood == /\ msgs = {<<"a", 1>>, <<"b", 2, 3>>}
            /\ r = [a |-> 0, b |-> 0]
Next == \E m \in msgs :
          /\ Len(m) < 5
          /\ r' = [r EXCEPT ![m[1]] = (@ + 1) % 3]
          /\ msgs' = (msgs \ {m}) \cup {Append(m, r.a + r.b)}
====
