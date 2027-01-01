---- MODULE MaskWidths ----
EXTENDS Naturals, FiniteSets
VARIABLES a, b, c, p, q, r
Init == /\ a = 1..63 /\ b = 1..64 /\ c = 1..65
        /\ p = (1..7) \X (1..9) /\ q = (1..8) \X (1..8) /\ r = (1..5) \X (1..13)
Next == /\ a' = a \ {63}
        /\ b' = b \ {64}
        /\ c' = c \ {65}
        /\ p' = p \ {<<7, 9>>}
        /\ q' = q \ {<<8, 8>>}
        /\ r' = r \ {<<5, 13>>}
TypeOK == /\ a \subseteq 1..63 /\ b \subseteq 1..64 /\ c \subseteq 1..65
          /\ p \subseteq ((1..7) \X (1..9))
          /\ q \subseteq ((1..8) \X (1..8))
          /\ r \subseteq ((1..5) \X (1..13))
High == /\ Cardinality(a) = Cardinality(p)
        /\ Cardinality(b) = Cardinality(q)
        /\ Cardinality(c) = Cardinality(r)
====
