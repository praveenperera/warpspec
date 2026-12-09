---- MODULE Proofs ----
EXTENDS Naturals
CONSTANT S
THEOREM Thm == ASSUME NEW x \in Nat, x > 0 PROVE x + 1 > 1
<1>1. x + 1 > 0 + 1
  OBVIOUS
<1>2. x + 1 > 1
  BY <1>1
<1> QED
  BY <1>2
THEOREM \A n \in Nat : n >= 0
<1> TAKE n \in Nat
<1>1. n >= 0 OBVIOUS
<1>2. PICK m \in Nat : m = n
  OBVIOUS
<1>3. m >= 0 BY <1>1, <1>2
<1>4. SUFFICES ASSUME TRUE PROVE n >= 0
  OBVIOUS
<1>5. CASE n = 0 OBVIOUS
<1>6. DEFINE Z == 0
<1>7. Z = 0 BY DEF Z
<1> USE DEF Z
<1> HIDE <1>1
<1> QED OBVIOUS
LEMMA L1 == TRUE
USE L1
HIDE L1
====
