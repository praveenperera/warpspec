---- MODULE LetChain ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET D0 == x = 0
           D1 == D0 \/ D0
           D2 == D1 \/ D1
           D3 == D2 \/ D2
           D4 == D3 \/ D3
           D5 == D4 \/ D4
           D6 == D5 \/ D5
           D7 == D6 \/ D6
           D8 == D7 \/ D7
           D9 == D8 \/ D8
           D10 == D9 \/ D9
           D11 == D10 \/ D10
           D12 == D11 \/ D11
           D13 == D12 \/ D12
           D14 == D13 \/ D13
           D15 == D14 \/ D14
           D16 == D15 \/ D15
           D17 == D16 \/ D16
           D18 == D17 \/ D17
           D19 == D18 \/ D18
           D20 == D19 \/ D19
           D21 == D20 \/ D20
           D22 == D21 \/ D21
           D23 == D22 \/ D22
           D24 == D23 \/ D23
           D25 == D24 \/ D24
           D26 == D25 \/ D25
           D27 == D26 \/ D26
           D28 == D27 \/ D27
           D29 == D28 \/ D28
           D30 == D29 \/ D29
       IN D30
Prop == LET E0 == x = 0
            E1 == E0 \/ E0
            E2 == E1 \/ E1
            E3 == E2 \/ E2
            E4 == E3 \/ E3
            E5 == E4 \/ E4
            E6 == E5 \/ E5
            E7 == E6 \/ E6
            E8 == E7 \/ E7
            E9 == E8 \/ E8
            E10 == E9 \/ E9
            E11 == E10 \/ E10
            E12 == E11 \/ E11
            E13 == E12 \/ E12
            E14 == E13 \/ E13
            E15 == E14 \/ E14
            E16 == E15 \/ E15
            E17 == E16 \/ E16
            E18 == E17 \/ E17
            E19 == E18 \/ E18
            E20 == E19 \/ E19
            E21 == E20 \/ E20
            E22 == E21 \/ E21
            E23 == E22 \/ E22
            E24 == E23 \/ E23
            E25 == E24 \/ E24
            E26 == E25 \/ E25
            E27 == E26 \/ E26
            E28 == E27 \/ E27
            E29 == E28 \/ E28
            E30 == E29 \/ E29
        IN <>E30
====
