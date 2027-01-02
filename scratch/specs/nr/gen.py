import os
D=os.path.dirname(os.path.abspath(__file__))
F={}
def m(n,vars_,init,nxt,inv,cfg='',defs='',inv2=True):
    F[n]=(f"""---- MODULE {n} ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE {vars_}
{defs}
Init == {init}
Next ==
  {nxt}
Inv == {inv}
====
""",f"CONSTANT P = {{p1, p2}}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg}")
A='[i \\in 1..2700 |-> i]'
m('Ends','x','x = '+A,"\\E j \\in {1, 1350, 2700} : x' = [x EXCEPT ![j] = 1]",'Len(x) = 2700')
m('Zero','x','x = [i \\in 0..2699 |-> i]',"\\E j \\in 1..3 : x' = [x EXCEPT ![j] = 1]",'x[5] = 5')
m('ZeroEnds','x','x = [i \\in 0..2699 |-> i]',"\\E j \\in {0, 1350, 2699} : x' = [x EXCEPT ![j] = 1]",'x[5] = 5')
m('InRec','x','x = [a |-> '+A+', b |-> 0]',"\\/ \\E j \\in 1..3 : x' = [x EXCEPT !.a[j] = 1]\n  \\/ x.b < 2 /\\ x' = [x EXCEPT !.b = @ + 1]",'Len(x.a) = 2700')
m('InTup','x','x = <<0, '+A+'>>',"\\/ \\E j \\in 1..3 : x' = [x EXCEPT ![2][j] = 1]\n  \\/ x[1] < 2 /\\ x' = [x EXCEPT ![1] = @ + 1]",'Len(x[2]) = 2700')
m('InFun','x','x = [k \\in 1..3 |-> [i \\in 1..900 |-> i]]',"\\E j \\in 1..2, k \\in 1..3 : x' = [x EXCEPT ![k][j] = 1]",'Len(x[2]) = 900')
m('InFun0','x','x = [k \\in P |-> [i \\in 1..1350 |-> i]]',"\\E j \\in 1..2, k \\in P : x' = [x EXCEPT ![k][j] = 1]",'\\A k \\in P : Len(x[k]) = 1350')
m('Pairs','x','x = [i \\in 1..600 |-> <<IF i = 1 THEN 2000000000 ELSE i * 3000000, i % 2 = 0>>]',"\\E j \\in {1, 300, 600} : x' = [x EXCEPT ![j] = <<@[1] - 1000000, ~@[2]>>] /\\ x[j][1] > 1799000000",'Len(x) = 600')
m('Viol','x','x = '+A,"\\E j \\in 1..3 : x' = [x EXCEPT ![j] = 1]",'x[2] = 2 \\/ x[3] = 3')
m('Plus','x','x = '+A,"\\E j \\in {2, 2047, 2700} : x[j] < 2703 /\\ x[j] # 5 /\\ (j = 2047 => x[j] < 2050) /\\ x' = [x EXCEPT ![j] = @ + 1]",'Len(x) = 2700')
m('PlusC','x','x = '+A,"\\E j \\in {2, 2047, 2700} : x' = [x EXCEPT ![j] = @ + 1]",'Len(x) = 2700','CONSTRAINT Con\n','Con == x[2] < 5 /\\ x[2047] < 2050 /\\ x[2700] < 2702')
m('Strs','x','x = [i \\in 1..2700 |-> IF i % 2 = 0 THEN i ELSE 0]',"\\E j \\in 1..4 : x' = [x EXCEPT ![j] = 7]",'Len(x) = 2700')
m('TwoB','x','x = [i \\in 1..60, j \\in 1..45 |-> i * j]',"\\E j \\in 1..3 : x' = [x EXCEPT ![j, 1] = 1]",'x[4, 4] = 16')
m('Down','x','x = [i \\in 1..2700 |-> 2701 - i]',"\\E j \\in 2698..2700 : x' = [x EXCEPT ![j] = 1]",'Len(x) = 2700')
m('Flip','x','x = '+A,"x' = [i \\in 1..2700 |-> x[2701 - i]]",'Len(x) = 2700')
m('SymKeys','x','x = [k \\in P |-> [i \\in 1..1350 |-> i]]',"\\E j \\in 1..2, k \\in P : x' = [x EXCEPT ![k][j] = 1]",'\\A k \\in P : Len(x[k]) = 1350','SYMMETRY Perms\n','Perms == Permutations(P)')
m('SymPair','x','x = [k \\in P \\X (1..1350) |-> k[2]]',"\\E j \\in 1..2, k \\in P : x' = [x EXCEPT ![k, j] = 1]",'\\A k \\in P : x[k, 7] = 7','SYMMETRY Perms\n','Perms == Permutations(P)')
m('Viewed','x, n','x = '+A+' /\\ n = 0',"\\/ \\E j \\in 1..3 : x' = [x EXCEPT ![j] = 1] /\\ n' = n\n  \\/ n < 3 /\\ n' = n + 1 /\\ x' = x",'Len(x) = 2700','VIEW Vw\n','Vw == <<x[1], x[2], x[3]>>')
m('ViewAll','x, n','x = '+A+' /\\ n = 0',"\\/ \\E j \\in 1..3 : x' = [x EXCEPT ![j] = 1] /\\ n' = n\n  \\/ n < 3 /\\ n' = n + 1 /\\ x' = x",'Len(x) = 2700','VIEW Vw\n','Vw == x')
m('Sets','x','x = [i \\in 1..600 |-> {i, i + 40}]',"\\E j \\in 1..3 : x' = [x EXCEPT ![j] = @ \\cup {1}]",'Cardinality(x[9]) = 2')
m('Lens','x','x = [i \\in 1..300 |-> IF i < 4 THEN <<1, 2, 3, 4, 5, 6, 7, 8>> ELSE <<i>>]',"\\E j \\in {2, 9} : Len(x[j]) < 9 /\\ x' = [x EXCEPT ![j] = Append(@, 300)]",'Len(x) = 300')
m('Bad','x','x = '+A,"\\E j \\in 1..3 : x' = [x EXCEPT ![j] = x[2699 + j]]",'Len(x) = 2700')
for n,(t,c) in F.items():
    open(f'{D}/{n}.tla','w').write(t); open(f'{D}/{n}.cfg','w').write(c)
