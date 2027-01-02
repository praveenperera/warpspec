import os
D=os.path.dirname(os.path.abspath(__file__))
def m(n,vars_,init,nxt,inv,cfg='',defs=''):
    open(f'{D}/{n}.tla','w').write(f"---- MODULE {n} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE {vars_}\n{defs}\nInit == {init}\nNext ==\n  {nxt}\nInv == {inv}\n====\n")
    open(f'{D}/{n}.cfg','w').write(f"INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg}")
for k in (257,1000,3000,4096,5000):
    m(f'Big{k}','x',f'x = 1..{k}',"\\E j \\in 1..3 : x' = x \\ {j}",f'{k} \\in x')
    m(f'BigUn{k}','x',f'x = {{1}}',f"\\E j \\in 1..3 : x' = x \\cup {{j, {k} + j}}",f'1 \\in x')
m('Fn4','x','x = [k \\in 1..4 |-> 1..900]',"\\E j \\in 1..2, k \\in 1..4 : x' = [x EXCEPT ![k] = @ \\ {j}]",'\\A k \\in 1..4 : 9 \\in x[k]')
m('Fn20','x','x = [k \\in 1..20 |-> 1..300]',"\\E j \\in 1..2, k \\in {1, 20} : x' = [x EXCEPT ![k] = @ \\ {j}]",'\\A k \\in 1..20 : 9 \\in x[k]')
m('FnSeqs','x','x = [k \\in 1..20 |-> {<<>>}]',"\\E k \\in {1, 20}, c \\in 1..3 : \\E s \\in x[k] : Len(s) < 2 /\\ x' = [x EXCEPT ![k] = (@ \\ {s}) \\cup {Append(s, c)}]",'\\A k \\in 1..20 : x[k] \\in SUBSET Seq(1..3) /\\ \\A s \\in x[k] : Len(s) < 3')
m('FnCard','x','x = [k \\in 1..30 |-> {}]',"\\E k \\in {1, 30}, c \\in 1..2 : Cardinality(x[k]) < 2 /\\ x' = [x EXCEPT ![k] = @ \\cup {<<c, c * 1000>>}]",'\\A k \\in 1..30 : Cardinality(x[k]) <= 2')
m('FnPieces','x','x = [k \\in 1..20 |-> {{<<0, 0>>, <<0, 1>>}, {<<2, 2>>}}]',"\\E k \\in {1, 20} : \\E p \\in x[k] : x' = [x EXCEPT ![k] = (@ \\ {p}) \\cup {{<<(c[1] + 1) % 4, c[2]>> : c \\in p}}]",'\\A k \\in 1..20 : x[k] \\in SUBSET SUBSET ((0..3) \\X (0..3))')
m('SetPairs','x','x = (1..60) \\X (1..60)',"\\E j \\in 1..3 : x' = x \\ {<<j, j>>}",'<<9, 9>> \\in x')
m('FnBag','x','x = [k \\in 1..20 |-> {k * 100}]',"\\E k \\in {1, 20} : x[k] # {} /\\ x' = [x EXCEPT ![k] = {}]",'\\A k \\in 1..20 : Cardinality(x[k]) < 2')

m('Two','x, y','x = 1..300 /\\ y = {}',"\\E j \\in x : j < 4 /\\ x' = x \\ {j} /\\ y' = y \\cup {j * 1000}",'x \\cap y = {}')
m('Ops','x, y','x = 1..300 /\\ y = 100..400',"\\/ \\E j \\in 1..2 : x' = x \\ {j} /\\ y' = y \\cup {j}\n  \\/ x' = x \\cap y /\\ y' = y \\ x\n  \\/ x' = x \\cup y /\\ y' = {n \\in y : n % 2 = 0}",'x \\subseteq 1..400 /\\ Cardinality(y) < 302')
m('InSets','x','x = {1..300}',"\\E j \\in 1..2, s \\in x : x' = x \\cup {s \\ {j}}",'\\A s \\in x : 9 \\in s')
m('Key','x','x = [s \\in {1..300, 2..299} |-> 0]',"\\E s \\in DOMAIN x : x[s] < 2 /\\ x' = [x EXCEPT ![s] = @ + 1]",'x[1..300] < 3')
m('RecS','x','x = [a |-> 1..300, b |-> <<1..200, 5>>]',"\\E j \\in 1..2 : \\/ x' = [x EXCEPT !.a = @ \\ {j}]\n    \\/ x' = [x EXCEPT !.b[1] = @ \\ {j}]",'9 \\in x.a')
m('NegB','x','x = {0 - 200, 0, 150}',"\\E j \\in {0 - 200, 0 - 3, 150, 99} : x' = (x \\ {j}) \\cup {0 - j}",'Cardinality(x) < 5')
m('VBad','x','x = 1..300',"\\E j \\in 1..3 : x' = x \\ {j}",'1 \\in x \\/ 2 \\in x')
