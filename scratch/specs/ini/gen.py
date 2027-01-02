import os
D=os.path.dirname(os.path.abspath(__file__))
def m(n,vars_,init,nxt,inv):
    open(f'{D}/{n}.tla','w').write(f"---- MODULE {n} ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE {vars_}\nInit == {init}\nNext ==\n  {nxt}\nInv == {inv}\n====\n")
    open(f'{D}/{n}.cfg','w').write("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
T='TRUE'
# initial sequence past the guessed length, still growing
m('SeqInit','q','q = [i \\in 1..90 |-> i % 3]',"Len(q) < 93 /\\ q' = Append(q, 1)",'Len(q) < 94')
m('SeqInitRec','q','q = [a |-> [i \\in 1..90 |-> i % 3]]',"Len(q.a) < 93 /\\ q' = [q EXCEPT !.a = Append(@, 1)]",'Len(q.a) < 94')
# initial set past the guessed size, over pairs of an open kind
m('SetInit','s, k','s = {<<i, i * 7>> : i \\in 1..40} /\\ k = 0',"k < 3 /\\ k' = k + 1 /\\ s' = s \\cup {<<k, 0 - k>>}",'Cardinality(s) < 50')
# initial integer past the guessed room
m('IntInit','n','n = 100000',"n < 100003 /\\ n' = n + 1",'n > 0')
m('IntInits','n','n \\in {1, 100000}',"n % 10 < 5 /\\ n' = n + 1",'n > 0')
# sparse range: many members out of 0..4095
m('Wide4k','s, k','s = {} /\\ k = 0',"k < 3 /\\ k' = k + 1 /\\ s' = s \\cup {i * 37 % 4096 : i \\in (k * 40)..(k * 40 + 39)}",'Cardinality(s) < 130')
m('Wide4kFn','f, k','f = [i \\in 1..20 |-> {}] /\\ k = 0',"k < 12 /\\ k' = k + 1 /\\ f' = [f EXCEPT ![k + 1] = @ \\cup {k * 300, 7}]",'Cardinality(f[1]) < 4')
m('Init20Of4k','s','s = {i * 200 : i \\in 0..19}',"\\E j \\in 1..3 : s' = s \\cup {j}",'Cardinality(s) < 24')
