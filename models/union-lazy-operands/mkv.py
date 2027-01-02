Vs={'cup':r'W \cup C','cupr':r'C \cup W','minus':r'W \ C','cap':r'W \cap w','pow':r'(SUBSET C) \cup W','ecup':r'(C \ C) \cup W'}
Ts={'sub':r'{2} \subseteq V','lsub':r'V \subseteq {1,2,3}','lsubs':r'V \subseteq SUBSET {1,2,3}','capl':r'(V \cap {2}) = {2}','capr':r'({2} \cap V) = {2}','minr':r'({2} \ V) = {}','minl':r'(V \ {2}) = {}',
'cupin':r'2 \in (V \cup {7})','card':r'Cardinality(V) < 9','fin':r'IsFiniteSet(V)','filt':r'2 \in {e \in V : TRUE}','map':r'2 \in {e : e \in V}','ex':r'\E e \in V : e = 2','all':r'\A e \in V : e < 9','choose':r'(CHOOSE e \in V : TRUE) \in {1,2,3}',
'fun':r'2 \in DOMAIN [e \in V |-> 1]','tup':r'Len(<<V>>) = 1','inset':r'V \in {{2}, {1,2}}','bigu':r'2 \in UNION {V}','bigu2':r'2 \in UNION {V, {3}}','powin':r'{2} \in SUBSET V','eq':r'V = {1,2}','ne':r'V # {1,2}','arg':r'Id(V) \subseteq {1,2,3}','argm':r'Mem(V)','prod':r'<<2,2>> \in (V \X {2})','fset':r'[i \in {1} |-> 2] \in [{1} -> V]','rec':r'[a |-> 2] \in [a: V]','seq':r'<<2>> \in Seq(V)','iff':r'2 \in (IF k = 5 THEN {2} ELSE V)','empty':r'V = {}','capv':r'2 \in (V \cap V)','minv':r'2 \in ({2,3} \ V)','sv':r'(V \cap {2}) \subseteq V'}
import os
Ts.update(app=r'[e \in V |-> 1][2] = 1',exin=r'\E e \in {2} : e \in V',lets=r'LET S == V IN 2 \in S /\ 2 \in S',neg=r'~(2 \in V)',subsub=r'{{2}} \subseteq SUBSET V')
for v,ve in Vs.items():
  for s in ('inv','nxt'):
    for t,te in list(Ts.items())+([('asg',None),('mem',None),('exa',None)] if s=='nxt' else []):
      if s=='nxt' and t in ('inset','ne','eq','empty','minl','rec','fset','prod','seq','fin','bigu2','subsub','neg','lsubs','capr','minv','cupin'): continue
      d=f'v/{s}-{v}-{t}'; os.makedirs(d)
      inv='T => k # 1' if s=='inv' else 'k # 2'
      y="y' = y"; g='TRUE'
      if t=='asg': y="y' = V"
      elif t=='mem': y=r"y' \in V"
      elif t=='exa': y=r"\E e \in V : y' = e"
      elif s=='nxt': g='T'
      yi = '{2}' if t=='asg' else '2'
      open(d+'/Fuzz.tla','w').write(f'''---- MODULE Fuzz ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT None
VARIABLES x, k, w, y
C == {{2}}
W == CASE x = 0 -> None [] x = 1 -> {{1, 2}} [] OTHER -> {{3}}
V == {ve}
Id(S) == S
Mem(S) == 2 \\in S
T == {te or 'TRUE'}
Init == x = 1 /\\ k = 0 /\\ w = {{1, 2}} /\\ y = {yi}
Next == {g} /\\ k < 2 /\\ k' = k + 1 /\\ x' \\in 0..2 /\\ w' = (CASE x' = 0 -> None [] x' = 1 -> {{1, 2}} [] OTHER -> {{3}}) /\\ {y}
Inv == {inv}
====
''')
      open(d+'/Fuzz.cfg','w').write("INIT Init\nNEXT Next\nCONSTANT None = None\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
