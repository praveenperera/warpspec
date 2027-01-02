# extra uses that list or keep a set made from a value that is no set
import os
Vs={'w':'W','cup':r'W \cup C','minus':r'W \ C','filt':r'{e \in W : e < 9}','if':r'IF x = 9 THEN {1} ELSE W \cup C','case':r'CASE x = 9 -> {1} [] x = 0 -> W \cup C [] OTHER -> C','ucap':r'(W \cup C) \cup {7}'}
Ts={'mem':r'2 \in V','memd':r'2 \in D','memdc':r'2 \in (D \cup C)','sub':r'C \subseteq V','lsub':r'V \subseteq 1..9','capl':r'(V \cap C) = C','minr':r'(C \ V) = {}','fold':r'FoldSet(LAMBDA a, b : a + b, 0, V) < 99','tlce':r'TLCEval(V) \subseteq 1..9','fn':r'[e \in V |-> 1][2] = 1','fntup':r'Len(<<[e \in V |-> 1]>>) = 1','dom':r'2 \in DOMAIN [e \in V |-> 1]','prodt':r'Len(<<V \X C>>) = 1','powt':r'Len(<<SUBSET V>>) = 1','fst':r'Len(<<[C -> V]>>) = 1','filtt':r'Len(<<{e \in V : TRUE}>>) = 1','ex':r'\E e \in V : e = 2','card':r'Cardinality(V) < 9','unit':r'Len(<<UNION {V, C}>>) = 1','choice':r'2 \in (IF k = 7 THEN Nat ELSE V)','casein':r'2 \in (CASE k = 7 -> Nat [] k # 7 -> V)','capcap':r'2 \in (V \cap (W \cup C))','bothc':r'(V \cap (W \cup C)) \subseteq 1..9','seq':r'Len(<<V, V>>) = 2'}
for v,ve in Vs.items():
  for s in ('a','b'):
    for t,te in Ts.items():
      d=f'x/{s}-{v}-{t}'; os.makedirs(d)
      init='x = 1' if s=='a' else r'x \in 0..2'
      open(d+'/Fuzz.tla','w').write(f'''---- MODULE Fuzz ----
EXTENDS Integers, Sequences, FiniteSets, TLC, FiniteSetsExt
CONSTANT None
VARIABLES x, k, w
C == {{2}}
W == CASE x = 0 -> None [] x = 1 -> {{1, 2}} [] OTHER -> {{2, 3}}
V == {ve}
D == IF k = 7 THEN Nat ELSE V
T == {te}
Init == {init} /\\ k = 0 /\\ w = CASE x = 0 -> None [] x = 1 -> {{1, 2}} [] OTHER -> {{2, 3}}
Next == k < 2 /\\ k' = k + 1 /\\ x' \\in 0..2 /\\ w' = CASE x' = 0 -> None [] x' = 1 -> {{1, 2}} [] OTHER -> {{2, 3}}
Inv == T => k # {1 if s=='b' else 2}
====
''')
      open(d+'/Fuzz.cfg','w').write("INIT Init\nNEXT Next\nCONSTANT None = None\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
