import random,sys,os
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 20270101); D=sys.argv[1]
base=['V','W','{1,2}','{a,b}','{}','{a,1}','S','(1..3)']
def st(d):
    if d==0 or random.random()<.2: return random.choice(base)
    k=random.randrange(11); A=lambda:st(d-1)
    return [lambda:f'({A()} \\cup {A()})',lambda:f'({A()} \\cap {A()})',lambda:f'({A()} \\ {A()})',
      lambda:f'{{e \\in {A()} : {random.choice(["TRUE","e # 1","e \\in S","e = a"])}}}',lambda:f'(SUBSET {A()})',
      lambda:f'[{A()} -> {random.choice(["{1}","BOOLEAN",A()])}]',lambda:f'({A()} \\X {A()})',lambda:f'(UNION {{{A()}, {A()}}})',
      lambda:f'DOMAIN [e \\in {A()} |-> 1]',lambda:f'{{<<e>> : e \\in {A()}}}',lambda:f'(IF x = 0 THEN {A()} ELSE {A()})'][k]()
def pred():
    s=lambda:st(random.choice([1,2,2])); el=random.choice(['a','1','2','{}','{a}','<<1,a>>','x','b'])
    return random.choice([lambda:f'{el} \\in {s()}',lambda:f'{s()} \\subseteq {s()}',lambda:f'{s()} = {s()}',lambda:f'\\E e \\in {s()} : e = {el}',
      lambda:f'\\A e \\in {s()} : e # {el}',lambda:f'Cardinality({s()}) < 9',lambda:f'IsFiniteSet({s()})',lambda:f'{el} \\notin {s()}',
      lambda:f'Len(<<{s()}>>) = 1',lambda:f'(CHOOSE e \\in {s()} : TRUE) # {el}',lambda:f'TLCEval({s()}) # {{}}'])()
for i in range(int(sys.argv[2])):
    d=f'{D}/r{i:03}'; os.mkdir(d)
    # a and b are untyped model values; V is a model value used as a set
    open(d+'/R.tla','w').write(f'''---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {{a, b}}
W == {{1, a}}
Init == x = 0
Next == x < 2 /\\ x' = x + 1 {random.choice(['','/\\ (x = 0 \\/ '+pred()+')'])}
Inv == {pred()}
====
''')
    open(d+'/R.cfg','w').write('CONSTANTS a = a\nb = b\nV = V\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n')
