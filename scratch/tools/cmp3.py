import json,sys
S='/tmp/claude-0/s/506028366276/scratchpad'
A,B=sys.argv[1:3]
a=json.load(open(f'{S}/size.{A}.json')); b=json.load(open(f'{S}/size.{B}.json'))
n=[s for s in a if s in b and a[s][1] and b[s][1]]
w=sorted(((b[s][1]-a[s][1],a[s][1],b[s][1],s) for s in n if b[s][1]!=a[s][1]),reverse=True)
print('both',len(n),A,sum(a[s][1] for s in n),B,sum(b[s][1] for s in n),'wider',sum(x[0]>0 for x in w),'narrower',sum(x[0]<0 for x in w))
for x in w:
    if x[0]>0 or len(sys.argv)>3: print(*x)
for s in a:
    if bool(a[s][1])!=bool(b.get(s,[0,0])[1]) and len(sys.argv)>3: print('only',A if a[s][1] else B,s,(b if a[s][1] else a).get(s,['?'])[0][-120:])
