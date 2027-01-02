from load import *
modes=['plain','compact64','compact','spill','cspill','frontier','slots','autoram','ckpt','pause','interp']
print(len(D))
base=[c for c in D if ans(D[c].get(('new','plain')))]
print('new plain answers',len(base),' v4 plain answers',sum(ans(D[c].get(('v4','plain'))) for c in D))
same=[c for c in base if ans(D[c].get(('v4','plain'))) and key(D[c]['new','plain'],1)==key(D[c]['v4','plain'],1)]
print('plain same as v4 full',len(same),'by key',sum(ans(D[c].get(('v4','plain'))) and key(D[c]['new','plain'])==key(D[c]['v4','plain']) for c in base))
print('%-10s %6s %6s %8s %8s %8s'%('mode','newAns','v4Ans','LOST','v4engine','lost&same'))
for m in modes:
    n=[c for c in D if ans(D[c].get(('new',m)))]; v=[c for c in D if ans(D[c].get(('v4',m)))]
    lost=[c for c in v if c not in n]
    l2=[c for c in lost if c in base and key(D[c]['new','plain'])==key(D[c]['v4',m])]
    print('%-10s %6d %6d %8d %8s %8d'%(m,len(n),len(v),len(lost),dict(collections.Counter(D[c]['v4',m]['engine'] for c in v)),len(l2)))
