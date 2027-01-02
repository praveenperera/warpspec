import json,glob,os,collections
from load import ans,key,collections
S=os.environ['S'];W=collections.defaultdict(dict)
for f in glob.glob(S+'/m/wide.*.jsonl'):
    for l in open(f): r=json.loads(l); W[r['cfg']][r['bin'],r['mode']]=r
print(len(W))
for m in('plain','compact','cspill','slots','pause'):
    N=[c for c in W if ans(W[c].get(('new',m)))];V=[c for c in W if ans(W[c].get(('v4',m)))]
    lost=[c for c in V if c not in N]
    print(m,'new',len(N),'v4',len(V),'lost',len(lost),'of which plain new answers',sum(ans(W[c]['new','plain']) for c in lost),'gained',len([c for c in N if c not in V]))
    g=collections.Counter((W[c]['new',m].get('err'),(W[c]['new',m].get('msg') or '')[:150],W[c]['new',m]['exit']) for c in lost)
    for k,n in g.most_common(6): print('    ',n,k,[c.split('/')[-1] for c in lost if (W[c]['new',m].get('err'),(W[c]['new',m].get('msg') or '')[:150],W[c]['new',m]['exit'])==k][:4])
# compact+liveness in new
for m in('compact','cspill','pause'):
    print(m,collections.Counter((W[c].get(('new',m),{}).get('msg') or '')[:110] for c in W if not ans(W[c].get(('new',m))) and ans(W[c].get(('new','plain')))).most_common(6))
