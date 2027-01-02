import json,glob,os,collections
S=os.environ['S'];R=collections.defaultdict(dict)
for f in glob.glob(S+'/m/tf.?.jsonl'):
    for l in open(f): r=json.loads(l); R[r['cfg']][r['bin']]=r['r']
print(len(R))
k=lambda r:(r['exit'],r.get('gen'),r.get('dist'),r.get('depth'),r.get('tl'))
A=lambda r:r and r['exit'] not in(1,3,'timeout')
for m in('plain','checkpoint','pause','recover'):
    n=[c for c in R if A(R[c]['new'].get(m))];v=[c for c in R if A(R[c]['v4'].get(m))]
    lost=[c for c in v if c not in n]; eq=[c for c in lost if A(R[c]['new']['plain']) and k(R[c]['new']['plain'])==k(R[c]['v4'][m])]
    print(m,'new',len(n),'v4',len(v),'lost',len(lost),'tlc-plain of new equals',len(eq),'v4 exits',collections.Counter(R[c]['v4'][m]['exit'] for c in R if m in R[c]['v4']).most_common(6),'new',collections.Counter(R[c]['new'][m]['exit'] for c in R if m in R[c]['new']).most_common(6))
print(collections.Counter(R[c]['v4']['checkpoint'].get('tail','')[-120:] for c in R if R[c]['v4']['checkpoint']['exit']==1).most_common(5))
