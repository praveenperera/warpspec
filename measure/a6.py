from load import *
n=collections.Counter()
for c in D:
    r=D[c].get(('v4','ckpt'))
    if ans(r): n[len([f for f in (r.get('files') or []) if f.startswith('ckpt')]), (r.get('ck') or {}).get('saves')]+=1
print('v4 finished ckpt runs: data dirs/saves',n.most_common(8))
n=collections.Counter()
for c in D:
    r=D[c].get(('v4','pause'))
    if r: n[r.get('first'),r['exit'] if r.get('first')==3 else '-']+=1
print('v4 pause first exit / recover exit',n.most_common(12))
lost=[c for c in D if ans(D[c].get(('v4','pause'))) and not ans(D[c]['new','pause'])]
print('lost pause',len(lost),'really paused+resumed in v4',sum(D[c]['v4','pause'].get('first')==3 for c in lost))
open('pl.tsv','w').write(''.join(f"{D[c]['new','plain']['tla']}\t{c}\n" for c in lost if D[c]['v4','pause'].get('first')==3))
