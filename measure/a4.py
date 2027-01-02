from load import *
# TLC against the interpreter's plain answer on the lost rows
lost=set()
for m in ['compact64','compact','spill','cspill','autoram','ckpt','pause']: lost|={c for c in D if ans(D[c].get(('v4',m))) and not ans(D[c][('new',m)])}
n=collections.Counter(); bad=[]
for c in sorted(lost):
    p=D[c]['new','plain']; t=TL.get(c)
    if not t: n['noTLC']+=1; continue
    if not ans(p): n['no plain answer']+=1; bad.append((c,'NOPLAIN',t)); continue
    g=p['gen'] if p['gen'] is not None else p['sgen']; d=p['dist'] if p['dist'] is not None else p['sdist']
    ok=t['exit']==p['exit'] and (p['depth'] is None or t['depth']==p['depth']) and (g is None or (t['gen'],t['dist'])==(g,d))
    n['agree' if ok else 'differ']+=1
    if not ok: bad.append((c,(p['exit'],g,d,p['depth'],p['tl']),(t['exit'],t.get('gen'),t.get('dist'),t.get('depth'),t.get('tl')),t.get('viol')))
print(len(lost),n); [print(str(b)[:330]) for b in bad]
