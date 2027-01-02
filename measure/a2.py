from load import *
import statistics as st
for m in ['compact64','compact','spill','cspill','frontier','slots','autoram','ckpt','pause','interp']:
    print('==',m)
    for b in ('new','v4'):
        c=collections.Counter((r.get('err'),r.get('msg','')[:110]) for c in D for r in [D[c].get((b,m))] if r and not ans(r))
        print(' ',b,sum(c.values())); [print('     ',n,k) for k,n in c.most_common(7)]
for b in('new','v4'):
  for m in ['plain','jit','compact64','spill','interp','ckpt']:
    x=sorted(D[c][b,m]['rss'] for c in D if ans(D[c].get((b,m))) and 'rss' in D[c][b,m]); 
    if x: print(b,m,'rss MiB median',st.median(x),'p95',x[int(.95*len(x))],'max',x[-1])
