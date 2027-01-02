import json,glob,os,collections,gzip
from load import ans,key,D
S=os.environ['S'];W=collections.defaultdict(dict)
for f in glob.glob(S+'/m/wide.*.jsonl'):
    for l in open(f): r=json.loads(l); W[r['cfg']][r['bin'],r['mode']]=r
C=collections.Counter
def g(m,a,b): return [c for c in W if ans(W[c].get((a,m))) and not ans(W[c].get((b,m)))]
for m in('compact','pause','slots'):
    print(m,'gained; what v4 said:',C((W[c]['v4',m].get('msg') or str(W[c]['v4',m]['exit']))[:90] for c in g(m,'new','v4')).most_common(6))
    print(m,'lost w/ plain new:',[(c,W[c]['new',m]['exit']) for c in g(m,'v4','new') if ans(W[c]['new','plain'])])
for m in('compact','cspill','slots','pause'):
    b=[c for c in W if ans(W[c]['new',m]) and ans(W[c]['v4',m])]
    print(m,'both answer',len(b),'key equal',sum(key(W[c]['new',m])==key(W[c]['v4',m]) for c in b),'| new',m,'vs new plain: both',len(q:=[c for c in W if ans(W[c]['new',m]) and ans(W[c]['new','plain'])]),'equal',sum(key(W[c]['new',m])==key(W[c]['new','plain']) for c in q),[c.split('/')[-1] for c in q if key(W[c]['new',m])!=key(W[c]['new','plain'])][:12])
print('engines new compact',C(W[c]['new','compact'].get('engine') for c in W if ans(W[c]['new','compact'])))
print('v4 interp+option: no data (interp mode was run without storage options)')
ol=[c for c in D if ans(D[c].get(('v4','plain'))) and not ans(D[c]['new','plain'])]; print('plain lost of 287:',[c.split('/')[-1] for c in ol])
ol=[c for c in W if ans(W[c].get(('v4','plain'))) and not ans(W[c]['new','plain'])]; print('plain lost of 860:',[(c.split('/')[-1],W[c]['new','plain']['exit']) for c in ol])
# free-text-free table
o=gzip.GzipFile(S+'/results.tsv.gz','wb',mtime=0); n=0
o.write(b'set\tcfg\tbinary\tmode\texit\tresult\tgenerated\tdistinct\tdepth\ttrace_len\tengine\terror_kind\tpeak_rss_mib\n')
for s,X in(('declined',D),('rest',W)):
    for c in sorted(X):
        for (b,m),r in sorted(X[c].items()):
            o.write(('\t'.join(str(r.get(k)) if r.get(k) is not None else '' for k in ())+ '\t'.join([s,c,{'new':'base','v4':'v0.4.0'}[b],m]+[str(r.get(k)) if r.get(k) is not None else '' for k in('exit','result','gen','dist','depth','tl','engine','err','rss')])+'\n').encode()); n+=1
o.close(); print(n,os.path.getsize(S+'/results.tsv.gz'))
L=open(S+'/lost.tsv','w'); L.write('cfg\toption\tcompiler_outcome\tcompiler_reason\tbase_plain_answers\tplain_equals_v040\n')
for m in('compact64','compact','spill','cspill','autoram','ckpt','pause','slots'):
    for c in sorted(D):
        if ans(D[c].get(('v4',m))) and not ans(D[c]['new',m]):
            j=(D[c].get(('new','jit')) or {}); k=j.get('comp') or {}
            L.write('\t'.join([c,m,str(k.get('outcome') or k.get('status') or ''),str(k.get('reason') or k.get('cause') or ''),str(ans(D[c]['new','plain'])),str(key(D[c]['new','plain'])==key(D[c]['v4',m]))])+'\n')
L.close()
