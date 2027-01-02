import json,collections,sys,glob,re
S='/tmp/claude-0/s/291542155446/scratchpad/res/'
def load(*fs):
    R={}
    for f in fs:
        for l in open(f):
            r=json.loads(l); R[r.get('mode'),r['tla'],r['cfg']]=dict(r)
    return R
new=load(S+'new.jsonl'); v4={}
for l in open(S+'v4.jsonl'):
    r=json.loads(l); (new if r['bin']=='new' else v4)[r['mode'],r['tla'],r['cfg']]=r
T=load(*glob.glob(S+'tlc.*.jsonl'))
def key(r): return (r['exit'],r.get('gen') if r.get('gen') is not None else r.get('sgen'),r.get('dist') if r.get('dist') is not None else r.get('sdist'))
def tr(r): return [{k:re.sub(r'\s+','',v or '') for k,v in (s[1] or {}).items()} for s in r.get('tr') or []]
modes=['compact64','compact','cspill','spill','autoram','slots','frontier','plain']
for m in modes:
    n=collections.Counter(); ex=collections.defaultdict(list)
    for (mm,t,c),r in new.items():
        if mm!=m: continue
        o=v4.get((m,t,c)); x=T.get((None,t,c)); name=c.split('/')[-1][:-4]
        ans=r['exit']!=1 and r['exit']!='timeout'
        if o:
            oa=o['exit'] not in(1,'timeout')
            if oa and not ans: n['LOST']+=1; ex['LOST'].append((name,o['exit'],o.get('engine'),r.get('err'),(r.get('msg') or '')[:110]))
            elif ans and not oa: n['gained']+=1
            elif ans and key(o)!=key(r): n['v4differs']+=1; ex['v4differs'].append((name,key(o),key(r),x and key(x)))
            elif ans: n['v4same']+=1
            else: n['neither']+=1
        if x and ans:
            kx,kr=key(x),key(r)
            if kx[0]=='timeout': n['tlc timeout']+=1; continue
            if kx==kr or (kx[0]==kr[0] and kx[1] is None): 
                n['tlc same']+=1
                if r['exit'] in(12,11,13) :
                    a,b=tr(r),tr(x)
                    if r['exit']==13 and not a: n['lasso']+=1
                    elif a==b: n['trace same']+=1
                    else: n['trace differs']+=1; ex['trace differs'].append((name,len(a),len(b)))
            else: n['tlc DIFF']+=1; ex['tlc DIFF'].append((name,kx,kr))
    print('==',m,dict(n))
    for k in sys.argv[1:]:
        for e in ex[k]: print('   ',k,e)
