import json,glob,collections,os
S=os.environ['S']
D=collections.defaultdict(dict)
for f in glob.glob(S+'/m/main.*.jsonl'):
    for l in open(f):
        r=json.loads(l); D[r['cfg']][r['bin'],r['mode']]=r
for f in glob.glob(S+'/m/jit.[0-3].jsonl'):
    for l in open(f):
        r=json.loads(l)
        if r['cfg'] in D: D[r['cfg']]['new','jit']=r
TL={}
for f in glob.glob(S+'/m/tlc.[0-3].jsonl'):
    for l in open(f): r=json.loads(l); TL[r['cfg']]=r
ANS=('ok','violation','deadlock','error')
def ans(r): return r is not None and r.get('result') in ANS
def key(r,full=False): 
    k=(r['exit'],r.get('result'),r.get('gen'),r.get('dist'),r.get('depth'),json.dumps(r.get('vt')),r.get('tl'))
    return k+((r.get('th'),r.get('lh'),r.get('ph')) if full else ())
