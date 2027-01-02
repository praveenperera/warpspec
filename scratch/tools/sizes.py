# the state layout `gen` gives each corpus model. Usage: sizes.py OUT BIN JOBS
import json,subprocess,sys,glob,os,re,hashlib,tempfile,time,concurrent.futures as cf
out,bin_,jobs=sys.argv[1:4]
specs=sorted(s for s in glob.glob('specs/regress/*.tla')+glob.glob('tests/specs/*.tla')+glob.glob('specs/*/MC*.tla')+glob.glob('corpus/examples/specifications/*/*.tla') if os.path.exists(s[:-4]+'.cfg'))
def go(s):
    t=time.time()
    with tempfile.TemporaryDirectory() as d:
        o=d+'/g.rs'
        try: r=subprocess.run([bin_,'gen',s,s[:-4]+'.cfg',o],capture_output=True,text=True,timeout=40)
        except subprocess.TimeoutExpired: return s,['timeout',None,None,40]
        if r.returncode or not os.path.exists(o): return s,['exit %d '%r.returncode+(r.stderr or r.stdout)[-160:],None,None,time.time()-t]
        x=open(o).read()
        w=re.search(r'State = \[u64; (\d+)\]',x) or re.search(r'fn successors<S: Sink>\(s: &\[u64; (\d+)\]',x)
        w=w or re.search(r': (\d+) words,',r.stdout+r.stderr)
        lay=''.join(l for l in x.splitlines() if 'vars: vec![Var' in l)
        return s,['ok',int(w.group(1)) if w else None,hashlib.md5(lay.encode()).hexdigest(),time.time()-t,len(x)]
with cf.ThreadPoolExecutor(int(jobs)) as p: res=dict(p.map(go,specs))
json.dump(res,open(out,'w'),indent=0); print(len(res),sum(r[0]=='ok' for r in res.values()))
