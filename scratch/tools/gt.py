import sys,os,subprocess,tempfile,resource
S=os.environ['S']; B={'old':os.environ['OLD'],'base':S+'/relbase','new':S+'/'+os.environ.get('NEWB','rel7')}
def t(b,s,n=5):
    best=9e9
    for _ in range(n):
        with tempfile.TemporaryDirectory() as d:
            a=resource.getrusage(resource.RUSAGE_CHILDREN)
            subprocess.run([B[b],'gen',s,s[:-4]+'.cfg',d+'/g.rs'],capture_output=True)
            z=resource.getrusage(resource.RUSAGE_CHILDREN)
            best=min(best,z.ru_utime+z.ru_stime-a.ru_utime-a.ru_stime)
    return best
for s in sys.argv[1:]:
    r={b:t(b,s) for b in B}
    print(f"{os.path.basename(s):32} v0.4.0 {r['old']:.3f}  base {r['base']:.3f}  new {r['new']:.3f}  x{r['new']/r['base']:.2f}",flush=True)
