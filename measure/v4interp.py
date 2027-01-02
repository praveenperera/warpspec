import subprocess,json,os,collections,concurrent.futures as cf,sys,shutil,tempfile
S=os.environ['S'];R='/home/user/warpspec/'
rows=[l.split('\t')[:2] for l in open(S+'/report/measure/decl.tsv')]
rows=[r for r in rows if r[1].strip().endswith('.cfg')][::6]
O={'compact':['--compact','4096'],'cspill':['--compact','4096','--spill','D/s'],'spill':['--spill','D/s'],'autoram':['--auto-ram','256M'],'ckpt':['--checkpoint','D/c'],'slots':['--slots','1048576']}
def one(j):
    (t,c),m=j; d=tempfile.mkdtemp(dir=S+'/tmp')
    try:
        p=subprocess.run([S+'/v040/warpspec','check',R+t,R+c.strip(),'--cpu-backend','interp','--json',*[x.replace('D/',d+'/') for x in O[m]]],cwd=d,capture_output=True,timeout=20,env=dict(os.environ,WARPSPEC_NO_GPU='1',WARPSPEC_CACHE_DIR=S+'/cache-v4'))
        try:
            r=json.loads(p.stdout); return m,p.returncode,r['result'],((r.get('error') or {}).get('message') or '')[:150]
        except ValueError: return m,p.returncode,'nojson',p.stderr.decode()[:150]
    except subprocess.TimeoutExpired: return m,'timeout','',''
    finally: shutil.rmtree(d,ignore_errors=True)
C=collections.Counter(cf.ThreadPoolExecutor(3).map(one,[(r,m) for r in rows for m in O]))
for k,n in sorted(C.items(),key=str): print(n,k)
