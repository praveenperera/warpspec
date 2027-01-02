import subprocess,os,sys,json,time
def r(a,env={}):
    t=time.time();q=subprocess.Popen(a,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=dict(os.environ,WARPSPEC_CACHE_DIR='/tmp/claude-0/s/789471559403/scratchpad/cache-new',**env));o=q.stdout.read();_,st,ru=os.wait4(q.pid,0);return o,ru.ru_maxrss/1024,time.time()-t
B=os.environ['S']+'/bin/base'
for c in sys.argv[1:]:
    for x in (['--cpu-backend','interp'],['--cpu-backend','jit'],['--cpu-backend','jit','--compact','65536'],['--cpu-backend','jit','--spill','sp','--spill-ram','1M'],['--cpu-backend','jit','--compact','65536','--spill','sp','--spill-ram','1M']):
        for th in ('1','4'):
            o,m,t=r([B,'check','Grow.tla',c,'--cpu','--json','--threads',th,*x]); j=json.loads(o); s=j['stats'] or {}
            print(c,th,' '.join(x),j['exit_code'],s.get('distinct'),'rss %.0f MiB'%m,'%.2fs'%t,(j.get('error') or {}).get('message','')[:80],(j.get('runner') or {}).get('index'))
