# how far peak RSS and process growth pass a resident limit
import subprocess,os,json,concurrent.futures as cf,time
S=os.environ['S'];M=S+'/report/measure'
def r(a):
    c,mib,th=a
    q=subprocess.Popen([S+'/bin/proto2','check','Grow.tla',c,'--cpu-backend','interp','--json','--threads',th],cwd=M,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=dict(os.environ,WARPSPEC_NO_GPU='1',WARPSPEC_CACHE_DIR=S+'/cache-new',**({'PROTO_RAM':str(mib<<20)} if mib else {})))
    o=q.stdout.read();_,_,ru=os.wait4(q.pid,0);j=json.loads(o);return a,j['exit_code'],(j.get('stats') or {}).get('distinct'),ru.ru_maxrss/1024,((j.get('error') or {}).get('message') or '')[:230]
jobs=[(c,m,t) for c in ('G20.cfg','G120.cfg') for m in (0,1,4,16,32,64,128) for t in ('1','4')]
for x in cf.ThreadPoolExecutor(2).map(r,jobs): print(*x)
