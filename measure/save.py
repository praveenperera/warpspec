import subprocess,os,json,concurrent.futures as cf,collections,re,csv
S=os.environ['S'];R='/home/user/warpspec/'
real={l.split('\t')[1].strip() for l in open(S+'/report/measure/pl.tsv')}
rows=set()
for l in open(S+'/report/measure/lost.tsv'):
    f=l.rstrip('\n').split('\t')
    if 'pause' in f or 'ckpt' in f:
        c=next(x for x in f if x.endswith('.cfg')); rows.add(c)
d={l.split('\t')[1].strip():l.split('\t')[0] for l in open(S+'/report/measure/decl.tsv')}
d.update({l.split('\t')[1].strip():l.split('\t')[0] for l in open(S+'/report/measure/rest.tsv')})
def r(c):
    try:p=subprocess.run([S+'/bin/proto2','check',R+d[c],R+c,'--cpu-backend','interp','--json','--threads','1'],capture_output=True,timeout=20,cwd=S+'/tmp',env=dict(os.environ,PROTO_SAVE='1',WARPSPEC_NO_GPU='1',WARPSPEC_CACHE_DIR=S+'/cache-new'))
    except subprocess.TimeoutExpired: return c,'timeout',[]
    return c,p.returncode,[tuple(map(int,re.findall(r'\d+',x))) for x in p.stderr.decode().splitlines() if x.startswith('SAVE')]
C=collections.Counter();names=collections.defaultdict(list)
for c,x,l in cf.ThreadPoolExecutor(4).map(r,sorted(rows)):
    o=any(a[2] for a in l);f=any(a[3] for a in l);n=any(a[4] for a in l)
    k=('levels>=2' if len(l)>=2 else 'levels<2','really paused' if c in real else '','opaque' if o else '','filter' if f else '','unnormalized' if n else '')
    C[k]+=1;names[k].append(c.split('/')[-1])
print(len(rows))
for k,n in C.most_common(): print(n,k,names[k][:12] if any(k[2:]) else '')
