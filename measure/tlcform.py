import sys,os,re,json,subprocess,tempfile,shutil
S=os.environ['S'];T='/home/user/warpspec'; B={'v4':S+'/v040/warpspec','new':S+'/bin/base'}
k,n=map(int,os.environ['PART'].split('/')); rows=[l.split() for l in open(sys.argv[1])][k::n]; o=open(sys.argv[2],'a')
def go(b,t,c,extra,d,env={}):
    try: p=subprocess.run([B[b],'tlc','-workers','1','-noGenerateSpecTE','-config',f'{T}/{c}',*extra,f'{T}/{t}'],cwd=d,capture_output=True,timeout=10,env=dict(os.environ,WARPSPEC_CACHE_DIR=S+'/cache-'+b,**env))
    except subprocess.TimeoutExpired: return dict(exit='timeout')
    x=p.stdout.decode(errors='replace'); m=re.findall(r'^(\d+) states generated, (\d+) distinct',x,re.M); dp=re.findall(r'complete state graph search is (\d+)',x)
    return dict(exit=p.returncode,gen=int(m[-1][0]) if m else None,dist=int(m[-1][1]) if m else None,depth=int(dp[-1]) if dp else None,tl=len(re.findall(r'^State \d+:',x,re.M)),tail=(x+p.stderr.decode(errors='replace'))[-250:] if p.returncode==1 else '')
for t,c in rows:
    for b in ('new','v4'):
        d=tempfile.mkdtemp(dir=S+'/tmp')
        r={'plain':go(b,t,c,[],d),'checkpoint':go(b,t,c,['-checkpoint','1','-metadir',d+'/m'],d)}
        p=go(b,t,c,['-checkpoint','1','-metadir',d+'/p'],d,{'TLAGPU_PAUSE_AT_DEPTH':'2'}); r['pause']=p
        if p['exit']==3: r['recover']=go(b,t,c,['-recover',d+'/p'],d)
        o.write(json.dumps(dict(bin=b,tla=t,cfg=c,r=r))+'\n');o.flush(); shutil.rmtree(d,ignore_errors=True)
