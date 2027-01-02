#!/usr/bin/env python3
"""sweep.py LIST OUT MODE... : run each (bin,mode) on each tla<TAB>cfg of LIST, 4 at a time"""
import sys,json,subprocess,os,tempfile,shutil,concurrent.futures as cf,hashlib,time
S=os.environ['S']; REPO='/home/user/warpspec'
BIN={'v4':S+'/v040/warpspec','new':os.environ.get('NEW',S+'/bin/base')}
OPT={'plain':[], 'jit':['--cpu-backend','jit'], 'interp':['--cpu-backend','interp'],
 'compact':['--compact','4096'],'compact64':['--compact','64'],'spill':['--spill','@D/s','--spill-ram','64M'],
 'cspill':['--compact','4096','--spill','@D/s','--spill-ram','64M'],
 'slots':['--slots','1048576'],'frontier':['--frontier','65536'],'autoram':['--auto-ram','256M'],
 'ckpt':['--checkpoint','@D/c','--checkpoint-interval','0'],}
class P: pass
def run(a,cwd,env,tmo):
    import threading
    o=open(cwd+'/.out','w+b');e=open(cwd+'/.err','w+b')
    q=subprocess.Popen(a,cwd=cwd,env=env,stdout=o,stderr=e,stdin=subprocess.DEVNULL); dead=[]
    w=threading.Timer(tmo,lambda:(dead.append(1),q.kill())); w.start()
    _,st,ru=os.wait4(q.pid,0); w.cancel(); q.returncode=os.waitstatus_to_exitcode(st)
    o.seek(0);e.seek(0);p=P();p.returncode=q.returncode;p.stdout=o.read();p.stderr=e.read();p.rss=ru.ru_maxrss//1024
    return None if dead else p
def states(t): return [s.get('tla') or s.get('vars') for s in t or [] if isinstance(s,dict)]
def lasso(l): return {k:(states(v) if isinstance(v,list) else v) for k,v in (l or {}).items()} if isinstance(l,dict) else (states(l) if l else None)
def H(x): return hashlib.sha1(json.dumps(x,sort_keys=True).encode()).hexdigest()[:8]
def sig(j):
    st=j.get('stats') or {}; sb=j.get('stopped_bfs') or {}; cb=j.get('compiled_bfs') or {}
    t=j.get('trace') or []; l=lasso(j.get('lasso_trace'))
    return dict(exit=j['exit_code'],result=j['result'],gen=st.get('generated'),dist=st.get('distinct'),depth=st.get('depth'),
      sgen=(sb or cb).get('generated'),sdist=(sb or cb).get('distinct'),viol=j.get('violation') and H(j['violation']),vt=j.get('violation'),tl=len(t),tr=[[x.get('action'),x.get('tla')] for x in t][:400],th=H(states(t)),lh=H(l),
      engine=j.get('cpu_backend'),err=(j.get('error') or {}).get('kind'),msg=((j.get('error') or {}).get('message') or '')[:400],
      comp=j.get('compile'),prints=len(j.get('prints') or []),ph=H(j.get('prints')),
      notes=j.get('notes'),runner=(j.get('runner') or {}).get('index') if isinstance(j.get('runner'),dict) else None,ck=j.get('checkpoint'))
def one(b,mode,tla,cfg):
    if mode=='pause': return pause(b,tla,cfg)
    return plain(b,mode,tla,cfg)
def pause(b,tla,cfg):
    d=tempfile.mkdtemp(dir=S+'/tmp')
    try:
        env=dict(os.environ,WARPSPEC_CACHE_DIR=S+'/cache-'+b,WARPSPEC_NO_GPU='1')
        out=[]
        for ex,e in ((['--checkpoint',d+'/c','--checkpoint-interval','0'],dict(env,TLAGPU_PAUSE_AT_DEPTH='2')),(['--recover',d+'/c'],env)):
            p=run([BIN[b],'check',REPO+'/'+tla,REPO+'/'+cfg,'--cpu','--json','--threads','1',*ex],d,e,20)
            if p is None: return dict(exit='timeout')
            try: r=sig(json.loads(p.stdout))
            except Exception as x: r=dict(exit=p.returncode,result='nojson')
            out.append(r)
            if r['exit']!=3: break
        r=dict(out[-1]); r['first']=out[0]['exit']; r['ck1']=out[0].get('ck'); return r
    finally: shutil.rmtree(d,ignore_errors=True)
def plain(b,mode,tla,cfg):
    d=tempfile.mkdtemp(dir=S+'/tmp')
    try:
        env=dict(os.environ,WARPSPEC_CACHE_DIR=S+'/cache-'+b,WARPSPEC_NO_GPU='1')
        extra=[x.replace('@D',d) for x in OPT[mode]]
        t0=time.time()
        try: p=run([BIN[b],'check',REPO+'/'+tla,REPO+'/'+cfg,*([] if mode=='frontier' else ['--cpu']),'--json','--threads',os.environ.get('W','1'),*extra],d,env,float(os.environ.get('TMO','20')))
        except subprocess.TimeoutExpired: return dict(exit='timeout')
        if p is None: return dict(exit='timeout')
        try: r=sig(json.loads(p.stdout))
        except Exception as e: return dict(exit=p.returncode,result='nojson',msg=(p.stdout[-200:]+p.stderr[-300:]).decode(errors='replace'))
        r['rss']=p.rss; r['secs']=round(time.time()-t0,2)
        if mode=='ckpt': r['files']=sorted(os.listdir(d+'/c')) if os.path.isdir(d+'/c') else None
        return r
    finally: shutil.rmtree(d,ignore_errors=True)
def main():
    rows=[l.rstrip('\n').split('\t')[:2] for l in open(sys.argv[1])]
    part=os.environ.get('PART'); 
    if part: k,n=map(int,part.split('/')); rows=rows[k::n]
    jobs=[(b,m,t,c) for t,c in rows for b,m in (x.split(':') for x in sys.argv[3:])]
    os.makedirs(S+'/tmp',exist_ok=True)
    with cf.ThreadPoolExecutor(int(os.environ.get("J","4"))) as ex, open(sys.argv[2],'a') as o:
        for (b,m,t,c),r in zip(jobs,ex.map(lambda j:one(*j),jobs)):
            o.write(json.dumps(dict(bin=b,mode=m,tla=t,cfg=c,**r))+'\n'); o.flush()
main()
