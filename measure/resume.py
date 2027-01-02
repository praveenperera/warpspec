#!/usr/bin/env python3
"""resume.py LIST OUT: each spec plain, then paused before each level and resumed, W2 threads for the resumed run"""
import sys,json,os,tempfile,shutil,concurrent.futures as cf
sys.argv,av=[sys.argv[0],os.devnull,os.devnull],sys.argv
import importlib.util
S=os.environ['S']; REPO='/home/user/warpspec'; B=os.environ['NEW']
src=open(os.path.dirname(os.path.abspath(__file__))+'/sweep.py').read().replace('\nmain()\n','\n'); exec(src)
sys.argv=av; W1=os.environ.get('W1','1'); W2=os.environ.get('W2','1'); MAX=int(os.environ.get('MAXD','4'))
def go(tla,cfg,d,env,*x,w='1'):
    p=run([B,'check',REPO+'/'+tla,REPO+'/'+cfg,'--cpu','--json','--threads',w,'--skip-liveness',*x],d,env,40)
    if p is None: return dict(exit='timeout')
    try: j=json.loads(p.stdout); r=sig(j); r['printed']=j.get('prints') or []; r['stderr']=p.stderr.decode()[-300:]; return r
    except Exception: return dict(exit=p.returncode,result='nojson',msg=p.stderr.decode()[-300:])
K=['exit','gen','dist','sgen','sdist','depth','viol','tl','tr','lh','err']
def one(row):
    tla,cfg=row; d=tempfile.mkdtemp(dir=S+'/tmp'); out=dict(tla=tla,cfg=cfg,rows=[])
    try:
        env=dict(os.environ,WARPSPEC_CACHE_DIR=S+'/cache-new',WARPSPEC_NO_GPU='1')
        p=go(tla,cfg,d,env); out['plain']={k:p.get(k) for k in ['exit','gen','dist','depth','engine','msg']}
        for at in range(1,MAX+1):
            ck=f'{d}/c{at}'
            a=go(tla,cfg,d,dict(env,TLAGPU_PAUSE_AT_DEPTH=str(at)),'--checkpoint',ck,'--checkpoint-interval','100000',w=W1)
            if a['exit']!=3:
                diff=[k for k in K if a.get(k)!=p.get(k)]+([] if a.get('printed')==p.get('printed') else ['prints'])
                out['rows'].append(dict(at=at,end='unpaused',diff=diff,notes=a.get('notes'),msg=a.get('msg')))
                break
            b=go(tla,cfg,d,env,'--recover',ck,w=W2)
            diff=[(k,str(p.get(k))[:60],str(b.get(k))[:60]) for k in K if b.get(k)!=p.get(k)]
            if b['exit'] in (12,13,11): pr=(a['printed']+b.get('printed',[]))[:len(p['printed'])]==p['printed']
            else: pr=a['printed']+b.get('printed',[])==p['printed']
            if not pr: diff.append('prints')
            out['rows'].append(dict(at=at,end='resumed',mode=(a.get('ck') or {}).get('mode'),engine=b.get('engine'),diff=diff,msg=b.get('msg')))
        return out
    finally: shutil.rmtree(d,ignore_errors=True)
rows=[l.rstrip('\n').split('\t')[:2] for l in open(av[1])]
with cf.ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex, open(av[2],'w') as o:
    for r in ex.map(one,rows): o.write(json.dumps(r)+'\n'); o.flush()
