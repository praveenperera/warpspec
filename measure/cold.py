import subprocess,sys,time,tempfile,os,json,statistics as st
S=os.environ['S']; rows=[l.split() for l in open(sys.argv[1])][:20]; reps=int(sys.argv[2])
bins={'v040':S+'/v040/warpspec','new':sys.argv[3]}
modes={'compact':['--compact','65536'],'spill':['--spill',None],'auto-ram':['--auto-ram','1G'],'slots':['--slots','65536']}
out=open(sys.argv[4],'w')
for tla,cfg in rows:
  for mode,a in modes.items():
    t={k:[] for k in bins}; rc={}
    for r in range(reps):
      for k in (('v040','new') if r%2==0 else ('new','v040')):
        with tempfile.TemporaryDirectory(dir=S) as d:
          env=dict(os.environ,WARPSPEC_CACHE_DIR=d+'/c',XDG_CACHE_HOME=d+'/x',HOME=d); env.pop('WARPSPEC_TIER0',None)
          args=[x or d+'/sp' for x in a]
          t0=time.perf_counter(); p=subprocess.run([bins[k],'check',tla,cfg,'--cpu','--json']+args,env=env,capture_output=True,cwd='/home/user/warpspec')
          t[k].append(time.perf_counter()-t0)
          try: v=json.loads(p.stdout); rc[k]=(p.returncode,(v.get('stats')or{}).get('distinct'),v.get('cpu_backend'),(v.get('tier0')or{}).get('outcome'))
          except Exception: rc[k]=(p.returncode,)
    print(json.dumps(dict(cfg=cfg,mode=mode,**{k:st.median(v) for k,v in t.items()},rc=rc)),file=out,flush=True)
