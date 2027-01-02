# forced-jit build time, peak memory and verdict of each corpus model. Usage: perf.py OUT BIN JOBS
import json,subprocess,sys,glob,os,time,resource,concurrent.futures as cf,tempfile,shutil
out,bin_,jobs=sys.argv[1:4]
specs=sorted(s for s in glob.glob('specs/regress/*.tla')+glob.glob('tests/specs/*.tla')+glob.glob('specs/*/MC*.tla')+glob.glob('corpus/examples/specifications/*/*.tla') if os.path.exists(s[:-4]+'.cfg'))
def go(s):
    with tempfile.TemporaryDirectory() as d:
        t=time.time(); p=None
        f=open(d+'/o','w+')
        p=subprocess.Popen([bin_,'check','--cpu-backend','jit','--no-cache','--json','--threads','1',s],stdout=f,stderr=subprocess.DEVNULL)
        end=t+20
        while True:
            pid,st,ru=os.wait4(p.pid,os.WNOHANG)
            if pid: break
            if time.time()>end:
                p.kill(); pid,st,ru=os.wait4(p.pid,0); return s,{'timeout':True,'rss':ru.ru_maxrss}
            time.sleep(0.01)
        p.returncode=0
        f.seek(0); x=f.read()
        r={'rss':ru.ru_maxrss,'cpu':ru.ru_utime+ru.ru_stime,'wall':time.time()-t}
        try: v=json.loads(x)
        except Exception: r['raw']=x[-200:]; return s,r
        t=v.get('timings') or {}; st=v.get('stats') or v.get('compiled_bfs') or {}
        e=v.get('error') or {}
        r|={'exit':v.get('exit_code'),'gen_s':t.get('generate_s'),'build_s':t.get('build_s'),'n':[st.get(k) for k in('generated','distinct','depth')],'err':(e.get('message') or '')[:160],'backend':v.get('cpu_backend')}
        return s,r
with cf.ThreadPoolExecutor(int(jobs)) as p: res=dict(p.map(go,specs))
json.dump(res,open(out,'w'),indent=0); print(len(res))
