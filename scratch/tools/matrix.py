#!/usr/bin/env python3
"""matrix.py BINS(comma: old,new) MODES(comma) spec|cfg|flags ... : runs each row/mode in parallel (4 at once)"""
import sys,json,subprocess,os,re,tempfile,time
from concurrent.futures import ThreadPoolExecutor
S=os.environ["S"]; BIN={"old":os.environ["OLD"],"new":os.environ["NEW"],"dev":S+"/devt/debug/warpspec","rel":S+"/rel8","base":S+"/symbase"}
MODES={"jit":"--cpu --cpu-backend jit","interp":"--cpu --cpu-backend interp","auto":"--cpu","compact":"--cpu --compact 65536","spill":"--cpu --compact 65536 --spill SPDIR",
"jcompact":"--cpu --cpu-backend jit --compact 65536","jspill":"--cpu --cpu-backend jit --compact 65536 --spill SPDIR",
"hspill":"--cpu --spill SPDIR","jhspill":"--cpu --cpu-backend jit --spill SPDIR","cont":"--cpu --cpu-backend jit --continue","dfid":"--cpu --cpu-backend jit --dfid 200","fp128":"--cpu --cpu-backend jit --fp128",
"sim":"--cpu --cpu-backend jit --simulate --num-traces 5 --seed 1 --depth 200","gen":"--cpu --cpu-backend jit --generate --num-traces 5 --seed 1 --depth 200","slots":"--cpu --slots 1048576","cold":"--cpu --no-cache","ckpt":"CKPT"}
MODES.update({k[2:]:v for k,v in []})
def run(job):
    b,spec,cfg,flags,mode=job
    cmd=[BIN[b],"check",spec]+([cfg] if cfg else [])+MODES.get(mode,mode).replace("SPDIR",S+"/w/sp").replace("CKPT","--cpu --checkpoint "+tempfile.mkdtemp(dir=S+"/w")).split()+flags+["--json"]
    t=time.time()
    try: p=subprocess.run(cmd,capture_output=True,text=True,timeout=float(os.environ.get("T","50")))
    except subprocess.TimeoutExpired: return job,"TIMEOUT"
    try: v=json.loads(p.stdout)
    except Exception: return job,f"exit {p.returncode} NOJSON {p.stdout[:150]!r} {p.stderr[:150]!r}"
    s=v.get("stats") or {}; e=v.get("error") or {}; sb=v.get("stopped_bfs") or v.get("compiled_bfs") or {}
    g=lambda k:s.get(k,sb.get(k)); w=v.get("auto_widen"); tr=v.get("trace"); sim=v.get("simulation")
    r=f"exit {p.returncode} {v['cpu_backend']} {g('generated')}/{g('distinct')}/{g('depth')}"
    if tr: r+=f" trace{len(tr)}"
    if v.get("violation"): r+=f" {v['violation'].get('property')}"
    if v["prints"]: r+=f" prints{len(v['prints'])}"
    if sim: r+=" sim"+str({k:sim[k] for k in ('traces','states_generated','states','behaviors') if k in sim})
    if e: r+=f" [{e.get('kind')}: {str(e.get('message'))[:int(os.environ.get('M','130'))]}]"
    if w: r+=f" widen{[ (x['to'].get('int_bits'),x['to'].get('seq_words'),x['to'].get('set_cap')) for x in w['steps']]}"+(f" refused:{w['refused'][:60]}" if w.get('refused') else "")
    return job,r+f" {time.time()-t:.1f}s"
bins=sys.argv[1].split(","); modes=sys.argv[2].split(",")
jobs=[]
for row in sys.argv[3:]:
    p=(row.split("|")+["",""])[:3]
    for m in modes:
        for b in bins: jobs.append((b,p[0],p[1],p[2].split(),m))
with ThreadPoolExecutor(4) as ex:
    for j,r in ex.map(run,jobs): print(f"{os.path.basename(j[1])}{'+'+os.path.basename(j[2]) if j[2] else ''} {j[4]:9} {j[0]}: {r}",flush=True)
