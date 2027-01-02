# samp.py SPEC DELAY COUNT: innermost warpspec frames of the busy thread
import subprocess,sys,time,re,os,signal
S=os.environ['S']; f,delay,n=sys.argv[1],float(sys.argv[2]),int(sys.argv[3])
p=subprocess.Popen([S+'/devt/debug/warpspec','check','--cpu-backend','jit','--no-cache','--json',f],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
for _ in range(n):
    time.sleep(delay)
    if p.poll() is not None: print('ended'); break
    o=subprocess.run(['gdb','-p',str(p.pid),'-batch','-ex','thread apply all bt 60'],capture_output=True,text=True,errors='replace').stdout
    best=[]
    for t in re.split(r'\nThread ',o):
        fr=[re.sub(r'^#\d+\s+(0x\w+ in )?','',l) for l in t.splitlines() if l.startswith('#')]
        fr=[re.sub(r' \(.*','',x)[:110] for x in fr]
        if fr and not re.search('futex|wait|poll|join',fr[0]): best=max(best,fr,key=len)
    names=[x for i,x in enumerate(best) if re.search('warpspec|cranelift|regalloc',x) and x not in best[:i]]
    print('\n'.join(names[:int(os.environ.get('N','18'))])); print('---')
p.kill()
