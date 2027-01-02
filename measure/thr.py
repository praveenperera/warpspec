import json,subprocess,os,collections
from concurrent.futures import ThreadPoolExecutor as X
from load import *
S=os.environ['S'];T='/home/user/warpspec/'
lost=[c for c in D if ans(D[c].get(('v4','pause'))) and not ans(D[c]['new','pause']) and ans(D[c]['new','plain'])]
def f(c):
    p=subprocess.run([S+'/bin/base','check',T+D[c]['new','plain']['tla'],T+c,'--cpu','--json','--threads','4','--cpu-backend','interp'],capture_output=True,cwd=S+'/tmp',timeout=30); j=json.loads(p.stdout); return c,j['threads'],len(j['prints'])
r=list(X(4).map(f,lost)); print(len(r),collections.Counter((t,bool(p)) for _,t,p in r)); print([c for c,t,_ in r if t!=4][:60])
