import subprocess,os,json,concurrent.futures as cf,collections
S=os.environ['S'];R='/home/user/warpspec/'
rows=[l.rstrip('\n').split('\t')[:2] for l in open(S+'/report/measure/pl.tsv')]
def r(a):
    t,c=a
    try:p=subprocess.run([S+'/bin/proto','check',R+t,R+c,'--cpu-backend','interp','--json','--threads','4'],capture_output=True,timeout=25,cwd=S+'/tmp',env=dict(os.environ,WARPSPEC_NO_GPU='1',WARPSPEC_CACHE_DIR=S+'/cache-new'))
    except subprocess.TimeoutExpired: return c,'timeout',0,0,[]
    j=json.loads(p.stdout);return c,j['exit_code'],j['threads'],len(j.get('prints') or []),[n for n in j.get('notes') or []]
for x in cf.ThreadPoolExecutor(2).map(r,rows): print(*x)
