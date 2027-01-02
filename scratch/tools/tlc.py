import sys,subprocess,re,os
from concurrent.futures import ThreadPoolExecutor
S=os.environ["S"];J=os.environ["JAR"]
def r(f):
    n=f[:-4]
    p=subprocess.run(["java","-XX:+UseSerialGC","-Xmx500m","-cp",J,"tlc2.TLC","-workers","1","-noGenerateSpecTE","-metadir",f"{S}/w/tlc/{n}",f],capture_output=True,text=True)
    o=p.stdout; m=re.findall(r"(\d+) states generated, (\d+) distinct",o); d=re.findall(r"depth of the complete state graph search is (\d+)",o)
    e=re.findall(r"Error: (.*)",o)
    return n,f"{n} exit {p.returncode} {m[-1][0]+'/'+m[-1][1] if m else None}/{d[0] if d else '?'} states{len(re.findall(r'^State ',o,re.M))} {e[:2]}"
with ThreadPoolExecutor(3) as ex:
    for n,x in ex.map(r,sys.argv[1:]): print(x,flush=True)
