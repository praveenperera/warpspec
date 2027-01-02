"""vs.py TLCFILE MODES files: compares dev with TLC's exit and counts, prints differences"""
import sys,subprocess,re,os
S=os.environ["S"]; t={}
for l in open(sys.argv[1]):
    m=re.match(r"(\S+) exit (\d+) (\S+)",l)
    if m: t[m[1]]=(int(m[2]),m[3])
fs=[f for f in sys.argv[3:] if f[:-4] in t]
o=subprocess.run([sys.executable,"-I",S+"/matrix.py","dev",sys.argv[2]]+fs,capture_output=True,text=True).stdout
ok=bad=0
for l in o.splitlines():
    m=re.match(r"(\S+)\.tla (\S+) +dev: (.*)",l)
    if not m: continue
    r=re.match(r"exit (\d+) (\S+) (\S+)",m[3]); e=t[m[1]]
    if r and int(r[1])==e[0] and r[3]==e[1]: ok+=1
    else: bad+=1; print(l[:230],"| TLC",e)
print("ok",ok,"differ",bad)
