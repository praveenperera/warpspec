import sys,os,re,json,subprocess,tempfile,shutil
S=os.environ['S'];T='/home/user/warpspec'
rows=[l.split() for l in open(sys.argv[1])]; k,n=map(int,os.environ['PART'].split('/'))
o=open(sys.argv[2],'a')
for t,c in rows[k::n]:
    d=tempfile.mkdtemp(dir=S+'/tmp')
    try:
        p=subprocess.run(['java','-Xmx2g','-XX:+UseSerialGC','-XX:TieredStopAtLevel=1','-cp',f'{T}/tools/tla2tools.jar:{T}/tools/CommunityModules-deps.jar','tlc2.TLC','-workers','1','-metadir',d+'/m','-noGenerateSpecTE','-config',f'{T}/{c}',f'{T}/{t}'],cwd=d,capture_output=True,timeout=40)
        x=p.stdout.decode(errors='replace')
        m=re.findall(r'^(\d+) states generated, (\d+) distinct',x,re.M); dp=re.findall(r'complete state graph search is (\d+)',x)
        v=re.findall(r'(Invariant \S+ is violated|Deadlock reached|Temporal properties were violated|property \S+ (?:of \S+ )?is violated|Error: .*)',x)
        r=dict(exit=p.returncode,gen=int(m[-1][0]) if m else None,dist=int(m[-1][1]) if m else None,depth=int(dp[-1]) if dp else None,viol=v[:2],tl=len(re.findall(r'^State \d+:',x,re.M)))
    except subprocess.TimeoutExpired: r=dict(exit='timeout')
    shutil.rmtree(d,ignore_errors=True)
    o.write(json.dumps(dict(tla=t,cfg=c,**r))+'\n');o.flush()
