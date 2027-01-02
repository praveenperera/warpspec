import csv,gzip,os,collections
S=os.environ['S'];M=S+'/report/measure/'
rows=list(csv.DictReader(gzip.open(M+'results.tsv.gz','rt'),delimiter='\t'))
P={r['cfg']:r for r in rows if r['binary']=='base' and r['mode']=='plain'}
V={(r['cfg'],r['mode']):r for r in rows if r['binary']=='v0.4.0'}
lost=collections.defaultdict(list)
for r in csv.DictReader(open(M+'lost.tsv'),delimiter='\t'):
    if r['base_plain_answers']=='True': lost[r['option']].append(r['cfg'])
for o,cs in lost.items():
    big=[(c.split('/')[-1],P[c]['peak_rss_mib'],P[c]['distinct']) for c in cs if float(P[c]['peak_rss_mib'] or 0)>18+56]
    cap=[(c.split('/')[-1],P[c]['distinct']) for c in cs if int(P[c]['distinct'] or 0)>{'compact64':512,'compact':32768,'cspill':32768}.get(o,10**12)]
    print(o,len(cs),'rss>74:',big,'over capacity:',cap, [V[c,o]['distinct'] for c,_ in [(x,0) for x in cs if (x.split('/')[-1],P[x]['distinct']) in cap]])
