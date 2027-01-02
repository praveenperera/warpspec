import json,os,sys
S=os.environ['S']; L=lambda n: json.load(open(f'{S}/perf.{n}.json'))
a,b=sys.argv[1:3]; A,B=L(a),L(b)
t=lambda r:(r.get('build_s') or 0)+(r.get('gen_s') or 0)
both=[k for k in A if k in B and t(A[k])>0 and t(B[k])>0]
print('models compiled by both',len(both),'compile s',round(sum(t(A[k]) for k in both),1),round(sum(t(B[k]) for k in both),1),'rss MB sum',sum(A[k]['rss'] for k in both)//1024,sum(B[k]['rss'] for k in both)//1024)
print('-- time up'); 
for k in sorted(both,key=lambda k:t(A[k])-t(B[k]))[:0:-1][:0]: pass
for k in sorted(both,key=lambda k:t(B[k])-t(A[k]),reverse=True)[:22]: print(f'{os.path.basename(k):34} {t(A[k]):.2f} -> {t(B[k]):.2f}  gen {A[k]["gen_s"]:.2f}->{B[k]["gen_s"]:.2f} build {A[k]["build_s"]:.2f}->{B[k]["build_s"]:.2f}')
print('-- rss up')
for k in sorted(both,key=lambda k:B[k]['rss']-A[k]['rss'],reverse=True)[:14]: print(f'{os.path.basename(k):34} {A[k]["rss"]//1024} -> {B[k]["rss"]//1024}')
print('-- answers that differ (exit, counts)')
for k in A:
    x,y=A[k],B.get(k,{})
    if (x.get('exit'),x.get('n'))!=(y.get('exit'),y.get('n')): print(os.path.basename(k),x.get('exit'),x.get('n'),x.get('err','')[:70],'->',y.get('exit'),y.get('n'),y.get('err','')[:110], 'timeout' if y.get('timeout') else '', 'TO' if x.get('timeout') else '')
