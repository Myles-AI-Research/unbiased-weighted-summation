"""Exact replay of small discrete schedules on the archived CPU probe."""
import json,sys
from pathlib import Path
from time import perf_counter as now
from itertools import permutations,product
from collections import defaultdict
import numpy as np
from design import fit,evaluate,sample
J=range(4)

def pivotal(w,u):
    # For b=n-1, the omission law is specified by the inclusion marginals.
    t=0
    for i,x in enumerate(sorted(w)):
        if i and sum(sorted(w)[:i+1])/i >= x:
            t=sum(sorted(w)[:i+1])/i
    p=np.minimum(1,w/t)
    assert abs(p.sum()-3)<1e-12
    return [(1-p[i],(w/p)@u-w[i]*u[i]/p[i],i) for i in J if p[i]<1]

def cached(w,u):
    # Rejection-resampling duplicates gives sequential PPS without replacement.
    # Rao-Blackwellize the first draw given the unordered set.
    mass=np.zeros(4); num=np.zeros(4)
    for i,j,k,h in permutations(J):
        p=w[i]*w[j]/(1-w[i])*w[k]/(1-w[i]-w[j])
        mass[h]+=p
        num[h]+=p*u[i]
    return [(p,v/p,h) for h,(p,v) in enumerate(zip(mass,num))]

def head(w,u):
    i,j,k,l=np.argsort(-w)
    return [(w[r]/(w[k]+w[l]),w[i]*u[i]+w[j]*u[j]+(w[k]+w[l])*u[r],m) for r,m in ((k,l),(l,k))]

def policies(w,u):
    t=w@u
    out={}
    out['full']=[(1.,t,-1)]
    ix=np.argsort(-w)[:3]
    out['top']=[(1.,w[ix]@u[ix]/w[ix].sum(),next(iter(set(J)-set(ix))))]
    out['head']=head(w,u)
    out['pivotal']=pivotal(w,u)
    out['cache']=cached(w,u)
    out['iid']=[(w[i]*w[j]*w[k],(u[i]+u[j]+u[k])/3,tuple({i,j,k})) for i,j,k in product(J,repeat=3)]
    out['vote']=[(t**i*(1-t)**(3-i)*[1,3,3,1][i],i/3,-2) for i in range(4)]
    return out

def point(p,y):
    p=np.clip(p,1e-14,1-1e-14)
    return np.array([float((p>.5)==y),(p-y)**2,-np.log(p if y else 1-p)])

def getone(r,rng):
    w,u,y,sec=np.array(r['w']),np.array(r['u']),r['y'],np.array(r['seconds'])
    t=w@u
    tab=policies(w,u)
    times=defaultdict(float)
    values={}
    for name in ['fixed','feedback']:
        a=now()
        d=fit(w,name=='feedback')
        b=now()
        for _ in range(5):
            sample(d,lambda j:u[j],rng)
        times[name]=(b-a)+(now()-b)/5
        values[name]=d['risk']
        values[name+'_fit']=b-a
        tab[name]=evaluate(d,u)
    rows={}
    for name,law in tab.items():
        assert abs(sum(p for p,x,j in law)-1)<1e-7
        bias=sum(p*x for p,x,j in law)-t
        if name!='top':assert abs(bias)<1e-7
        def cost(j):
            if isinstance(j,tuple):return sum(sec[k+2] for k in j)
            if j==-2:return 3*w@sec[2:6]
            return sum(sec[k+2] for k in J if k!=j)
        rows[name]=np.r_[sum(p*(x-t)**2 for p,x,j in law),sum(p*point(x,y) for p,x,j in law),
                          sec[1]+times[name]+sum(p*cost(j) for p,x,j in law)]
    return rows,values

def main(path):
    data=[json.loads(l) for l in open(path,encoding='utf8')]
    rng=np.random.default_rng(541)
    for task in dict.fromkeys(d['task'] for d in data):
        block=[d for d in data if d['task']==task]
        assert [d['i'] for d in block]==list(range(16 if task.startswith('dev') else 64))
        a=[getone(d,rng) for d in block]
        rows={k:np.array([r[k] for r,v in a]) for k in a[0][0]}
        values={k:np.array([v[k] for r,v in a]) for k in a[0][1]}
        print(task,'label MSE, expected accuracy, Brier, NLL, serial seconds (replay)')
        for k,v in rows.items():print(k, *np.round(v.mean(0),8))
        w,u,y,d,c,f,s=[np.array([l[k] for l in block]) for k in ['w','u','y','direct','dummy','forced','seconds']]
        t=(w*u).sum(1)
        for k,p,tm in [('direct',d,s[:,0]),('dummy',c,s[:,-1]),('forced',f,s[:,1]+s[:,6]),('uniform',u.mean(1),s[:,1:6].sum(1))]:
            print(k,np.round(np.mean([point(x,z) for x,z in zip(p,y)],0),7),round(tm.mean(),5),'positive',sum(p>.5))
        shifted=np.array([[point(p,z) for p,z in zip((np.roll(w,i,axis=0)*u).sum(1),y)] for i in range(1,len(y))]).mean(1)
        print('shifts min median max',np.round(np.quantile(shifted,[0,.5,1],axis=0),7))
        ratio=values['fixed']/values['feedback']-1
        print('vertex improvement > 1e-5',sum(ratio>1e-5),'max',round(ratio.max(),7))
        print('full positive',sum(t>.5),'u spread > .1',sum(np.ptp(u,axis=1)>.1),'fit ms',*[round(1000*values[k+'_fit'].mean(),3) for k in ['fixed','feedback']])
        gap=rows['fixed'][:,0]-rows['feedback'][:,0]
        for k in ['fixed','head','cache','pivotal','top']:
            print('feedback beats',k,sum(rows['feedback'][:,0]+1e-10<rows[k][:,0]))
        print('fixed minus feedback MSE, extremes by id',[(int(i),round(gap[i],10)) for i in [gap.argmin(),gap.argmax()]])
        for k in ['fixed','feedback']:
            pick=ratio>1e-5
            if pick.any():print(k,'selected MSE',round(rows[k][pick,0].mean(),10))
        print(flush=True)
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('rows.jsonl'))

